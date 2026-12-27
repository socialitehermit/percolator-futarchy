import Futarchy.Proofs.HistoryBase

/-!
# Futarchy.Proofs.HistoryStep

Complete single-step transition semantics for all 18 instructions of
`Futarchy.GovernanceModule.dispatch`, proving:
- `initRealm_step` .. `redeemLpQuote_step` (all 18 handlers)
- `ours_step`, `other_step`, `reap_step`, `carry`
- `onlyTheOwnerChangesAPosition : OnlyTheOwnerChangesAPosition`

Zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/
set_option autoImplicit false

namespace Futarchy.Proofs.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.HandlerContract
open Futarchy Futarchy.GovernanceModule Futarchy.Audit
open Futarchy.Proofs.ChecksInside

/-! ### Shared helpers -/

private theorem add_ok {a b r : UInt64} (h : (Scalar.add a b).eval = .ok r) :
    r = a + b ∧ a.toNat + b.toNat < 2 ^ 64 ∧ r.toNat = a.toNat + b.toNat := by
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else .error Err.arithmeticOverflow) = .ok r at h
  split at h
  · next fits => obtain rfl := Except.ok.inj h; exact ⟨rfl, fits, MathAuto.toNat_add_eq fits⟩
  · cases h

private theorem sub_ok {a b r : UInt64} (h : (Scalar.sub a b).eval = .ok r) :
    r = a - b ∧ b.toNat ≤ a.toNat ∧ r.toNat = a.toNat - b.toNat := by
  change (if b.toNat ≤ a.toNat then Except.ok (a - b) else .error _) = .ok r at h
  split at h
  · next le => obtain rfl := Except.ok.inj h; exact ⟨rfl, le, UInt64.toNat_sub_of_le a b le⟩
  · cases h

private theorem scalar_bind_ok {α β : Type} (m : Scalar α) (f : α → Scalar β) (b : β) :
    (m >>= f).eval = .ok b ↔ ∃ a, m.eval = .ok a ∧ (f a).eval = .ok b := by
  show (m.eval >>= fun a => (f a).eval) = .ok b ↔ _
  cases m.eval with
  | error e => simp [Bind.bind, Except.bind]
  | ok a => simp [Bind.bind, Except.bind]

private theorem scalar_pure_ok {α : Type} (a b : α) :
    (Pure.pure a : Scalar α).eval = .ok b ↔ b = a := by
  change Except.ok a = Except.ok b ↔ b = a
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => h ▸ rfl⟩

private theorem applyWordsBytes_eq_afterWrites (data : ByteArray) (fs : Contract.Words) :
    DslLifecycle.applyWordsBytes data fs =
      afterWrites { key := Pubkey.zero, owner := Pubkey.zero, lamports := 0, data := data, executable := false } fs := by
  induction fs generalizing data with
  | nil => rfl
  | cons f rest ih =>
    rw [DslLifecycle.applyWordsBytes, afterWrites_cons]
    exact ih _

private theorem inputs_key_eq {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (i : Fin n) :
    d.inputs.key i = d.key i := rfl

private theorem inputs_acct_eq {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (i : Fin n) :
    d.inputs.acct i = d.c.acctOrEmpty (d.key i) := rfl

private theorem inputs_ix_eq {op : UInt8} {n : Nat} (d : Attempt dispatch op n) :
    d.inputs.ix = d.ix := rfl

private theorem size_iff {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (i : Fin n) (size : UInt64) :
    UInt64.ofNat (d.inputs.acct i).data.size = size ↔ (d.c.acctOrEmpty (d.key i)).data.size = size.toNat := by
  have small : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  constructor
  · intro same; rw [← same, UInt64.toNat_ofNat']; exact (Nat.mod_eq_of_lt small).symm
  · intro same; change UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size = size; rw [same, UInt64.ofNat_toNat]

private theorem signer_iff {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (i : Fin n) :
    ({ signer := true } : AccountSpec (Fin n)).Sat d.inputs i ↔ d.key i ∈ d.sg :=
  (d.sat_plain i _ rfl rfl rfl rfl rfl).trans ⟨fun both => both.2 rfl, fun signed => ⟨nofun, fun _ => signed⟩⟩

private theorem written {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ok : d.ok)
    {R : Type} {read : ByteArray → R} {i : Fin n} (only : (d.account i read).OnlyDataChanges) :
    d.committed.acctOrEmpty (d.key i) =
      { d.c.acctOrEmpty (d.key i) with data := (d.after.acctOrEmpty (d.key i)).data } := by
  have live : (d.after.acctOrEmpty (d.key i)).lamports ≠ 0 := by
    have same := congrArg ChainAcct.lamports only.2.1
    exact fun zero => only.1 (same.symm.trans zero)
  rw [← d.after_survivor ok live]; exact only.2.1

private theorem written_is {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ok : d.ok)
    {R : Type} {read : ByteArray → R} {i : Fin n} (only : (d.account i read).OnlyDataChanges)
    {size : UInt64} {tag : UInt32}
    (owner : (d.c.acctOrEmpty (d.key i)).owner = d.pid)
    (sized : (d.c.acctOrEmpty (d.key i)).data.size = size.toNat)
    (tagged : byteArrayReadU32 (d.after.acctOrEmpty (d.key i)).data 0 = tag) :
    Is d.pid size tag (d.committed.acctOrEmpty (d.key i)) ∧
      (d.committed.acctOrEmpty (d.key i)).data = (d.after.acctOrEmpty (d.key i)).data := by
  rw [written ok only]
  exact ⟨⟨owner, only.2.2.trans sized, tagged⟩, rfl⟩

private theorem written_live {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ok : d.ok)
    {R : Type} {read : ByteArray → R} {i : Fin n} (only : (d.account i read).OnlyDataChanges) :
    (d.committed.acctOrEmpty (d.key i)).lamports ≠ 0 := by
  rw [written ok only]; exact only.1

private theorem Live.of_rest {pid : Pubkey} {c c' : Chain} (live : Live pid c) (keys : List Pubkey)
    (rest : ∀ k, k ∉ keys → c'.acctOrEmpty k = c.acctOrEmpty k)
    (listed : ∀ k ∈ keys, at_ pid c' k ≠ .none → (c'.acctOrEmpty k).lamports ≠ 0) : Live pid c' := by
  intro k there
  by_cases here : k ∈ keys
  · exact listed k here there
  · unfold at_ at there; rw [rest k here] at there ⊢; exact live k there

theorem Untouched.look {pid : Pubkey} {a b : ChainAcct} (same : Untouched a b) :
    look pid b = look pid a := by
  rw [same.1]; exact look_congr rfl rfl

private theorem free_of_unused {pid : Pubkey} {a : ChainAcct} {s : UInt64}
    (unused : IsRecord a pid s 0) : look pid a = .none := look_unused unused.2.2.2

private theorem apart_fin {op : UInt8} {n : Nat} {d : Attempt dispatch op n}
    (count : d.metas.length = n) (dist : d.Distinct) {i j : Fin n} (ne : i ≠ j) :
    d.key i ≠ d.key j := d.apart_of_distinct count dist ne

private theorem spec_rec {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (i : Fin n)
    {s : UInt64} {m : UInt32} {w : Bool} {e : UInt64}
    (sat : ({ writable := w, owner := .program, minSize := s, exactSize := some s,
              tag := some (0, m), errTag := e } : AccountSpec (Fin n)).Sat d.inputs i) :
    IsRecord (d.c.acctOrEmpty (d.key i)) d.pid s m :=
  ⟨sat.lamports rfl, sat.owner, (size_iff d i s).mp (sat.exactSize s rfl), sat.tag 0 m rfl⟩

private theorem spec_realm {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (i : Fin n) {w : Bool}
    (sat : ({ realmSpec with writable := w } : AccountSpec (Fin n)).Sat d.inputs i) :
    IsRecord (d.c.acctOrEmpty (d.key i)) d.pid FutarchyRealm.size FUT_REALM_MAGIC :=
  spec_rec d i sat

private theorem spec_prop {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (i : Fin n) {w : Bool}
    (sat : (proposalSpec w : AccountSpec (Fin n)).Sat d.inputs i) :
    IsRecord (d.c.acctOrEmpty (d.key i)) d.pid GovProposal.size GOV_PROP_MAGIC :=
  spec_rec d i sat

private theorem spec_mkt {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (i : Fin n) {w : Bool}
    (sat : (marketSpec w : AccountSpec (Fin n)).Sat d.inputs i) :
    IsRecord (d.c.acctOrEmpty (d.key i)) d.pid FutarchyMarket.size FUT_MARKET_MAGIC :=
  spec_rec d i sat

private theorem spec_pos {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (i : Fin n) {w : Bool}
    (sat : (posSpec w : AccountSpec (Fin n)).Sat d.inputs i) :
    IsRecord (d.c.acctOrEmpty (d.key i)) d.pid TraderPosition.size FUT_POS_MAGIC :=
  spec_rec d i sat

private theorem ran_plain {op : UInt8} {n : Nat} {d : Attempt dispatch op n}
    {k : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64}
    (mem : (op, exactly n (Handler.entry h getClockSlot dupErr) Err.invalidArgument) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (quiet : ∀ a slot new p, (h d.c.slot).after a slot new p = Pure.pure ())
    (ok : d.ok) (fits : n < 2 ^ 64 := by decide) :
    d.Meets (h d.c.slot) ∧
      ∃ v new, (h d.c.slot).read.eval d.inputs = .ok v ∧
        ((h d.c.slot).compute v d.c.slot).eval = .ok new ∧
        WroteBut d.c d.committed d.pid
          (List.ofFn fun i => (d.key ((h d.c.slot).targets i), ((h d.c.slot).fields i v d.c.slot new).words)) [] := by
  have met := d.met h dispatch_eq mem safe bound ok fits
  obtain ⟨_, _, _, v, new, read, computed⟩ := d.met h dispatch_eq mem safe bound ok fits
  have ⟨_, _, did⟩ := d.quiet_did h dispatch_eq mem safe bound quiet ok fits
  exact ⟨met, v, new, read, computed, did v new read computed⟩

private theorem transfer1_frame {pid : Pubkey} {c c' : Chain}
    {t src dst mint auth : Pubkey} {amt : UInt64}
    (notToken : pid ≠ splTokenProgId)
    (_sent : Transferred c c' mint src dst auth amt)
    (tWas : (c.acctOrEmpty t).owner = pid) (tNow : (c'.acctOrEmpty t).owner = pid)
    (others : ∀ k, k ∉ [t, src, dst] → c'.acctOrEmpty k = c.acctOrEmpty k) :
    ∀ k, OfTokenProgram c c' k → k ≠ src → k ≠ dst → c'.acctOrEmpty k = c.acctOrEmpty k := by
  intro k tok neS neD
  refine others k (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨fun h => ?_, neS, neD⟩
    subst h; rcases tok with o | o
    · exact notToken (tWas.symm.trans o)
    · exact notToken (tNow.symm.trans o))

private theorem transfer2_frame {pid : Pubkey} {c c' : Chain}
    {t1 t2 src dst mint auth : Pubkey} {amt : UInt64}
    (notToken : pid ≠ splTokenProgId)
    (_sent : Transferred c c' mint src dst auth amt)
    (t1Was : (c.acctOrEmpty t1).owner = pid) (t1Now : (c'.acctOrEmpty t1).owner = pid)
    (t2Was : (c.acctOrEmpty t2).owner = pid) (t2Now : (c'.acctOrEmpty t2).owner = pid)
    (others : ∀ k, k ∉ [t1, t2, src, dst] → c'.acctOrEmpty k = c.acctOrEmpty k) :
    ∀ k, OfTokenProgram c c' k → k ≠ src → k ≠ dst → c'.acctOrEmpty k = c.acctOrEmpty k := by
  intro k tok neS neD
  refine others k (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨fun h => ?_, fun h => ?_, neS, neD⟩
    · subst h; rcases tok with o | o
      · exact notToken (t1Was.symm.trans o)
      · exact notToken (t1Now.symm.trans o)
    · subst h; rcases tok with o | o
      · exact notToken (t2Was.symm.trans o)
      · exact notToken (t2Now.symm.trans o))

private theorem at_of_transfer2 {pid : Pubkey} {c c' : Chain}
    {t1 t2 src dst mint auth : Pubkey} {amt : UInt64} {r1 r2 : Rec}
    (notToken : pid ≠ splTokenProgId)
    (sent : Transferred c c' mint src dst auth amt)
    (h1 : at_ pid c' t1 = r1) (h2 : at_ pid c' t2 = r2)
    (_ne12 : t1 ≠ t2)
    (others : ∀ k, k ∉ [t1, t2, src, dst] → c'.acctOrEmpty k = c.acctOrEmpty k) :
    at_ pid c' = put (put (at_ pid c) t2 r2) t1 r1 := by
  funext k
  by_cases k1 : k = t1
  · subst k1; rw [put_same, h1]
  · rw [put_other _ _ k1]
    by_cases k2 : k = t2
    · subst k2; rw [put_same, h2]
    · rw [put_other _ _ k2]
      by_cases ends : k = src ∨ k = dst
      · have hn := token_none notToken sent ends; exact hn.2.trans hn.1.symm
      · exact congrArg (look pid) (others k (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨k1, k2, fun h => ends (.inl h), fun h => ends (.inr h)⟩))

private theorem live_of_transfer2 {pid : Pubkey} {c c' : Chain}
    {t1 t2 src dst mint auth : Pubkey} {amt : UInt64}
    (notToken : pid ≠ splTokenProgId) (live : Live pid c)
    (sent : Transferred c c' mint src dst auth amt)
    (l1 : (c'.acctOrEmpty t1).lamports ≠ 0) (l2 : (c'.acctOrEmpty t2).lamports ≠ 0)
    (others : ∀ k, k ∉ [t1, t2, src, dst] → c'.acctOrEmpty k = c.acctOrEmpty k) : Live pid c' :=
  live.of_rest [t1, t2, src, dst] others fun k hk there => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact l1
    · exact l2
    · exact absurd (token_none notToken sent (.inl rfl)).2 there
    · exact absurd (token_none notToken sent (.inr rfl)).2 there

private theorem at_of_transfer1 {pid : Pubkey} {c c' : Chain}
    {t src dst mint auth : Pubkey} {amt : UInt64} {r : Rec}
    (notToken : pid ≠ splTokenProgId)
    (sent : Transferred c c' mint src dst auth amt)
    (h1 : at_ pid c' t = r)
    (others : ∀ k, k ∉ [t, src, dst] → c'.acctOrEmpty k = c.acctOrEmpty k) :
    at_ pid c' = put (at_ pid c) t r := by
  funext k
  by_cases k1 : k = t
  · subst k1; rw [put_same, h1]
  · rw [put_other _ _ k1]
    by_cases ends : k = src ∨ k = dst
    · have hn := token_none notToken sent ends; exact hn.2.trans hn.1.symm
    · exact congrArg (look pid) (others k (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨k1, fun h => ends (.inl h), fun h => ends (.inr h)⟩))

private theorem live_of_transfer1 {pid : Pubkey} {c c' : Chain}
    {t src dst mint auth : Pubkey} {amt : UInt64}
    (notToken : pid ≠ splTokenProgId) (live : Live pid c)
    (sent : Transferred c c' mint src dst auth amt)
    (l1 : (c'.acctOrEmpty t).lamports ≠ 0)
    (others : ∀ k, k ∉ [t, src, dst] → c'.acctOrEmpty k = c.acctOrEmpty k) : Live pid c' :=
  live.of_rest [t, src, dst] others fun k hk there => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact l1
    · exact absurd (token_none notToken sent (.inl rfl)).2 there
    · exact absurd (token_none notToken sent (.inr rfl)).2 there

private theorem free_of_apart {op : UInt8} {n : Nat} {d : Attempt dispatch op n}
    (count : d.metas.length = n) (dist : d.Distinct) (i a b : Fin n) (ha : i ≠ a) (hb : i ≠ b) :
    d.key i ∉ [d.key a, d.key b] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨apart_fin count dist ha, apart_fin count dist hb⟩

private theorem free2_of_apart {op : UInt8} {n : Nat} {d : Attempt dispatch op n}
    (count : d.metas.length = n) (dist : d.Distinct) (t1 t2 src dst : Fin n)
    (h1s : t1 ≠ src) (h1d : t1 ≠ dst) (h2s : t2 ≠ src) (h2d : t2 ≠ dst) :
    (d.key t1 ∉ [d.key src, d.key dst]) ∧ (d.key t2 ∉ [d.key src, d.key dst]) :=
  ⟨free_of_apart count dist t1 src dst h1s h1d, free_of_apart count dist t2 src dst h2s h2d⟩

private theorem mem_pair {α : Type} {a b x : α} (h : x ∈ [a, b]) : x = a ∨ x = b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact h

/-! ### Op 0: `InitRealm` -/

theorem initRealm_step (d : InitRealmCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((0 : UInt8), exactly InitRealm.count
      (Handler.entryPda InitRealm.vaultAuthority InitRealm.handler FErr.aliased) Err.invalidArgument) ∈ rows := by
    rw [← initRealm_row_eq]; simp [rows]
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (.of_rows dispatch_eq mem) ok) (by decide)
  obtain ⟨_, v, _, _, _, _, read, _, _, _, wrote⟩ :=
    Handler.ran_pda_no_call InitRealm.handler (fun _ => initRealm_safe _ _) (fun _ => initRealm_bounded _ _)
      (fun _ _ _ _ => rfl) d.fits ran (by decide)
  obtain ⟨met, pda⟩ := d.met_pda InitRealm.handler dispatch_eq mem
    (fun _ => initRealm_safe _ _) (fun _ => initRealm_bounded _ _) ok (by decide)
  have pdaEq : InitRealm.vaultAuthority.canonical d.inputs =
      tryFindPda (vaultSeeds d.realm.key) (pubkeyToBytes d.pid) := by
    unfold PdaSeeds.canonical vaultSeeds
    exact congrArg (tryFindPda · _) ((List.append_nil _).trans (List.append_nil _))
  rw [PdaCheck.matchesPda_iff, pdaEq] at pda
  have atCanon : AtCanonical (vaultSeeds d.realm.key) d.pid d.authority.key := ⟨_, pda⟩
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hBmSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hQmSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hBvSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hQvSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hCount := met.count
  have hDist := met.distinct
  have unused : IsRecord d.realm.old d.pid FutarchyRealm.size 0 :=
    ((d.sat_record _ _ rfl rfl rfl rfl (by decide)).mp hRealmSat).2.2
  have bmSize : d.baseMint.old.data.size = 82 := (size_iff d 1 82).mp (hBmSat.exactSize _ rfl)
  have qmSize : d.quoteMint.old.data.size = 82 := (size_iff d 2 82).mp (hQmSat.exactSize _ rfl)
  have bvSize : d.baseVault.old.data.size = 165 := (size_iff d 3 165).mp (hBvSat.exactSize _ rfl)
  have qvSize : d.quoteVault.old.data.size = 165 := (size_iff d 4 165).mp (hQvSat.exactSize _ rfl)
  have bvLive : d.baseVault.old.lamports ≠ 0 := hBvSat.lamports rfl
  have qvLive : d.quoteVault.old.lamports ≠ 0 := hQvSat.lamports rfl
  have bvOwner : d.baseVault.old.owner = d.baseMint.old.owner := hBvSat.owner
  have qvOwner : d.quoteVault.old.owner = d.quoteMint.old.owner := hQvSat.owner
  simp only [InitRealm.handler, InitRealm.mintOk, InitRealm.vaultOk, InitRealm.notNativeMint] at read
  query_ok [DslPubkeyQuery.requireKeyEqConst_eval_ok_iff, DslPubkeyQuery.readKey, Query.arg] at read
  obtain ⟨-, ⟨hBmOwn, hBmInit, hBmFree⟩, ⟨hQmOwn, hQmInit, hQmFree⟩, -, -,
    ⟨hBvMint, hBvAuth, hBvDel, hBvState, hBvNat, hBvClose⟩,
    ⟨hQvMint, hQvAuth, hQvDel, hQvState, hQvNat, hQvClose⟩, -, -, hv⟩ := read
  have wbut : WroteBut d.c d.committed d.pid
      [(d.realm.key, ((InitRealm.handler (InitRealm.vaultAuthority.gate.signer d.inputs) d.c.slot).fields 0 v d.c.slot ()).words)] [] :=
    .of_agree wrote (fun _ _ => rfl) wrote.slot
  have data := d.newData ok wbut (List.Mem.head _) nofun unused.1 FutarchyRealm.readBytes
  have only := d.onlyData ok wbut (List.Mem.head _) nofun unused.1 FutarchyRealm.readBytes
  have others := d.onlyChanges (keys := [d.realm.key]) wbut (fun p hp => by cases List.mem_singleton.mp hp; exact List.Mem.head _) nofun
  have after : d.realm.after =
      { magic := FUT_REALM_MAGIC, vaultAuthBump := InitRealm.vaultAuthority.bump d.inputs,
        baseMint := d.baseMint.key, quoteMint := d.quoteMint.key,
        baseVault := d.baseVault.key, quoteVault := d.quoteVault.key,
        tradingPeriodSlots := byteArrayReadU64 d.ix 1, passThresholdBps := byteArrayReadU64 d.ix 9,
        nextProposalId := 0 } :=
    (congrArg (fun a : ChainAcct => FutarchyRealm.readBytes a.data) data).trans
      (by
        dsimp only [InitRealm.handler]
        rw [← hv]
        exact realm_all d.realm.old unused.2.2.1
          (InitRealm.vaultAuthority.bump d.inputs) d.baseMint.key d.quoteMint.key
          d.baseVault.key d.quoteVault.key (byteArrayReadU64 d.ix 1) (byteArrayReadU64 d.ix 9))
  have now := written_is ok only (tag := FUT_REALM_MAGIC) unused.2.1 unused.2.2.1 (congrArg FutarchyRealm.magic after)
  have rest (k : Pubkey) (ne : k ≠ d.realm.key) : d.committed.acctOrEmpty k = d.c.acctOrEmpty k :=
    others k fun h => ne (List.mem_singleton.mp h)
  refine ⟨.initRealm (r := d.realm.key) (authority := d.authority.key) (R := d.realm.after)
    (free_of_unused unused) (by rw [after]) ?_ atCanon ?_ ?_ ?_ ?_ ?_ (coins_stay notToken fun k => ?_),
    live.of_rest [d.realm.key] others fun k hk _ => by obtain rfl := List.mem_singleton.mp hk; exact written_live ok only⟩
  · funext k
    by_cases h : k = d.realm.key
    · subst h; rw [put_same]; exact (look_realm now.1).trans (congrArg Rec.realm (congrArg FutarchyRealm.readBytes now.2))
    · rw [put_other _ _ h]; exact congrArg (look d.pid) (rest k h)
  · rw [after]; exact ⟨hBmOwn, bmSize, hBmInit, hBmFree⟩
  · rw [after]; exact ⟨hQmOwn, qmSize, hQmInit, hQmFree⟩
  · rw [after]; exact ⟨⟨bvOwner.trans hBmOwn, bvSize, hBvState⟩, bvLive, hBvMint, hBvAuth, hBvDel, hBvClose, hBvNat⟩
  · rw [after]; exact ⟨⟨qvOwner.trans hQmOwn, qvSize, hQvState⟩, qvLive, hQvMint, hQvAuth, hQvDel, hQvClose, hQvNat⟩
  · rw [after]; exact apart_fin hCount hDist (i := 3) (j := 4) (by decide)
  · by_cases h : k = d.realm.key
    · subst h; exact .inl ⟨unused.2.1, fun t => notToken (now.1.1.symm.trans t)⟩
    · exact .inr (.same (rest k h))

/-! ### Op 1: `CreateProposal` -/

theorem propose_step (d : CreateProposalCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((1 : UInt8), exactly Propose.count (Handler.entry proposeHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← propose_row_eq]; simp [rows]
  obtain ⟨met, v, new, read, comp, wbut⟩ :=
    ran_plain proposeHandler mem (propose_safe _) (propose_bounded _) (fun _ _ _ _ => rfl) ok
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hPropSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have isRealm := Is.of_record (spec_realm d 0 hRealmSat)
  have unused : IsRecord d.proposal.old d.pid GovProposal.size 0 :=
    ((d.sat_record _ _ rfl rfl rfl rfl (by decide)).mp hPropSat).2.2
  simp only [proposeHandler] at read comp
  query_ok [DslPubkeyQuery.readKey, DslPubkeyQuery.argPubkey, Query.arg] at read
  obtain ⟨-, -, hKind, -, rfl⟩ := read
  rw [scalar_bind_ok] at comp; obtain ⟨ve, _, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨nn, hNn, comp⟩ := comp
  rw [scalar_pure_ok] at comp; subst comp
  obtain ⟨rfl, hFits, -⟩ := add_ok hNn
  have rData := d.newData ok wbut (List.Mem.head _) nofun (hRealmSat.lamports rfl) FutarchyRealm.readBytes
  have pData := d.newData ok wbut (List.Mem.tail _ (List.Mem.head _)) nofun unused.1 GovProposal.readBytes
  have rOnly := d.onlyData ok wbut (List.Mem.head _) nofun (hRealmSat.lamports rfl) FutarchyRealm.readBytes
  have pOnly := d.onlyData ok wbut (List.Mem.tail _ (List.Mem.head _)) nofun unused.1 GovProposal.readBytes
  have others := d.onlyChanges (keys := [d.realm.key, d.proposal.key]) wbut (fun p hp => by
    rcases mem_pair hp with rfl | rfl
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)) nofun
  have rAfter : d.realm.after = { d.realm.before with nextProposalId := d.realm.before.nextProposalId + 1 } :=
    (congrArg (fun a : ChainAcct => FutarchyRealm.readBytes a.data) rData).trans
      (by
        dsimp only [proposeHandler, DslBranch.vec2, Writes.put, Writes.nil, Writes.words, afterWrites_cons, afterWrites_nil]
        exact realm_next d.realm.old.data isRealm.2.1 (d.realm.before.nextProposalId + 1))
  have pAfter : d.proposal.after =
      { magic := GOV_PROP_MAGIC, passed := 0, actionKind := byteArrayRead d.ix 1,
        targetKind := byteArrayRead d.ix 2, realm := d.realm.key,
        proposalId := d.realm.before.nextProposalId, targetKey := byteArrayReadPubkey d.ix 11,
        receiptProgram := byteArrayReadPubkey d.ix 43, newValue := byteArrayReadU64 d.ix 3,
        votingEndSlot := ve, snapshotSupply := byteArrayReadU64 d.baseMint.old.data 36, yesVotes := 0 } :=
    (congrArg (fun a : ChainAcct => GovProposal.readBytes a.data) pData).trans
      (by
        dsimp only [proposeHandler, DslBranch.vec2]
        exact proposal_all d.proposal.old unused.2.2.1
          (byteArrayRead d.ix 1) (byteArrayRead d.ix 2) d.realm.key
          d.realm.before.nextProposalId (byteArrayReadPubkey d.ix 11) (byteArrayReadPubkey d.ix 43)
          (byteArrayReadU64 d.ix 3) ve (byteArrayReadU64 d.baseMint.old.data 36))
  have rNow := written_is ok rOnly (tag := FUT_REALM_MAGIC) isRealm.1 isRealm.2.1
    ((congrArg FutarchyRealm.magic rAfter).trans isRealm.2.2)
  have pNow := written_is ok pOnly (tag := GOV_PROP_MAGIC) unused.2.1 unused.2.2.1
    (congrArg GovProposal.magic pAfter)
  have rest (k : Pubkey) (neR : k ≠ d.realm.key) (neP : k ≠ d.proposal.key) :=
    others k (by simp [neR, neP])
  refine ⟨.createProposal (r := d.realm.key) (k := d.proposal.key) (R := d.realm.before) (p := d.proposal.after)
    (look_realm isRealm) (free_of_unused unused) hFits (by rw [pAfter]; exact hKind)
    (by rw [pAfter]) (by rw [pAfter]) (by rw [pAfter]) (by rw [pAfter]) ?_ (coins_stay notToken fun k => ?_),
    live.of_rest [d.realm.key, d.proposal.key] others fun k hk _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact written_live ok rOnly
      · exact written_live ok pOnly⟩
  · funext k
    by_cases hR : k = d.realm.key
    · subst hR; rw [put_same, ← rAfter]; exact (look_realm rNow.1).trans (congrArg Rec.realm (congrArg FutarchyRealm.readBytes rNow.2))
    · rw [put_other _ _ hR]
      by_cases hP : k = d.proposal.key
      · subst hP; rw [put_same]; exact (look_proposal pNow.1).trans (congrArg Rec.proposal (congrArg GovProposal.readBytes pNow.2))
      · rw [put_other _ _ hP]; exact congrArg (look d.pid) (rest k hR hP)
  · by_cases hR : k = d.realm.key
    · subst hR; exact .inl ⟨isRealm.1, fun t => notToken (rNow.1.1.symm.trans t)⟩
    by_cases hP : k = d.proposal.key
    · subst hP; exact .inl ⟨unused.2.1, fun t => notToken (pNow.1.1.symm.trans t)⟩
    · exact .inr (.same (rest k hR hP))

/-! ### Op 2: `OpenMarket` & Op 5: `OpenPosition` (`CreateCall`) -/

theorem openMarket_step (d : OpenMarketCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId)
    (_notSys : d.pid ≠ systemProgId) : Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((2 : UInt8), exactly OpenMarket.count
      (Handler.createEntry marketCreate openMarketHandler FErr.aliased) Err.invalidArgument) ∈ rows := by
    rw [← openMarket_row_eq]; simp [rows]
  obtain ⟨met, made⟩ := d.met_create openMarketHandler dispatch_eq mem (openMarket_safe _) (openMarket_bounded _)
    (fun i => Fin.elim0 i) ok
  obtain ⟨v, new, read, comp⟩ := met.reads
  have mk := made v new read comp
  obtain ⟨fresh, paid, surv, bytes⟩ := d.created ok mk.created id FutarchyMarket.readBytes
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hPropSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have isRealm := Is.of_record (spec_realm d 0 hRealmSat)
  have isProp := Is.of_record (spec_prop d 1 hPropSat)
  simp only [openMarketHandler] at read
  query_ok [DslPubkeyQuery.readKey] at read
  obtain ⟨-, hPropRealm, -, rfl⟩ := read
  have pdaEq : marketCreate.address.canonical d.inputs =
      tryFindPda (marketSeeds d.realm.key d.proposal.key) (pubkeyToBytes d.pid) := by
    unfold PdaSeeds.canonical marketSeeds
    unfold PdaSeeds.flatBytes PdaSeedItem.bytes; rfl
  have atCanon : AtCanonical (marketSeeds d.realm.key d.proposal.key) d.pid d.market.key := by
    have h := mk.address; rw [PdaCheck.matchesPda_iff, pdaEq] at h; exact ⟨_, h⟩
  have mEq : d.committed.acctOrEmpty d.market.key =
      (d.account marketCreate.address.account FutarchyMarket.readBytes).new :=
    (d.after_survivor ok surv).symm
  have mComm : FutarchyMarket.readBytes (d.committed.acctOrEmpty d.market.key).data =
      { magic := FUT_MARKET_MAGIC, outcome := OUTCOME_OPEN, lpSettled := 0,
        realm := d.realm.key, proposal := d.proposal.key, lpOwner := d.creator.key,
        startSlot := d.c.slot, endSlot := d.proposal.before.votingEndSlot, lastTwapSlot := d.c.slot,
        thresholdBps := d.realm.before.passThresholdBps,
        passBase := 0, passQuote := 0, failBase := 0, failQuote := 0,
        passTwapNum := 0, failTwapNum := 0, totalBase := 0, totalQuote := 0 } := by
    rw [mEq]
    refine (congrArg FutarchyMarket.readBytes bytes).trans ?_
    rw [applyWordsBytes_eq_afterWrites]
    exact market_create_all _ (by simp [DslCreateRecord.zeroData, marketCreate, FutarchyMarket.size, ByteArray.size, Array.size_replicate]) _ _ _ _ _ _
  have mIs : Is d.pid FutarchyMarket.size FUT_MARKET_MAGIC (d.committed.acctOrEmpty d.market.key) :=
    ⟨fresh.2.1, fresh.2.2.1, by
      change (FutarchyMarket.readBytes (d.committed.acctOrEmpty d.market.key).data).magic = FUT_MARKET_MAGIC
      exact congrArg FutarchyMarket.magic mComm⟩
  have free : at_ d.pid d.c d.market.key = .none := look_empty mk.created.unused.2
  have creatorSame : Untouched (d.c.acctOrEmpty d.creator.key) (d.committed.acctOrEmpty d.creator.key) := by
    refine ⟨paid.2, fun data => ?_⟩
    have zero : missing d.c.rent (d.account marketCreate.address.account FutarchyMarket.readBytes) marketCreate.size = 0 :=
      Nat.eq_zero_of_not_pos fun pos => data (mk.created.payerEmpty (Nat.lt_of_sub_pos pos))
    have sum := paid.1; rw [zero] at sum; exact Nat.le_of_eq sum.symm
  have others := d.onlyChanges (keys := [d.creator.key, d.market.key]) mk.wrote (fun p hp => nomatch hp)
    (fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; exact hk)
  have rest (k : Pubkey) (neP : k ≠ d.creator.key) (neM : k ≠ d.market.key) :=
    others k (by simp [neP, neM])
  refine ⟨.openMarket (r := d.realm.key) (prop := d.proposal.key) (mkt := d.market.key)
    (R := d.realm.before) (p := d.proposal.before) (M := FutarchyMarket.readBytes (d.committed.acctOrEmpty d.market.key).data)
    (look_realm isRealm) (look_proposal isProp) free hPropRealm
    (by rw [mComm]) (by rw [mComm]) (by rw [mComm])
    (by rw [mComm]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    atCanon ?_ ?_,
    live.of_rest [d.creator.key, d.market.key] others fun k hk there => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · unfold at_ at there; rw [creatorSame.look] at there
        have data : (d.c.acctOrEmpty d.creator.key).data.size ≠ 0 := fun e => there (look_empty e)
        have old := live d.creator.key there
        have grew := creatorSame.2 data
        intro hz
        refine old (UInt64.toNat_inj.mp (Nat.le_zero.mp (Nat.le_trans grew (Nat.le_of_eq ?_))))
        exact congrArg UInt64.toNat hz
      · rw [mEq]; exact surv⟩
  · funext k
    by_cases hM : k = d.market.key
    · subst hM; rw [put_same]; exact look_market mIs
    · rw [put_other _ _ hM]
      by_cases hP : k = d.creator.key
      · subst hP; exact @Untouched.look d.pid _ _ creatorSame
      · exact congrArg (look d.pid) (rest k hP hM)
  · intro k tok
    by_cases hM : k = d.market.key
    · subst hM; rcases tok with t | t
      · exact absurd (mk.created.unused.1.symm.trans t) (by decide)
      · exact absurd (fresh.2.1.symm.trans t) notToken
    by_cases hP : k = d.creator.key
    · subst hP; exact creatorSame
    · exact .same (rest k hP hM)

theorem openPos_step (d : OpenPosCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId)
    (_notSys : d.pid ≠ systemProgId) : Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((5 : UInt8), exactly OpenPos.count
      (Handler.createEntry positionCreate openPosHandler FErr.aliased) Err.invalidArgument) ∈ rows := by
    rw [← openPos_row_eq]; simp [rows]
  obtain ⟨met, made⟩ := d.met_create openPosHandler dispatch_eq mem (openPos_safe _) (openPos_bounded _)
    (fun i => Fin.elim0 i) ok
  obtain ⟨v, new, read, comp⟩ := met.reads
  have mk := made v new read comp
  obtain ⟨fresh, paid, surv, bytes⟩ := d.created ok mk.created id TraderPosition.readBytes
  have hMktSat := met.specs _ (List.Mem.head _)
  have isMkt := Is.of_record (spec_mkt d 0 hMktSat)
  simp only [openPosHandler] at read
  query_ok [DslPubkeyQuery.readKey] at read
  obtain ⟨-, rfl⟩ := read
  have pdaEq : positionCreate.address.canonical d.inputs =
      tryFindPda (posSeeds d.market.key d.owner.key) (pubkeyToBytes d.pid) := by
    unfold PdaSeeds.canonical posSeeds
    unfold PdaSeeds.flatBytes PdaSeedItem.bytes; rfl
  have atCanon : AtCanonical (posSeeds d.market.key d.owner.key) d.pid d.position.key := by
    have h := mk.address; rw [PdaCheck.matchesPda_iff, pdaEq] at h; exact ⟨_, h⟩
  have pEq : d.committed.acctOrEmpty d.position.key =
      (d.account positionCreate.address.account TraderPosition.readBytes).new :=
    (d.after_survivor ok surv).symm
  have pComm : TraderPosition.readBytes (d.committed.acctOrEmpty d.position.key).data =
      { magic := FUT_POS_MAGIC, claimedBase := 0, claimedQuote := 0,
        market := d.market.key, owner := d.owner.key,
        passBase := 0, passQuote := 0, failBase := 0, failQuote := 0 } := by
    rw [pEq]
    refine (congrArg TraderPosition.readBytes bytes).trans ?_
    rw [applyWordsBytes_eq_afterWrites]
    exact pos_create_all _ (by simp [DslCreateRecord.zeroData, positionCreate, TraderPosition.size, ByteArray.size, Array.size_replicate]) _ _
  have pIs : Is d.pid TraderPosition.size FUT_POS_MAGIC (d.committed.acctOrEmpty d.position.key) :=
    ⟨fresh.2.1, fresh.2.2.1, by
      change (TraderPosition.readBytes (d.committed.acctOrEmpty d.position.key).data).magic = FUT_POS_MAGIC
      exact congrArg TraderPosition.magic pComm⟩
  have free : at_ d.pid d.c d.position.key = .none := look_empty mk.created.unused.2
  have ownerSame : Untouched (d.c.acctOrEmpty d.owner.key) (d.committed.acctOrEmpty d.owner.key) := by
    refine ⟨paid.2, fun data => ?_⟩
    have zero : missing d.c.rent (d.account positionCreate.address.account TraderPosition.readBytes) positionCreate.size = 0 :=
      Nat.eq_zero_of_not_pos fun pos => data (mk.created.payerEmpty (Nat.lt_of_sub_pos pos))
    have sum := paid.1; rw [zero] at sum; exact Nat.le_of_eq sum.symm
  have others := d.onlyChanges (keys := [d.owner.key, d.position.key]) mk.wrote (fun p hp => nomatch hp)
    (fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; exact hk)
  have rest (k : Pubkey) (neO : k ≠ d.owner.key) (neP : k ≠ d.position.key) :=
    others k (by simp [neO, neP])
  refine ⟨.openPosition (mkt := d.market.key) (pos := d.position.key) (owner := d.owner.key)
    (M := d.market.before) (P := TraderPosition.readBytes (d.committed.acctOrEmpty d.position.key).data)
    (look_market isMkt) free (by rw [pComm]) (by rw [pComm])
    (by rw [pComm]; exact ⟨rfl, rfl, rfl, rfl⟩)
    atCanon ?_ ?_,
    live.of_rest [d.owner.key, d.position.key] others fun k hk there => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · unfold at_ at there; rw [ownerSame.look] at there
        have data : (d.c.acctOrEmpty d.owner.key).data.size ≠ 0 := fun e => there (look_empty e)
        have old := live d.owner.key there
        have grew := ownerSame.2 data
        intro hz
        refine old (UInt64.toNat_inj.mp (Nat.le_zero.mp (Nat.le_trans grew (Nat.le_of_eq ?_))))
        exact congrArg UInt64.toNat hz
      · rw [pEq]; exact surv⟩
  · funext k
    by_cases hP : k = d.position.key
    · subst hP; rw [put_same]; exact look_position pIs
    · rw [put_other _ _ hP]
      by_cases hO : k = d.owner.key
      · subst hO; exact @Untouched.look d.pid _ _ ownerSame
      · exact congrArg (look d.pid) (rest k hO hP)
  · intro k tok
    by_cases hP : k = d.position.key
    · subst hP; rcases tok with t | t
      · exact absurd (mk.created.unused.1.symm.trans t) (by decide)
      · exact absurd (fresh.2.1.symm.trans t) notToken
    by_cases hO : k = d.owner.key
    · subst hO; exact ownerSame
    · exact .same (rest k hO hP)

/-! ### Ops 3 & 4: `SeedBase` & `SeedQuote` -/

theorem seedBase_step (d : SeedBaseCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((3 : UInt8), exactly SeedBase.count (Handler.entry seedBaseHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← seedBase_row_eq]; simp [rows]
  obtain ⟨met, v, new, sent⟩ := d.met_transfer seedBaseHandler dispatch_eq mem (seedBase_safe _)
    (seedBase_bounded _) (fun _ _ _ _ => rfl) rfl (by decide) (by intro i; have : i = 0 := Subsingleton.elim _ _; subst this; dsimp only [seedBaseHandler, seedQuoteHandler, redeemLpBaseHandler, redeemLpQuoteHandler, seedBaseTransfer, seedQuoteTransfer, redeemLpBaseTransfer, redeemLpQuoteTransfer]; exact ⟨by decide, by decide⟩) ok
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hMktSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hLpSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have isRealm := Is.of_record (spec_realm d 0 hRealmSat)
  have isMkt := Is.of_record (spec_mkt d 1 hMktSat)
  have lpSigned := (signer_iff d 2).mp hLpSat
  have read := sent.read; have comp := sent.computed
  simp only [seedBaseHandler] at read comp
  query_ok [Query.arg] at read
  obtain ⟨-, hMktRealm, -, -, hVault, hOpen, hPbZero, hAmtPos, -, rfl⟩ := read
  rw [scalar_bind_ok] at comp; obtain ⟨_, _, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨nt, hNt, comp⟩ := comp
  rw [scalar_pure_ok] at comp
  obtain ⟨hNtEq, hFits, -⟩ := add_ok hNt
  have notEnds : d.market.key ∉ [d.lpBase.key, d.baseVault.key] :=
    free_of_apart met.count met.distinct 1 3 5 (by decide) (by decide)
  have data := d.newData ok sent.wrote (List.Mem.head _) notEnds (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have only := d.onlyData ok sent.wrote (List.Mem.head _) notEnds (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have others := d.onlyChanges (keys := [d.market.key, d.lpBase.key, d.baseVault.key]) sent.wrote (fun p hp => by cases List.mem_singleton.mp hp; exact List.Mem.head _)
    (fun k hk => by rcases mem_pair hk with rfl | rfl; exact List.Mem.tail _ (List.Mem.head _); exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have mAfter : d.market.after = { d.market.before with
      startSlot := new.startSlot, lastTwapSlot := new.lastTwap,
      passBase := byteArrayReadU64 d.ix 1, failBase := byteArrayReadU64 d.ix 1,
      totalBase := d.market.before.totalBase + byteArrayReadU64 d.ix 1 } := by
    have hNew : new.newTotal = d.market.before.totalBase + byteArrayReadU64 d.ix 1 := by
      rw [comp]; exact hNtEq
    exact (congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) data).trans
      (by rw [← hNew]; exact market_seedBase d.market.old isMkt.2.1 _ _ _ _)
  have mNow := written_is ok only (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have hAt : at_ d.pid d.committed d.market.key = .market d.market.after :=
    (look_market mNow.1).trans (by rw [mNow.2]; rfl)
  rw [mAfter] at hAt
  refine ⟨.seedBase (r := d.realm.key) (mkt := d.market.key) (mint := d.baseMint.key)
    (from_ := d.lpBase.key) (lp := d.lpOwner.key) (R := d.realm.before) (M := d.market.before)
    (look_realm isRealm) (look_market isMkt) hMktRealm hOpen hPbZero hAmtPos lpSigned hFits
    (at_of_transfer1 notToken sent.moved hAt others)
    (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault]; exact sent.moved) (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault]; exact apart_fin met.count met.distinct (i := 3) (j := 5) (by decide))
    (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault]; exact transfer1_frame notToken sent.moved isMkt.1 mNow.1.1 others),
    live_of_transfer1 notToken live sent.moved (written_live ok only) others⟩

theorem seedQuote_step (d : SeedQuoteCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((4 : UInt8), exactly SeedQuote.count (Handler.entry seedQuoteHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← seedQuote_row_eq]; simp [rows]
  obtain ⟨met, v, new, sent⟩ := d.met_transfer seedQuoteHandler dispatch_eq mem (seedQuote_safe _)
    (seedQuote_bounded _) (fun _ _ _ _ => rfl) rfl (by decide) (by intro i; have : i = 0 := Subsingleton.elim _ _; subst this; dsimp only [seedBaseHandler, seedQuoteHandler, redeemLpBaseHandler, redeemLpQuoteHandler, seedBaseTransfer, seedQuoteTransfer, redeemLpBaseTransfer, redeemLpQuoteTransfer]; exact ⟨by decide, by decide⟩) ok
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hMktSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hLpSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have isRealm := Is.of_record (spec_realm d 0 hRealmSat)
  have isMkt := Is.of_record (spec_mkt d 1 hMktSat)
  have lpSigned := (signer_iff d 2).mp hLpSat
  have read := sent.read; have comp := sent.computed
  simp only [seedQuoteHandler] at read comp
  query_ok [Query.arg] at read
  obtain ⟨-, hMktRealm, -, -, hVault, hOpen, hPqZero, hAmtPos, -, rfl⟩ := read
  rw [scalar_bind_ok] at comp; obtain ⟨_, _, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨nt, hNt, comp⟩ := comp
  rw [scalar_pure_ok] at comp
  obtain ⟨hNtEq, hFits, -⟩ := add_ok hNt
  have notEnds : d.market.key ∉ [d.lpQuote.key, d.quoteVault.key] :=
    free_of_apart met.count met.distinct 1 3 5 (by decide) (by decide)
  have data := d.newData ok sent.wrote (List.Mem.head _) notEnds (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have only := d.onlyData ok sent.wrote (List.Mem.head _) notEnds (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have others := d.onlyChanges (keys := [d.market.key, d.lpQuote.key, d.quoteVault.key]) sent.wrote (fun p hp => by cases List.mem_singleton.mp hp; exact List.Mem.head _)
    (fun k hk => by rcases mem_pair hk with rfl | rfl; exact List.Mem.tail _ (List.Mem.head _); exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have mAfter : d.market.after = { d.market.before with
      startSlot := new.startSlot, lastTwapSlot := new.lastTwap,
      passQuote := byteArrayReadU64 d.ix 1, failQuote := byteArrayReadU64 d.ix 1,
      totalQuote := d.market.before.totalQuote + byteArrayReadU64 d.ix 1 } := by
    have hNew : new.newTotal = d.market.before.totalQuote + byteArrayReadU64 d.ix 1 := by
      rw [comp]; exact hNtEq
    exact (congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) data).trans
      (by rw [← hNew]; exact market_seedQuote d.market.old isMkt.2.1 _ _ _ _)
  have mNow := written_is ok only (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have hAt : at_ d.pid d.committed d.market.key = .market d.market.after :=
    (look_market mNow.1).trans (by rw [mNow.2]; rfl)
  rw [mAfter] at hAt
  refine ⟨.seedQuote (r := d.realm.key) (mkt := d.market.key) (mint := d.quoteMint.key)
    (from_ := d.lpQuote.key) (lp := d.lpOwner.key) (R := d.realm.before) (M := d.market.before)
    (look_realm isRealm) (look_market isMkt) hMktRealm hOpen hPqZero hAmtPos lpSigned hFits
    (at_of_transfer1 notToken sent.moved hAt others)
    (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault]; exact sent.moved) (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault]; exact apart_fin met.count met.distinct (i := 3) (j := 5) (by decide))
    (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault]; exact transfer1_frame notToken sent.moved isMkt.1 mNow.1.1 others),
    live_of_transfer1 notToken live sent.moved (written_live ok only) others⟩

/-! ### Ops 6 & 7: `DepositBase` & `DepositQuote` -/

theorem depositBase_step (d : DepositBaseCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((6 : UInt8), exactly DepositBase.count (Handler.entry depositBaseHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← depositBase_row_eq]; simp [rows]
  obtain ⟨met, v, new, sent⟩ := d.met_transfer depositBaseHandler dispatch_eq mem (depositBase_safe _)
    (depositBase_bounded _) (fun _ _ _ _ => rfl) rfl (by decide) (by intro i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩; dsimp only [depositBaseHandler, depositQuoteHandler, mergeBaseHandler, mergeQuoteHandler, redeemBaseHandler, redeemQuoteHandler, depositBaseTransfer, depositQuoteTransfer, mergeBaseTransfer, mergeQuoteTransfer, redeemBaseTransfer, redeemQuoteTransfer, DslBranch.vec2]; exact ⟨by decide, by decide⟩; have : j = 0 := Subsingleton.elim _ _; subst this; dsimp only [depositBaseHandler, depositQuoteHandler, mergeBaseHandler, mergeQuoteHandler, redeemBaseHandler, redeemQuoteHandler, depositBaseTransfer, depositQuoteTransfer, mergeBaseTransfer, mergeQuoteTransfer, redeemBaseTransfer, redeemQuoteTransfer, DslBranch.vec2]; exact ⟨by decide, by decide⟩) ok
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hMktSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hPosSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hOwnSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have isRealm := Is.of_record (spec_realm d 0 hRealmSat)
  have isMkt := Is.of_record (spec_mkt d 1 hMktSat)
  have isPos := Is.of_record (spec_pos d 2 hPosSat)
  have signed := (signer_iff d 3).mp hOwnSat
  have read := sent.read; have comp := sent.computed
  simp only [depositBaseHandler] at read comp
  query_ok [Query.arg] at read
  obtain ⟨-, hMktRealm, hPosMkt, hPosOwn, -, hVault, hOpen, -, rfl⟩ := read
  rw [scalar_bind_ok] at comp; obtain ⟨_, _, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨np, hNp, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨nf, hNf, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨nt, hNt, comp⟩ := comp
  rw [scalar_pure_ok] at comp; subst comp
  obtain ⟨rfl, hFitsP, -⟩ := add_ok hNp
  obtain ⟨rfl, hFitsF, -⟩ := add_ok hNf
  obtain ⟨rfl, hFitsT, -⟩ := add_ok hNt
  obtain ⟨notEndsM, notEndsP⟩ := free2_of_apart met.count met.distinct 1 2 4 6
    (by decide) (by decide) (by decide) (by decide)
  have mData := d.newData ok sent.wrote (List.Mem.head _) notEndsM (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have mOnly := d.onlyData ok sent.wrote (List.Mem.head _) notEndsM (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have pData := d.newData ok sent.wrote (List.Mem.tail _ (List.Mem.head _)) notEndsP (hPosSat.lamports rfl) TraderPosition.readBytes
  have pOnly := d.onlyData ok sent.wrote (List.Mem.tail _ (List.Mem.head _)) notEndsP (hPosSat.lamports rfl) TraderPosition.readBytes
  have others := d.onlyChanges (keys := [d.market.key, d.position.key, d.srcBase.key, d.baseVault.key]) sent.wrote
    (fun p hp => by rcases mem_pair hp with rfl | rfl; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _))
    (fun k hk => by rcases mem_pair hk with rfl | rfl; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)); exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have mAfter : d.market.after = { d.market.before with totalBase := d.market.before.totalBase + byteArrayReadU64 d.ix 1 } :=
    (congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) mData).trans
      (market_totalBase d.market.old.data isMkt.2.1 _)
  have pAfter : d.position.after = { d.position.before with
      passBase := d.position.before.passBase + byteArrayReadU64 d.ix 1,
      failBase := d.position.before.failBase + byteArrayReadU64 d.ix 1 } :=
    (congrArg (fun a : ChainAcct => TraderPosition.readBytes a.data) pData).trans
      (pos_base d.position.old isPos.2.1 _ _)
  have mNow := written_is ok mOnly (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have pNow := written_is ok pOnly (tag := FUT_POS_MAGIC) isPos.1 isPos.2.1
    ((congrArg TraderPosition.magic pAfter).trans isPos.2.2)
  have hAtM : at_ d.pid d.committed d.market.key = .market d.market.after :=
    (look_market mNow.1).trans (by rw [mNow.2]; rfl)
  have hAtP : at_ d.pid d.committed d.position.key = .position d.position.after :=
    (look_position pNow.1).trans (by rw [pNow.2]; rfl)
  rw [mAfter] at hAtM; rw [pAfter] at hAtP
  refine ⟨.depositBase (r := d.realm.key) (mkt := d.market.key) (pos := d.position.key)
    (mint := d.baseMint.key) (from_ := d.srcBase.key) (owner := d.owner.key)
    (R := d.realm.before) (M := d.market.before) (P := d.position.before)
    (look_realm isRealm) (look_market isMkt) (look_position isPos) hMktRealm hPosMkt
    ⟨signed, hPosOwn⟩ hOpen hFitsP hFitsF hFitsT
    (at_of_transfer2 notToken sent.moved hAtM hAtP (apart_fin met.count met.distinct (i := 1) (j := 2) (by decide)) others)
    (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault]; exact sent.moved) (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault]; exact apart_fin met.count met.distinct (i := 4) (j := 6) (by decide))
    (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault]; exact transfer2_frame notToken sent.moved isMkt.1 mNow.1.1 isPos.1 pNow.1.1 others),
    live_of_transfer2 notToken live sent.moved (written_live ok mOnly) (written_live ok pOnly) others⟩

theorem depositQuote_step (d : DepositQuoteCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((7 : UInt8), exactly DepositQuote.count (Handler.entry depositQuoteHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← depositQuote_row_eq]; simp [rows]
  obtain ⟨met, v, new, sent⟩ := d.met_transfer depositQuoteHandler dispatch_eq mem (depositQuote_safe _)
    (depositQuote_bounded _) (fun _ _ _ _ => rfl) rfl (by decide) (by intro i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩; dsimp only [depositBaseHandler, depositQuoteHandler, mergeBaseHandler, mergeQuoteHandler, redeemBaseHandler, redeemQuoteHandler, depositBaseTransfer, depositQuoteTransfer, mergeBaseTransfer, mergeQuoteTransfer, redeemBaseTransfer, redeemQuoteTransfer, DslBranch.vec2]; exact ⟨by decide, by decide⟩; have : j = 0 := Subsingleton.elim _ _; subst this; dsimp only [depositBaseHandler, depositQuoteHandler, mergeBaseHandler, mergeQuoteHandler, redeemBaseHandler, redeemQuoteHandler, depositBaseTransfer, depositQuoteTransfer, mergeBaseTransfer, mergeQuoteTransfer, redeemBaseTransfer, redeemQuoteTransfer, DslBranch.vec2]; exact ⟨by decide, by decide⟩) ok
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hMktSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hPosSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hOwnSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have isRealm := Is.of_record (spec_realm d 0 hRealmSat)
  have isMkt := Is.of_record (spec_mkt d 1 hMktSat)
  have isPos := Is.of_record (spec_pos d 2 hPosSat)
  have signed := (signer_iff d 3).mp hOwnSat
  have read := sent.read; have comp := sent.computed
  simp only [depositQuoteHandler] at read comp
  query_ok [Query.arg] at read
  obtain ⟨-, hMktRealm, hPosMkt, hPosOwn, -, hVault, hOpen, -, rfl⟩ := read
  rw [scalar_bind_ok] at comp; obtain ⟨_, _, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨np, hNp, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨nf, hNf, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨nt, hNt, comp⟩ := comp
  rw [scalar_pure_ok] at comp; subst comp
  obtain ⟨rfl, hFitsP, -⟩ := add_ok hNp
  obtain ⟨rfl, hFitsF, -⟩ := add_ok hNf
  obtain ⟨rfl, hFitsT, -⟩ := add_ok hNt
  obtain ⟨notEndsM, notEndsP⟩ := free2_of_apart met.count met.distinct 1 2 4 6
    (by decide) (by decide) (by decide) (by decide)
  have mData := d.newData ok sent.wrote (List.Mem.head _) notEndsM (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have mOnly := d.onlyData ok sent.wrote (List.Mem.head _) notEndsM (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have pData := d.newData ok sent.wrote (List.Mem.tail _ (List.Mem.head _)) notEndsP (hPosSat.lamports rfl) TraderPosition.readBytes
  have pOnly := d.onlyData ok sent.wrote (List.Mem.tail _ (List.Mem.head _)) notEndsP (hPosSat.lamports rfl) TraderPosition.readBytes
  have others := d.onlyChanges (keys := [d.market.key, d.position.key, d.srcQuote.key, d.quoteVault.key]) sent.wrote
    (fun p hp => by rcases mem_pair hp with rfl | rfl; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _))
    (fun k hk => by rcases mem_pair hk with rfl | rfl; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)); exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have mAfter : d.market.after = { d.market.before with totalQuote := d.market.before.totalQuote + byteArrayReadU64 d.ix 1 } :=
    (congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) mData).trans
      (market_totalQuote d.market.old.data isMkt.2.1 _)
  have pAfter : d.position.after = { d.position.before with
      passQuote := d.position.before.passQuote + byteArrayReadU64 d.ix 1,
      failQuote := d.position.before.failQuote + byteArrayReadU64 d.ix 1 } :=
    (congrArg (fun a : ChainAcct => TraderPosition.readBytes a.data) pData).trans
      (pos_quote d.position.old isPos.2.1 _ _)
  have mNow := written_is ok mOnly (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have pNow := written_is ok pOnly (tag := FUT_POS_MAGIC) isPos.1 isPos.2.1
    ((congrArg TraderPosition.magic pAfter).trans isPos.2.2)
  have hAtM : at_ d.pid d.committed d.market.key = .market d.market.after :=
    (look_market mNow.1).trans (by rw [mNow.2]; rfl)
  have hAtP : at_ d.pid d.committed d.position.key = .position d.position.after :=
    (look_position pNow.1).trans (by rw [pNow.2]; rfl)
  rw [mAfter] at hAtM; rw [pAfter] at hAtP
  refine ⟨.depositQuote (r := d.realm.key) (mkt := d.market.key) (pos := d.position.key)
    (mint := d.quoteMint.key) (from_ := d.srcQuote.key) (owner := d.owner.key)
    (R := d.realm.before) (M := d.market.before) (P := d.position.before)
    (look_realm isRealm) (look_market isMkt) (look_position isPos) hMktRealm hPosMkt
    ⟨signed, hPosOwn⟩ hOpen hFitsP hFitsF hFitsT
    (at_of_transfer2 notToken sent.moved hAtM hAtP (apart_fin met.count met.distinct (i := 1) (j := 2) (by decide)) others)
    (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault]; exact sent.moved) (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault]; exact apart_fin met.count met.distinct (i := 4) (j := 6) (by decide))
    (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault]; exact transfer2_frame notToken sent.moved isMkt.1 mNow.1.1 isPos.1 pNow.1.1 others),
    live_of_transfer2 notToken live sent.moved (written_live ok mOnly) (written_live ok pOnly) others⟩

/-! ### Ops 8 & 9: `MergeBase` & `MergeQuote` -/

theorem mergeBase_step (d : MergeBaseCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((8 : UInt8), exactly MergeBase.count (Handler.entry mergeBaseHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← mergeBase_row_eq]; simp [rows]
  obtain ⟨met, v, new, sent⟩ := d.met_transfer mergeBaseHandler dispatch_eq mem (mergeBase_safe _)
    (mergeBase_bounded _) (fun _ _ _ _ => rfl) rfl (by decide) (by intro i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩; dsimp only [depositBaseHandler, depositQuoteHandler, mergeBaseHandler, mergeQuoteHandler, redeemBaseHandler, redeemQuoteHandler, depositBaseTransfer, depositQuoteTransfer, mergeBaseTransfer, mergeQuoteTransfer, redeemBaseTransfer, redeemQuoteTransfer, DslBranch.vec2]; exact ⟨by decide, by decide⟩; have : j = 0 := Subsingleton.elim _ _; subst this; dsimp only [depositBaseHandler, depositQuoteHandler, mergeBaseHandler, mergeQuoteHandler, redeemBaseHandler, redeemQuoteHandler, depositBaseTransfer, depositQuoteTransfer, mergeBaseTransfer, mergeQuoteTransfer, redeemBaseTransfer, redeemQuoteTransfer, DslBranch.vec2]; exact ⟨by decide, by decide⟩) ok
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hMktSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hPosSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hOwnSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have isRealm := Is.of_record (spec_realm d 0 hRealmSat)
  have isMkt := Is.of_record (spec_mkt d 1 hMktSat)
  have isPos := Is.of_record (spec_pos d 2 hPosSat)
  have signed := (signer_iff d 3).mp hOwnSat
  have read := sent.read; have comp := sent.computed
  simp only [mergeBaseHandler] at read comp
  query_ok [Query.arg] at read
  obtain ⟨-, hMktRealm, hPosMkt, hPosOwn, -, hVault, hOpen, -, rfl⟩ := read
  rw [scalar_bind_ok] at comp; obtain ⟨np, hNp, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨nf, hNf, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨nt, hNt, comp⟩ := comp
  rw [scalar_pure_ok] at comp; subst comp
  obtain ⟨rfl, hLeP, -⟩ := sub_ok hNp
  obtain ⟨rfl, hLeF, -⟩ := sub_ok hNf
  obtain ⟨rfl, hLeT, -⟩ := sub_ok hNt
  obtain ⟨notEndsM, notEndsP⟩ := free2_of_apart met.count met.distinct 1 2 6 4
    (by decide) (by decide) (by decide) (by decide)
  have mData := d.newData ok sent.wrote (List.Mem.head _) notEndsM (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have mOnly := d.onlyData ok sent.wrote (List.Mem.head _) notEndsM (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have pData := d.newData ok sent.wrote (List.Mem.tail _ (List.Mem.head _)) notEndsP (hPosSat.lamports rfl) TraderPosition.readBytes
  have pOnly := d.onlyData ok sent.wrote (List.Mem.tail _ (List.Mem.head _)) notEndsP (hPosSat.lamports rfl) TraderPosition.readBytes
  have others := d.onlyChanges (keys := [d.market.key, d.position.key, d.baseVault.key, d.dstBase.key]) sent.wrote
    (fun p hp => by rcases mem_pair hp with rfl | rfl; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _))
    (fun k hk => by rcases mem_pair hk with rfl | rfl; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)); exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have mAfter : d.market.after = { d.market.before with totalBase := d.market.before.totalBase - byteArrayReadU64 d.ix 1 } :=
    (congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) mData).trans
      (market_totalBase d.market.old.data isMkt.2.1 _)
  have pAfter : d.position.after = { d.position.before with
      passBase := d.position.before.passBase - byteArrayReadU64 d.ix 1,
      failBase := d.position.before.failBase - byteArrayReadU64 d.ix 1 } :=
    (congrArg (fun a : ChainAcct => TraderPosition.readBytes a.data) pData).trans
      (pos_base d.position.old isPos.2.1 _ _)
  have mNow := written_is ok mOnly (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have pNow := written_is ok pOnly (tag := FUT_POS_MAGIC) isPos.1 isPos.2.1
    ((congrArg TraderPosition.magic pAfter).trans isPos.2.2)
  have hAtM : at_ d.pid d.committed d.market.key = .market d.market.after :=
    (look_market mNow.1).trans (by rw [mNow.2]; rfl)
  have hAtP : at_ d.pid d.committed d.position.key = .position d.position.after :=
    (look_position pNow.1).trans (by rw [pNow.2]; rfl)
  rw [mAfter] at hAtM; rw [pAfter] at hAtP
  refine ⟨.mergeBase (r := d.realm.key) (mkt := d.market.key) (pos := d.position.key)
    (mint := d.baseMint.key) (dst := d.dstBase.key) (auth := d.authority.key)
    (R := d.realm.before) (M := d.market.before) (P := d.position.before)
    (look_realm isRealm) (look_market isMkt) (look_position isPos) hMktRealm hPosMkt
    (by rw [show d.position.before.owner = d.owner.key from hPosOwn]; exact signed) hOpen hLeP hLeF hLeT
    (at_of_transfer2 notToken sent.moved hAtM hAtP (apart_fin met.count met.distinct (i := 1) (j := 2) (by decide)) others)
    (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault]; exact sent.moved) (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault]; exact apart_fin met.count met.distinct (i := 4) (j := 6) (by decide))
    (fun k tok neD neV => transfer2_frame notToken sent.moved isMkt.1 mNow.1.1 isPos.1 pNow.1.1 others k tok (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault] at neV; exact neV) neD),
    live_of_transfer2 notToken live sent.moved (written_live ok mOnly) (written_live ok pOnly) others⟩

theorem mergeQuote_step (d : MergeQuoteCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((9 : UInt8), exactly MergeQuote.count (Handler.entry mergeQuoteHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← mergeQuote_row_eq]; simp [rows]
  obtain ⟨met, v, new, sent⟩ := d.met_transfer mergeQuoteHandler dispatch_eq mem (mergeQuote_safe _)
    (mergeQuote_bounded _) (fun _ _ _ _ => rfl) rfl (by decide) (by intro i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩; dsimp only [depositBaseHandler, depositQuoteHandler, mergeBaseHandler, mergeQuoteHandler, redeemBaseHandler, redeemQuoteHandler, depositBaseTransfer, depositQuoteTransfer, mergeBaseTransfer, mergeQuoteTransfer, redeemBaseTransfer, redeemQuoteTransfer, DslBranch.vec2]; exact ⟨by decide, by decide⟩; have : j = 0 := Subsingleton.elim _ _; subst this; dsimp only [depositBaseHandler, depositQuoteHandler, mergeBaseHandler, mergeQuoteHandler, redeemBaseHandler, redeemQuoteHandler, depositBaseTransfer, depositQuoteTransfer, mergeBaseTransfer, mergeQuoteTransfer, redeemBaseTransfer, redeemQuoteTransfer, DslBranch.vec2]; exact ⟨by decide, by decide⟩) ok
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hMktSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hPosSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hOwnSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have isRealm := Is.of_record (spec_realm d 0 hRealmSat)
  have isMkt := Is.of_record (spec_mkt d 1 hMktSat)
  have isPos := Is.of_record (spec_pos d 2 hPosSat)
  have signed := (signer_iff d 3).mp hOwnSat
  have read := sent.read; have comp := sent.computed
  simp only [mergeQuoteHandler] at read comp
  query_ok [Query.arg] at read
  obtain ⟨-, hMktRealm, hPosMkt, hPosOwn, -, hVault, hOpen, -, rfl⟩ := read
  rw [scalar_bind_ok] at comp; obtain ⟨np, hNp, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨nf, hNf, comp⟩ := comp
  rw [scalar_bind_ok] at comp; obtain ⟨nt, hNt, comp⟩ := comp
  rw [scalar_pure_ok] at comp; subst comp
  obtain ⟨rfl, hLeP, -⟩ := sub_ok hNp
  obtain ⟨rfl, hLeF, -⟩ := sub_ok hNf
  obtain ⟨rfl, hLeT, -⟩ := sub_ok hNt
  obtain ⟨notEndsM, notEndsP⟩ := free2_of_apart met.count met.distinct 1 2 6 4
    (by decide) (by decide) (by decide) (by decide)
  have mData := d.newData ok sent.wrote (List.Mem.head _) notEndsM (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have mOnly := d.onlyData ok sent.wrote (List.Mem.head _) notEndsM (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have pData := d.newData ok sent.wrote (List.Mem.tail _ (List.Mem.head _)) notEndsP (hPosSat.lamports rfl) TraderPosition.readBytes
  have pOnly := d.onlyData ok sent.wrote (List.Mem.tail _ (List.Mem.head _)) notEndsP (hPosSat.lamports rfl) TraderPosition.readBytes
  have others := d.onlyChanges (keys := [d.market.key, d.position.key, d.quoteVault.key, d.dstQuote.key]) sent.wrote
    (fun p hp => by rcases mem_pair hp with rfl | rfl; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _))
    (fun k hk => by rcases mem_pair hk with rfl | rfl; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)); exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have mAfter : d.market.after = { d.market.before with totalQuote := d.market.before.totalQuote - byteArrayReadU64 d.ix 1 } :=
    (congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) mData).trans
      (market_totalQuote d.market.old.data isMkt.2.1 _)
  have pAfter : d.position.after = { d.position.before with
      passQuote := d.position.before.passQuote - byteArrayReadU64 d.ix 1,
      failQuote := d.position.before.failQuote - byteArrayReadU64 d.ix 1 } :=
    (congrArg (fun a : ChainAcct => TraderPosition.readBytes a.data) pData).trans
      (pos_quote d.position.old isPos.2.1 _ _)
  have mNow := written_is ok mOnly (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have pNow := written_is ok pOnly (tag := FUT_POS_MAGIC) isPos.1 isPos.2.1
    ((congrArg TraderPosition.magic pAfter).trans isPos.2.2)
  have hAtM : at_ d.pid d.committed d.market.key = .market d.market.after :=
    (look_market mNow.1).trans (by rw [mNow.2]; rfl)
  have hAtP : at_ d.pid d.committed d.position.key = .position d.position.after :=
    (look_position pNow.1).trans (by rw [pNow.2]; rfl)
  rw [mAfter] at hAtM; rw [pAfter] at hAtP
  refine ⟨.mergeQuote (r := d.realm.key) (mkt := d.market.key) (pos := d.position.key)
    (mint := d.quoteMint.key) (dst := d.dstQuote.key) (auth := d.authority.key)
    (R := d.realm.before) (M := d.market.before) (P := d.position.before)
    (look_realm isRealm) (look_market isMkt) (look_position isPos) hMktRealm hPosMkt
    (by rw [show d.position.before.owner = d.owner.key from hPosOwn]; exact signed) hOpen hLeP hLeF hLeT
    (at_of_transfer2 notToken sent.moved hAtM hAtP (apart_fin met.count met.distinct (i := 1) (j := 2) (by decide)) others)
    (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault]; exact sent.moved) (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault]; exact apart_fin met.count met.distinct (i := 4) (j := 6) (by decide))
    (fun k tok neD neV => transfer2_frame notToken sent.moved isMkt.1 mNow.1.1 isPos.1 pNow.1.1 others k tok (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault] at neV; exact neV) neD),
    live_of_transfer2 notToken live sent.moved (written_live ok mOnly) (written_live ok pOnly) others⟩

/-! ### Ops 10 & 11: `TradePass` & `TradeFail` -/

theorem tradePass_step (d : TradePassCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((10 : UInt8), exactly TradeAcc.count (Handler.entry tradePassHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← tradePass_row_eq]; simp [rows]
  obtain ⟨met, v, new, read, comp, wbut⟩ :=
    ran_plain tradePassHandler mem (tradePass_safe _) (tradePass_bounded _) (fun _ _ _ _ => rfl) ok
  have hMktSat := met.specs _ (List.Mem.head _)
  have hPosSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hOwnSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have isMkt := Is.of_record (spec_mkt d 0 hMktSat)
  have isPos := Is.of_record (spec_pos d 1 hPosSat)
  have signed := (signer_iff d 2).mp hOwnSat
  simp only [tradePassHandler] at read comp
  query_ok [Query.arg] at read
  obtain ⟨-, hPosMkt, hPosOwn, hOpen, hReady, -, -, hv⟩ := read
  have ⟨⟨⟨hPbPos, hPqPos⟩, _⟩, _⟩ :
      ((0 < d.market.before.passBase.toNat ∧ 0 < d.market.before.passQuote.toNat) ∧
        0 < d.market.before.failBase.toNat) ∧ 0 < d.market.before.failQuote.toNat := by
    exact hReady
  have hSound :=
    Futarchy.Proofs.computeTrade_sound v d.c.slot true new (by rw [← hv]; exact hPbPos) (by rw [← hv]; exact hPqPos) comp
  have mData := d.newData ok wbut (List.Mem.head _) nofun (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have mOnly := d.onlyData ok wbut (List.Mem.head _) nofun (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have pData := d.newData ok wbut (List.Mem.tail _ (List.Mem.head _)) nofun (hPosSat.lamports rfl) TraderPosition.readBytes
  have pOnly := d.onlyData ok wbut (List.Mem.tail _ (List.Mem.head _)) nofun (hPosSat.lamports rfl) TraderPosition.readBytes
  have others := d.onlyChanges (keys := [d.market.key, d.position.key]) wbut
    (fun p hp => by rcases mem_pair hp with rfl | rfl; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _)) nofun
  have mAfter : d.market.after = { d.market.before with
      lastTwapSlot := d.c.slot, passBase := new.newResBase, passQuote := new.newResQuote,
      passTwapNum := new.passTwapNum, failTwapNum := new.failTwapNum } :=
    (congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) mData).trans
      (market_tradePass d.market.old isMkt.2.1 _ _ _ _ _)
  have pAfter : d.position.after = { d.position.before with
      passBase := new.newPosBase, passQuote := new.newPosQuote } :=
    (congrArg (fun a : ChainAcct => TraderPosition.readBytes a.data) pData).trans
      (pos_tradePass d.position.old isPos.2.1 _ _)
  have mNow := written_is ok mOnly (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have pNow := written_is ok pOnly (tag := FUT_POS_MAGIC) isPos.1 isPos.2.1
    ((congrArg TraderPosition.magic pAfter).trans isPos.2.2)
  have rest (k : Pubkey) (neM : k ≠ d.market.key) (neP : k ≠ d.position.key) :=
    others k (by simp [neM, neP])
  refine ⟨.tradePass (mkt := d.market.key) (pos := d.position.key)
    (M := d.market.before) (P := d.position.before) (pt := new.passTwapNum) (ft := new.failTwapNum)
    (look_market isMkt) (look_position isPos) hPosMkt (by rw [show d.position.before.owner = d.owner.key from hPosOwn]; exact signed) hOpen hPbPos hPqPos hSound.2.1 hSound.2.2.1 (by rw [← hv] at hSound; exact hSound.2.2.2.1) (by rw [← hv] at hSound; exact hSound.2.2.2.2)
    ?_ (coins_stay notToken fun k => ?_),
    live.of_rest [d.market.key, d.position.key] others fun k hk _ => by
      rcases mem_pair hk with rfl | rfl
      · exact written_live ok mOnly
      · exact written_live ok pOnly⟩
  · funext k
    by_cases hM : k = d.market.key
    · subst hM; rw [put_same, ← mAfter]; exact (look_market mNow.1).trans (by rw [mNow.2]; rfl)
    · rw [put_other _ _ hM]
      by_cases hP : k = d.position.key
      · subst hP; rw [put_same, ← pAfter]; exact (look_position pNow.1).trans (by rw [pNow.2]; rfl)
      · rw [put_other _ _ hP]; exact congrArg (look d.pid) (rest k hM hP)
  · by_cases hM : k = d.market.key
    · subst hM; exact .inl ⟨isMkt.1, fun t => notToken (mNow.1.1.symm.trans t)⟩
    by_cases hP : k = d.position.key
    · subst hP; exact .inl ⟨isPos.1, fun t => notToken (pNow.1.1.symm.trans t)⟩
    · exact .inr (.same (rest k hM hP))

theorem tradeFail_step (d : TradeFailCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((11 : UInt8), exactly TradeAcc.count (Handler.entry tradeFailHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← tradeFail_row_eq]; simp [rows]
  obtain ⟨met, v, new, read, comp, wbut⟩ :=
    ran_plain tradeFailHandler mem (tradeFail_safe _) (tradeFail_bounded _) (fun _ _ _ _ => rfl) ok
  have hMktSat := met.specs _ (List.Mem.head _)
  have hPosSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hOwnSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have isMkt := Is.of_record (spec_mkt d 0 hMktSat)
  have isPos := Is.of_record (spec_pos d 1 hPosSat)
  have signed := (signer_iff d 2).mp hOwnSat
  simp only [tradeFailHandler] at read comp
  query_ok [Query.arg] at read
  obtain ⟨-, hPosMkt, hPosOwn, hOpen, hReady, -, -, hv⟩ := read
  have ⟨⟨_, hFbPos⟩, hFqPos⟩ :
      ((0 < d.market.before.passBase.toNat ∧ 0 < d.market.before.passQuote.toNat) ∧
        0 < d.market.before.failBase.toNat) ∧ 0 < d.market.before.failQuote.toNat := by
    exact hReady
  have hSound :=
    Futarchy.Proofs.computeTrade_sound v d.c.slot false new (by rw [← hv]; exact hFbPos) (by rw [← hv]; exact hFqPos) comp
  have mData := d.newData ok wbut (List.Mem.head _) nofun (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have mOnly := d.onlyData ok wbut (List.Mem.head _) nofun (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have pData := d.newData ok wbut (List.Mem.tail _ (List.Mem.head _)) nofun (hPosSat.lamports rfl) TraderPosition.readBytes
  have pOnly := d.onlyData ok wbut (List.Mem.tail _ (List.Mem.head _)) nofun (hPosSat.lamports rfl) TraderPosition.readBytes
  have others := d.onlyChanges (keys := [d.market.key, d.position.key]) wbut
    (fun p hp => by rcases mem_pair hp with rfl | rfl; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _)) nofun
  have mAfter : d.market.after = { d.market.before with
      lastTwapSlot := d.c.slot, failBase := new.newResBase, failQuote := new.newResQuote,
      passTwapNum := new.passTwapNum, failTwapNum := new.failTwapNum } :=
    (congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) mData).trans
      (market_tradeFail d.market.old isMkt.2.1 _ _ _ _ _)
  have pAfter : d.position.after = { d.position.before with
      failBase := new.newPosBase, failQuote := new.newPosQuote } :=
    (congrArg (fun a : ChainAcct => TraderPosition.readBytes a.data) pData).trans
      (pos_tradeFail d.position.old isPos.2.1 _ _)
  have mNow := written_is ok mOnly (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have pNow := written_is ok pOnly (tag := FUT_POS_MAGIC) isPos.1 isPos.2.1
    ((congrArg TraderPosition.magic pAfter).trans isPos.2.2)
  have rest (k : Pubkey) (neM : k ≠ d.market.key) (neP : k ≠ d.position.key) :=
    others k (by simp [neM, neP])
  refine ⟨.tradeFail (mkt := d.market.key) (pos := d.position.key)
    (M := d.market.before) (P := d.position.before) (pt := new.passTwapNum) (ft := new.failTwapNum)
    (look_market isMkt) (look_position isPos) hPosMkt (by rw [show d.position.before.owner = d.owner.key from hPosOwn]; exact signed) hOpen hFbPos hFqPos hSound.2.1 hSound.2.2.1 (by rw [← hv] at hSound; exact hSound.2.2.2.1) (by rw [← hv] at hSound; exact hSound.2.2.2.2)
    ?_ (coins_stay notToken fun k => ?_),
    live.of_rest [d.market.key, d.position.key] others fun k hk _ => by
      rcases mem_pair hk with rfl | rfl
      · exact written_live ok mOnly
      · exact written_live ok pOnly⟩
  · funext k
    by_cases hM : k = d.market.key
    · subst hM; rw [put_same, ← mAfter]; exact (look_market mNow.1).trans (by rw [mNow.2]; rfl)
    · rw [put_other _ _ hM]
      by_cases hP : k = d.position.key
      · subst hP; rw [put_same, ← pAfter]; exact (look_position pNow.1).trans (by rw [pNow.2]; rfl)
      · rw [put_other _ _ hP]; exact congrArg (look d.pid) (rest k hM hP)
  · by_cases hM : k = d.market.key
    · subst hM; exact .inl ⟨isMkt.1, fun t => notToken (mNow.1.1.symm.trans t)⟩
    by_cases hP : k = d.position.key
    · subst hP; exact .inl ⟨isPos.1, fun t => notToken (pNow.1.1.symm.trans t)⟩
    · exact .inr (.same (rest k hM hP))

/-! ### Ops 12 & 13: `FinalizeMarket` & `ExecuteVeto` -/

theorem finalize_step (d : FinalizeMarketCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((12 : UInt8), exactly FinalizeAcc.count (Handler.entry finalizeHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← finalize_row_eq]; simp [rows]
  obtain ⟨met, v, new, read, _, wbut⟩ :=
    ran_plain finalizeHandler mem (finalize_safe _) (finalize_bounded _) (fun _ _ _ _ => rfl) ok
  have hPropSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hMktSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have isProp := Is.of_record (spec_prop d 1 hPropSat)
  have isMkt := Is.of_record (spec_mkt d 2 hMktSat)
  simp only [finalizeHandler] at read
  query_ok [Query.arg] at read
  obtain ⟨-, -, -, -, hUndec, hOpen, rfl⟩ := read
  have pData := d.newData ok wbut (List.Mem.head _) nofun (hPropSat.lamports rfl) GovProposal.readBytes
  have pOnly := d.onlyData ok wbut (List.Mem.head _) nofun (hPropSat.lamports rfl) GovProposal.readBytes
  have mData := d.newData ok wbut (List.Mem.tail _ (List.Mem.head _)) nofun (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have mOnly := d.onlyData ok wbut (List.Mem.tail _ (List.Mem.head _)) nofun (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have others := d.onlyChanges (keys := [d.proposal.key, d.market.key]) wbut
    (fun p hp => by rcases mem_pair hp with rfl | rfl; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _)) nofun
  have pAfter : d.proposal.after = { d.proposal.before with
      passed := if new.passWins then 1 else 0,
      snapshotSupply := new.windowSlots, yesVotes := new.passAvg } :=
    (congrArg (fun a : ChainAcct => GovProposal.readBytes a.data) pData).trans
      (proposal_finalize d.proposal.old isProp.2.1 _ _ _)
  have mAfter : d.market.after = { d.market.before with
      outcome := if new.passWins then OUTCOME_PASS else OUTCOME_FAIL,
      lastTwapSlot := d.market.before.endSlot,
      passTwapNum := new.passTwapNum, failTwapNum := new.failTwapNum } :=
    (congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) mData).trans
      (market_finalize d.market.old isMkt.2.1 _ _ _ _)
  have pNow := written_is ok pOnly (tag := GOV_PROP_MAGIC) isProp.1 isProp.2.1
    ((congrArg GovProposal.magic pAfter).trans isProp.2.2)
  have mNow := written_is ok mOnly (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have rest (k : Pubkey) (neP : k ≠ d.proposal.key) (neM : k ≠ d.market.key) :=
    others k (by simp [neP, neM])
  refine ⟨.finalizeMarket (prop := d.proposal.key) (mkt := d.market.key)
    (p := d.proposal.before) (M := d.market.before) (wins := new.passWins)
    (winSlots := new.windowSlots) (passAvg := new.passAvg)
    (pt := new.passTwapNum) (ft := new.failTwapNum)
    (look_proposal isProp) (look_market isMkt) hUndec hOpen ?_ (coins_stay notToken fun k => ?_),
    live.of_rest [d.proposal.key, d.market.key] others fun k hk _ => by
      rcases mem_pair hk with rfl | rfl
      · exact written_live ok pOnly
      · exact written_live ok mOnly⟩
  · funext k
    by_cases hP : k = d.proposal.key
    · subst hP; rw [put_same, ← pAfter]; exact (look_proposal pNow.1).trans (by rw [pNow.2]; rfl)
    · rw [put_other _ _ hP]
      by_cases hM : k = d.market.key
      · subst hM; rw [put_same, ← mAfter]; exact (look_market mNow.1).trans (by rw [mNow.2]; rfl)
      · rw [put_other _ _ hM]; exact congrArg (look d.pid) (rest k hP hM)
  · by_cases hP : k = d.proposal.key
    · subst hP; exact .inl ⟨isProp.1, fun t => notToken (pNow.1.1.symm.trans t)⟩
    by_cases hM : k = d.market.key
    · subst hM; exact .inl ⟨isMkt.1, fun t => notToken (mNow.1.1.symm.trans t)⟩
    · exact .inr (.same (rest k hP hM))

theorem executeVeto_step (d : ExecuteVetoCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((13 : UInt8), exactly VetoAcc.count (Handler.entry executeVetoHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← executeVeto_row_eq]; simp [rows]
  obtain ⟨met, v, new, read, _, wbut⟩ :=
    ran_plain executeVetoHandler mem (executeVeto_safe _) (executeVeto_bounded _) (fun _ _ _ _ => rfl) ok
  have hVpSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hVmSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hTpSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have isVp := Is.of_record (spec_prop d 1 hVpSat)
  have isVm := Is.of_record (spec_mkt d 2 hVmSat)
  have isTp := Is.of_record (spec_prop d 3 hTpSat)
  simp only [executeVetoHandler] at read
  query_ok [Query.arg] at read
  obtain ⟨-, hVpRealm, hTpRealm, -, -, hVpVeto, hVpPass, -, hTpNotVeto, hTpPass, hTargetKey, hTargetId, rfl⟩ := read
  have tData := d.newData ok wbut (List.Mem.head _) nofun (hTpSat.lamports rfl) GovProposal.readBytes
  have tOnly := d.onlyData ok wbut (List.Mem.head _) nofun (hTpSat.lamports rfl) GovProposal.readBytes
  have others := d.onlyChanges (keys := [d.targetProp.key]) wbut (fun p hp => by cases List.mem_singleton.mp hp; exact List.Mem.head _) nofun
  have tAfter : d.targetProp.after = { d.targetProp.before with passed := 2 } :=
    (congrArg (fun a : ChainAcct => GovProposal.readBytes a.data) tData).trans
      (proposal_veto d.targetProp.old.data isTp.2.1)
  have tNow := written_is ok tOnly (tag := GOV_PROP_MAGIC) isTp.1 isTp.2.1
    ((congrArg GovProposal.magic tAfter).trans isTp.2.2)
  have rest (k : Pubkey) (neT : k ≠ d.targetProp.key) := others k fun h => neT (List.mem_singleton.mp h)
  refine ⟨.executeVeto (r := d.realm.key) (vetoProp := d.vetoProp.key) (vetoMkt := d.vetoMarket.key)
    (targetProp := d.targetProp.key) (vp := d.vetoProp.before) (tp := d.targetProp.before)
    (vm := d.vetoMarket.before)
    (look_proposal isVp) (look_market isVm) (look_proposal isTp)
    hVpRealm hTpRealm hVpVeto hVpPass hTpNotVeto hTpPass hTargetKey hTargetId
    ?_ (coins_stay notToken fun k => ?_),
    live.of_rest [d.targetProp.key] others fun k hk _ => by obtain rfl := List.mem_singleton.mp hk; exact written_live ok tOnly⟩
  · funext k
    by_cases hT : k = d.targetProp.key
    · subst hT; rw [put_same, ← tAfter]; exact (look_proposal tNow.1).trans (by rw [tNow.2]; rfl)
    · rw [put_other _ _ hT]; exact congrArg (look d.pid) (rest k hT)
  · by_cases hT : k = d.targetProp.key
    · subst hT; exact .inl ⟨isTp.1, fun t => notToken (tNow.1.1.symm.trans t)⟩
    · exact .inr (.same (rest k hT))

/-! ### Ops 14–17: `RedeemBase`, `RedeemQuote`, `RedeemLpBase`, `RedeemLpQuote` -/

set_option maxHeartbeats 800000 in
theorem redeemBase_step (d : RedeemBaseCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((14 : UInt8), exactly RedeemBase.count (Handler.entry redeemBaseHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← redeemBase_row_eq]; simp [rows]
  obtain ⟨met, v, new, sent⟩ := d.met_transfer redeemBaseHandler dispatch_eq mem (redeemBase_safe _)
    (redeemBase_bounded _) (fun _ _ _ _ => rfl) rfl (by decide) (by intro i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩; dsimp only [depositBaseHandler, depositQuoteHandler, mergeBaseHandler, mergeQuoteHandler, redeemBaseHandler, redeemQuoteHandler, depositBaseTransfer, depositQuoteTransfer, mergeBaseTransfer, mergeQuoteTransfer, redeemBaseTransfer, redeemQuoteTransfer, DslBranch.vec2]; exact ⟨by decide, by decide⟩; have : j = 0 := Subsingleton.elim _ _; subst this; dsimp only [depositBaseHandler, depositQuoteHandler, mergeBaseHandler, mergeQuoteHandler, redeemBaseHandler, redeemQuoteHandler, depositBaseTransfer, depositQuoteTransfer, mergeBaseTransfer, mergeQuoteTransfer, redeemBaseTransfer, redeemQuoteTransfer, DslBranch.vec2]; exact ⟨by decide, by decide⟩) ok
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hMktSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hPosSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hOwnSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have isRealm := Is.of_record (spec_realm d 0 hRealmSat)
  have isMkt := Is.of_record (spec_mkt d 1 hMktSat)
  have isPos := Is.of_record (spec_pos d 2 hPosSat)
  have signed := (signer_iff d 3).mp hOwnSat
  have read := sent.read; have comp := sent.computed
  simp only [redeemBaseHandler] at read comp
  query_ok [Query.arg] at read
  obtain ⟨-, hMktRealm, hPosMkt, hPosOwn, -, hVault, hSettled, -, -, hv⟩ := read
  rw [scalar_bind_ok] at comp; obtain ⟨nt, hNt, comp⟩ := comp
  rw [scalar_pure_ok] at comp; subst comp
  obtain ⟨rfl, hLeT, -⟩ := sub_ok hNt
  have hSettledOr : d.market.before.outcome = OUTCOME_PASS ∨ d.market.before.outcome = OUTCOME_FAIL :=
    hSettled
  obtain ⟨notEndsM, notEndsP⟩ := free2_of_apart met.count met.distinct 1 2 6 4
    (by decide) (by decide) (by decide) (by decide)
  have mData := d.newData ok sent.wrote (List.Mem.head _) notEndsM (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have mOnly := d.onlyData ok sent.wrote (List.Mem.head _) notEndsM (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have pData := d.newData ok sent.wrote (List.Mem.tail _ (List.Mem.head _)) notEndsP (hPosSat.lamports rfl) TraderPosition.readBytes
  have pOnly := d.onlyData ok sent.wrote (List.Mem.tail _ (List.Mem.head _)) notEndsP (hPosSat.lamports rfl) TraderPosition.readBytes
  have others := d.onlyChanges (keys := [d.market.key, d.position.key, d.baseVault.key, d.dstBase.key]) sent.wrote
    (fun p hp => by rcases mem_pair hp with rfl | rfl; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _))
    (fun k hk => by rcases mem_pair hk with rfl | rfl; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)); exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  let w := if d.market.before.outcome = OUTCOME_PASS then d.position.before.passBase else d.position.before.failBase
  have hWin : v.winAmt = w := by
    rw [← hv]; dsimp only [w, FutarchyMarket.readBytes, TraderPosition.readBytes]
    by_cases h : byteArrayRead (d.c.acctOrEmpty (d.key 1)).data FutarchyMarket.outcomeOff.toNat = OUTCOME_PASS
    · simp only [inputs_acct_eq, h, ↓reduceIte]; exact (ite_eq_left h).symm
    · simp only [inputs_acct_eq, h, ↓reduceIte]; exact (ite_eq_right h).symm
  have hTot : v.mktTotal = d.market.before.totalBase := by rw [← hv]; rfl
  have hNew : v.mktTotal - v.winAmt = d.market.before.totalBase - w := by rw [hTot, hWin]
  have mAfter : d.market.after = { d.market.before with totalBase := d.market.before.totalBase - w } :=
    (congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) mData).trans
      (by dsimp only [redeemBaseHandler, DslBranch.vec2, Writes.put, Writes.nil, Writes.words, afterWrites_cons, afterWrites_nil]; rw [← hNew]; exact market_totalBase d.market.old.data isMkt.2.1 _)
  have pAfter : d.position.after = { d.position.before with claimedBase := 1, passBase := 0, failBase := 0 } :=
    (congrArg (fun a : ChainAcct => TraderPosition.readBytes a.data) pData).trans
      (by dsimp only [redeemBaseHandler, DslBranch.vec2]; rw [show v.headFirst = byteArrayReadU64 d.position.old.data 0 by rw [← hv]; rfl]; exact pos_redeemBase d.position.old isPos.2.1)
  have mNow := written_is ok mOnly (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have pNow := written_is ok pOnly (tag := FUT_POS_MAGIC) isPos.1 isPos.2.1
    ((congrArg TraderPosition.magic pAfter).trans isPos.2.2)
  have hAtM : at_ d.pid d.committed d.market.key = .market d.market.after :=
    (look_market mNow.1).trans (by rw [mNow.2]; rfl)
  have hAtP : at_ d.pid d.committed d.position.key = .position d.position.after :=
    (look_position pNow.1).trans (by rw [pNow.2]; rfl)
  rw [mAfter] at hAtM; rw [pAfter] at hAtP
  refine ⟨.redeemBase (r := d.realm.key) (mkt := d.market.key) (pos := d.position.key)
    (mint := d.baseMint.key) (dst := d.dstBase.key) (auth := d.authority.key)
    (R := d.realm.before) (M := d.market.before) (P := d.position.before) (winAmt := w)
    (look_realm isRealm) (look_market isMkt) (look_position isPos) hMktRealm hPosMkt
    (by rw [show d.position.before.owner = d.owner.key from hPosOwn]; exact signed) hSettledOr rfl (by rw [← hWin, ← hTot]; exact hLeT)
    (at_of_transfer2 notToken sent.moved hAtM hAtP (apart_fin met.count met.distinct (i := 1) (j := 2) (by decide)) others)
    (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault]; have hm := sent.moved; change Transferred d.c d.committed d.baseMint.key d.baseVault.key d.dstBase.key d.authority.key v.winAmt at hm; rw [hWin] at hm; exact hm) (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault]; exact apart_fin met.count met.distinct (i := 4) (j := 6) (by decide))
    (fun k tok neD neV => transfer2_frame notToken sent.moved isMkt.1 mNow.1.1 isPos.1 pNow.1.1 others k tok (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault] at neV; exact neV) neD),
    live_of_transfer2 notToken live sent.moved (written_live ok mOnly) (written_live ok pOnly) others⟩

set_option maxHeartbeats 800000 in
theorem redeemQuote_step (d : RedeemQuoteCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((15 : UInt8), exactly RedeemQuote.count (Handler.entry redeemQuoteHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← redeemQuote_row_eq]; simp [rows]
  obtain ⟨met, v, new, sent⟩ := d.met_transfer redeemQuoteHandler dispatch_eq mem (redeemQuote_safe _)
    (redeemQuote_bounded _) (fun _ _ _ _ => rfl) rfl (by decide) (by intro i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩; dsimp only [depositBaseHandler, depositQuoteHandler, mergeBaseHandler, mergeQuoteHandler, redeemBaseHandler, redeemQuoteHandler, depositBaseTransfer, depositQuoteTransfer, mergeBaseTransfer, mergeQuoteTransfer, redeemBaseTransfer, redeemQuoteTransfer, DslBranch.vec2]; exact ⟨by decide, by decide⟩; have : j = 0 := Subsingleton.elim _ _; subst this; dsimp only [depositBaseHandler, depositQuoteHandler, mergeBaseHandler, mergeQuoteHandler, redeemBaseHandler, redeemQuoteHandler, depositBaseTransfer, depositQuoteTransfer, mergeBaseTransfer, mergeQuoteTransfer, redeemBaseTransfer, redeemQuoteTransfer, DslBranch.vec2]; exact ⟨by decide, by decide⟩) ok
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hMktSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have hPosSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hOwnSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have isRealm := Is.of_record (spec_realm d 0 hRealmSat)
  have isMkt := Is.of_record (spec_mkt d 1 hMktSat)
  have isPos := Is.of_record (spec_pos d 2 hPosSat)
  have signed := (signer_iff d 3).mp hOwnSat
  have read := sent.read; have comp := sent.computed
  simp only [redeemQuoteHandler] at read comp
  query_ok [Query.arg] at read
  obtain ⟨-, hMktRealm, hPosMkt, hPosOwn, -, hVault, hSettled, -, -, hv⟩ := read
  rw [scalar_bind_ok] at comp; obtain ⟨nt, hNt, comp⟩ := comp
  rw [scalar_pure_ok] at comp; subst comp
  obtain ⟨rfl, hLeT, -⟩ := sub_ok hNt
  have hSettledOr : d.market.before.outcome = OUTCOME_PASS ∨ d.market.before.outcome = OUTCOME_FAIL :=
    hSettled
  obtain ⟨notEndsM, notEndsP⟩ := free2_of_apart met.count met.distinct 1 2 6 4
    (by decide) (by decide) (by decide) (by decide)
  have mData := d.newData ok sent.wrote (List.Mem.head _) notEndsM (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have mOnly := d.onlyData ok sent.wrote (List.Mem.head _) notEndsM (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have pData := d.newData ok sent.wrote (List.Mem.tail _ (List.Mem.head _)) notEndsP (hPosSat.lamports rfl) TraderPosition.readBytes
  have pOnly := d.onlyData ok sent.wrote (List.Mem.tail _ (List.Mem.head _)) notEndsP (hPosSat.lamports rfl) TraderPosition.readBytes
  have others := d.onlyChanges (keys := [d.market.key, d.position.key, d.quoteVault.key, d.dstQuote.key]) sent.wrote
    (fun p hp => by rcases mem_pair hp with rfl | rfl; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _))
    (fun k hk => by rcases mem_pair hk with rfl | rfl; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)); exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  let w := if d.market.before.outcome = OUTCOME_PASS then d.position.before.passQuote else d.position.before.failQuote
  have hWin : v.winAmt = w := by
    rw [← hv]; dsimp only [w, FutarchyMarket.readBytes, TraderPosition.readBytes]
    by_cases h : byteArrayRead (d.c.acctOrEmpty (d.key 1)).data FutarchyMarket.outcomeOff.toNat = OUTCOME_PASS
    · simp only [inputs_acct_eq, h, ↓reduceIte]; exact (ite_eq_left h).symm
    · simp only [inputs_acct_eq, h, ↓reduceIte]; exact (ite_eq_right h).symm
  have hTot : v.mktTotal = d.market.before.totalQuote := by rw [← hv]; rfl
  have hNew : v.mktTotal - v.winAmt = d.market.before.totalQuote - w := by rw [hTot, hWin]
  have mAfter : d.market.after = { d.market.before with totalQuote := d.market.before.totalQuote - w } :=
    (congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) mData).trans
      (by dsimp only [redeemQuoteHandler, DslBranch.vec2, Writes.put, Writes.nil, Writes.words, afterWrites_cons, afterWrites_nil]; rw [← hNew]; exact market_totalQuote d.market.old.data isMkt.2.1 _)
  have pAfter : d.position.after = { d.position.before with claimedQuote := 1, passQuote := 0, failQuote := 0 } :=
    (congrArg (fun a : ChainAcct => TraderPosition.readBytes a.data) pData).trans
      (by dsimp only [redeemQuoteHandler, DslBranch.vec2]; rw [show v.headFirst = byteArrayReadU64 d.position.old.data 0 by rw [← hv]; rfl]; exact pos_redeemQuote d.position.old isPos.2.1)
  have mNow := written_is ok mOnly (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have pNow := written_is ok pOnly (tag := FUT_POS_MAGIC) isPos.1 isPos.2.1
    ((congrArg TraderPosition.magic pAfter).trans isPos.2.2)
  have hAtM : at_ d.pid d.committed d.market.key = .market d.market.after :=
    (look_market mNow.1).trans (by rw [mNow.2]; rfl)
  have hAtP : at_ d.pid d.committed d.position.key = .position d.position.after :=
    (look_position pNow.1).trans (by rw [pNow.2]; rfl)
  rw [mAfter] at hAtM; rw [pAfter] at hAtP
  refine ⟨.redeemQuote (r := d.realm.key) (mkt := d.market.key) (pos := d.position.key)
    (mint := d.quoteMint.key) (dst := d.dstQuote.key) (auth := d.authority.key)
    (R := d.realm.before) (M := d.market.before) (P := d.position.before) (winAmt := w)
    (look_realm isRealm) (look_market isMkt) (look_position isPos) hMktRealm hPosMkt
    (by rw [show d.position.before.owner = d.owner.key from hPosOwn]; exact signed) hSettledOr rfl (by rw [← hWin, ← hTot]; exact hLeT)
    (at_of_transfer2 notToken sent.moved hAtM hAtP (apart_fin met.count met.distinct (i := 1) (j := 2) (by decide)) others)
    (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault]; have hm := sent.moved; change Transferred d.c d.committed d.quoteMint.key d.quoteVault.key d.dstQuote.key d.authority.key v.winAmt at hm; rw [hWin] at hm; exact hm) (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault]; exact apart_fin met.count met.distinct (i := 4) (j := 6) (by decide))
    (fun k tok neD neV => transfer2_frame notToken sent.moved isMkt.1 mNow.1.1 isPos.1 pNow.1.1 others k tok (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault] at neV; exact neV) neD),
    live_of_transfer2 notToken live sent.moved (written_live ok mOnly) (written_live ok pOnly) others⟩

theorem redeemLpBase_step (d : RedeemLpBaseCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((16 : UInt8), exactly RedeemLpBase.count (Handler.entry redeemLpBaseHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← redeemLpBase_row_eq]; simp [rows]
  obtain ⟨met, v, new, sent⟩ := d.met_transfer redeemLpBaseHandler dispatch_eq mem (redeemLpBase_safe _)
    (redeemLpBase_bounded _) (fun _ _ _ _ => rfl) rfl (by decide) (by intro i; have : i = 0 := Subsingleton.elim _ _; subst this; dsimp only [seedBaseHandler, seedQuoteHandler, redeemLpBaseHandler, redeemLpQuoteHandler, seedBaseTransfer, seedQuoteTransfer, redeemLpBaseTransfer, redeemLpQuoteTransfer]; exact ⟨by decide, by decide⟩) ok
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hMktSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have isRealm := Is.of_record (spec_realm d 0 hRealmSat)
  have isMkt := Is.of_record (spec_mkt d 1 hMktSat)
  have read := sent.read; have comp := sent.computed
  simp only [redeemLpBaseHandler] at read comp
  query_ok [Query.arg] at read
  obtain ⟨-, hMktRealm, -, -, hVault, hSettled, -, -, hv⟩ := read
  rw [scalar_bind_ok] at comp; obtain ⟨nt, hNt, comp⟩ := comp
  rw [scalar_pure_ok] at comp; subst comp
  obtain ⟨rfl, hLeT, -⟩ := sub_ok hNt
  have hSettledOr : d.market.before.outcome = OUTCOME_PASS ∨ d.market.before.outcome = OUTCOME_FAIL :=
    hSettled
  have notEnds : d.market.key ∉ [d.baseVault.key, d.dstBase.key] :=
    free_of_apart met.count met.distinct 1 5 3 (by decide) (by decide)
  have mData := d.newData ok sent.wrote (List.Mem.head _) notEnds (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have mOnly := d.onlyData ok sent.wrote (List.Mem.head _) notEnds (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have others := d.onlyChanges (keys := [d.market.key, d.baseVault.key, d.dstBase.key]) sent.wrote (fun p hp => by cases List.mem_singleton.mp hp; exact List.Mem.head _)
    (fun k hk => by rcases mem_pair hk with rfl | rfl; exact List.Mem.tail _ (List.Mem.head _); exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  let w := if d.market.before.outcome = OUTCOME_PASS then d.market.before.passBase else d.market.before.failBase
  have hWin : v.winAmt = w := by
    rw [← hv]; dsimp only [w, FutarchyMarket.readBytes, TraderPosition.readBytes]
    by_cases h : byteArrayRead (d.c.acctOrEmpty (d.key 1)).data FutarchyMarket.outcomeOff.toNat = OUTCOME_PASS
    · simp only [inputs_acct_eq, h, ↓reduceIte]; exact (ite_eq_left h).symm
    · simp only [inputs_acct_eq, h, ↓reduceIte]; exact (ite_eq_right h).symm
  have hTot : v.mktTotal = d.market.before.totalBase := by rw [← hv]; rfl
  have hNew : v.mktTotal - v.winAmt = d.market.before.totalBase - w := by rw [hTot, hWin]
  have hHead : v.headFirst = byteArrayReadU64 d.market.old.data 0 := by rw [← hv]; rfl
  have hSet : v.lpSettled = d.market.before.lpSettled := by rw [← hv]; rfl
  have mAfter : d.market.after = { d.market.before with
      lpSettled := d.market.before.lpSettled ||| LP_BASE_CLAIMED,
      passBase := 0, failBase := 0, totalBase := d.market.before.totalBase - w } := by
    have hm := congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) mData
    dsimp only [redeemLpBaseHandler] at hm
    rw [hHead, hSet, hNew] at hm
    exact hm.trans (market_redeemLpBase d.market.old isMkt.2.1 (d.market.before.lpSettled ||| LP_BASE_CLAIMED) (d.market.before.totalBase - w))
  have mNow := written_is ok mOnly (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have hAtM : at_ d.pid d.committed d.market.key = .market d.market.after :=
    (look_market mNow.1).trans (by rw [mNow.2]; rfl)
  rw [mAfter] at hAtM
  refine ⟨.redeemLpBase (r := d.realm.key) (mkt := d.market.key) (mint := d.baseMint.key)
    (dst := d.dstBase.key) (auth := d.authority.key) (R := d.realm.before) (M := d.market.before) (winAmt := w)
    (look_realm isRealm) (look_market isMkt) hMktRealm hSettledOr
    rfl (by rw [← hWin, ← hTot]; exact hLeT)
    (at_of_transfer1 notToken sent.moved hAtM others)
    (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault]; have hm := sent.moved; change Transferred d.c d.committed d.baseMint.key d.baseVault.key d.dstBase.key d.authority.key v.winAmt at hm; rw [hWin] at hm; exact hm) (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault]; exact apart_fin met.count met.distinct (i := 3) (j := 5) (by decide))
    (fun k tok neD neV => transfer1_frame notToken sent.moved isMkt.1 mNow.1.1 others k tok (by rw [show d.realm.before.baseVault = d.baseVault.key from hVault] at neV; exact neV) neD),
    live_of_transfer1 notToken live sent.moved (written_live ok mOnly) others⟩

theorem redeemLpQuote_step (d : RedeemLpQuoteCall) (ok : d.ok) (notToken : d.pid ≠ splTokenProgId) :
    Step d.pid d.sg d.c d.committed := by
  intro live
  have mem : ((17 : UInt8), exactly RedeemLpQuote.count (Handler.entry redeemLpQuoteHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← redeemLpQuote_row_eq]; simp [rows]
  obtain ⟨met, v, new, sent⟩ := d.met_transfer redeemLpQuoteHandler dispatch_eq mem (redeemLpQuote_safe _)
    (redeemLpQuote_bounded _) (fun _ _ _ _ => rfl) rfl (by decide) (by intro i; have : i = 0 := Subsingleton.elim _ _; subst this; dsimp only [seedBaseHandler, seedQuoteHandler, redeemLpBaseHandler, redeemLpQuoteHandler, seedBaseTransfer, seedQuoteTransfer, redeemLpBaseTransfer, redeemLpQuoteTransfer]; exact ⟨by decide, by decide⟩) ok
  have hRealmSat := met.specs _ (List.Mem.head _)
  have hMktSat := met.specs _ (List.Mem.tail _ (List.Mem.head _))
  have isRealm := Is.of_record (spec_realm d 0 hRealmSat)
  have isMkt := Is.of_record (spec_mkt d 1 hMktSat)
  have read := sent.read; have comp := sent.computed
  simp only [redeemLpQuoteHandler] at read comp
  query_ok [Query.arg] at read
  obtain ⟨-, hMktRealm, -, -, hVault, hSettled, -, -, hv⟩ := read
  rw [scalar_bind_ok] at comp; obtain ⟨nt, hNt, comp⟩ := comp
  rw [scalar_pure_ok] at comp; subst comp
  obtain ⟨rfl, hLeT, -⟩ := sub_ok hNt
  have hSettledOr : d.market.before.outcome = OUTCOME_PASS ∨ d.market.before.outcome = OUTCOME_FAIL :=
    hSettled
  have notEnds : d.market.key ∉ [d.quoteVault.key, d.dstQuote.key] :=
    free_of_apart met.count met.distinct 1 5 3 (by decide) (by decide)
  have mData := d.newData ok sent.wrote (List.Mem.head _) notEnds (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have mOnly := d.onlyData ok sent.wrote (List.Mem.head _) notEnds (hMktSat.lamports rfl) FutarchyMarket.readBytes
  have others := d.onlyChanges (keys := [d.market.key, d.quoteVault.key, d.dstQuote.key]) sent.wrote (fun p hp => by cases List.mem_singleton.mp hp; exact List.Mem.head _)
    (fun k hk => by rcases mem_pair hk with rfl | rfl; exact List.Mem.tail _ (List.Mem.head _); exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  let w := if d.market.before.outcome = OUTCOME_PASS then d.market.before.passQuote else d.market.before.failQuote
  have hWin : v.winAmt = w := by
    rw [← hv]; dsimp only [w, FutarchyMarket.readBytes, TraderPosition.readBytes]
    by_cases h : byteArrayRead (d.c.acctOrEmpty (d.key 1)).data FutarchyMarket.outcomeOff.toNat = OUTCOME_PASS
    · simp only [inputs_acct_eq, h, ↓reduceIte]; exact (ite_eq_left h).symm
    · simp only [inputs_acct_eq, h, ↓reduceIte]; exact (ite_eq_right h).symm
  have hTot : v.mktTotal = d.market.before.totalQuote := by rw [← hv]; rfl
  have hNew : v.mktTotal - v.winAmt = d.market.before.totalQuote - w := by rw [hTot, hWin]
  have hHead : v.headFirst = byteArrayReadU64 d.market.old.data 0 := by rw [← hv]; rfl
  have hSet : v.lpSettled = d.market.before.lpSettled := by rw [← hv]; rfl
  have mAfter : d.market.after = { d.market.before with
      lpSettled := d.market.before.lpSettled ||| LP_QUOTE_CLAIMED,
      passQuote := 0, failQuote := 0, totalQuote := d.market.before.totalQuote - w } := by
    have hm := congrArg (fun a : ChainAcct => FutarchyMarket.readBytes a.data) mData
    dsimp only [redeemLpQuoteHandler] at hm
    rw [hHead, hSet, hNew] at hm
    exact hm.trans (market_redeemLpQuote d.market.old isMkt.2.1 (d.market.before.lpSettled ||| LP_QUOTE_CLAIMED) (d.market.before.totalQuote - w))
  have mNow := written_is ok mOnly (tag := FUT_MARKET_MAGIC) isMkt.1 isMkt.2.1
    ((congrArg FutarchyMarket.magic mAfter).trans isMkt.2.2)
  have hAtM : at_ d.pid d.committed d.market.key = .market d.market.after :=
    (look_market mNow.1).trans (by rw [mNow.2]; rfl)
  rw [mAfter] at hAtM
  refine ⟨.redeemLpQuote (r := d.realm.key) (mkt := d.market.key) (mint := d.quoteMint.key)
    (dst := d.dstQuote.key) (auth := d.authority.key) (R := d.realm.before) (M := d.market.before) (winAmt := w)
    (look_realm isRealm) (look_market isMkt) hMktRealm hSettledOr
    rfl (by rw [← hWin, ← hTot]; exact hLeT)
    (at_of_transfer1 notToken sent.moved hAtM others)
    (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault]; have hm := sent.moved; change Transferred d.c d.committed d.quoteMint.key d.quoteVault.key d.dstQuote.key d.authority.key v.winAmt at hm; rw [hWin] at hm; exact hm) (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault]; exact apart_fin met.count met.distinct (i := 3) (j := 5) (by decide))
    (fun k tok neD neV => transfer1_frame notToken sent.moved isMkt.1 mNow.1.1 others k tok (by rw [show d.realm.before.quoteVault = d.quoteVault.key from hVault] at neV; exact neV) neD),
    live_of_transfer1 notToken live sent.moved (written_live ok mOnly) others⟩

/-! ### Composition over any Solana transaction history -/

theorem ours_step {dep : Deployment} {c c' : Chain} {ms : List TxAccMeta} {signers : List Pubkey}
    {data : ByteArray} {calls : List CpiCall}
    (program : dep.entrypoint = dispatch) (notToken : dep.progId ≠ splTokenProgId)
    (notSys : dep.progId ≠ systemProgId)
    (step : EntryStep dep c (.ours ms signers data calls) c') : Step dep.progId signers c c' := by
  have go {op : UInt8} {n : Nat} {d : Attempt dispatch op n}
      (ran : Ran d dep c (.ours ms signers data calls) c')
      (holds : d.ok → d.pid ≠ splTokenProgId → d.pid ≠ systemProgId → Step d.pid d.sg d.c d.committed) :
      Step dep.progId signers c c' := by
    obtain ⟨ok, pid, start, stop, same⟩ := ran
    obtain ⟨-, signed, -, -⟩ := TxEntry.ours.inj same
    rw [← pid] at notToken notSys ⊢
    rw [← start, ← stop, signed]
    exact holds ok notToken notSys
  rcases described dep c c' ms signers data calls program step with
    ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ |
    ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ |
    ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩
  · exact go ran fun ok nt _ => initRealm_step d ok nt
  · exact go ran fun ok nt _ => propose_step d ok nt
  · exact go ran fun ok nt ns => openMarket_step d ok nt ns
  · exact go ran fun ok nt _ => seedBase_step d ok nt
  · exact go ran fun ok nt _ => seedQuote_step d ok nt
  · exact go ran fun ok nt ns => openPos_step d ok nt ns
  · exact go ran fun ok nt _ => depositBase_step d ok nt
  · exact go ran fun ok nt _ => depositQuote_step d ok nt
  · exact go ran fun ok nt _ => mergeBase_step d ok nt
  · exact go ran fun ok nt _ => mergeQuote_step d ok nt
  · exact go ran fun ok nt _ => tradePass_step d ok nt
  · exact go ran fun ok nt _ => tradeFail_step d ok nt
  · exact go ran fun ok nt _ => finalize_step d ok nt
  · exact go ran fun ok nt _ => executeVeto_step d ok nt
  · exact go ran fun ok nt _ => redeemBase_step d ok nt
  · exact go ran fun ok nt _ => redeemQuote_step d ok nt
  · exact go ran fun ok nt _ => redeemLpBase_step d ok nt
  · exact go ran fun ok nt _ => redeemLpQuote_step d ok nt

/-- Another program changes no record of this one. -/
theorem other_step {dep : Deployment} {c c' : Chain} {p : Pubkey} (notSystem : dep.progId ≠ systemProgId)
    (step : EntryStep dep c (.other p) c') (live : Live dep.progId c) :
    at_ dep.progId c' = at_ dep.progId c ∧ Live dep.progId c' := by
  cases step with
  | other notOurs rules _ =>
    have each (k : Pubkey) : at_ dep.progId c' k = at_ dep.progId c k ∧
        (at_ dep.progId c k ≠ .none → (c'.acctOrEmpty k).lamports ≠ 0) := by
      by_cases mine : (c.acctOrEmpty k).owner = dep.progId
      · cases had : c.accts k with
        | none =>
          simp only [Chain.acctOrEmpty, had] at mine
          exact absurd mine.symm notSystem
        | some a =>
          have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
          rw [old] at mine
          obtain ⟨lam, more, now⟩ := rules.ownerRule k a had fun same => notOurs (same.symm.trans mine)
          have new : c'.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, now]
          have same : at_ dep.progId c' k = at_ dep.progId c k := by
            unfold at_; rw [new, old]; exact look_congr rfl rfl
          refine ⟨same, fun there zero => live k there ?_⟩
          rw [new] at zero; rw [old]
          have none_ : lam.toNat = 0 := congrArg UInt64.toNat zero
          exact UInt64.toNat_inj.mp (Nat.le_zero.mp (none_ ▸ more))
      · have was : at_ dep.progId c k = .none := look_foreign mine
        refine ⟨?_, fun there => absurd was there⟩
        rw [was]
        by_cases now : (c'.acctOrEmpty k).owner = dep.progId
        · cases get : c'.accts k with
          | none =>
            simp only [Chain.acctOrEmpty, get] at now
            exact absurd now.symm notSystem
          | some a' =>
            have new : c'.acctOrEmpty k = a' := by simp only [Chain.acctOrEmpty, get]
            rw [new] at now
            have zeros := rules.assignZeroInit dep.progId k a' (fun same => notOurs same.symm) (by
              cases had : c.accts k with
              | none => exact .inl rfl
              | some a => refine .inr ⟨a, rfl, ?_⟩; simpa only [Chain.acctOrEmpty, had] using mine) get now
            unfold at_; rw [new]
            by_cases long : 4 ≤ a'.data.size
            · refine look_unused ?_
              unfold byteArrayReadU32
              simp only [zeros 0 (by omega), zeros 1 (by omega), zeros 2 (by omega), zeros 3 (by omega), Nat.zero_add]
              rfl
            · exact look_small (by omega)
        · exact look_foreign now
    refine ⟨funext fun k => (each k).1, fun k there => ?_⟩
    rw [(each k).1] at there; exact (each k).2 there

/-- Reaping zero-lamport accounts removes no live record. -/
theorem reap_step {pid : Pubkey} {c : Chain} (live : Live pid c) :
    at_ pid (reapZeroLamportAccounts c) = at_ pid c ∧ Live pid (reapZeroLamportAccounts c) := by
  have each (k : Pubkey) (there : at_ pid c k ≠ .none) :
      (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
    have full := live k there
    cases had : c.accts k with
    | none => exact absurd (by simp only [Chain.acctOrEmpty, had]) full
    | some a =>
      have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
      have kept := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ full⟩
      rw [old]; simp only [Chain.acctOrEmpty, kept]
  have all : at_ pid (reapZeroLamportAccounts c) = at_ pid c := by
    funext k
    by_cases there : at_ pid c k = .none
    · rw [there]
      cases get : (reapZeroLamportAccounts c).accts k with
      | none => refine look_empty ?_; simp only [Chain.acctOrEmpty, get]; rfl
      | some a =>
        have had := (reapZeroLamportAccounts_accts_some.mp get).1
        have same : (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
          simp only [Chain.acctOrEmpty, get, had]
        unfold at_ at there ⊢; rw [same]; exact there
    · exact congrArg (look pid) (each k there)
  refine ⟨all, fun k there => ?_⟩
  rw [all] at there; rw [each k there]; exact live k there

/-- Induction rule for any record-and-time invariant across an arbitrary Solana history. -/
theorem carry {dep : Deployment} (program : dep.entrypoint = dispatch) (notSystem : dep.progId ≠ systemProgId)
    (notToken : dep.progId ≠ splTokenProgId) (Inv : (Pubkey → Rec) → Nat → Prop)
    (ours : ∀ c c' signers, Change dep.progId signers c c' → Inv (at_ dep.progId c) c.slot.toNat →
      Inv (at_ dep.progId c') c.slot.toNat)
    (later : ∀ f s s', s ≤ s' → Inv f s → Inv f s') {c c' : Chain} {entries : List TxEntry}
    (path : HistoryPath (EntryStep dep) c entries c') (live : Live dep.progId c)
    (start : Inv (at_ dep.progId c) c.slot.toNat) :
    Live dep.progId c' ∧ Inv (at_ dep.progId c') c'.slot.toNat := by
  induction path with
  | nil => exact ⟨live, start⟩
  | @entry a b _ e _ step _ ih =>
    have slot := step.slot_eq
    cases e with
    | ours ms signers ix calls =>
      obtain ⟨change, after⟩ := ours_step program notToken notSystem step live
      exact ih after (slot ▸ ours _ _ _ change start)
    | other p =>
      obtain ⟨same, after⟩ := other_step notSystem step live
      refine ih after ?_; rw [same, slot]; exact start
  | @reap a _ _ _ ih =>
    obtain ⟨same, after⟩ := reap_step live
    refine ih after ?_; rw [same]; exact start
  | @time a b _ _ slot accts _ ih =>
    have same (k : Pubkey) : b.acctOrEmpty k = a.acctOrEmpty k := by simp only [Chain.acctOrEmpty, accts]
    have all : at_ dep.progId b = at_ dep.progId a := funext fun k => congrArg (look dep.progId) (same k)
    refine ih (fun k there => ?_) ?_
    · rw [all] at there; rw [same k]; exact live k there
    · rw [all]; exact later _ _ _ slot start

/-! ### Promise 2: `OnlyTheOwnerChangesAPosition` -/

theorem Change.posOwnerSigned {pid : Pubkey} {signers : List Pubkey} {c c' : Chain} {k : Pubkey}
    {P : TraderPosition} (ch : Change pid signers c c') (seen : at_ pid c k = .position P) :
    at_ pid c' k = .position P ∨ P.owner ∈ signers := by
  cases ch with
  | @initRealm r _ _ free _ now =>
    rw [now]; left
    rw [put_other _ _ (fun h => by subst h; cases free.symm.trans seen)]; exact seen
  | @createProposal r pk _ _ realm free _ _ _ _ _ _ now =>
    rw [now]; left
    have neK : k ≠ pk := fun h => by subst h; cases free.symm.trans seen
    have neR : k ≠ r := fun h => by subst h; cases realm.symm.trans seen
    rw [put_other _ _ neR, put_other _ _ neK]; exact seen
  | openMarket _ _ free _ _ _ _ _ _ now =>
    rw [now]; left; rw [put_other _ _ (fun h => by subst h; cases free.symm.trans seen)]; exact seen
  | seedBase _ hm _ _ _ _ _ _ now =>
    rw [now]; left; rw [put_other _ _ (fun h => by subst h; cases hm.symm.trans seen)]; exact seen
  | seedQuote _ hm _ _ _ _ _ _ now =>
    rw [now]; left; rw [put_other _ _ (fun h => by subst h; cases hm.symm.trans seen)]; exact seen
  | openPosition _ free _ _ _ _ now =>
    rw [now]; left; rw [put_other _ _ (fun h => by subst h; cases free.symm.trans seen)]; exact seen
  | @depositBase _ _ pos _ _ _ _ _ _ _ _ hm hp _ _ sg _ _ _ _ now =>
    by_cases h : k = pos
    · subst h; rw [hp] at seen; cases seen; right; exact sg.2 ▸ sg.1
    · rw [now]; left
      rw [put_other _ _ (fun hM => by subst hM; cases hm.symm.trans seen), put_other _ _ h]; exact seen
  | @depositQuote _ _ pos _ _ _ _ _ _ _ _ hm hp _ _ sg _ _ _ _ now =>
    by_cases h : k = pos
    · subst h; rw [hp] at seen; cases seen; right; exact sg.2 ▸ sg.1
    · rw [now]; left
      rw [put_other _ _ (fun hM => by subst hM; cases hm.symm.trans seen), put_other _ _ h]; exact seen
  | @mergeBase _ _ pos _ _ _ _ _ _ _ _ hm hp _ _ sg _ _ _ _ now =>
    by_cases h : k = pos
    · subst h; rw [hp] at seen; cases seen; right; exact sg
    · rw [now]; left
      rw [put_other _ _ (fun hM => by subst hM; cases hm.symm.trans seen), put_other _ _ h]; exact seen
  | @mergeQuote _ _ pos _ _ _ _ _ _ _ _ hm hp _ _ sg _ _ _ _ now =>
    by_cases h : k = pos
    · subst h; rw [hp] at seen; cases seen; right; exact sg
    · rw [now]; left
      rw [put_other _ _ (fun hM => by subst hM; cases hm.symm.trans seen), put_other _ _ h]; exact seen
  | @tradePass _ pos _ _ _ _ _ _ _ _ hm hp _ sg _ _ _ _ _ _ _ now =>
    by_cases h : k = pos
    · subst h; rw [hp] at seen; cases seen; right; exact sg
    · rw [now]; left
      rw [put_other _ _ (fun hM => by subst hM; cases hm.symm.trans seen), put_other _ _ h]; exact seen
  | @tradeFail _ pos _ _ _ _ _ _ _ _ hm hp _ sg _ _ _ _ _ _ _ now =>
    by_cases h : k = pos
    · subst h; rw [hp] at seen; cases seen; right; exact sg
    · rw [now]; left
      rw [put_other _ _ (fun hM => by subst hM; cases hm.symm.trans seen), put_other _ _ h]; exact seen
  | finalizeMarket hp hm _ _ now =>
    rw [now]; left
    rw [put_other _ _ (fun hP => by subst hP; cases hp.symm.trans seen),
      put_other _ _ (fun hM => by subst hM; cases hm.symm.trans seen)]; exact seen
  | executeVeto _ _ htp _ _ _ _ _ _ _ _ now =>
    rw [now]; left; rw [put_other _ _ (fun hT => by subst hT; cases htp.symm.trans seen)]; exact seen
  | @redeemBase _ _ pos _ _ _ _ _ _ _ _ hm hp _ _ sg _ _ _ now =>
    by_cases h : k = pos
    · subst h; rw [hp] at seen; cases seen; right; exact sg
    · rw [now]; left
      rw [put_other _ _ (fun hM => by subst hM; cases hm.symm.trans seen), put_other _ _ h]; exact seen
  | @redeemQuote _ _ pos _ _ _ _ _ _ _ _ hm hp _ _ sg _ _ _ now =>
    by_cases h : k = pos
    · subst h; rw [hp] at seen; cases seen; right; exact sg
    · rw [now]; left
      rw [put_other _ _ (fun hM => by subst hM; cases hm.symm.trans seen), put_other _ _ h]; exact seen
  | redeemLpBase _ hm _ _ _ _ now =>
    rw [now]; left; rw [put_other _ _ (fun hM => by subst hM; cases hm.symm.trans seen)]; exact seen
  | redeemLpQuote _ hm _ _ _ _ now =>
    rw [now]; left; rw [put_other _ _ (fun hM => by subst hM; cases hm.symm.trans seen)]; exact seen

theorem live_of_onChain {dep : Deployment} {c : Chain}
    (on : OnChain dep c) : Live dep.progId c := by
  obtain ⟨⟨prog, notSys, c₀, _, hstart, path⟩, notToken⟩ := on
  have none_ (k : Pubkey) : at_ dep.progId c₀ k = .none := look_foreign (hstart.unowned k)
  exact (carry prog notSys notToken (fun _ _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    path (fun k there => absurd (none_ k) there) trivial).1

theorem onlyTheOwnerChangesAPosition : OnlyTheOwnerChangesAPosition := by
  intro dep c c' entry k on step isPos
  have live := live_of_onChain on
  obtain ⟨⟨hprog, hns, _⟩, notToken⟩ := on
  have seen : at_ dep.progId c k = .position (posAt c k) := look_position isPos.2
  cases entry with
  | ours ms signers ix calls =>
    obtain ⟨ch, live'⟩ := ours_step hprog notToken hns step live
    rcases ch.posOwnerSigned seen with stayed | signed
    · exact .inl (of_position_at live' stayed)
    · exact .inr ⟨ms, signers, ix, calls, rfl, signed⟩
  | other p =>
    obtain ⟨same, live'⟩ := other_step hns step live
    exact .inl (of_position_at live' (by rw [same, seen]))

end Futarchy.Proofs.History
