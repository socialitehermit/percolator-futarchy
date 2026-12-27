import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.HandlerMeetsPda
import LeanSVM.Verify.HandlerMeetsTransfer
import LeanSVM.Verify.HandlerMeetsCreate
import LeanSVM.Verify.PromiseHistory
import Futarchy.Audit.History
import Futarchy.Proofs.ChecksInside
import Futarchy.Proofs.SwapProofs
import Futarchy.Proofs.DecisionProofs

/-!
# Futarchy.Proofs.HistoryBase

Shared definitions, bit/record readback lemmas, `Change` relation covering all 18 instructions,
`EveryCallIsDescribed`, and `row_eq`/`Safe` lemmas for `Futarchy.GovernanceModule.dispatch`.

Zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/
set_option autoImplicit false

namespace Futarchy.Proofs.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.HandlerContract
open Futarchy Futarchy.GovernanceModule Futarchy.Audit
open Futarchy.Proofs.ChecksInside

/-! ### Bit-level readback helpers -/

theorem byte_ext {a b : UInt8} (bits : ∀ i ∈ List.range 8, a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b := by
  apply UInt8.toBitVec_inj.mp
  exact BitVec.eq_of_getLsbD_eq fun i small => bits i (List.mem_range.mpr small)

theorem bit_mod (x : BitVec 64) (i : Nat) (h : i < 64) : (x % 4294967296#64)[i] = (decide (i < 32) && x[i]) := by
  rw [← BitVec.getLsbD_eq_getElem h, ← BitVec.getLsbD_eq_getElem h]
  simp only [BitVec.getLsbD, BitVec.toNat_umod]
  exact Nat.testBit_mod_two_pow x.toNat 32 i

scoped macro "bits" : tactic => `(tactic| (
  refine byte_ext ?_
  change ∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7], _
  dsl_each simp [BitVec.getLsbD_of_ge, bit_mod]))

theorem u32_low (b : ByteArray) (off : Nat) : byteArrayReadU32 b off = (byteArrayReadU64 b off).toUInt32 :=
  (SvmState.u32_or_shl32_toUInt32 _ _).symm

theorem byte4 (b : ByteArray) (off : Nat) :
    byteArrayRead b (off + 4) = (byteArrayReadU64 b off >>> 32).toUInt8 := by
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd]
  bits

theorem byte5 (b : ByteArray) (off : Nat) :
    byteArrayRead b (off + 5) = (byteArrayReadU64 b off >>> 40).toUInt8 := by
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd]
  bits

theorem byte6 (b : ByteArray) (off : Nat) :
    byteArrayRead b (off + 6) = (byteArrayReadU64 b off >>> 48).toUInt8 := by
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd]
  bits

theorem realmHead_magic (b : UInt8) : (realmHeadWord b).toUInt32 = FUT_REALM_MAGIC := by
  apply UInt32.toBitVec_inj.mp; unfold realmHeadWord; ext i hi; simp

theorem realmHead_bump (b : UInt8) : (realmHeadWord b >>> 32).toUInt8 = b := by
  revert b; decide +kernel

theorem propOpen_magic (a t : UInt8) : (proposalOpenWord a t).toUInt32 = GOV_PROP_MAGIC := by
  apply UInt32.toBitVec_inj.mp; unfold proposalOpenWord; ext i hi; simp

theorem propOpen_passed (a t : UInt8) : (proposalOpenWord a t >>> 32).toUInt8 = 0 := by
  unfold proposalOpenWord; bits

theorem propOpen_action (a t : UInt8) : (proposalOpenWord a t >>> 40).toUInt8 = a := by
  unfold proposalOpenWord; bits

theorem propOpen_target (a t : UInt8) : (proposalOpenWord a t >>> 48).toUInt8 = t := by
  unfold proposalOpenWord; bits

theorem marketHead_magic : marketHeadWord.toUInt32 = FUT_MARKET_MAGIC := by decide
theorem marketHead_outcome : (marketHeadWord >>> 32).toUInt8 = OUTCOME_OPEN := by decide
theorem marketHead_lpSettled : (marketHeadWord >>> 40).toUInt8 = 0 := by decide

theorem posHead_magic : posHeadWord.toUInt32 = FUT_POS_MAGIC := by decide
theorem posHead_cb : (posHeadWord >>> 32).toUInt8 = 0 := by decide
theorem posHead_cq : (posHeadWord >>> 40).toUInt8 = 0 := by decide

theorem setByte4_magic (w : UInt64) (p : UInt8) : (setByte4 w p).toUInt32 = w.toUInt32 := by
  apply UInt32.toBitVec_inj.mp; unfold setByte4; ext i hi
  have ones : ∀ i (h : i < 32), (4294967295#32)[i] = true := by decide
  simp [ones i hi]

theorem setByte4_byte4 (w : UInt64) (p : UInt8) : (setByte4 w p >>> 32).toUInt8 = p := by
  unfold setByte4; bits

theorem setByte4_byte5 (w : UInt64) (p : UInt8) : (setByte4 w p >>> 40).toUInt8 = (w >>> 40).toUInt8 := by
  unfold setByte4; bits

theorem setByte4_byte6 (w : UInt64) (p : UInt8) : (setByte4 w p >>> 48).toUInt8 = (w >>> 48).toUInt8 := by
  unfold setByte4; bits

theorem setByte5_magic (w : UInt64) (p : UInt8) : (setByte5 w p).toUInt32 = w.toUInt32 := by
  apply UInt32.toBitVec_inj.mp; unfold setByte5; ext i hi
  have ones : ∀ i (h : i < 32), (4294967295#32)[i] = true := by decide
  simp [ones i hi]

theorem setByte5_byte4 (w : UInt64) (p : UInt8) : (setByte5 w p >>> 32).toUInt8 = (w >>> 32).toUInt8 := by
  unfold setByte5; bits

theorem setByte5_byte5 (w : UInt64) (p : UInt8) : (setByte5 w p >>> 40).toUInt8 = p := by
  unfold setByte5; bits

/-! ### Record universe & map helpers -/

inductive Rec where
  | none
  | realm (r : FutarchyRealm)
  | proposal (p : GovProposal)
  | market (m : FutarchyMarket)
  | position (p : TraderPosition)

def Is (pid : Pubkey) (size : UInt64) (tag : UInt32) (a : ChainAcct) : Prop :=
  a.owner = pid ∧ a.data.size = size.toNat ∧ byteArrayReadU32 a.data 0 = tag

instance (pid : Pubkey) (size : UInt64) (tag : UInt32) (a : ChainAcct) : Decidable (Is pid size tag a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def look (pid : Pubkey) (a : ChainAcct) : Rec :=
  if Is pid FutarchyRealm.size FUT_REALM_MAGIC a then .realm (FutarchyRealm.readBytes a.data)
  else if Is pid GovProposal.size GOV_PROP_MAGIC a then .proposal (GovProposal.readBytes a.data)
  else if Is pid FutarchyMarket.size FUT_MARKET_MAGIC a then .market (FutarchyMarket.readBytes a.data)
  else if Is pid TraderPosition.size FUT_POS_MAGIC a then .position (TraderPosition.readBytes a.data)
  else .none

def at_ (pid : Pubkey) (c : Chain) (k : Pubkey) : Rec := look pid (c.acctOrEmpty k)

def put (f : Pubkey → Rec) (k : Pubkey) (r : Rec) : Pubkey → Rec :=
  fun x => if x = k then r else f x

theorem put_same (f : Pubkey → Rec) (k : Pubkey) (r : Rec) : put f k r k = r := by
  simp [put]

theorem put_other (f : Pubkey → Rec) {k x : Pubkey} (r : Rec) (ne : x ≠ k) : put f k r x = f x := by
  simp [put, ne]

theorem put_eq {f : Pubkey → Rec} {k x : Pubkey} {r s : Rec} (seen : put f k r x = s) :
    (x = k ∧ r = s) ∨ (x ≠ k ∧ f x = s) := by
  by_cases here : x = k
  · subst here; exact .inl ⟨rfl, (put_same f x r).symm.trans seen⟩
  · exact .inr ⟨here, (put_other f r here).symm.trans seen⟩

/-- Every decoded record on `c` has nonzero lamports. -/
def Live (pid : Pubkey) (c : Chain) : Prop :=
  ∀ k, at_ pid c k ≠ .none → (c.acctOrEmpty k).lamports ≠ 0

theorem Is.unique {pid : Pubkey} {a : ChainAcct} {s t : UInt64} {m n : UInt32}
    (x : Is pid s m a) (y : Is pid t n a) : m = n :=
  x.2.2.symm.trans y.2.2

theorem Is.of_record {pid : Pubkey} {a : ChainAcct} {s : UInt64} {m : UInt32}
    (r : IsRecord a pid s m) : Is pid s m a := ⟨r.2.1, r.2.2.1, r.2.2.2⟩

theorem look_realm {pid : Pubkey} {a : ChainAcct} (is : Is pid FutarchyRealm.size FUT_REALM_MAGIC a) :
    look pid a = .realm (FutarchyRealm.readBytes a.data) := by
  unfold look; rw [ite_eq_left is]

theorem look_proposal {pid : Pubkey} {a : ChainAcct} (is : Is pid GovProposal.size GOV_PROP_MAGIC a) :
    look pid a = .proposal (GovProposal.readBytes a.data) := by
  unfold look
  rw [ite_eq_right (fun o => absurd (o.unique is) (by decide)), ite_eq_left is]

theorem look_market {pid : Pubkey} {a : ChainAcct} (is : Is pid FutarchyMarket.size FUT_MARKET_MAGIC a) :
    look pid a = .market (FutarchyMarket.readBytes a.data) := by
  unfold look
  rw [ite_eq_right (fun o => absurd (o.unique is) (by decide)),
    ite_eq_right (fun o => absurd (o.unique is) (by decide)), ite_eq_left is]

theorem look_position {pid : Pubkey} {a : ChainAcct} (is : Is pid TraderPosition.size FUT_POS_MAGIC a) :
    look pid a = .position (TraderPosition.readBytes a.data) := by
  unfold look
  rw [ite_eq_right (fun o => absurd (o.unique is) (by decide)),
    ite_eq_right (fun o => absurd (o.unique is) (by decide)),
    ite_eq_right (fun o => absurd (o.unique is) (by decide)), ite_eq_left is]

theorem look_none {pid : Pubkey} {a : ChainAcct}
    (no : ∀ s m, Is pid s m a →
      m ≠ FUT_REALM_MAGIC ∧ m ≠ GOV_PROP_MAGIC ∧ m ≠ FUT_MARKET_MAGIC ∧ m ≠ FUT_POS_MAGIC) :
    look pid a = .none := by
  unfold look
  rw [ite_eq_right (fun is => (no _ _ is).1 rfl), ite_eq_right (fun is => (no _ _ is).2.1 rfl),
    ite_eq_right (fun is => (no _ _ is).2.2.1 rfl), ite_eq_right (fun is => (no _ _ is).2.2.2 rfl)]

theorem look_foreign {pid : Pubkey} {a : ChainAcct} (other : a.owner ≠ pid) : look pid a = .none :=
  look_none fun _ _ is => absurd is.1 other

theorem look_unused {pid : Pubkey} {a : ChainAcct} (zero : byteArrayReadU32 a.data 0 = 0) : look pid a = .none :=
  look_none fun _ _ is => by rw [← is.2.2, zero]; decide

theorem look_small {pid : Pubkey} {a : ChainAcct} (small : a.data.size < 104) : look pid a = .none := by
  have not {size : UInt64} (least : 104 ≤ size.toNat) (is : a.data.size = size.toNat) : False := by omega
  unfold look
  rw [ite_eq_right fun is => not (by decide) is.2.1, ite_eq_right fun is => not (by decide) is.2.1,
    ite_eq_right fun is => not (by decide) is.2.1, ite_eq_right fun is => not (by decide) is.2.1]

theorem look_empty {pid : Pubkey} {a : ChainAcct} (empty : a.data.size = 0) : look pid a = .none :=
  look_small (by omega)

theorem look_congr {pid : Pubkey} {a b : ChainAcct} (owner : b.owner = a.owner) (data : b.data = a.data) :
    look pid b = look pid a := by
  cases a; cases b; dsimp only at owner data; subst owner data; rfl

theorem byte4_0 (b : ByteArray) : byteArrayRead b 4 = (byteArrayReadU64 b 0 >>> 32).toUInt8 := byte4 b 0
theorem byte5_0 (b : ByteArray) : byteArrayRead b 5 = (byteArrayReadU64 b 0 >>> 40).toUInt8 := byte5 b 0
theorem byte6_0 (b : ByteArray) : byteArrayRead b 6 = (byteArrayReadU64 b 0 >>> 48).toUInt8 := byte6 b 0

theorem of_realm_at {pid : Pubkey} {c : Chain} {k : Pubkey} {R : FutarchyRealm}
    (live : Live pid c) (seen : at_ pid c k = .realm R) :
    Audit.IsRealm c pid k ∧ realmAt c k = R := by
  have hz : (c.acctOrEmpty k).lamports ≠ 0 := live k (by rw [seen]; nofun)
  unfold at_ look at seen
  split at seen
  · next is => exact ⟨⟨hz, is⟩, Rec.realm.inj seen⟩
  split at seen
  · cases seen
  split at seen
  · cases seen
  split at seen
  · cases seen
  · cases seen

theorem of_proposal_at {pid : Pubkey} {c : Chain} {k : Pubkey} {p : GovProposal}
    (live : Live pid c) (seen : at_ pid c k = .proposal p) :
    Audit.IsProposal c pid k ∧ proposalAt c k = p := by
  have hz : (c.acctOrEmpty k).lamports ≠ 0 := live k (by rw [seen]; nofun)
  unfold at_ look at seen
  split at seen
  · cases seen
  split at seen
  · next is => exact ⟨⟨hz, is⟩, Rec.proposal.inj seen⟩
  split at seen
  · cases seen
  split at seen
  · cases seen
  · cases seen

theorem of_market_at {pid : Pubkey} {c : Chain} {k : Pubkey} {m : FutarchyMarket}
    (live : Live pid c) (seen : at_ pid c k = .market m) :
    Audit.IsMarket c pid k ∧ marketAt c k = m := by
  have hz : (c.acctOrEmpty k).lamports ≠ 0 := live k (by rw [seen]; nofun)
  unfold at_ look at seen
  split at seen
  · cases seen
  split at seen
  · cases seen
  split at seen
  · next is => exact ⟨⟨hz, is⟩, Rec.market.inj seen⟩
  split at seen
  · cases seen
  · cases seen

theorem of_position_at {pid : Pubkey} {c : Chain} {k : Pubkey} {p : TraderPosition}
    (live : Live pid c) (seen : at_ pid c k = .position p) :
    Audit.IsPosition c pid k ∧ posAt c k = p := by
  have hz : (c.acctOrEmpty k).lamports ≠ 0 := live k (by rw [seen]; nofun)
  unfold at_ look at seen
  split at seen
  · cases seen
  split at seen
  · cases seen
  split at seen
  · cases seen
  split at seen
  · next is => exact ⟨⟨hz, is⟩, Rec.position.inj seen⟩
  · cases seen

/-! ### Token-account preservation predicates -/

/-- `b` is `a`, possibly with more lamports when `a` has data. -/
def Untouched (a b : ChainAcct) : Prop :=
  b = { a with lamports := b.lamports } ∧ (a.data.size ≠ 0 → a.lamports.toNat ≤ b.lamports.toNat)

theorem Untouched.same {a b : ChainAcct} (eq : b = a) : Untouched a b := by
  subst eq; exact ⟨rfl, fun _ => Nat.le_refl _⟩

abbrev OfTokenProgram (c c' : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = splTokenProgId ∨ (c'.acctOrEmpty k).owner = splTokenProgId

def CoinsStay (c c' : Chain) : Prop :=
  ∀ k, OfTokenProgram c c' k → Untouched (c.acctOrEmpty k) (c'.acctOrEmpty k)

theorem coins_stay {pid : Pubkey} {c c' : Chain} (notToken : pid ≠ splTokenProgId)
    (each : ∀ k, ((c.acctOrEmpty k).owner = pid ∧ (c'.acctOrEmpty k).owner ≠ splTokenProgId) ∨
      Untouched (c.acctOrEmpty k) (c'.acctOrEmpty k)) : CoinsStay c c' := by
  intro k tok
  rcases each k with ⟨was, now⟩ | same
  · rcases tok with h | h
    · exact absurd (was.symm.trans h) notToken
    · exact absurd h now
  · exact same

theorem token_none {pid : Pubkey} {c c' : Chain} {mint src dst auth k : Pubkey} {amount : UInt64}
    (notToken : pid ≠ splTokenProgId) (sent : Transferred c c' mint src dst auth amount)
    (ends : k = src ∨ k = dst) : at_ pid c k = .none ∧ at_ pid c' k = .none := by
  rcases ends with rfl | rfl
  · exact ⟨look_foreign fun o => notToken (o.symm.trans sent.source.1),
      look_foreign fun o => notToken (o.symm.trans (sent.sourceBytes.1.trans sent.source.1))⟩
  · exact ⟨look_foreign fun o => notToken (o.symm.trans sent.destination.1),
      look_foreign fun o => notToken (o.symm.trans (sent.destinationBytes.1.trans sent.destination.1))⟩

/-! ### Abstract transition relation `Change` covering all 18 instructions -/

inductive Change (pid : Pubkey) (signers : List Pubkey) (c c' : Chain) : Prop where
  | initRealm {r authority : Pubkey} {R : FutarchyRealm}
      (free : at_ pid c r = .none)
      (first : R.nextProposalId = 0)
      (now : at_ pid c' = put (at_ pid c) r (.realm R))
      (address : AtCanonical (vaultSeeds r) pid authority)
      (baseMint : NobodyCanFreeze (c.acctOrEmpty R.baseMint))
      (quoteMint : NobodyCanFreeze (c.acctOrEmpty R.quoteMint))
      (baseVault : OnlyFor (c.acctOrEmpty R.baseVault) R.baseMint authority)
      (quoteVault : OnlyFor (c.acctOrEmpty R.quoteVault) R.quoteMint authority)
      (distinctVaults : R.baseVault ≠ R.quoteVault)
      (coins : CoinsStay c c')
  | createProposal {r k : Pubkey} {R : FutarchyRealm} {p : GovProposal}
      (realm : at_ pid c r = .realm R)
      (free : at_ pid c k = .none)
      (fits : R.nextProposalId.toNat + 1 < 2 ^ 64)
      (kind : IsKind p.actionKind)
      (inRealm : p.realm = r)
      (number : p.proposalId = R.nextProposalId)
      (undecided : p.passed = 0)
      (noVotes : p.yesVotes = 0)
      (now : at_ pid c' = put (put (at_ pid c) k (.proposal p)) r
        (.realm { R with nextProposalId := R.nextProposalId + 1 }))
      (coins : CoinsStay c c')
  | openMarket {r prop mkt : Pubkey} {R : FutarchyRealm} {p : GovProposal} {M : FutarchyMarket}
      (realm : at_ pid c r = .realm R)
      (proposal : at_ pid c prop = .proposal p)
      (free : at_ pid c mkt = .none)
      (propRealm : p.realm = r)
      (mktRealm : M.realm = r)
      (mktProp : M.proposal = prop)
      (open_ : M.outcome = OUTCOME_OPEN)
      (zeros : M.passBase = 0 ∧ M.passQuote = 0 ∧ M.failBase = 0 ∧ M.failQuote = 0 ∧
        M.totalBase = 0 ∧ M.totalQuote = 0)
      (address : AtCanonical (marketSeeds r prop) pid mkt)
      (now : at_ pid c' = put (at_ pid c) mkt (.market M))
      (coins : CoinsStay c c')
  | seedBase {r mkt mint from_ lp : Pubkey} {R : FutarchyRealm} {M : FutarchyMarket}
      {amt sSlot lSlot : UInt64}
      (realm : at_ pid c r = .realm R)
      (market : at_ pid c mkt = .market M)
      (inRealm : M.realm = r)
      (open_ : M.outcome = OUTCOME_OPEN)
      (unseeded : M.passBase = 0)
      (posAmt : 0 < amt.toNat)
      (signed : lp ∈ signers)
      (fits : M.totalBase.toNat + amt.toNat < 2 ^ 64)
      (now : at_ pid c' = put (at_ pid c) mkt (.market { M with
        startSlot := sSlot, lastTwapSlot := lSlot,
        passBase := amt, failBase := amt, totalBase := M.totalBase + amt }))
      (paid : Transferred c c' mint from_ R.baseVault lp amt)
      (apart : from_ ≠ R.baseVault)
      (others : ∀ k, OfTokenProgram c c' k → k ≠ from_ → k ≠ R.baseVault →
        c'.acctOrEmpty k = c.acctOrEmpty k)
  | seedQuote {r mkt mint from_ lp : Pubkey} {R : FutarchyRealm} {M : FutarchyMarket}
      {amt sSlot lSlot : UInt64}
      (realm : at_ pid c r = .realm R)
      (market : at_ pid c mkt = .market M)
      (inRealm : M.realm = r)
      (open_ : M.outcome = OUTCOME_OPEN)
      (unseeded : M.passQuote = 0)
      (posAmt : 0 < amt.toNat)
      (signed : lp ∈ signers)
      (fits : M.totalQuote.toNat + amt.toNat < 2 ^ 64)
      (now : at_ pid c' = put (at_ pid c) mkt (.market { M with
        startSlot := sSlot, lastTwapSlot := lSlot,
        passQuote := amt, failQuote := amt, totalQuote := M.totalQuote + amt }))
      (paid : Transferred c c' mint from_ R.quoteVault lp amt)
      (apart : from_ ≠ R.quoteVault)
      (others : ∀ k, OfTokenProgram c c' k → k ≠ from_ → k ≠ R.quoteVault →
        c'.acctOrEmpty k = c.acctOrEmpty k)
  | openPosition {mkt pos owner : Pubkey} {M : FutarchyMarket} {P : TraderPosition}
      (market : at_ pid c mkt = .market M)
      (free : at_ pid c pos = .none)
      (posMkt : P.market = mkt)
      (posOwner : P.owner = owner)
      (zeros : P.passBase = 0 ∧ P.passQuote = 0 ∧ P.failBase = 0 ∧ P.failQuote = 0)
      (address : AtCanonical (posSeeds mkt owner) pid pos)
      (now : at_ pid c' = put (at_ pid c) pos (.position P))
      (coins : CoinsStay c c')
  | depositBase {r mkt pos mint from_ owner : Pubkey} {R : FutarchyRealm} {M : FutarchyMarket}
      {P : TraderPosition} {amt : UInt64}
      (realm : at_ pid c r = .realm R)
      (market : at_ pid c mkt = .market M)
      (position : at_ pid c pos = .position P)
      (inRealm : M.realm = r)
      (inMkt : P.market = mkt)
      (signed : owner ∈ signers ∧ P.owner = owner)
      (open_ : M.outcome = OUTCOME_OPEN)
      (fitsP : P.passBase.toNat + amt.toNat < 2 ^ 64)
      (fitsF : P.failBase.toNat + amt.toNat < 2 ^ 64)
      (fitsT : M.totalBase.toNat + amt.toNat < 2 ^ 64)
      (now : at_ pid c' = put (put (at_ pid c) pos (.position { P with
        passBase := P.passBase + amt, failBase := P.failBase + amt })) mkt
        (.market { M with totalBase := M.totalBase + amt }))
      (paid : Transferred c c' mint from_ R.baseVault owner amt)
      (apart : from_ ≠ R.baseVault)
      (others : ∀ k, OfTokenProgram c c' k → k ≠ from_ → k ≠ R.baseVault →
        c'.acctOrEmpty k = c.acctOrEmpty k)
  | depositQuote {r mkt pos mint from_ owner : Pubkey} {R : FutarchyRealm} {M : FutarchyMarket}
      {P : TraderPosition} {amt : UInt64}
      (realm : at_ pid c r = .realm R)
      (market : at_ pid c mkt = .market M)
      (position : at_ pid c pos = .position P)
      (inRealm : M.realm = r)
      (inMkt : P.market = mkt)
      (signed : owner ∈ signers ∧ P.owner = owner)
      (open_ : M.outcome = OUTCOME_OPEN)
      (fitsP : P.passQuote.toNat + amt.toNat < 2 ^ 64)
      (fitsF : P.failQuote.toNat + amt.toNat < 2 ^ 64)
      (fitsT : M.totalQuote.toNat + amt.toNat < 2 ^ 64)
      (now : at_ pid c' = put (put (at_ pid c) pos (.position { P with
        passQuote := P.passQuote + amt, failQuote := P.failQuote + amt })) mkt
        (.market { M with totalQuote := M.totalQuote + amt }))
      (paid : Transferred c c' mint from_ R.quoteVault owner amt)
      (apart : from_ ≠ R.quoteVault)
      (others : ∀ k, OfTokenProgram c c' k → k ≠ from_ → k ≠ R.quoteVault →
        c'.acctOrEmpty k = c.acctOrEmpty k)
  | mergeBase {r mkt pos mint dst auth : Pubkey} {R : FutarchyRealm} {M : FutarchyMarket}
      {P : TraderPosition} {amt : UInt64}
      (realm : at_ pid c r = .realm R)
      (market : at_ pid c mkt = .market M)
      (position : at_ pid c pos = .position P)
      (inRealm : M.realm = r)
      (inMkt : P.market = mkt)
      (signed : P.owner ∈ signers)
      (open_ : M.outcome = OUTCOME_OPEN)
      (leP : amt.toNat ≤ P.passBase.toNat)
      (leF : amt.toNat ≤ P.failBase.toNat)
      (leT : amt.toNat ≤ M.totalBase.toNat)
      (now : at_ pid c' = put (put (at_ pid c) pos (.position { P with
        passBase := P.passBase - amt, failBase := P.failBase - amt })) mkt
        (.market { M with totalBase := M.totalBase - amt }))
      (paid : Transferred c c' mint R.baseVault dst auth amt)
      (apart : dst ≠ R.baseVault)
      (others : ∀ k, OfTokenProgram c c' k → k ≠ dst → k ≠ R.baseVault →
        c'.acctOrEmpty k = c.acctOrEmpty k)
  | mergeQuote {r mkt pos mint dst auth : Pubkey} {R : FutarchyRealm} {M : FutarchyMarket}
      {P : TraderPosition} {amt : UInt64}
      (realm : at_ pid c r = .realm R)
      (market : at_ pid c mkt = .market M)
      (position : at_ pid c pos = .position P)
      (inRealm : M.realm = r)
      (inMkt : P.market = mkt)
      (signed : P.owner ∈ signers)
      (open_ : M.outcome = OUTCOME_OPEN)
      (leP : amt.toNat ≤ P.passQuote.toNat)
      (leF : amt.toNat ≤ P.failQuote.toNat)
      (leT : amt.toNat ≤ M.totalQuote.toNat)
      (now : at_ pid c' = put (put (at_ pid c) pos (.position { P with
        passQuote := P.passQuote - amt, failQuote := P.failQuote - amt })) mkt
        (.market { M with totalQuote := M.totalQuote - amt }))
      (paid : Transferred c c' mint R.quoteVault dst auth amt)
      (apart : dst ≠ R.quoteVault)
      (others : ∀ k, OfTokenProgram c c' k → k ≠ dst → k ≠ R.quoteVault →
        c'.acctOrEmpty k = c.acctOrEmpty k)
  | tradePass {mkt pos : Pubkey} {M : FutarchyMarket} {P : TraderPosition}
      {nrb nrq npb npq pt ft : UInt64}
      (market : at_ pid c mkt = .market M)
      (position : at_ pid c pos = .position P)
      (inMkt : P.market = mkt)
      (signed : P.owner ∈ signers)
      (open_ : M.outcome = OUTCOME_OPEN)
      (oldPosB : 0 < M.passBase.toNat)
      (oldPosQ : 0 < M.passQuote.toNat)
      (newPosB : 0 < nrb.toNat)
      (newPosQ : 0 < nrq.toNat)
      (consB : nrb.toNat + npb.toNat = M.passBase.toNat + P.passBase.toNat)
      (consQ : nrq.toNat + npq.toNat = M.passQuote.toNat + P.passQuote.toNat)
      (now : at_ pid c' = put (put (at_ pid c) pos (.position { P with passBase := npb, passQuote := npq })) mkt
        (.market { M with lastTwapSlot := c.slot, passBase := nrb, passQuote := nrq, passTwapNum := pt, failTwapNum := ft }))
      (coins : CoinsStay c c')
  | tradeFail {mkt pos : Pubkey} {M : FutarchyMarket} {P : TraderPosition}
      {nrb nrq npb npq pt ft : UInt64}
      (market : at_ pid c mkt = .market M)
      (position : at_ pid c pos = .position P)
      (inMkt : P.market = mkt)
      (signed : P.owner ∈ signers)
      (open_ : M.outcome = OUTCOME_OPEN)
      (oldPosB : 0 < M.failBase.toNat)
      (oldPosQ : 0 < M.failQuote.toNat)
      (newPosB : 0 < nrb.toNat)
      (newPosQ : 0 < nrq.toNat)
      (consB : nrb.toNat + npb.toNat = M.failBase.toNat + P.failBase.toNat)
      (consQ : nrq.toNat + npq.toNat = M.failQuote.toNat + P.failQuote.toNat)
      (now : at_ pid c' = put (put (at_ pid c) pos (.position { P with failBase := npb, failQuote := npq })) mkt
        (.market { M with lastTwapSlot := c.slot, failBase := nrb, failQuote := nrq, passTwapNum := pt, failTwapNum := ft }))
      (coins : CoinsStay c c')
  | finalizeMarket {prop mkt : Pubkey} {p : GovProposal} {M : FutarchyMarket}
      {wins : Bool} {winSlots passAvg pt ft : UInt64}
      (proposal : at_ pid c prop = .proposal p)
      (market : at_ pid c mkt = .market M)
      (undecided : p.passed = 0)
      (open_ : M.outcome = OUTCOME_OPEN)
      (now : at_ pid c' = put (put (at_ pid c) mkt (.market { M with
        outcome := if wins then OUTCOME_PASS else OUTCOME_FAIL,
        lastTwapSlot := M.endSlot, passTwapNum := pt, failTwapNum := ft })) prop
        (.proposal { p with
          passed := if wins then 1 else 0,
          snapshotSupply := winSlots,
          yesVotes := passAvg }))
      (coins : CoinsStay c c')
  | executeVeto {r vetoProp vetoMkt targetProp : Pubkey} {vp tp : GovProposal} {vm : FutarchyMarket}
      (vpAt : at_ pid c vetoProp = .proposal vp)
      (vmAt : at_ pid c vetoMkt = .market vm)
      (tpAt : at_ pid c targetProp = .proposal tp)
      (vpRealm : vp.realm = r)
      (tpRealm : tp.realm = r)
      (vpIsVeto : vp.actionKind = VETO)
      (vpPassed : vp.passed = 1)
      (tpNotVeto : tp.actionKind ≠ VETO)
      (tpPassed : tp.passed = 1)
      (targetsKey : vp.targetKey = targetProp)
      (targetsId : vp.newValue = tp.proposalId)
      (now : at_ pid c' = put (at_ pid c) targetProp (.proposal { tp with passed := 2 }))
      (coins : CoinsStay c c')
  | redeemBase {r mkt pos mint dst auth : Pubkey} {R : FutarchyRealm} {M : FutarchyMarket}
      {P : TraderPosition} {winAmt : UInt64}
      (realm : at_ pid c r = .realm R)
      (market : at_ pid c mkt = .market M)
      (position : at_ pid c pos = .position P)
      (inRealm : M.realm = r)
      (inMkt : P.market = mkt)
      (signed : P.owner ∈ signers)
      (settled : M.outcome = OUTCOME_PASS ∨ M.outcome = OUTCOME_FAIL)
      (winDef : winAmt = if M.outcome = OUTCOME_PASS then P.passBase else P.failBase)
      (leT : winAmt.toNat ≤ M.totalBase.toNat)
      (now : at_ pid c' = put (put (at_ pid c) pos (.position { P with
        claimedBase := 1, passBase := 0, failBase := 0 })) mkt
        (.market { M with totalBase := M.totalBase - winAmt }))
      (paid : Transferred c c' mint R.baseVault dst auth winAmt)
      (apart : dst ≠ R.baseVault)
      (others : ∀ k, OfTokenProgram c c' k → k ≠ dst → k ≠ R.baseVault →
        c'.acctOrEmpty k = c.acctOrEmpty k)
  | redeemQuote {r mkt pos mint dst auth : Pubkey} {R : FutarchyRealm} {M : FutarchyMarket}
      {P : TraderPosition} {winAmt : UInt64}
      (realm : at_ pid c r = .realm R)
      (market : at_ pid c mkt = .market M)
      (position : at_ pid c pos = .position P)
      (inRealm : M.realm = r)
      (inMkt : P.market = mkt)
      (signed : P.owner ∈ signers)
      (settled : M.outcome = OUTCOME_PASS ∨ M.outcome = OUTCOME_FAIL)
      (winDef : winAmt = if M.outcome = OUTCOME_PASS then P.passQuote else P.failQuote)
      (leT : winAmt.toNat ≤ M.totalQuote.toNat)
      (now : at_ pid c' = put (put (at_ pid c) pos (.position { P with
        claimedQuote := 1, passQuote := 0, failQuote := 0 })) mkt
        (.market { M with totalQuote := M.totalQuote - winAmt }))
      (paid : Transferred c c' mint R.quoteVault dst auth winAmt)
      (apart : dst ≠ R.quoteVault)
      (others : ∀ k, OfTokenProgram c c' k → k ≠ dst → k ≠ R.quoteVault →
        c'.acctOrEmpty k = c.acctOrEmpty k)
  | redeemLpBase {r mkt mint dst auth : Pubkey} {R : FutarchyRealm} {M : FutarchyMarket}
      {winAmt : UInt64}
      (realm : at_ pid c r = .realm R)
      (market : at_ pid c mkt = .market M)
      (inRealm : M.realm = r)
      (settled : M.outcome = OUTCOME_PASS ∨ M.outcome = OUTCOME_FAIL)
      (winDef : winAmt = if M.outcome = OUTCOME_PASS then M.passBase else M.failBase)
      (leT : winAmt.toNat ≤ M.totalBase.toNat)
      (now : at_ pid c' = put (at_ pid c) mkt (.market { M with
        lpSettled := M.lpSettled ||| LP_BASE_CLAIMED,
        passBase := 0, failBase := 0, totalBase := M.totalBase - winAmt }))
      (paid : Transferred c c' mint R.baseVault dst auth winAmt)
      (apart : dst ≠ R.baseVault)
      (others : ∀ k, OfTokenProgram c c' k → k ≠ dst → k ≠ R.baseVault →
        c'.acctOrEmpty k = c.acctOrEmpty k)
  | redeemLpQuote {r mkt mint dst auth : Pubkey} {R : FutarchyRealm} {M : FutarchyMarket}
      {winAmt : UInt64}
      (realm : at_ pid c r = .realm R)
      (market : at_ pid c mkt = .market M)
      (inRealm : M.realm = r)
      (settled : M.outcome = OUTCOME_PASS ∨ M.outcome = OUTCOME_FAIL)
      (winDef : winAmt = if M.outcome = OUTCOME_PASS then M.passQuote else M.failQuote)
      (leT : winAmt.toNat ≤ M.totalQuote.toNat)
      (now : at_ pid c' = put (at_ pid c) mkt (.market { M with
        lpSettled := M.lpSettled ||| LP_QUOTE_CLAIMED,
        passQuote := 0, failQuote := 0, totalQuote := M.totalQuote - winAmt }))
      (paid : Transferred c c' mint R.quoteVault dst auth winAmt)
      (apart : dst ≠ R.quoteVault)
      (others : ∀ k, OfTokenProgram c c' k → k ≠ dst → k ≠ R.quoteVault →
        c'.acctOrEmpty k = c.acctOrEmpty k)

/-- Combined single-step obligation for every instruction of `Futarchy.GovernanceModule.dispatch`. -/
def Step (pid : Pubkey) (signers : List Pubkey) (c c' : Chain) : Prop :=
  Live pid c → Change pid signers c c' ∧ Live pid c'

/-! ### `row_eq` & `Safe` lemmas for all 18 handlers -/

theorem initRealm_row_eq : handleInitRealm =
    exactly InitRealm.count (Handler.entryPda InitRealm.vaultAuthority InitRealm.handler FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem propose_row_eq : handleCreateProposal =
    exactly Propose.count (Handler.entry proposeHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem openMarket_row_eq : handleOpenMarket =
    exactly OpenMarket.count (Handler.createEntry marketCreate openMarketHandler FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem seedBase_row_eq : handleSeedBase =
    exactly SeedBase.count (Handler.entry seedBaseHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem seedQuote_row_eq : handleSeedQuote =
    exactly SeedQuote.count (Handler.entry seedQuoteHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem openPos_row_eq : handleOpenPosition =
    exactly OpenPos.count (Handler.createEntry positionCreate openPosHandler FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem depositBase_row_eq : handleDepositBase =
    exactly DepositBase.count (Handler.entry depositBaseHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem depositQuote_row_eq : handleDepositQuote =
    exactly DepositQuote.count (Handler.entry depositQuoteHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem mergeBase_row_eq : handleMergeBase =
    exactly MergeBase.count (Handler.entry mergeBaseHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem mergeQuote_row_eq : handleMergeQuote =
    exactly MergeQuote.count (Handler.entry mergeQuoteHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem tradePass_row_eq : handleTradePass =
    exactly TradeAcc.count (Handler.entry tradePassHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem tradeFail_row_eq : handleTradeFail =
    exactly TradeAcc.count (Handler.entry tradeFailHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem finalize_row_eq : handleFinalizeMarket =
    exactly FinalizeAcc.count (Handler.entry finalizeHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem executeVeto_row_eq : handleExecuteVeto =
    exactly VetoAcc.count (Handler.entry executeVetoHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem redeemBase_row_eq : handleRedeemBase =
    exactly RedeemBase.count (Handler.entry redeemBaseHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem redeemQuote_row_eq : handleRedeemQuote =
    exactly RedeemQuote.count (Handler.entry redeemQuoteHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem redeemLpBase_row_eq : handleRedeemLpBase =
    exactly RedeemLpBase.count (Handler.entry redeemLpBaseHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
theorem redeemLpQuote_row_eq : handleRedeemLpQuote =
    exactly RedeemLpQuote.count (Handler.entry redeemLpQuoteHandler getClockSlot FErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _

theorem initRealm_safe (s : PdaSigner (Fin InitRealm.count)) (n : UInt64) : (InitRealm.handler s n).toUpdateN.Safe := by dsl_safe InitRealm.handler s n
theorem propose_safe (n : UInt64) : (proposeHandler n).toUpdateN.Safe := by dsl_safe proposeHandler n
theorem openMarket_safe (n : UInt64) : (openMarketHandler n).toUpdateN.Safe := by dsl_safe openMarketHandler n
theorem seedBase_safe (n : UInt64) : (seedBaseHandler n).toUpdateN.Safe := by dsl_safe seedBaseHandler n
theorem seedQuote_safe (n : UInt64) : (seedQuoteHandler n).toUpdateN.Safe := by dsl_safe seedQuoteHandler n
theorem openPos_safe (n : UInt64) : (openPosHandler n).toUpdateN.Safe := by dsl_safe openPosHandler n
theorem depositBase_safe (n : UInt64) : (depositBaseHandler n).toUpdateN.Safe := by dsl_safe depositBaseHandler n
theorem depositQuote_safe (n : UInt64) : (depositQuoteHandler n).toUpdateN.Safe := by dsl_safe depositQuoteHandler n
theorem mergeBase_safe (n : UInt64) : (mergeBaseHandler n).toUpdateN.Safe := by dsl_safe mergeBaseHandler n
theorem mergeQuote_safe (n : UInt64) : (mergeQuoteHandler n).toUpdateN.Safe := by dsl_safe mergeQuoteHandler n
theorem tradePass_safe (n : UInt64) : (tradePassHandler n).toUpdateN.Safe := by dsl_safe tradePassHandler n
theorem tradeFail_safe (n : UInt64) : (tradeFailHandler n).toUpdateN.Safe := by dsl_safe tradeFailHandler n
theorem finalize_safe (n : UInt64) : (finalizeHandler n).toUpdateN.Safe := by dsl_safe finalizeHandler n
theorem executeVeto_safe (n : UInt64) : (executeVetoHandler n).toUpdateN.Safe := by dsl_safe executeVetoHandler n
theorem redeemBase_safe (n : UInt64) : (redeemBaseHandler n).toUpdateN.Safe := by dsl_safe redeemBaseHandler n
theorem redeemQuote_safe (n : UInt64) : (redeemQuoteHandler n).toUpdateN.Safe := by dsl_safe redeemQuoteHandler n
theorem redeemLpBase_safe (n : UInt64) : (redeemLpBaseHandler n).toUpdateN.Safe := by dsl_safe redeemLpBaseHandler n
theorem redeemLpQuote_safe (n : UInt64) : (redeemLpQuoteHandler n).toUpdateN.Safe := by dsl_safe redeemLpQuoteHandler n

/-! ### `EveryCallIsDescribed` -/

theorem described : EveryCallIsDescribed := by
  intro dep c c' ms signers data calls program step entry
  cases step with
  | @ours _ _ _ _ cpi linked returns post policy _ bounds unlinked run recorded accepted =>
    rw [program] at run
    have ran : RanCalling (dispatchRows rows FErr.badOp) c ms signers data dep.progId (commitIx c ms signers post)
        calls := by
      rw [← dispatch_eq]
      exact ⟨{ serializeTxWithCpi c ms signers data dep.progId cpi with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns }, post,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked, run, rfl, recorded⟩
    obtain ⟨long, handler, member, done⟩ := RanCalling.row bounds ran (by decide)
    have go (op : UInt8) (n : Nat) (one : Ptr → SolanaM Unit) (byte : byteArrayRead data 0 = op)
        (exact_ : RanCalling (CheckedDispatch.exactly n one Err.invalidArgument) c ms signers data dep.progId
          (commitIx c ms signers post) calls) (small : n < 2 ^ 64) :
        ∃ d : Attempt dispatch op n, Ran d dep c entry (commitIx c ms signers post) := by
      obtain ⟨count, -⟩ := RanCalling.exactly bounds exact_ small
      let d : Attempt dispatch op n :=
        { c := c, pid := dep.progId, sg := signers, ix := data, metas := ms, cpi := cpi, linked := linked,
          returns := returns, enough := Nat.le_of_eq count.symm, fits := bounds, opcode := ⟨long, byte⟩,
          policy := policy, unlinked := unlinked }
      have doneRun : dispatch ACC_MEM_LO d.start = .ok () post := run
      refine ⟨d, ⟨post, run, accepted⟩, rfl, rfl, ?_, ?_⟩
      · unfold Attempt.committed; rw [d.result_of_run doneRun accepted]
      · unfold Attempt.calls; rw [d.result_of_run doneRun accepted]; exact congrArg _ recorded.symm
    simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with
      ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
      ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
      ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [initRealm_row_eq] at done; obtain ⟨d, is⟩ := go 0 _ _ h done (by decide); exact .inl ⟨d, is⟩
    · rw [propose_row_eq] at done; obtain ⟨d, is⟩ := go 1 _ _ h done (by decide); exact .inr (.inl ⟨d, is⟩)
    · rw [openMarket_row_eq] at done; obtain ⟨d, is⟩ := go 2 _ _ h done (by decide); exact .inr (.inr (.inl ⟨d, is⟩))
    · rw [seedBase_row_eq] at done; obtain ⟨d, is⟩ := go 3 _ _ h done (by decide); exact .inr (.inr (.inr (.inl ⟨d, is⟩)))
    · rw [seedQuote_row_eq] at done; obtain ⟨d, is⟩ := go 4 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))
    · rw [openPos_row_eq] at done; obtain ⟨d, is⟩ := go 5 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))
    · rw [depositBase_row_eq] at done; obtain ⟨d, is⟩ := go 6 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))))
    · rw [depositQuote_row_eq] at done; obtain ⟨d, is⟩ := go 7 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))))
    · rw [mergeBase_row_eq] at done; obtain ⟨d, is⟩ := go 8 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))))))
    · rw [mergeQuote_row_eq] at done; obtain ⟨d, is⟩ := go 9 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))))))
    · rw [tradePass_row_eq] at done; obtain ⟨d, is⟩ := go 10 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))))))))
    · rw [tradeFail_row_eq] at done; obtain ⟨d, is⟩ := go 11 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))))))))
    · rw [finalize_row_eq] at done; obtain ⟨d, is⟩ := go 12 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))))))))))
    · rw [executeVeto_row_eq] at done; obtain ⟨d, is⟩ := go 13 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))))))))))
    · rw [redeemBase_row_eq] at done; obtain ⟨d, is⟩ := go 14 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))))))))))))
    · rw [redeemQuote_row_eq] at done; obtain ⟨d, is⟩ := go 15 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩)))))))))))))))
    · rw [redeemLpBase_row_eq] at done; obtain ⟨d, is⟩ := go 16 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, is⟩))))))))))))))))
    · rw [redeemLpQuote_row_eq] at done; obtain ⟨d, is⟩ := go 17 _ _ h done (by decide); exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨d, is⟩))))))))))))))))

/-! ### Record `readBytes` write-back helpers -/

/-- Helper: reduce `afterWrites` of a `Writes` list to nested `patch` calls for `dsl_read_back`. -/
theorem afterWrites_cons (a : ChainAcct) (off : UInt64) (val : UInt64) (rest : Contract.Words) :
    afterWrites a ((off, val) :: rest) =
      afterWrites { a with data := patch a.data off.toNat (u64ToLeBytes val) } rest := by
  unfold afterWrites
  exact congrArg ChainAcct.data (words_apply_at Pubkey.zero Pubkey.zero rest _ _ (by
    simp only [Contract.apply, ↓reduceIte]))

theorem afterWrites_nil (a : ChainAcct) : afterWrites a [] = a.data := rfl

local macro "unfold_offs" : tactic => `(tactic| (
  simp only [Writes.put, Writes.nil, Writes.words, DslPubkeyQuery.putPubkey,
    List.cons_append, List.nil_append, List.append_assoc, afterWrites_cons, afterWrites_nil,
    FutarchyRealm.readBytes, GovProposal.readBytes, FutarchyMarket.readBytes, TraderPosition.readBytes,
    FutarchyRealm.magicOff, FutarchyRealm.vaultAuthBumpOff, FutarchyRealm.baseMintOff,
    FutarchyRealm.quoteMintOff, FutarchyRealm.baseVaultOff, FutarchyRealm.quoteVaultOff,
    FutarchyRealm.tradingPeriodSlotsOff, FutarchyRealm.passThresholdBpsOff,
    FutarchyRealm.nextProposalIdOff,
    GovProposal.magicOff, GovProposal.passedOff, GovProposal.actionKindOff, GovProposal.targetKindOff,
    GovProposal.realmOff, GovProposal.proposalIdOff, GovProposal.targetKeyOff, GovProposal.receiptProgramOff,
    GovProposal.newValueOff, GovProposal.votingEndSlotOff, GovProposal.snapshotSupplyOff,
    GovProposal.yesVotesOff,
    FutarchyMarket.magicOff, FutarchyMarket.outcomeOff, FutarchyMarket.lpSettledOff,
    FutarchyMarket.realmOff, FutarchyMarket.proposalOff,
    FutarchyMarket.lpOwnerOff, FutarchyMarket.startSlotOff, FutarchyMarket.endSlotOff,
    FutarchyMarket.lastTwapSlotOff, FutarchyMarket.thresholdBpsOff,
    FutarchyMarket.passBaseOff, FutarchyMarket.passQuoteOff, FutarchyMarket.failBaseOff,
    FutarchyMarket.failQuoteOff, FutarchyMarket.passTwapNumOff, FutarchyMarket.failTwapNumOff,
    FutarchyMarket.totalBaseOff, FutarchyMarket.totalQuoteOff,
    TraderPosition.magicOff, TraderPosition.claimedBaseOff, TraderPosition.claimedQuoteOff,
    TraderPosition.marketOff, TraderPosition.ownerOff,
    TraderPosition.passBaseOff, TraderPosition.passQuoteOff, TraderPosition.failBaseOff,
    TraderPosition.failQuoteOff, UInt64.toNat_add, UInt64.reduceToNat,
    Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, u32_low]
  try simp only [byte4_0]
  try simp only [byte5_0]
  try simp only [byte6_0]))

theorem realm_all (a : ChainAcct) (size : a.data.size = 160) (bump : UInt8)
    (bm qm bv qv : Pubkey) (period thr : UInt64) :
    FutarchyRealm.readBytes (afterWrites a
      (Writes.put FutarchyRealm.magicOff (realmHeadWord bump) <|
       DslPubkeyQuery.putPubkey FutarchyRealm.baseMintOff bm <|
       DslPubkeyQuery.putPubkey FutarchyRealm.quoteMintOff qm <|
       DslPubkeyQuery.putPubkey FutarchyRealm.baseVaultOff bv <|
       DslPubkeyQuery.putPubkey FutarchyRealm.quoteVaultOff qv <|
       Writes.put FutarchyRealm.tradingPeriodSlotsOff period <|
       Writes.put FutarchyRealm.passThresholdBpsOff thr <|
       Writes.put FutarchyRealm.nextProposalIdOff 0 Writes.nil).words) =
      { magic := FUT_REALM_MAGIC, vaultAuthBump := bump, baseMint := bm, quoteMint := qm,
        baseVault := bv, quoteVault := qv, tradingPeriodSlots := period,
        passThresholdBps := thr, nextProposalId := 0 } := by
  unfold_offs
  dsl_read_back
  simp only [realmHead_magic, realmHead_bump]

theorem realm_next (d : ByteArray) (size : d.size = 160) (next : UInt64) :
    FutarchyRealm.readBytes (patch d 152 (u64ToLeBytes next)) =
      { FutarchyRealm.readBytes d with nextProposalId := next } := by
  unfold_offs
  dsl_read_back

theorem proposal_all (a : ChainAcct) (size : a.data.size = 144) (kind target : UInt8)
    (realm : Pubkey) (number : UInt64) (key prog : Pubkey) (val votingEnd supply : UInt64) :
    GovProposal.readBytes (afterWrites a
      (Writes.put GovProposal.magicOff (proposalOpenWord kind target) <|
       DslPubkeyQuery.putPubkey GovProposal.realmOff realm <|
       Writes.put GovProposal.proposalIdOff number <|
       DslPubkeyQuery.putPubkey GovProposal.targetKeyOff key <|
       DslPubkeyQuery.putPubkey GovProposal.receiptProgramOff prog <|
       Writes.put GovProposal.newValueOff val <|
       Writes.put GovProposal.votingEndSlotOff votingEnd <|
       Writes.put GovProposal.snapshotSupplyOff supply <|
       Writes.put GovProposal.yesVotesOff 0 Writes.nil).words) =
      { magic := GOV_PROP_MAGIC, passed := 0, actionKind := kind, targetKind := target,
        realm := realm, proposalId := number, targetKey := key, receiptProgram := prog,
        newValue := val, votingEndSlot := votingEnd, snapshotSupply := supply, yesVotes := 0 } := by
  unfold_offs
  dsl_read_back
  simp only [propOpen_magic, propOpen_passed, propOpen_action, propOpen_target]

theorem proposal_finalize (a : ChainAcct) (size : a.data.size = 144) (p : UInt8) (sup yes : UInt64) :
    GovProposal.readBytes (afterWrites a
      (Writes.put GovProposal.magicOff (setByte4 (byteArrayReadU64 a.data 0) p) <|
       Writes.put GovProposal.snapshotSupplyOff sup <|
       Writes.put GovProposal.yesVotesOff yes Writes.nil).words) =
      { GovProposal.readBytes a.data with passed := p, snapshotSupply := sup, yesVotes := yes } := by
  unfold_offs
  dsl_read_back
  simp only [setByte4_magic, setByte4_byte4, setByte4_byte5, setByte4_byte6]

theorem proposal_veto (d : ByteArray) (size : d.size = 144) :
    GovProposal.readBytes (patch d 0 (u64ToLeBytes (setByte4 (byteArrayReadU64 d 0) 2))) =
      { GovProposal.readBytes d with passed := 2 } := by
  unfold_offs
  dsl_read_back
  simp only [setByte4_magic, setByte4_byte4, setByte4_byte5, setByte4_byte6]

theorem market_seedBase (a : ChainAcct) (size : a.data.size = 200) (sSlot lSlot amt tot : UInt64) :
    FutarchyMarket.readBytes (afterWrites a
      (Writes.put FutarchyMarket.startSlotOff sSlot <|
       Writes.put FutarchyMarket.lastTwapSlotOff lSlot <|
       Writes.put FutarchyMarket.passBaseOff amt <|
       Writes.put FutarchyMarket.failBaseOff amt <|
       Writes.put FutarchyMarket.totalBaseOff tot Writes.nil).words) =
      { FutarchyMarket.readBytes a.data with
        startSlot := sSlot, lastTwapSlot := lSlot,
        passBase := amt, failBase := amt, totalBase := tot } := by
  unfold_offs
  dsl_read_back

theorem market_seedQuote (a : ChainAcct) (size : a.data.size = 200) (sSlot lSlot amt tot : UInt64) :
    FutarchyMarket.readBytes (afterWrites a
      (Writes.put FutarchyMarket.startSlotOff sSlot <|
       Writes.put FutarchyMarket.lastTwapSlotOff lSlot <|
       Writes.put FutarchyMarket.passQuoteOff amt <|
       Writes.put FutarchyMarket.failQuoteOff amt <|
       Writes.put FutarchyMarket.totalQuoteOff tot Writes.nil).words) =
      { FutarchyMarket.readBytes a.data with
        startSlot := sSlot, lastTwapSlot := lSlot,
        passQuote := amt, failQuote := amt, totalQuote := tot } := by
  unfold_offs
  dsl_read_back

theorem market_totalBase (d : ByteArray) (size : d.size = 200) (tot : UInt64) :
    FutarchyMarket.readBytes (patch d 184 (u64ToLeBytes tot)) =
      { FutarchyMarket.readBytes d with totalBase := tot } := by
  unfold_offs
  dsl_read_back

theorem market_totalQuote (d : ByteArray) (size : d.size = 200) (tot : UInt64) :
    FutarchyMarket.readBytes (patch d 192 (u64ToLeBytes tot)) =
      { FutarchyMarket.readBytes d with totalQuote := tot } := by
  unfold_offs
  dsl_read_back

theorem market_tradePass (a : ChainAcct) (size : a.data.size = 200) (slot nrb nrq pt ft : UInt64) :
    FutarchyMarket.readBytes (afterWrites a
      (Writes.put FutarchyMarket.lastTwapSlotOff slot <|
       Writes.put FutarchyMarket.passBaseOff nrb <|
       Writes.put FutarchyMarket.passQuoteOff nrq <|
       Writes.put FutarchyMarket.passTwapNumOff pt <|
       Writes.put FutarchyMarket.failTwapNumOff ft Writes.nil).words) =
      { FutarchyMarket.readBytes a.data with
        lastTwapSlot := slot, passBase := nrb, passQuote := nrq, passTwapNum := pt, failTwapNum := ft } := by
  unfold_offs
  dsl_read_back

theorem market_tradeFail (a : ChainAcct) (size : a.data.size = 200) (slot nrb nrq pt ft : UInt64) :
    FutarchyMarket.readBytes (afterWrites a
      (Writes.put FutarchyMarket.lastTwapSlotOff slot <|
       Writes.put FutarchyMarket.failBaseOff nrb <|
       Writes.put FutarchyMarket.failQuoteOff nrq <|
       Writes.put FutarchyMarket.passTwapNumOff pt <|
       Writes.put FutarchyMarket.failTwapNumOff ft Writes.nil).words) =
      { FutarchyMarket.readBytes a.data with
        lastTwapSlot := slot, failBase := nrb, failQuote := nrq, passTwapNum := pt, failTwapNum := ft } := by
  unfold_offs
  dsl_read_back

theorem market_finalize (a : ChainAcct) (size : a.data.size = 200) (out : UInt8) (endSlot pt ft : UInt64) :
    FutarchyMarket.readBytes (afterWrites a
      (Writes.put FutarchyMarket.magicOff (setByte4 (byteArrayReadU64 a.data 0) out) <|
       Writes.put FutarchyMarket.lastTwapSlotOff endSlot <|
       Writes.put FutarchyMarket.passTwapNumOff pt <|
       Writes.put FutarchyMarket.failTwapNumOff ft Writes.nil).words) =
      { FutarchyMarket.readBytes a.data with
        outcome := out, lastTwapSlot := endSlot, passTwapNum := pt, failTwapNum := ft } := by
  unfold_offs
  dsl_read_back
  simp only [setByte4_magic, setByte4_byte4, setByte4_byte5]

theorem market_redeemLpBase (a : ChainAcct) (size : a.data.size = 200) (s : UInt8) (tot : UInt64) :
    FutarchyMarket.readBytes (afterWrites a
      (Writes.put FutarchyMarket.magicOff (setByte5 (byteArrayReadU64 a.data 0) s) <|
       Writes.put FutarchyMarket.passBaseOff 0 <|
       Writes.put FutarchyMarket.failBaseOff 0 <|
       Writes.put FutarchyMarket.totalBaseOff tot Writes.nil).words) =
      { FutarchyMarket.readBytes a.data with lpSettled := s, passBase := 0, failBase := 0, totalBase := tot } := by
  unfold_offs
  dsl_read_back
  simp only [setByte5_magic, setByte5_byte4, setByte5_byte5]

theorem market_redeemLpQuote (a : ChainAcct) (size : a.data.size = 200) (s : UInt8) (tot : UInt64) :
    FutarchyMarket.readBytes (afterWrites a
      (Writes.put FutarchyMarket.magicOff (setByte5 (byteArrayReadU64 a.data 0) s) <|
       Writes.put FutarchyMarket.passQuoteOff 0 <|
       Writes.put FutarchyMarket.failQuoteOff 0 <|
       Writes.put FutarchyMarket.totalQuoteOff tot Writes.nil).words) =
      { FutarchyMarket.readBytes a.data with lpSettled := s, passQuote := 0, failQuote := 0, totalQuote := tot } := by
  unfold_offs
  dsl_read_back
  simp only [setByte5_magic, setByte5_byte4, setByte5_byte5]

theorem pos_base (a : ChainAcct) (size : a.data.size = 104) (pb fb : UInt64) :
    TraderPosition.readBytes (afterWrites a
      (Writes.put TraderPosition.passBaseOff pb <|
       Writes.put TraderPosition.failBaseOff fb Writes.nil).words) =
      { TraderPosition.readBytes a.data with passBase := pb, failBase := fb } := by
  unfold_offs
  dsl_read_back

theorem pos_quote (a : ChainAcct) (size : a.data.size = 104) (pq fq : UInt64) :
    TraderPosition.readBytes (afterWrites a
      (Writes.put TraderPosition.passQuoteOff pq <|
       Writes.put TraderPosition.failQuoteOff fq Writes.nil).words) =
      { TraderPosition.readBytes a.data with passQuote := pq, failQuote := fq } := by
  unfold_offs
  dsl_read_back

theorem pos_tradePass (a : ChainAcct) (size : a.data.size = 104) (pb pq : UInt64) :
    TraderPosition.readBytes (afterWrites a
      (Writes.put TraderPosition.passBaseOff pb <|
       Writes.put TraderPosition.passQuoteOff pq Writes.nil).words) =
      { TraderPosition.readBytes a.data with passBase := pb, passQuote := pq } := by
  unfold_offs
  dsl_read_back

theorem pos_tradeFail (a : ChainAcct) (size : a.data.size = 104) (fb fq : UInt64) :
    TraderPosition.readBytes (afterWrites a
      (Writes.put TraderPosition.failBaseOff fb <|
       Writes.put TraderPosition.failQuoteOff fq Writes.nil).words) =
      { TraderPosition.readBytes a.data with failBase := fb, failQuote := fq } := by
  unfold_offs
  dsl_read_back

theorem pos_redeemBase (a : ChainAcct) (size : a.data.size = 104) :
    TraderPosition.readBytes (afterWrites a
      (Writes.put TraderPosition.magicOff (setByte4 (byteArrayReadU64 a.data 0) 1) <|
       Writes.put TraderPosition.passBaseOff 0 <|
       Writes.put TraderPosition.failBaseOff 0 Writes.nil).words) =
      { TraderPosition.readBytes a.data with claimedBase := 1, passBase := 0, failBase := 0 } := by
  unfold_offs
  dsl_read_back
  simp only [setByte4_magic, setByte4_byte4, setByte4_byte5]

theorem pos_redeemQuote (a : ChainAcct) (size : a.data.size = 104) :
    TraderPosition.readBytes (afterWrites a
      (Writes.put TraderPosition.magicOff (setByte5 (byteArrayReadU64 a.data 0) 1) <|
       Writes.put TraderPosition.passQuoteOff 0 <|
       Writes.put TraderPosition.failQuoteOff 0 Writes.nil).words) =
      { TraderPosition.readBytes a.data with claimedQuote := 1, passQuote := 0, failQuote := 0 } := by
  unfold_offs
  dsl_read_back
  simp only [setByte5_magic, setByte5_byte4, setByte5_byte5]

theorem market_create_all (a : ChainAcct) (size : a.data.size = 200)
    (r prop lp : Pubkey) (startSlot endSlot thr : UInt64) :
    FutarchyMarket.readBytes (afterWrites a
      (marketCreate.contents ⟨r, prop, lp, endSlot, thr⟩ startSlot () 0).words) =
      { magic := FUT_MARKET_MAGIC, outcome := OUTCOME_OPEN, lpSettled := 0,
        realm := r, proposal := prop, lpOwner := lp,
        startSlot := startSlot, endSlot := endSlot, lastTwapSlot := startSlot,
        thresholdBps := thr, passBase := 0, passQuote := 0, failBase := 0, failQuote := 0,
        passTwapNum := 0, failTwapNum := 0, totalBase := 0, totalQuote := 0 } := by
  simp only [marketCreate]
  unfold_offs
  dsl_read_back
  simp only [marketHead_magic, marketHead_outcome, marketHead_lpSettled]

theorem pos_create_all (a : ChainAcct) (size : a.data.size = 104) (mkt owner : Pubkey) :
    TraderPosition.readBytes (afterWrites a
      (positionCreate.contents ⟨mkt, owner⟩ 0 () 0).words) =
      { magic := FUT_POS_MAGIC, claimedBase := 0, claimedQuote := 0,
        market := mkt, owner := owner, passBase := 0, passQuote := 0, failBase := 0, failQuote := 0 } := by
  simp only [positionCreate]
  unfold_offs
  dsl_read_back
  simp only [posHead_magic, posHead_cb, posHead_cq]

end Futarchy.Proofs.History
