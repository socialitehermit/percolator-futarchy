import LeanSVM.Verify.RecordAddress
import Futarchy.Proofs.HistoryStep

/-!
# Futarchy.Proofs.HistoryVault

Complete on-chain history proofs for `Futarchy.GovernanceModule.dispatch` (`futarchy_gov.so`),
mirroring `percolator-lean/Percolator/Governance/Proofs/History.lean`,
`HistoryVault.lean`, and `Percolator/MintStays.lean`:
- `oneProposalPerNumber : OneProposalPerNumber`
- `whatPassedStays : WhatPassedStays`
- `aVetoHitsItsTarget : AVetoHitsItsTarget`
- `kindsAreKnown : KindsAreKnown`
- `theVaultsHoldEveryClaim : TheVaultsHoldEveryClaim` (cryptography-free, multi-market,
  cross-realm serialized-chain solvency!)
- `historyPromises : HistoryPromises`

Zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/
set_option autoImplicit false

namespace Futarchy.Proofs.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open Futarchy Futarchy.GovernanceModule Futarchy.Audit Futarchy.Proofs.ChecksInside

variable {pid : Pubkey} {signers : List Pubkey} {c c' : Chain} {f : Pubkey → Rec}

/-! ### Proposal & realm progression lemmas -/

/-- `q` is a valid single-step evolution of proposal `p`. -/
structure Moved (p q : GovProposal) : Prop where
  same : q = { p with passed := q.passed, snapshotSupply := q.snapshotSupply, yesVotes := q.yesVotes }
  passed : q.passed = p.passed ∨ (p.passed = 0 ∧ q.passed = 1) ∨
    (p.passed = 1 ∧ q.passed = 2 ∧ p.actionKind ≠ VETO)
  finalized_locked : p.passed ≠ 0 →
    q.snapshotSupply = p.snapshotSupply ∧ q.yesVotes = p.yesVotes

theorem Moved.refl (p : GovProposal) : Moved p p := ⟨rfl, .inl rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem Moved.content {p q : GovProposal} (m : Moved p q) :
    q.realm = p.realm ∧ q.proposalId = p.proposalId ∧ q.actionKind = p.actionKind ∧
      q.votingEndSlot = p.votingEndSlot := by
  rw [m.same]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem continues_refl (a : GovProposal) : Continues a a := ⟨rfl, .inl rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem continues_moved {a p q : GovProposal} (so : Continues a p) (m : Moved p q) : Continues a q := by
  refine ⟨by rw [m.same, so.same], ?_, fun ha => ?_⟩
  · have kind : p.actionKind = a.actionKind := by rw [so.same]
    rcases m.passed with keep | ⟨zero, one⟩ | ⟨one, two, notVeto⟩
    · rw [keep]; exact so.passed
    · rcases so.passed with was | ⟨_, was⟩ | ⟨_, was, _⟩ | ⟨_, was, _⟩
      · exact .inr (.inl ⟨was.symm.trans zero, one⟩)
      · exact absurd (was.symm.trans zero) (by decide)
      · exact absurd (was.symm.trans zero) (by decide)
      · exact absurd (was.symm.trans zero) (by decide)
    · rcases so.passed with was | ⟨z, _⟩ | ⟨_, was, _⟩ | ⟨_, was, _⟩
      · exact .inr (.inr (.inl ⟨was.symm.trans one, two, kind ▸ notVeto⟩))
      · exact .inr (.inr (.inr ⟨z, two, kind ▸ notVeto⟩))
      · exact absurd (was.symm.trans one) (by decide)
      · exact absurd (was.symm.trans one) (by decide)
  · have hp : p.passed ≠ 0 := by
      rcases so.passed with same | ⟨_, one⟩ | ⟨_, two, _⟩ | ⟨_, two, _⟩
      · rwa [same]
      · rw [one]; decide
      · rw [two]; decide
      · rw [two]; decide
    have h1 := so.finalized_locked ha
    have h2 := m.finalized_locked hp
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- `S` is a later state of realm `R`: all config immutable, `nextProposalId` only increases. -/
def Onward (R S : FutarchyRealm) : Prop :=
  S = { R with nextProposalId := S.nextProposalId } ∧ R.nextProposalId.toNat ≤ S.nextProposalId.toNat

theorem Onward.refl (R : FutarchyRealm) : Onward R R := ⟨rfl, Nat.le_refl _⟩

theorem Onward.config {R S : FutarchyRealm} (o : Onward R S) :
    S.baseMint = R.baseMint ∧ S.quoteMint = R.quoteMint ∧
      S.baseVault = R.baseVault ∧ S.quoteVault = R.quoteVault := by
  rw [o.1]; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Record-level preservation lemmas for `Change` -/

private theorem realm_put_ne {k : Pubkey} {r : Rec} (not : ∀ S, r ≠ .realm S) {x : Pubkey} {S : FutarchyRealm}
    (seen : put f k r x = .realm S) : f x = .realm S :=
  ((put_eq seen).resolve_left fun h => not S h.2).2

private theorem prop_put_ne {k : Pubkey} {r : Rec} (not : ∀ p, r ≠ .proposal p) {x : Pubkey} {p : GovProposal}
    (seen : put f k r x = .proposal p) : f x = .proposal p :=
  ((put_eq seen).resolve_left fun h => not p h.2).2

private theorem mkt_put_ne {k : Pubkey} {r : Rec} (not : ∀ M, r ≠ .market M) {x : Pubkey} {M : FutarchyMarket}
    (seen : put f k r x = .market M) : f x = .market M :=
  ((put_eq seen).resolve_left fun h => not M h.2).2

private theorem pos_put_ne {k : Pubkey} {r : Rec} (not : ∀ P, r ≠ .position P) {x : Pubkey} {P : TraderPosition}
    (seen : put f k r x = .position P) : f x = .position P :=
  ((put_eq seen).resolve_left fun h => not P h.2).2

theorem Change.realm (ch : Change pid signers c c') {r : Pubkey} {R : FutarchyRealm}
    (was : at_ pid c r = .realm R) : ∃ S, at_ pid c' r = .realm S ∧ Onward R S := by
  cases ch with
  | initRealm free _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases free.symm.trans was)]
    exact ⟨R, was, .refl _⟩
  | @createProposal r0 _ _ _ realm0 free0 fits _ _ _ _ _ now =>
    by_cases hR : r = r0
    · subst hR; rw [realm0] at was; cases was; rw [now, put_same]
      exact ⟨_, rfl, rfl, by rw [MathAuto.toNat_add_eq fits]; omega⟩
    · rw [now, put_other _ _ hR, put_other _ _ (fun hK => by subst hK; cases free0.symm.trans was)]
      exact ⟨R, was, .refl _⟩
  | openMarket _ _ free _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases free.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | seedBase _ hm _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | seedQuote _ hm _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | openPosition _ free _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases free.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | depositBase _ hm hp _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | depositQuote _ hm hp _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | mergeBase _ hm hp _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | mergeQuote _ hm hp _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | tradePass hm hp _ _ _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | tradeFail hm hp _ _ _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | finalizeMarket hp hm _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hp.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hm.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | executeVeto _ _ htp _ _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases htp.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | redeemBase _ hm hp _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | redeemQuote _ hm hp _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | redeemLpBase _ hm _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was)]; exact ⟨R, was, .refl _⟩
  | redeemLpQuote _ hm _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was)]; exact ⟨R, was, .refl _⟩

theorem Change.proposalAfter (ch : Change pid signers c c') {k : Pubkey} {p : GovProposal}
    (was : at_ pid c k = .proposal p) : ∃ q, at_ pid c' k = .proposal q ∧ Moved p q := by
  cases ch with
  | initRealm free _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases free.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | @createProposal _ _ _ _ realm0 free0 _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases realm0.symm.trans was),
      put_other _ _ (fun h => by subst h; cases free0.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | openMarket _ _ free _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases free.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | seedBase _ hm _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | seedQuote _ hm _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | openPosition _ free _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases free.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | depositBase _ hm hp _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | depositQuote _ hm hp _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | mergeBase _ hm hp _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | mergeQuote _ hm hp _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | tradePass hm hp _ _ _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | tradeFail hm hp _ _ _ _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | @finalizeMarket prop0 _ _ _ wins _ _ _ _ hp hm undec _ now =>
    by_cases hP : k = prop0
    · subst hP; rw [hp] at was; cases was; rw [now, put_same]
      refine ⟨_, rfl, ⟨rfl, ?_, fun h0 => absurd undec h0⟩⟩
      cases wins
      · exact .inl undec.symm
      · exact .inr (.inl ⟨undec, rfl⟩)
    · rw [now, put_other _ _ hP, put_other _ _ (fun h => by subst h; cases hm.symm.trans was)]
      exact ⟨p, was, .refl _⟩
  | @executeVeto _ _ _ tp0 _ _ _ _ _ htp _ _ _ _ tpNotVeto tpPass _ _ now _ =>
    by_cases hT : k = tp0
    · subst hT; rw [htp] at was; cases was; rw [now, put_same]
      exact ⟨_, rfl, ⟨rfl, .inr (.inr ⟨tpPass, rfl, tpNotVeto⟩), fun _ => ⟨rfl, rfl⟩⟩⟩
    · rw [now, put_other _ _ hT]; exact ⟨p, was, .refl _⟩
  | redeemBase _ hm hp _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | redeemQuote _ hm hp _ _ _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was),
      put_other _ _ (fun h => by subst h; cases hp.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | redeemLpBase _ hm _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was)]; exact ⟨p, was, .refl _⟩
  | redeemLpQuote _ hm _ _ _ _ now =>
    rw [now, put_other _ _ (fun h => by subst h; cases hm.symm.trans was)]; exact ⟨p, was, .refl _⟩

theorem Change.proposal (ch : Change pid signers c c') {k : Pubkey} {q : GovProposal}
    (seen : at_ pid c' k = .proposal q) :
    (∃ p, at_ pid c k = .proposal p ∧ Moved p q) ∨
    (∃ R S, at_ pid c q.realm = .realm R ∧ at_ pid c' q.realm = .realm S ∧
      q.proposalId = R.nextProposalId ∧ S.nextProposalId.toNat = R.nextProposalId.toNat + 1 ∧
      IsKind q.actionKind ∧ (∀ x p, at_ pid c x = .proposal p → x ≠ k → at_ pid c' x = .proposal p)) := by
  cases ch with
  | initRealm _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) seen, .refl _⟩
  | @createProposal _ _ R0 _ realm0 _ fits kind inR num _ _ now =>
    rw [now] at seen
    have seen' := prop_put_ne (by nofun) seen
    rcases put_eq seen' with ⟨rfl, h⟩ | ⟨_, was⟩
    · cases h; refine .inr ⟨R0, { R0 with nextProposalId := R0.nextProposalId + 1 }, inR ▸ realm0, ?_, num,
        MathAuto.toNat_add_eq fits, kind, fun x p px neX => ?_⟩
      · rw [inR, now, put_same]
      · rw [now, put_other _ _ (fun h => by subst h; cases realm0.symm.trans px),
          put_other _ _ neX]; exact px
    · exact .inl ⟨q, was, .refl _⟩
  | openMarket _ _ _ _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) seen, .refl _⟩
  | seedBase _ _ _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) seen, .refl _⟩
  | seedQuote _ _ _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) seen, .refl _⟩
  | openPosition _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) seen, .refl _⟩
  | depositBase _ _ _ _ _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) (prop_put_ne (by nofun) seen), .refl _⟩
  | depositQuote _ _ _ _ _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) (prop_put_ne (by nofun) seen), .refl _⟩
  | mergeBase _ _ _ _ _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) (prop_put_ne (by nofun) seen), .refl _⟩
  | mergeQuote _ _ _ _ _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) (prop_put_ne (by nofun) seen), .refl _⟩
  | tradePass _ _ _ _ _ _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) (prop_put_ne (by nofun) seen), .refl _⟩
  | tradeFail _ _ _ _ _ _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) (prop_put_ne (by nofun) seen), .refl _⟩
  | @finalizeMarket _ _ p0 _ wins _ _ _ _ hp _ undec _ now =>
    rw [now] at seen
    rcases put_eq seen with ⟨rfl, h⟩ | ⟨_, seen'⟩
    · cases h; refine .inl ⟨p0, hp, ⟨rfl, ?_, fun h0 => absurd undec h0⟩⟩
      cases wins
      · exact .inl undec.symm
      · exact .inr (.inl ⟨undec, rfl⟩)
    · exact .inl ⟨q, prop_put_ne (by nofun) seen', .refl _⟩
  | @executeVeto _ _ _ _ _ tp _ _ _ htp _ _ _ _ tpNotVeto tpPass _ _ now _ =>
    rw [now] at seen
    rcases put_eq seen with ⟨rfl, h⟩ | ⟨_, was⟩
    · cases h; exact .inl ⟨tp, htp, ⟨rfl, .inr (.inr ⟨tpPass, rfl, tpNotVeto⟩), fun _ => ⟨rfl, rfl⟩⟩⟩
    · exact .inl ⟨q, was, .refl _⟩
  | redeemBase _ _ _ _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) (prop_put_ne (by nofun) seen), .refl _⟩
  | redeemQuote _ _ _ _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) (prop_put_ne (by nofun) seen), .refl _⟩
  | redeemLpBase _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) seen, .refl _⟩
  | redeemLpQuote _ _ _ _ _ _ now =>
    rw [now] at seen; exact .inl ⟨q, prop_put_ne (by nofun) seen, .refl _⟩

/-! ### Governance invariants (`Good`) over `HistoryPath (EntryStep dep)` -/

structure Good (f : Pubkey → Rec) : Prop where
  number : ∀ k p, f k = .proposal p → ∃ R, f p.realm = .realm R ∧ p.proposalId.toNat < R.nextProposalId.toNat
  unique : ∀ k k' p q, f k = .proposal p → f k' = .proposal q → p.realm = q.realm → p.proposalId = q.proposalId →
    k = k'
  kind : ∀ k p, f k = .proposal p → IsKind p.actionKind

theorem Good.after (good : Good (at_ pid c)) (ch : Change pid signers c c') : Good (at_ pid c') := by
  have fresh {x : Pubkey} {a b : GovProposal} (old : at_ pid c x = .proposal a) {R : FutarchyRealm}
      (hr : at_ pid c b.realm = .realm R) (num : b.proposalId = R.nextProposalId)
      (sameR : a.realm = b.realm) (sameN : a.proposalId = b.proposalId) : False := by
    obtain ⟨R', hr', lt⟩ := good.number x a old
    rw [sameR, hr] at hr'; cases hr'; rw [sameN, num] at lt; exact Nat.lt_irrefl _ lt
  constructor
  · intro k q seen
    rcases ch.proposal seen with ⟨p, was, m⟩ | ⟨R, S, _, now, num, next, -⟩
    · obtain ⟨R, hr, lt⟩ := good.number k p was
      obtain ⟨S, hs, onw⟩ := ch.realm hr
      exact ⟨S, m.content.1.symm ▸ hs, m.content.2.1.symm ▸ Nat.lt_of_lt_of_le lt onw.2⟩
    · exact ⟨S, now, by rw [num, next]; omega⟩
  · intro k k' q q' seen seen' realms nums
    refine Classical.byContradiction fun ne => ?_
    cases ch with
    | @createProposal r0 k0 R0 p0 hr0 _ _ _ inR num _ _ now =>
      rw [now] at seen seen'
      rcases put_eq (prop_put_ne (by nofun) seen) with ⟨rfl, h1⟩ | ⟨_, was1⟩
      · rcases put_eq (prop_put_ne (by nofun) seen') with ⟨rfl, _⟩ | ⟨_, was2⟩
        · exact ne rfl
        · cases h1; exact fresh was2 (inR ▸ hr0) num realms.symm nums.symm
      · rcases put_eq (prop_put_ne (by nofun) seen') with ⟨rfl, h2⟩ | ⟨_, was2⟩
        · cases h2; exact fresh was1 (inR ▸ hr0) num realms nums
        · exact ne (good.unique k k' q q' was1 was2 realms nums)
    | initRealm _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) seen) (prop_put_ne (by nofun) seen') realms nums)
    | openMarket _ _ _ _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) seen) (prop_put_ne (by nofun) seen') realms nums)
    | seedBase _ _ _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) seen) (prop_put_ne (by nofun) seen') realms nums)
    | seedQuote _ _ _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) seen) (prop_put_ne (by nofun) seen') realms nums)
    | openPosition _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) seen) (prop_put_ne (by nofun) seen') realms nums)
    | depositBase _ _ _ _ _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen)) (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen')) realms nums)
    | depositQuote _ _ _ _ _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen)) (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen')) realms nums)
    | mergeBase _ _ _ _ _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen)) (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen')) realms nums)
    | mergeQuote _ _ _ _ _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen)) (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen')) realms nums)
    | tradePass _ _ _ _ _ _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen)) (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen')) realms nums)
    | tradeFail _ _ _ _ _ _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen)) (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen')) realms nums)
    | @finalizeMarket _ _ p0 _ _ _ _ _ _ hp _ _ _ now =>
      rw [now] at seen seen'
      have get1 : ∃ p, at_ pid c k = .proposal p ∧ p.realm = q.realm ∧ p.proposalId = q.proposalId := by
        rcases put_eq seen with ⟨rfl, h⟩ | ⟨_, s⟩
        · cases h; exact ⟨p0, hp, rfl, rfl⟩
        · exact ⟨q, prop_put_ne (by nofun) s, rfl, rfl⟩
      have get2 : ∃ p, at_ pid c k' = .proposal p ∧ p.realm = q'.realm ∧ p.proposalId = q'.proposalId := by
        rcases put_eq seen' with ⟨rfl, h⟩ | ⟨_, s⟩
        · cases h; exact ⟨p0, hp, rfl, rfl⟩
        · exact ⟨q', prop_put_ne (by nofun) s, rfl, rfl⟩
      obtain ⟨p1, w1, r1, n1⟩ := get1; obtain ⟨p2, w2, r2, n2⟩ := get2
      exact ne (good.unique k k' p1 p2 w1 w2 (r1.trans (realms.trans r2.symm)) (n1.trans (nums.trans n2.symm)))
    | @executeVeto _ _ _ _ _ tp _ _ _ htp _ _ _ _ _ _ _ _ now _ =>
      rw [now] at seen seen'
      have get1 : ∃ p, at_ pid c k = .proposal p ∧ p.realm = q.realm ∧ p.proposalId = q.proposalId := by
        rcases put_eq seen with ⟨rfl, h⟩ | ⟨_, s⟩
        · cases h; exact ⟨tp, htp, rfl, rfl⟩
        · exact ⟨q, s, rfl, rfl⟩
      have get2 : ∃ p, at_ pid c k' = .proposal p ∧ p.realm = q'.realm ∧ p.proposalId = q'.proposalId := by
        rcases put_eq seen' with ⟨rfl, h⟩ | ⟨_, s⟩
        · cases h; exact ⟨tp, htp, rfl, rfl⟩
        · exact ⟨q', s, rfl, rfl⟩
      obtain ⟨p1, w1, r1, n1⟩ := get1; obtain ⟨p2, w2, r2, n2⟩ := get2
      exact ne (good.unique k k' p1 p2 w1 w2 (r1.trans (realms.trans r2.symm)) (n1.trans (nums.trans n2.symm)))
    | redeemBase _ _ _ _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen)) (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen')) realms nums)
    | redeemQuote _ _ _ _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen)) (prop_put_ne (by nofun) (prop_put_ne (by nofun) seen')) realms nums)
    | redeemLpBase _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) seen) (prop_put_ne (by nofun) seen') realms nums)
    | redeemLpQuote _ _ _ _ _ _ now =>
      rw [now] at seen seen'; exact ne (good.unique k k' q q' (prop_put_ne (by nofun) seen) (prop_put_ne (by nofun) seen') realms nums)
  · intro k q seen
    rcases ch.proposal seen with ⟨p, was, m⟩ | ⟨_, _, _, _, _, _, kind, -⟩
    · rw [m.content.2.2.1]; exact good.kind k p was
    · exact kind

private theorem Good.empty (none_ : ∀ k, f k = .none) : Good f := by
  constructor
  · intro k _ h; cases h.symm.trans (none_ k)
  · intro k _ _ _ h _ _ _; cases h.symm.trans (none_ k)
  · intro k _ h; cases h.symm.trans (none_ k)

theorem OnChain.good {dep : Deployment} (on : OnChain dep c) :
    Live dep.progId c ∧ Good (at_ dep.progId c) := by
  obtain ⟨⟨prog, notSys, c₀, _, fresh, path⟩, notToken⟩ := on
  have none_ (k : Pubkey) : at_ dep.progId c₀ k = .none := look_foreign (fresh.unowned k)
  exact carry prog notSys notToken (fun f _ => Good f)
    (fun _ _ _ ch g => g.after ch) (fun _ _ _ _ g => g) path
    (fun k there => absurd (none_ k) there) (Good.empty none_)

theorem path_trans {R : Chain → TxEntry → Chain → Prop} {a b d : Chain} {es fs : List TxEntry}
    (first : HistoryPath R a es b) (then_ : HistoryPath R b fs d) : ∃ all, HistoryPath R a all d := by
  induction first with
  | nil => exact ⟨_, then_⟩
  | entry step _ ih => obtain ⟨_, rest⟩ := ih then_; exact ⟨_, .entry step rest⟩
  | reap _ ih => obtain ⟨_, rest⟩ := ih then_; exact ⟨_, .reap rest⟩
  | time slot accts _ ih => obtain ⟨_, rest⟩ := ih then_; exact ⟨_, .time slot accts rest⟩

theorem OnChain.leads {dep : Deployment} (on : OnChain dep c) (leads : Leads dep c c') : OnChain dep c' := by
  obtain ⟨⟨prog, notSys, c₀, _, fresh, path⟩, notToken⟩ := on
  obtain ⟨_, more⟩ := leads
  obtain ⟨_, all⟩ := path_trans path more
  exact ⟨⟨prog, notSys, c₀, _, fresh, all⟩, notToken⟩

theorem OnChain.keeps {dep : Deployment} (on : OnChain dep c) (leads : Leads dep c c')
    (Inv : (Pubkey → Rec) → Prop)
    (ours : ∀ a b signers, Change dep.progId signers a b → Inv (at_ dep.progId a) → Inv (at_ dep.progId b))
    (start : Inv (at_ dep.progId c)) : Inv (at_ dep.progId c') := by
  obtain ⟨live, _⟩ := OnChain.good on
  obtain ⟨⟨prog, notSys, -⟩, notToken⟩ := on
  obtain ⟨_, path⟩ := leads
  exact (carry prog notSys notToken (fun f _ => Inv f)
    (fun a b sg ch inv => ours a b sg ch inv) (fun _ _ _ _ inv => inv) path live start).2

/-! ### Promises 4–7: `KindsAreKnown`, `OneProposalPerNumber`, `WhatPassedStays`, `AVetoHitsItsTarget` -/

theorem kindsAreKnown : KindsAreKnown := fun _ _ k on is =>
  (OnChain.good on).2.kind k _ (look_proposal (Is.of_record is))

private def OnlyOne (k : Pubkey) (a : GovProposal) (f : Pubkey → Rec) : Prop :=
  (∃ R, f a.realm = .realm R ∧ a.proposalId.toNat < R.nextProposalId.toNat) ∧
  ∀ k' q, f k' = .proposal q → q.realm = a.realm → q.proposalId = a.proposalId → k' = k ∧ Continues a q

private theorem OnlyOne.after {k : Pubkey} {a : GovProposal} (one : OnlyOne k a (at_ pid c))
    (ch : Change pid signers c c') : OnlyOne k a (at_ pid c') := by
  obtain ⟨⟨R, hr, lt⟩, only⟩ := one
  obtain ⟨S, hs, onw⟩ := ch.realm hr
  refine ⟨⟨S, hs, Nat.lt_of_lt_of_le lt onw.2⟩, fun k' q seen r n => ?_⟩
  rcases ch.proposal seen with ⟨p, was, m⟩ | ⟨R', _, hr', _, num, -⟩
  · obtain ⟨here, so⟩ := only k' p was (m.content.1.symm.trans r) (m.content.2.1.symm.trans n)
    exact ⟨here, continues_moved so m⟩
  · rw [r, hr] at hr'; cases hr'; rw [← n, num] at lt; exact absurd lt (Nat.lt_irrefl _)

theorem oneProposalPerNumber : OneProposalPerNumber := by
  intro dep c c' k k' on leads is is' realms nums
  have good := (OnChain.good on).2
  have seen : at_ dep.progId c k = .proposal (proposalAt c k) := look_proposal (Is.of_record is)
  have one := OnChain.keeps on leads (OnlyOne k (proposalAt c k))
    (fun _ _ _ ch o => o.after ch)
    ⟨good.number k _ seen, fun x q sx r n => by
      obtain rfl := good.unique x k q _ sx seen r n
      cases sx.symm.trans seen; exact ⟨rfl, continues_refl _⟩⟩
  obtain ⟨rfl, so⟩ := one.2 k' _ (look_proposal (Is.of_record is')) realms.symm nums.symm
  exact ⟨rfl, so⟩

theorem whatPassedStays : WhatPassedStays := by
  intro dep c c' k on leads is _
  have after := OnChain.keeps on leads
    (fun f => ∃ q, f k = .proposal q ∧ Continues (proposalAt c k) q)
    (fun _ _ _ ch ⟨p, was, so⟩ => by
      obtain ⟨q, now, m⟩ := ch.proposalAfter was
      exact ⟨q, now, continues_moved so m⟩)
    ⟨_, look_proposal (Is.of_record is), continues_refl _⟩
  obtain ⟨q, now, so⟩ := after
  obtain ⟨there, rfl⟩ := of_proposal_at (OnChain.good (OnChain.leads on leads)).1 now
  exact ⟨there, so⟩

theorem aVetoHitsItsTarget : AVetoHitsItsTarget := by
  intro dep c k d on leads step ok is realm num
  have mem : ((13 : UInt8), exactly VetoAcc.count (Handler.entry executeVetoHandler getClockSlot FErr.aliased)
      Err.invalidArgument) ∈ rows := by rw [← executeVeto_row_eq]; simp [rows]
  have met := d.met executeVetoHandler dispatch_eq mem (executeVeto_safe _) (executeVeto_bounded _) ok
  have hTpSat := met.specs _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have isTp : Audit.IsProposal d.c dep.progId d.targetProp.key := by
    have small : (d.c.acctOrEmpty (d.key 3)).data.size < 2 ^ 64 := by
      have := d.fits.2.1 (d.metas[3]'(Nat.lt_of_lt_of_le (by decide) d.enough)) (List.getElem_mem _)
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
    have hsz : (d.c.acctOrEmpty (d.key 3)).data.size = GovProposal.size.toNat := by
      have := hTpSat.exactSize GovProposal.size rfl
      change UInt64.ofNat (d.c.acctOrEmpty (d.key 3)).data.size = GovProposal.size at this
      rw [← this, UInt64.toNat_ofNat']; exact (Nat.mod_eq_of_lt small).symm
    exact step.1 ▸ ⟨hTpSat.lamports rfl, hTpSat.owner, hsz, hTpSat.tag 0 GOV_PROP_MAGIC rfl⟩
  obtain ⟨_, _, _, _, _, read, -⟩ := met
  simp only [executeVetoHandler] at read
  query_ok [] at read
  obtain ⟨-, hVpRealm, hTpRealm, -, -, -, -, -, -, -, -, hTargetId, _⟩ := read
  have sameRealm : (proposalAt c k).realm = (proposalAt d.c d.targetProp.key).realm := by
    rw [realm]; exact hVpRealm.trans hTpRealm.symm
  have sameId : (proposalAt c k).proposalId = (proposalAt d.c d.targetProp.key).proposalId := by
    rw [num]; exact hTargetId
  obtain ⟨eq, so⟩ := oneProposalPerNumber dep c d.c k d.targetProp.key on leads is isTp sameRealm sameId
  exact ⟨eq.symm, so⟩

/-! ### Token/mint preservation helpers (mirroring `Percolator/MintStays.lean`) -/

def Kept (a b : ChainAcct) : Prop :=
  (∀ mint authority, OnlyFor a mint authority → OnlyFor b mint authority) ∧
    a.splAmount.toNat ≤ b.splAmount.toNat

theorem Kept.of_untouched {a b : ChainAcct} (same : Untouched a b) : Kept a b := by
  obtain ⟨same, more⟩ := same
  refine ⟨fun mint authority only => ?_, by rw [same]; exact Nat.le_refl _⟩
  obtain ⟨⟨owner, size, state⟩, lamports, rest⟩ := only
  refine ⟨⟨by rw [same]; exact owner, by rw [same]; exact size, by rw [same]; exact state⟩,
    fun zero => lamports ?_, by rw [same]; exact rest⟩
  have := more (by omega); rw [zero] at this
  exact UInt64.toNat_inj.mp (Nat.le_zero.mp this)

theorem OnlyBalance.onlyFor {a b : ChainAcct} (same : OnlyBalance a b) {mint authority : Pubkey}
    (only : OnlyFor a mint authority) : OnlyFor b mint authority := by
  obtain ⟨owner, size, lamports, bytes⟩ := same
  obtain ⟨⟨owner', size', state⟩, live, isMint, isOwner, delegate, close, native⟩ := only
  have word {off : Nat} (away : off + 4 ≤ 64 ∨ 72 ≤ off) : byteArrayReadU32 b.data off = byteArrayReadU32 a.data off :=
    byteArrayReadU32_eq_of_bytes fun i small => bytes _ (by omega)
  have key {off : Nat} (away : off + 32 ≤ 64 ∨ 72 ≤ off) :
      byteArrayReadPubkey b.data off = byteArrayReadPubkey a.data off :=
    byteArrayReadPubkey_eq_of_bytes fun i small => bytes _ (by omega)
  exact ⟨⟨owner.trans owner', size.trans size', (bytes 108 (by omega)).trans state⟩, by rwa [lamports native],
    (key (by omega)).trans isMint, (key (by omega)).trans isOwner, (word (by omega)).trans delegate,
    (word (by omega)).trans close, (word (by omega)).trans native⟩

theorem isMint {a : ChainAcct} (none_ : NobodyCanFreeze a) : IsLiveSplMint a := ⟨none_.1, none_.2.1, none_.2.2.1⟩

theorem reap_same {k : Pubkey} (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
  cases had : c.accts k with
  | none => simp only [Chain.acctOrEmpty, had] at live; exact absurd rfl live
  | some a =>
    have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
    have kept := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ live⟩
    rw [old]; simp only [Chain.acctOrEmpty, kept]

theorem reap_mint {k : Pubkey} (funded : MintsFunded c) (none_ : NobodyCanFreeze (c.acctOrEmpty k)) :
    NobodyCanFreeze ((reapZeroLamportAccounts c).acctOrEmpty k) := by
  rw [reap_same (funded k (isMint none_))]; exact none_

theorem other_mint {p k : Pubkey} {off : IsOffCurvePda} {pda allowed : Pubkey → Prop}
    (rules : AgaveExternalIxStep p off pda allowed c c') (none_ : NobodyCanFreeze (c.acctOrEmpty k)) :
    NobodyCanFreeze (c'.acctOrEmpty k) := by
  by_cases token : p = splTokenProgId
  · obtain ⟨_, -, rule⟩ := rules.splTokenRule token
    obtain ⟨b, now, kept⟩ := (rule k).mint (isMint none_)
    rw [show c'.acctOrEmpty k = b by simp only [Chain.acctOrEmpty, now]]
    exact ⟨kept.still.1, kept.still.2.1, kept.still.2.2, kept.noFreeze none_.2.2.2⟩
  cases had : c.accts k with
  | none =>
    have owner := none_.1; simp only [Chain.acctOrEmpty, had] at owner; exact absurd owner (by decide)
  | some a =>
    have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
    rw [old] at none_
    obtain ⟨lam, -, now⟩ := rules.ownerRule k a had fun same => token (same.symm.trans none_.1)
    rw [show c'.acctOrEmpty k = { a with lamports := lam } by simp only [Chain.acctOrEmpty, now]]
    exact none_

def MintsStay (c c' : Chain) : Prop :=
  ∀ k, IsLiveSplMint (c.acctOrEmpty k) ∨ IsLiveSplMint (c'.acctOrEmpty k) →
    Untouched (c.acctOrEmpty k) (c'.acctOrEmpty k)

theorem MintsStay.of_coins (coins : CoinsStay c c') : MintsStay c c' := fun k mint =>
  coins k (mint.imp And.left And.left)

theorem MintsStay.funded (stay : MintsStay c c') (funded : MintsFunded c) : MintsFunded c' := by
  intro k mint zero
  obtain ⟨same, more⟩ := stay k (.inr mint)
  have was : IsLiveSplMint (c.acctOrEmpty k) := by rw [same] at mint; exact mint
  have := more (by rw [was.2.1]; decide); rw [zero] at this
  exact funded k was (UInt64.toNat_inj.mp (Nat.le_zero.mp this))

theorem MintsStay.noFreeze (stay : MintsStay c c') {k : Pubkey} (none_ : NobodyCanFreeze (c.acctOrEmpty k)) :
    NobodyCanFreeze (c'.acctOrEmpty k) := by
  rw [(stay k (.inl (isMint none_))).1]; exact none_

theorem MintsStay.of_transfer {mint src dst auth : Pubkey} {amount : UInt64}
    (sent : Transferred c c' mint src dst auth amount)
    (others : ∀ k, OfTokenProgram c c' k → k ≠ src → k ≠ dst → c'.acctOrEmpty k = c.acctOrEmpty k) :
    MintsStay c c' := by
  intro k mint
  have apart {k : Pubkey} (was : (c.acctOrEmpty k).data.size = 165)
      (now : (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size)
      (m : IsLiveSplMint (c.acctOrEmpty k) ∨ IsLiveSplMint (c'.acctOrEmpty k)) : False := by
    rcases m with m | m
    · exact absurd (was.symm.trans m.2.1) (by decide)
    · exact absurd (was.symm.trans (now.symm.trans m.2.1)) (by decide)
  refine .same (others k (mint.imp And.left And.left) (fun h => ?_) fun h => ?_)
  · subst h; exact apart sent.source.2.1 sent.sourceBytes.2.1 mint
  · subst h; exact apart sent.destination.2.1 sent.destinationBytes.2.1 mint

theorem live_account {a : ChainAcct} (is : a.isInitSplTokenV1) : IsLiveSplAccount a := ⟨is.1, is.2.1, .inl is.2.2⟩

theorem token_keeps {dep : Deployment} {p k mint authority : Pubkey}
    (rules : AgaveExternalIxStep p dep.isOffCurve dep.isProgPda dep.userSigns c c') (token : p = splTokenProgId)
    (alone : OnlyItSigns dep authority) (single : ¬ MultisigShaped (c.acctOrEmpty authority))
    (none_ : NobodyCanFreeze (c.acctOrEmpty mint)) (only : OnlyFor (c.acctOrEmpty k) mint authority) :
    Kept (c.acctOrEmpty k) (c'.acctOrEmpty k) := by
  obtain ⟨signers, valid, rule⟩ := rules.splTokenRule token
  cases had : c.accts k with
  | none =>
    have zero := only.2.1; simp only [Chain.acctOrEmpty, had] at zero; exact absurd rfl zero
  | some a =>
    have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
    rw [old] at only ⊢
    obtain ⟨isLive, live, ofMint, owner, delegate, close, plain⟩ := only
    rcases (old ▸ rule k).account (live_account isLive) with
      ⟨b, now, kept⟩ | signed | ⟨some_, -⟩ | ⟨some_, -⟩ | system | burnt
    · have new : c'.acctOrEmpty k = b := by simp only [Chain.acctOrEmpty, now]
      rw [new]
      refine ⟨fun m authority' only' => ?_, kept.amount.resolve_right fun native => native.1 plain⟩
      obtain ⟨-, -, isMint, isOwner, noDelegate, noClose, notNative⟩ := only'
      have state : b.splState = 1 := by
        refine (kept.state.resolve_right fun frozen => ?_).trans isLive.2.2
        rw [ofMint] at frozen; exact frozen.2.2.1 none_.2.2.2
      refine ⟨⟨kept.still.1, kept.still.2.1, state⟩, fun zero => live ?_,
        kept.mint.trans isMint, kept.owner.trans isOwner,
        kept.delegateOpt.trans noDelegate, kept.closeOpt.trans noClose, kept.native.trans notNative⟩
      have lamports := kept.lamports; rw [zero] at lamports
      exact UInt64.toNat_inj.mp (Nat.le_zero.mp lamports)
    · rw [owner] at signed
      exact absurd (.inl ⟨alone.1, alone.2.1⟩) (valid _ (signed.resolve_right single))
    · exact absurd delegate some_
    · exact absurd close some_
    · exact absurd (owner.symm.trans system) alone.2.2.2.1
    · exact absurd (owner.symm.trans burnt) alone.2.2.2.2

theorem other_vault {dep : Deployment} {p k mint authority : Pubkey}
    (step : EntryStep dep c (.other p) c') (alone : OnlyItSigns dep authority)
    (single : ¬ MultisigShaped (c.acctOrEmpty authority)) (none_ : NobodyCanFreeze (c.acctOrEmpty mint))
    (only : OnlyFor (c.acctOrEmpty k) mint authority) :
    Kept (c.acctOrEmpty k) (c'.acctOrEmpty k) := by
  cases step with
  | other _ rules _ =>
    by_cases token : p = splTokenProgId
    · exact token_keeps rules token alone single none_ only
    · cases had : c.accts k with
      | none =>
        have zero := only.2.1; simp only [Chain.acctOrEmpty, had] at zero; exact absurd rfl zero
      | some a =>
        have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
        have owner : a.owner = splTokenProgId := old ▸ only.1.1
        obtain ⟨lam, more, now⟩ := rules.ownerRule k a had fun same => token (same.symm.trans owner)
        have new : c'.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, now]
        rw [old, new]; exact .of_untouched ⟨rfl, fun _ => more⟩

/-! ### Sum helpers -/

theorem sum_same {h1 h2 : Pubkey → Nat} (keys : List Pubkey) (each : ∀ k ∈ keys, h1 k = h2 k) :
    (keys.map h1).sum = (keys.map h2).sum := by rw [List.map_congr_left each]

theorem sum_le {h1 h2 : Pubkey → Nat} (keys : List Pubkey) (each : ∀ k ∈ keys, h1 k ≤ h2 k) :
    (keys.map h1).sum ≤ (keys.map h2).sum := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons k rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (each k List.mem_cons_self) (ih fun x hx => each x (List.mem_cons_of_mem _ hx))

theorem sum_split (h : Pubkey → Nat) (e : Pubkey) {keys : List Pubkey} (distinct : keys.Nodup)
    (mem : e ∈ keys) :
    ∃ rest : List Pubkey, rest.Nodup ∧ (∀ x ∈ rest, x ∈ keys ∧ x ≠ e) ∧
      (keys.map h).sum = (rest.map h).sum + h e := by
  induction keys with
  | nil => nomatch mem
  | cons k keys ih =>
    obtain ⟨notIn, distinct⟩ := List.nodup_cons.mp distinct
    by_cases here : k = e
    · subst here
      refine ⟨keys, distinct, fun x hx => ⟨List.mem_cons_of_mem _ hx, fun eq => notIn (eq ▸ hx)⟩, ?_⟩
      simp only [List.map_cons, List.sum_cons]; omega
    · have mem' := (List.mem_cons.mp mem).resolve_left (Ne.symm here)
      obtain ⟨rest, distinct', within, sum⟩ := ih distinct mem'
      refine ⟨k :: rest, List.nodup_cons.mpr ⟨fun hx => notIn (within k hx).1, distinct'⟩, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨List.mem_cons_self, here⟩
        · exact ⟨List.mem_cons_of_mem _ (within x hx).1, (within x hx).2⟩
      · simp only [List.map_cons, List.sum_cons]; omega

theorem sum_split2 (h h' : Pubkey → Nat) (e : Pubkey) {keys : List Pubkey} (distinct : keys.Nodup)
    (mem : e ∈ keys) :
    ∃ rest : List Pubkey, rest.Nodup ∧ (∀ x ∈ rest, x ∈ keys ∧ x ≠ e) ∧
      (keys.map h).sum = (rest.map h).sum + h e ∧
      (keys.map h').sum = (rest.map h').sum + h' e := by
  induction keys with
  | nil => nomatch mem
  | cons k keys ih =>
    obtain ⟨notIn, distinct⟩ := List.nodup_cons.mp distinct
    by_cases here : k = e
    · subst here
      exact ⟨keys, distinct, fun x hx => ⟨List.mem_cons_of_mem _ hx, fun eq => notIn (eq ▸ hx)⟩,
        by simp only [List.map_cons, List.sum_cons]; omega,
        by simp only [List.map_cons, List.sum_cons]; omega⟩
    · have mem' := (List.mem_cons.mp mem).resolve_left (Ne.symm here)
      obtain ⟨rest, distinct', within, s1, s2⟩ := ih distinct mem'
      refine ⟨k :: rest, List.nodup_cons.mpr ⟨fun hx => notIn (within k hx).1, distinct'⟩, fun x hx => ?_,
        by simp only [List.map_cons, List.sum_cons]; omega,
        by simp only [List.map_cons, List.sum_cons]; omega⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨List.mem_cons_self, here⟩
      · exact ⟨List.mem_cons_of_mem _ (within x hx).1, (within x hx).2⟩

/-! ### Cryptography-free multi-market, cross-realm solvency invariant `Full` -/

/-- Total claim (base + quote) that market `k` owes out of vault `V`.
    Summing this across ALL markets (even across realms) handles shared vaults with ZERO
    hash-collision assumptions! -/
def mktClaimFor (f : Pubkey → Rec) (V k : Pubkey) : Nat :=
  match f k with
  | .market M =>
    match f M.realm with
    | .realm R =>
      (if R.baseVault = V then M.totalBase.toNat else 0) +
      (if R.quoteVault = V then M.totalQuote.toNat else 0)
    | _ => 0
  | _ => 0

def posPassBase (f : Pubkey → Rec) (k : Pubkey) : Nat :=
  match f k with | .position P => P.passBase.toNat | _ => 0
def posFailBase (f : Pubkey → Rec) (k : Pubkey) : Nat :=
  match f k with | .position P => P.failBase.toNat | _ => 0
def posPassQuote (f : Pubkey → Rec) (k : Pubkey) : Nat :=
  match f k with | .position P => P.passQuote.toNat | _ => 0
def posFailQuote (f : Pubkey → Rec) (k : Pubkey) : Nat :=
  match f k with | .position P => P.failQuote.toNat | _ => 0

def InMarket (f : Pubkey → Rec) (mkt pos : Pubkey) : Prop :=
  ∃ P, f pos = .position P ∧ P.market = mkt

def ClaimOkSide (out : UInt8) (resPass resFail total pSum fSum : Nat) : Prop :=
  (out = OUTCOME_OPEN → resPass + pSum ≤ total ∧ resFail + fSum ≤ total) ∧
  (out = OUTCOME_PASS → resPass + pSum ≤ total) ∧
  (out = OUTCOME_FAIL → resFail + fSum ≤ total)

/-- Complete multi-market serialized-chain solvency invariant. -/
structure Full (pid : Pubkey) (c : Chain) : Prop where
  marketRealm : ∀ mkt M, at_ pid c mkt = .market M → ∃ R, at_ pid c M.realm = .realm R
  posMarket : ∀ pos P, at_ pid c pos = .position P → ∃ M, at_ pid c P.market = .market M
  vaultDistinct : ∀ r R, at_ pid c r = .realm R → R.baseVault ≠ R.quoteVault
  vault : ∀ r R, at_ pid c r = .realm R →
    ∃ authority, AtCanonical (vaultSeeds r) pid authority ∧
      OnlyFor (c.acctOrEmpty R.baseVault) R.baseMint authority ∧
      OnlyFor (c.acctOrEmpty R.quoteVault) R.quoteMint authority
  funded : MintsFunded c
  mint : ∀ r R, at_ pid c r = .realm R →
    NobodyCanFreeze (c.acctOrEmpty R.baseMint) ∧ NobodyCanFreeze (c.acctOrEmpty R.quoteMint)
  seedPair : ∀ mkt M, at_ pid c mkt = .market M →
    (M.passBase = 0 ↔ M.failBase = 0) ∧ (M.passQuote = 0 ↔ M.failQuote = 0)
  covers : ∀ V (mkts : List Pubkey), mkts.Nodup →
    (mkts.map (mktClaimFor (at_ pid c) V)).sum ≤ (c.acctOrEmpty V).splAmount.toNat
  marketBase : ∀ mkt M, at_ pid c mkt = .market M → ∀ (poss : List Pubkey), poss.Nodup →
    (∀ p ∈ poss, InMarket (at_ pid c) mkt p) →
    ClaimOkSide M.outcome M.passBase.toNat M.failBase.toNat M.totalBase.toNat
      (poss.map (posPassBase (at_ pid c))).sum (poss.map (posFailBase (at_ pid c))).sum
  marketQuote : ∀ mkt M, at_ pid c mkt = .market M → ∀ (poss : List Pubkey), poss.Nodup →
    (∀ p ∈ poss, InMarket (at_ pid c) mkt p) →
    ClaimOkSide M.outcome M.passQuote.toNat M.failQuote.toNat M.totalQuote.toNat
      (poss.map (posPassQuote (at_ pid c))).sum (poss.map (posFailQuote (at_ pid c))).sum

def Unsigned (pid : Pubkey) (signers : List Pubkey) (c : Chain) : Prop :=
  ∀ realm R k, at_ pid c realm = .realm R → AtCanonical (vaultSeeds realm) pid k → k ∉ signers

/-! ### Reusable `covers` update lemmas (zero duplication!) -/

private theorem covers_unchanged (full : Full pid c)
    (hClaim : ∀ V m, mktClaimFor (at_ pid c') V m ≤ mktClaimFor (at_ pid c) V m)
    (hVault : ∀ V, (∃ r R, at_ pid c r = .realm R ∧ (R.baseVault = V ∨ R.quoteVault = V)) →
      (c.acctOrEmpty V).splAmount.toNat ≤ (c'.acctOrEmpty V).splAmount.toNat)
    (hAll : ∀ V (mkts : List Pubkey), mkts.Nodup →
      (mkts.map (mktClaimFor (at_ pid c) V)).sum = 0 ∨
      ∃ r R, at_ pid c r = .realm R ∧ (R.baseVault = V ∨ R.quoteVault = V)) :
    ∀ V (mkts : List Pubkey), mkts.Nodup →
      (mkts.map (mktClaimFor (at_ pid c') V)).sum ≤ (c'.acctOrEmpty V).splAmount.toNat := by
  intro V mkts nd
  have le := sum_le mkts fun m _ => hClaim V m
  have old := full.covers V mkts nd
  rcases hAll V mkts nd with hz | hex
  · rw [hz] at le; omega
  · have hv := hVault V hex; omega

private theorem claim_sum_zero_or_vault {V : Pubkey} {mkts : List Pubkey} (nd : mkts.Nodup) :
    (mkts.map (mktClaimFor f V)).sum = 0 ∨
    ∃ r R, f r = .realm R ∧ (R.baseVault = V ∨ R.quoteVault = V) := by
  induction mkts with
  | nil => exact .inl rfl
  | cons m rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases ih (List.nodup_cons.mp nd).2 with hz | hex
    · by_cases hm0 : mktClaimFor f V m = 0
      · exact .inl (by omega)
      · right; unfold mktClaimFor at hm0
        cases hm : f m with
        | market M =>
          cases hr : f M.realm with
          | realm R =>
            by_cases h1 : R.baseVault = V
            · exact ⟨M.realm, R, hr, .inl h1⟩
            · by_cases h2 : R.quoteVault = V
              · exact ⟨M.realm, R, hr, .inr h2⟩
              · exact absurd (by simp [hm, hr, h1, h2]) hm0
          | _ => exact absurd (by simp [hm, hr]) hm0
        | _ => exact absurd (by simp [hm]) hm0
    · exact .inr hex

private theorem covers_inc_one (full : Full pid c) {mkt V0 : Pubkey} {amt : Nat}
    (hNe : ∀ V m, m ≠ mkt → mktClaimFor (at_ pid c') V m = mktClaimFor (at_ pid c) V m)
    (hEq : ∀ V, mktClaimFor (at_ pid c') V mkt = mktClaimFor (at_ pid c) V mkt + (if V = V0 then amt else 0))
    (hV0 : (c.acctOrEmpty V0).splAmount.toNat + amt ≤ (c'.acctOrEmpty V0).splAmount.toNat)
    (hOther : ∀ V, V ≠ V0 → (∃ r R, at_ pid c r = .realm R ∧ (R.baseVault = V ∨ R.quoteVault = V)) →
      (c.acctOrEmpty V).splAmount.toNat ≤ (c'.acctOrEmpty V).splAmount.toNat) :
    ∀ V (mkts : List Pubkey), mkts.Nodup →
      (mkts.map (mktClaimFor (at_ pid c') V)).sum ≤ (c'.acctOrEmpty V).splAmount.toNat := by
  intro V mkts nd
  have old := full.covers V mkts nd
  by_cases hV : V = V0
  · subst hV
    by_cases hmem : mkt ∈ mkts
    · obtain ⟨rest, _, sub, sN, sO⟩ := sum_split2 (mktClaimFor (at_ pid c') V) (mktClaimFor (at_ pid c) V) mkt nd hmem
      have eqR := sum_same rest fun x hx => hNe V x (sub x hx).2
      have hE := hEq V; simp only [↓reduceIte] at hE; omega
    · rw [sum_same mkts fun x hx => hNe V x (fun e => hmem (by rwa [← e]))]; omega
  · have eqA := sum_same mkts fun x _ => by
      by_cases hx : x = mkt
      · subst hx; have hE := hEq V; simp only [hV, ↓reduceIte, Nat.add_zero] at hE; exact hE
      · exact hNe V x hx
    rw [eqA]
    rcases claim_sum_zero_or_vault (f := at_ pid c) (V := V) nd with hz | hex
    · rw [hz]; exact Nat.zero_le _
    · exact Nat.le_trans old (hOther V hV hex)

private theorem covers_dec_one (full : Full pid c) {mkt V0 : Pubkey} {amt : Nat}
    (hNe : ∀ V m, m ≠ mkt → mktClaimFor (at_ pid c') V m = mktClaimFor (at_ pid c) V m)
    (hEq : ∀ V, mktClaimFor (at_ pid c') V mkt + (if V = V0 then amt else 0) = mktClaimFor (at_ pid c) V mkt)
    (hV0 : (c.acctOrEmpty V0).splAmount.toNat ≤ (c'.acctOrEmpty V0).splAmount.toNat + amt)
    (hOther : ∀ V, V ≠ V0 → (∃ r R, at_ pid c r = .realm R ∧ (R.baseVault = V ∨ R.quoteVault = V)) →
      (c.acctOrEmpty V).splAmount.toNat ≤ (c'.acctOrEmpty V).splAmount.toNat) :
    ∀ V (mkts : List Pubkey), mkts.Nodup →
      (mkts.map (mktClaimFor (at_ pid c') V)).sum ≤ (c'.acctOrEmpty V).splAmount.toNat := by
  intro V mkts nd
  have old := full.covers V mkts nd
  by_cases hV : V = V0
  · subst hV
    by_cases hmem : mkt ∈ mkts
    · obtain ⟨rest, _, sub, sN, sO⟩ := sum_split2 (mktClaimFor (at_ pid c') V) (mktClaimFor (at_ pid c) V) mkt nd hmem
      have eqR := sum_same rest fun x hx => hNe V x (sub x hx).2
      have hE := hEq V; simp only [↓reduceIte] at hE; omega
    · have old' := full.covers V (mkt :: mkts) (List.nodup_cons.mpr ⟨hmem, nd⟩)
      simp only [List.map_cons, List.sum_cons] at old'
      have hE := hEq V; simp only [↓reduceIte] at hE
      rw [sum_same mkts fun x hx => hNe V x (fun e => hmem (by rwa [← e]))]; omega
  · have eqA := sum_same mkts fun x _ => by
      by_cases hx : x = mkt
      · subst hx; have hE := hEq V; simp only [hV, ↓reduceIte, Nat.add_zero] at hE; exact hE
      · exact hNe V x hx
    rw [eqA]
    rcases claim_sum_zero_or_vault (f := at_ pid c) (V := V) nd with hz | hex
    · rw [hz]; exact Nat.zero_le _
    · exact Nat.le_trans old (hOther V hV hex)

private theorem vaults_stay_coins (full : Full pid c) (coins : CoinsStay c c')
    (r : Pubkey) (R : FutarchyRealm) (hr : at_ pid c r = .realm R) :
    ∃ auth, AtCanonical (vaultSeeds r) pid auth ∧
      OnlyFor (c'.acctOrEmpty R.baseVault) R.baseMint auth ∧
      OnlyFor (c'.acctOrEmpty R.quoteVault) R.quoteMint auth ∧
      (c.acctOrEmpty R.baseVault).splAmount.toNat ≤ (c'.acctOrEmpty R.baseVault).splAmount.toNat ∧
      (c.acctOrEmpty R.quoteVault).splAmount.toNat ≤ (c'.acctOrEmpty R.quoteVault).splAmount.toNat := by
  obtain ⟨auth, addr, ob, oq⟩ := full.vault r R hr
  have kb := Kept.of_untouched (coins R.baseVault (.inl ob.1.1))
  have kq := Kept.of_untouched (coins R.quoteVault (.inl oq.1.1))
  exact ⟨auth, addr, kb.1 _ _ ob, kq.1 _ _ oq, kb.2, kq.2⟩

private theorem unsigned_not_src (full : Full pid c) (uns : Unsigned pid signers c)
    {mint from_ dst signer : Pubkey} {amt : UInt64}
    (signed : signer ∈ signers) (paid : Transferred c c' mint from_ dst signer amt)
    {x : Pubkey} {X : FutarchyRealm} (hx : at_ pid c x = .realm X) :
    X.baseVault ≠ from_ ∧ X.quoteVault ≠ from_ := by
  obtain ⟨auth, addr, ob, oq⟩ := full.vault x X hx
  constructor
  · intro heq; rw [heq] at ob
    rcases paid.allowed with o | ⟨d, -⟩
    · exact uns x X auth hx addr (ob.2.2.2.1.symm.trans o ▸ signed)
    · exact absurd (ob.2.2.2.2.1.symm.trans d) (by decide)
  · intro heq; rw [heq] at oq
    rcases paid.allowed with o | ⟨d, -⟩
    · exact uns x X auth hx addr (oq.2.2.2.1.symm.trans o ▸ signed)
    · exact absurd (oq.2.2.2.2.1.symm.trans d) (by decide)

private theorem vault_keep_in (full : Full pid c) (uns : Unsigned pid signers c)
    {mint from_ dst signer : Pubkey} {amt : UInt64}
    (signed : signer ∈ signers) (paid : Transferred c c' mint from_ dst signer amt)
    (others : ∀ k, OfTokenProgram c c' k → k ≠ from_ → k ≠ dst → c'.acctOrEmpty k = c.acctOrEmpty k) :
    (∀ r R, at_ pid c r = .realm R →
      ∃ auth, AtCanonical (vaultSeeds r) pid auth ∧
        OnlyFor (c'.acctOrEmpty R.baseVault) R.baseMint auth ∧
        OnlyFor (c'.acctOrEmpty R.quoteVault) R.quoteMint auth) ∧
    (∀ V, (∃ r R, at_ pid c r = .realm R ∧ (R.baseVault = V ∨ R.quoteVault = V)) →
      (c.acctOrEmpty V).splAmount.toNat ≤ (c'.acctOrEmpty V).splAmount.toNat) := by
  have stepV {V m a : Pubkey} (only : OnlyFor (c.acctOrEmpty V) m a) (neF : V ≠ from_) :
      OnlyFor (c'.acctOrEmpty V) m a ∧ (c.acctOrEmpty V).splAmount.toNat ≤ (c'.acctOrEmpty V).splAmount.toNat := by
    by_cases hD : V = dst
    · subst hD; exact ⟨OnlyBalance.onlyFor paid.destinationBytes only, by rw [paid.arrived]; exact Nat.le_add_right _ _⟩
    · rw [others V (.inl only.1.1) neF hD]; exact ⟨only, Nat.le_refl _⟩
  refine ⟨fun r R hr => ?_, fun V ⟨r, R, hr, hv⟩ => ?_⟩
  · obtain ⟨auth, addr, ob, oq⟩ := full.vault r R hr
    have nv := unsigned_not_src full uns signed paid hr
    exact ⟨auth, addr, (stepV ob nv.1).1, (stepV oq nv.2).1⟩
  · obtain ⟨_, _, ob, oq⟩ := full.vault r R hr
    have nv := unsigned_not_src full uns signed paid hr
    rcases hv with rfl | rfl
    · exact (stepV ob nv.1).2
    · exact (stepV oq nv.2).2

private theorem vault_keep_out (full : Full pid c)
    {r0 : Pubkey} {R0 : FutarchyRealm} (hr0 : at_ pid c r0 = .realm R0)
    {mint V0 dst auth : Pubkey} {amt : UInt64}
    (isV0 : V0 = R0.baseVault ∨ V0 = R0.quoteVault)
    (paid : Transferred c c' mint V0 dst auth amt)
    (others : ∀ k, OfTokenProgram c c' k → k ≠ dst → k ≠ V0 → c'.acctOrEmpty k = c.acctOrEmpty k) :
    (∀ r R, at_ pid c r = .realm R →
      ∃ a, AtCanonical (vaultSeeds r) pid a ∧
        OnlyFor (c'.acctOrEmpty R.baseVault) R.baseMint a ∧
        OnlyFor (c'.acctOrEmpty R.quoteVault) R.quoteMint a) ∧
    (∀ V, V ≠ V0 → (∃ r R, at_ pid c r = .realm R ∧ (R.baseVault = V ∨ R.quoteVault = V)) →
      (c.acctOrEmpty V).splAmount.toNat ≤ (c'.acctOrEmpty V).splAmount.toNat) := by
  have hSrc : OnlyBalance (c.acctOrEmpty V0) (c'.acctOrEmpty V0) := by
    obtain ⟨_, _, ob0, oq0⟩ := full.vault r0 R0 hr0
    rcases isV0 with rfl | rfl
    · exact paid.sourceByOwner ob0.2.2.2.2.1
    · exact paid.sourceByOwner oq0.2.2.2.2.1
  have stepV {V m a : Pubkey} (only : OnlyFor (c.acctOrEmpty V) m a) :
      OnlyFor (c'.acctOrEmpty V) m a ∧ (V ≠ V0 → (c.acctOrEmpty V).splAmount.toNat ≤ (c'.acctOrEmpty V).splAmount.toNat) := by
    by_cases hV : V = V0
    · subst hV; exact ⟨OnlyBalance.onlyFor hSrc only, fun h => absurd rfl h⟩
    · by_cases hD : V = dst
      · subst hD; exact ⟨OnlyBalance.onlyFor paid.destinationBytes only, fun _ => by rw [paid.arrived]; exact Nat.le_add_right _ _⟩
      · rw [others V (.inl only.1.1) hD hV]; exact ⟨only, fun _ => Nat.le_refl _⟩
  refine ⟨fun r R hr => ?_, fun V hne ⟨r, R, hr, hv⟩ => ?_⟩
  · obtain ⟨a, addr, ob, oq⟩ := full.vault r R hr
    exact ⟨a, addr, (stepV ob).1, (stepV oq).1⟩
  · obtain ⟨_, _, ob, oq⟩ := full.vault r R hr
    rcases hv with rfl | rfl
    · exact (stepV ob).2 hne
    · exact (stepV oq).2 hne

/-! ### `mktClaimFor` under single-market updates -/

/-- When `m` is updated from `M0` to `M1` with the same `realm`, `mktClaimFor` on all OTHER markets
    is unchanged (as long as `m` was not a realm). -/
private theorem claim_put_mkt_ne {k V m : Pubkey} {M0 M1 : FutarchyMarket}
    (hm0 : f k = .market M0) (hNe : m ≠ k) :
    mktClaimFor (put f k (.market M1)) V m = mktClaimFor f V m := by
  unfold mktClaimFor; rw [put_other _ _ hNe]
  cases hm : f m with
  | market M =>
    dsimp only
    by_cases h : M.realm = k
    · rw [h, put_same, hm0]
    · rw [put_other _ _ h]
  | _ => rfl

/-- For a 2-target update (`market` + `position`), `mktClaimFor` on all other markets is unchanged. -/
private theorem claim_put2_ne {mkt pos V m : Pubkey} {M0 M1 : FutarchyMarket} {P0 P1 : TraderPosition}
    (hm0 : f mkt = .market M0) (hp0 : f pos = .position P0) (hNe : m ≠ mkt) :
    mktClaimFor (put (put f pos (.position P1)) mkt (.market M1)) V m = mktClaimFor f V m := by
  unfold mktClaimFor
  rw [put_other _ _ hNe]
  by_cases hP : m = pos
  · subst hP; rw [put_same, hp0]
  · rw [put_other _ _ hP]
    cases hm : f m with
    | market M =>
      dsimp only
      by_cases h1 : M.realm = mkt
      · rw [h1, put_same, hm0]
      · rw [put_other _ _ h1]
        by_cases h2 : M.realm = pos
        · rw [h2, put_same, hp0]
        · rw [put_other _ _ h2]
    | _ => rfl

/-! ### `Full.after` — all 18 instructions, zero `sorry` -/

theorem Full.after (full : Full pid c) (ch : Change pid signers c c') (uns : Unsigned pid signers c) :
    Full pid c' := by
  cases ch with
  | @initRealm r0 auth0 R0 free _ now addr bm qm bv qv distV coins =>
    have mints := MintsStay.of_coins coins
    have rBack {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) :
        (x = r0 ∧ S = R0) ∨ at_ pid c x = .realm S := by
      rw [now] at hs; rcases put_eq hs with ⟨rfl, h⟩ | ⟨_, h⟩
      · exact .inl ⟨rfl, (Rec.realm.inj h).symm⟩
      · exact .inr h
    have mEq {m : Pubkey} {M : FutarchyMarket} (hm : at_ pid c' m = .market M) : at_ pid c m = .market M := by
      rw [now] at hm; exact mkt_put_ne (by nofun) hm
    have pEq {p : Pubkey} {P : TraderPosition} (hp : at_ pid c' p = .position P) : at_ pid c p = .position P := by
      rw [now] at hp; exact pos_put_ne (by nofun) hp
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; obtain ⟨R, hR⟩ := full.marketRealm m M (mEq hm)
      exact ⟨R, by rw [now, put_other _ _ (fun h => by subst h; cases hR.symm.trans free)]; exact hR⟩
    · intro p P hp; obtain ⟨M, hM⟩ := full.posMarket p P (pEq hp)
      exact ⟨M, by rw [now, put_other _ _ (fun h => by subst h; cases hM.symm.trans free)]; exact hM⟩
    · intro r S hs; rcases rBack hs with ⟨rfl, rfl⟩ | hr
      · exact distV
      · exact full.vaultDistinct r S hr
    · intro r S hs; rcases rBack hs with ⟨rfl, rfl⟩ | hr
      · exact ⟨auth0, addr, (Kept.of_untouched (coins _ (.inl bv.1.1))).1 _ _ bv,
          (Kept.of_untouched (coins _ (.inl qv.1.1))).1 _ _ qv⟩
      · obtain ⟨a, ad, ob, oq, _, _⟩ := vaults_stay_coins full coins r S hr; exact ⟨a, ad, ob, oq⟩
    · intro r S hs; rcases rBack hs with ⟨rfl, rfl⟩ | hr
      · exact ⟨mints.noFreeze bm, mints.noFreeze qm⟩
      · exact ⟨mints.noFreeze (full.mint r S hr).1, mints.noFreeze (full.mint r S hr).2⟩
    · intro m M hm; exact full.seedPair m M (mEq hm)
    · refine covers_unchanged full (fun V m => ?_) (fun V ⟨r, R, hr, hv⟩ => ?_) (fun _ _ nd => claim_sum_zero_or_vault nd)
      · unfold mktClaimFor; rw [now]; by_cases h : m = r0
        · rw [h, put_same, free]; exact Nat.zero_le _
        · rw [put_other _ _ h]; cases hm : at_ pid c m with
          | market M =>
            dsimp only
            obtain ⟨R, hR⟩ := full.marketRealm m M hm
            rw [put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans free)]
            exact Nat.le_refl _
          | _ => exact Nat.le_refl _
      · obtain ⟨_, _, _, _, kb, kq⟩ := vaults_stay_coins full coins r R hr
        rcases hv with rfl | rfl <;> assumption
    · intro m M hm poss nd hp
      have eP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun p _ => by
        unfold posPassBase; rw [now]; by_cases h : p = r0
        · subst h; rw [put_same, free]
        · rw [put_other _ _ h]
      have eF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun p _ => by
        unfold posFailBase; rw [now]; by_cases h : p = r0
        · subst h; rw [put_same, free]
        · rw [put_other _ _ h]
      rw [eP, eF]; exact full.marketBase m M (mEq hm) poss nd fun p h => by
        obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
    · intro m M hm poss nd hp
      have eP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun p _ => by
        unfold posPassQuote; rw [now]; by_cases h : p = r0
        · subst h; rw [put_same, free]
        · rw [put_other _ _ h]
      have eF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun p _ => by
        unfold posFailQuote; rw [now]; by_cases h : p = r0
        · subst h; rw [put_same, free]
        · rw [put_other _ _ h]
      rw [eP, eF]; exact full.marketQuote m M (mEq hm) poss nd fun p h => by
        obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
  | @createProposal r0 k0 R0 _ hr0 free0 _ _ _ _ _ _ now coins =>
    have mints := MintsStay.of_coins coins
    have rBack {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) :
        ∃ R, at_ pid c x = .realm R ∧ S.baseMint = R.baseMint ∧ S.quoteMint = R.quoteMint ∧
          S.baseVault = R.baseVault ∧ S.quoteVault = R.quoteVault := by
      rw [now] at hs; rcases put_eq hs with ⟨rfl, h⟩ | ⟨_, hs'⟩
      · cases h; exact ⟨R0, hr0, rfl, rfl, rfl, rfl⟩
      · exact ⟨S, realm_put_ne (by nofun) hs', rfl, rfl, rfl, rfl⟩
    have mEq {m : Pubkey} {M : FutarchyMarket} (hm : at_ pid c' m = .market M) : at_ pid c m = .market M := by
      rw [now] at hm; exact mkt_put_ne (by nofun) (mkt_put_ne (by nofun) hm)
    have pEq {p : Pubkey} {P : TraderPosition} (hp : at_ pid c' p = .position P) : at_ pid c p = .position P := by
      rw [now] at hp; exact pos_put_ne (by nofun) (pos_put_ne (by nofun) hp)
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; obtain ⟨R, hR⟩ := full.marketRealm m M (mEq hm)
      by_cases h : M.realm = r0
      · exact ⟨_, by rw [h, now, put_same]⟩
      · exact ⟨R, by rw [now, put_other _ _ h, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans free0)]; exact hR⟩
    · intro p P hp; obtain ⟨M, hM⟩ := full.posMarket p P (pEq hp)
      exact ⟨M, by rw [now, put_other _ _ (fun e => by subst e; cases hM.symm.trans hr0),
        put_other _ _ (fun e => by subst e; cases hM.symm.trans free0)]; exact hM⟩
    · intro r S hs; obtain ⟨R, hr, _, _, bv, qv⟩ := rBack hs; rw [bv, qv]; exact full.vaultDistinct r R hr
    · intro r S hs; obtain ⟨R, hr, bm, qm, bv, qv⟩ := rBack hs
      obtain ⟨a, ad, ob, oq, _, _⟩ := vaults_stay_coins full coins r R hr; exact ⟨a, ad, bm ▸ bv ▸ ob, qm ▸ qv ▸ oq⟩
    · intro r S hs; obtain ⟨R, hr, bm, qm, _, _⟩ := rBack hs
      exact ⟨mints.noFreeze (bm ▸ (full.mint r R hr).1), mints.noFreeze (qm ▸ (full.mint r R hr).2)⟩
    · intro m M hm; exact full.seedPair m M (mEq hm)
    · refine covers_unchanged full (fun V m => ?_) (fun V ⟨r, R, hr, hv⟩ => ?_) (fun _ _ nd => claim_sum_zero_or_vault nd)
      · unfold mktClaimFor; rw [now]; by_cases h : m = r0
        · rw [h, put_same, hr0]; exact Nat.le_refl _
        · rw [put_other _ _ h]; by_cases h2 : m = k0
          · rw [h2, put_same, free0]; exact Nat.zero_le _
          · rw [put_other _ _ h2]; cases hm : at_ pid c m with
            | market M =>
              dsimp only
              by_cases h3 : M.realm = r0
              · rw [h3, put_same, hr0]; exact Nat.le_refl _
              · rw [put_other _ _ h3]; obtain ⟨R, hR⟩ := full.marketRealm m M hm
                rw [put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans free0)]
                exact Nat.le_refl _
            | _ => exact Nat.le_refl _
      · obtain ⟨_, _, _, _, kb, kq⟩ := vaults_stay_coins full coins r R hr
        rcases hv with rfl | rfl <;> assumption
    · intro m M hm poss nd hp
      have eP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun p _ => by
        unfold posPassBase; rw [now]; by_cases h : p = r0
        · subst h; rw [put_same, hr0]
        · rw [put_other _ _ h]; by_cases h2 : p = k0
          · subst h2; rw [put_same, free0]
          · rw [put_other _ _ h2]
      have eF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun p _ => by
        unfold posFailBase; rw [now]; by_cases h : p = r0
        · subst h; rw [put_same, hr0]
        · rw [put_other _ _ h]; by_cases h2 : p = k0
          · subst h2; rw [put_same, free0]
          · rw [put_other _ _ h2]
      rw [eP, eF]; exact full.marketBase m M (mEq hm) poss nd fun p h => by
        obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
    · intro m M hm poss nd hp
      have eP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun p _ => by
        unfold posPassQuote; rw [now]; by_cases h : p = r0
        · subst h; rw [put_same, hr0]
        · rw [put_other _ _ h]; by_cases h2 : p = k0
          · subst h2; rw [put_same, free0]
          · rw [put_other _ _ h2]
      have eF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun p _ => by
        unfold posFailQuote; rw [now]; by_cases h : p = r0
        · subst h; rw [put_same, hr0]
        · rw [put_other _ _ h]; by_cases h2 : p = k0
          · subst h2; rw [put_same, free0]
          · rw [put_other _ _ h2]
      rw [eP, eF]; exact full.marketQuote m M (mEq hm) poss nd fun p h => by
        obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
  | @openMarket r0 _ mkt0 R0 _ M0 hr0 _ free0 _ mktR _ _ zeros _ now coins =>
    have mints := MintsStay.of_coins coins
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) hs
    have pEq {p : Pubkey} {P : TraderPosition} (hp : at_ pid c' p = .position P) : at_ pid c p = .position P := by
      rw [now] at hp; exact pos_put_ne (by nofun) hp
    have mBack {m : Pubkey} {M : FutarchyMarket} (hm : at_ pid c' m = .market M) :
        (m = mkt0 ∧ M = M0) ∨ at_ pid c m = .market M := by
      rw [now] at hm; rcases put_eq hm with ⟨rfl, h⟩ | ⟨_, h⟩
      · exact .inl ⟨rfl, (Rec.market.inj h).symm⟩
      · exact .inr h
    have zeroPos {p : Pubkey} (hp : InMarket (at_ pid c') mkt0 p) : False := by
      obtain ⟨P, hpp, hpm⟩ := hp; obtain ⟨M, hM⟩ := full.posMarket p P (pEq hpp)
      rw [hpm] at hM; cases hM.symm.trans free0
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rcases mBack hm with ⟨rfl, rfl⟩ | hm0
      · exact ⟨R0, by rw [mktR, now, put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans free0)]; exact hr0⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M hm0
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans free0)]; exact hR⟩
    · intro p P hp; obtain ⟨M, hM⟩ := full.posMarket p P (pEq hp)
      exact ⟨M, by rw [now, put_other _ _ (fun e => by subst e; cases hM.symm.trans free0)]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; obtain ⟨a, ad, ob, oq, _, _⟩ := vaults_stay_coins full coins r S (rEq hs); exact ⟨a, ad, ob, oq⟩
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rcases mBack hm with ⟨rfl, rfl⟩ | hm0
      · exact ⟨by simp [zeros.1, zeros.2.2.1], by simp [zeros.2.1, zeros.2.2.2.1]⟩
      · exact full.seedPair m M hm0
    · refine covers_unchanged full (fun V m => ?_) (fun V ⟨r, R, hr, hv⟩ => ?_) (fun _ _ nd => claim_sum_zero_or_vault nd)
      · unfold mktClaimFor; rw [now]; by_cases h : m = mkt0
        · rw [h, put_same, free0]; dsimp only; cases at_ pid c M0.realm <;> simp only [zeros.2.2.2.2.1, zeros.2.2.2.2.2, UInt64.toNat_zero, ite_self, Nat.add_zero] <;> split <;> exact Nat.le_refl _
        · rw [put_other _ _ h]; cases hm : at_ pid c m with
          | market M =>
            dsimp only
            obtain ⟨R, hR⟩ := full.marketRealm m M hm
            rw [put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans free0)]
            exact Nat.le_refl _
          | _ => exact Nat.le_refl _
      · obtain ⟨_, _, _, _, kb, kq⟩ := vaults_stay_coins full coins r R hr
        rcases hv with rfl | rfl <;> assumption
    · intro m M hm poss nd hp; rcases mBack hm with ⟨rfl, rfl⟩ | hm0
      · cases poss with
        | nil => simp [ClaimOkSide, zeros.1, zeros.2.2.1, zeros.2.2.2.2.1]
        | cons p _ => exact False.elim (zeroPos (hp p List.mem_cons_self))
      · have eP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun p _ => by
          unfold posPassBase; rw [now]; by_cases h : p = mkt0
          · subst h; rw [put_same, free0]
          · rw [put_other _ _ h]
        have eF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun p _ => by
          unfold posFailBase; rw [now]; by_cases h : p = mkt0
          · subst h; rw [put_same, free0]
          · rw [put_other _ _ h]
        rw [eP, eF]; exact full.marketBase m M hm0 poss nd fun p h => by
          obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
    · intro m M hm poss nd hp; rcases mBack hm with ⟨rfl, rfl⟩ | hm0
      · cases poss with
        | nil => simp [ClaimOkSide, zeros.2.1, zeros.2.2.2.1, zeros.2.2.2.2.2]
        | cons p _ => exact False.elim (zeroPos (hp p List.mem_cons_self))
      · have eP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun p _ => by
          unfold posPassQuote; rw [now]; by_cases h : p = mkt0
          · subst h; rw [put_same, free0]
          · rw [put_other _ _ h]
        have eF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun p _ => by
          unfold posFailQuote; rw [now]; by_cases h : p = mkt0
          · subst h; rw [put_same, free0]
          · rw [put_other _ _ h]
        rw [eP, eF]; exact full.marketQuote m M hm0 poss nd fun p h => by
          obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
  | @seedBase r0 mkt0 _ _ _ R0 M0 amt _ _ hr0 hm0 inR0 open0 unseed posAmt signed fits now paid _ others =>
    have mints : MintsStay c c' := .of_transfer paid others
    have ⟨hVK, hVLe⟩ := vault_keep_in full uns signed paid others
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) hs
    have pEq {p : Pubkey} {P : TraderPosition} (hp : at_ pid c' p = .position P) : at_ pid c p = .position P := by
      rw [now] at hp; exact pos_put_ne (by nofun) hp
    have dist0 := full.vaultDistinct r0 R0 hr0
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact ⟨R0, by rw [inR0, now, put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0)]; exact hr0⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M hm'
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0)]; exact hR⟩
    · intro p P hp; obtain ⟨M, hM⟩ := full.posMarket p P (pEq hp)
      by_cases h : P.market = mkt0
      · exact ⟨_, by rw [h, now, put_same]⟩
      · exact ⟨M, by rw [now, put_other _ _ h]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; exact hVK r S (rEq hs)
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; have hne : amt ≠ 0 := fun z => by rw [z] at posAmt; exact absurd posAmt (by decide)
        exact ⟨by simp [hne], (full.seedPair mkt0 M0 hm0).2⟩
      · exact full.seedPair m M hm'
    · refine covers_inc_one full (mkt := mkt0) (V0 := R0.baseVault) (amt := amt.toNat)
        (fun V m ne => by rw [now]; exact claim_put_mkt_ne hm0 ne)
        (fun V => by
          unfold mktClaimFor; rw [now, put_same, hm0]; dsimp only; rw [inR0,
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0), hr0]
          dsimp only; rw [MathAuto.toNat_add_eq fits]
          by_cases h1 : R0.baseVault = V
          · have h2 : R0.quoteVault ≠ V := fun e => full.vaultDistinct r0 R0 hr0 (h1.trans e.symm)
            repeat rw [ite_eq_left h1]
            repeat rw [ite_eq_right h2]
            try rw [ite_eq_left h1.symm]
            try rw [ite_eq_right h2.symm]
            try omega
          · by_cases h2 : R0.quoteVault = V
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_left h2]
              try rw [ite_eq_left h2.symm]
              try rw [ite_eq_right (Ne.symm h1)]
              try omega
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_right h2]
              try rw [ite_eq_right (Ne.symm h1)]
              try rw [ite_eq_right (Ne.symm h2)]
              try omega)
        (by rw [paid.arrived]; exact Nat.le_refl _)
        (fun V _ hex => hVLe V hex)
    · intro m M hm poss nd hp; rw [now] at hm
      have eP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun p _ => by
        unfold posPassBase; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have eF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun p _ => by
        unfold posFailBase; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have hp0 : ∀ p ∈ poss, InMarket (at_ pid c) m p := fun p h => by obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
      rw [eP, eF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; have hfZ := (full.seedPair mkt0 M0 hm0).1.mp unseed
        have old := (full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0)).1 open0
        rw [unseed] at old; rw [hfZ] at old; have hT := MathAuto.toNat_add_eq fits; dsimp only at *
        refine ⟨fun _ => ⟨?_, ?_⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩ <;> ((try dsimp only); omega)
      · exact full.marketBase m M hm' poss nd hp0
    · intro m M hm poss nd hp; rw [now] at hm
      have eP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun p _ => by
        unfold posPassQuote; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have eF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun p _ => by
        unfold posFailQuote; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have hp0 : ∀ p ∈ poss, InMarket (at_ pid c) m p := fun p h => by obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
      rw [eP, eF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0)
      · exact full.marketQuote m M hm' poss nd hp0
  | @seedQuote r0 mkt0 _ _ _ R0 M0 amt _ _ hr0 hm0 inR0 open0 unseed posAmt signed fits now paid _ others =>
    have mints : MintsStay c c' := .of_transfer paid others
    have ⟨hVK, hVLe⟩ := vault_keep_in full uns signed paid others
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) hs
    have pEq {p : Pubkey} {P : TraderPosition} (hp : at_ pid c' p = .position P) : at_ pid c p = .position P := by
      rw [now] at hp; exact pos_put_ne (by nofun) hp
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact ⟨R0, by rw [inR0, now, put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0)]; exact hr0⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M hm'
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0)]; exact hR⟩
    · intro p P hp; obtain ⟨M, hM⟩ := full.posMarket p P (pEq hp)
      by_cases h : P.market = mkt0
      · exact ⟨_, by rw [h, now, put_same]⟩
      · exact ⟨M, by rw [now, put_other _ _ h]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; exact hVK r S (rEq hs)
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; have hne : amt ≠ 0 := fun z => by rw [z] at posAmt; exact absurd posAmt (by decide)
        exact ⟨(full.seedPair mkt0 M0 hm0).1, by simp [hne]⟩
      · exact full.seedPair m M hm'
    · refine covers_inc_one full (mkt := mkt0) (V0 := R0.quoteVault) (amt := amt.toNat)
        (fun V m ne => by rw [now]; exact claim_put_mkt_ne hm0 ne)
        (fun V => by
          unfold mktClaimFor; rw [now, put_same, hm0]; dsimp only; rw [inR0,
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0), hr0]
          dsimp only; rw [MathAuto.toNat_add_eq fits]
          by_cases h1 : R0.baseVault = V
          · have h2 : R0.quoteVault ≠ V := fun e => full.vaultDistinct r0 R0 hr0 (h1.trans e.symm)
            repeat rw [ite_eq_left h1]
            repeat rw [ite_eq_right h2]
            try rw [ite_eq_left h1.symm]
            try rw [ite_eq_right h2.symm]
            try omega
          · by_cases h2 : R0.quoteVault = V
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_left h2]
              try rw [ite_eq_left h2.symm]
              try rw [ite_eq_right (Ne.symm h1)]
              try omega
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_right h2]
              try rw [ite_eq_right (Ne.symm h1)]
              try rw [ite_eq_right (Ne.symm h2)]
              try omega)
        (by rw [paid.arrived]; exact Nat.le_refl _)
        (fun V _ hex => hVLe V hex)
    · intro m M hm poss nd hp; rw [now] at hm
      have eP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun p _ => by
        unfold posPassBase; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have eF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun p _ => by
        unfold posFailBase; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have hp0 : ∀ p ∈ poss, InMarket (at_ pid c) m p := fun p h => by obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
      rw [eP, eF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0)
      · exact full.marketBase m M hm' poss nd hp0
    · intro m M hm poss nd hp; rw [now] at hm
      have eP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun p _ => by
        unfold posPassQuote; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have eF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun p _ => by
        unfold posFailQuote; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have hp0 : ∀ p ∈ poss, InMarket (at_ pid c) m p := fun p h => by obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
      rw [eP, eF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; have hfZ := (full.seedPair mkt0 M0 hm0).2.mp unseed
        have old := (full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0)).1 open0
        rw [unseed] at old; rw [hfZ] at old; have hT := MathAuto.toNat_add_eq fits; dsimp only at *
        refine ⟨fun _ => ⟨?_, ?_⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩ <;> ((try dsimp only); omega)
      · exact full.marketQuote m M hm' poss nd hp0
  | @openPosition mkt0 pos0 _ M0 P0 hm0 free0 posM _ zeros _ now coins =>
    have mints := MintsStay.of_coins coins
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) hs
    have mEq {m : Pubkey} {M : FutarchyMarket} (hm : at_ pid c' m = .market M) : at_ pid c m = .market M := by
      rw [now] at hm; exact mkt_put_ne (by nofun) hm
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; obtain ⟨R, hR⟩ := full.marketRealm m M (mEq hm)
      exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans free0)]; exact hR⟩
    · intro p P hp; rw [now] at hp; rcases put_eq hp with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨M0, by rw [posM, now, put_other _ _ (fun e => by subst e; cases hm0.symm.trans free0)]; exact hm0⟩
      · obtain ⟨M, hM⟩ := full.posMarket p P hp'
        exact ⟨M, by rw [now, put_other _ _ (fun e => by subst e; cases hM.symm.trans free0)]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; obtain ⟨a, ad, ob, oq, _, _⟩ := vaults_stay_coins full coins r S (rEq hs); exact ⟨a, ad, ob, oq⟩
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; exact full.seedPair m M (mEq hm)
    · refine covers_unchanged full (fun V m => ?_) (fun V ⟨r, R, hr, hv⟩ => ?_) (fun _ _ nd => claim_sum_zero_or_vault nd)
      · unfold mktClaimFor; rw [now]; by_cases h : m = pos0
        · rw [h, put_same, free0]; exact Nat.zero_le _
        · rw [put_other _ _ h]; cases hm : at_ pid c m with
          | market M =>
            dsimp only
            obtain ⟨R, hR⟩ := full.marketRealm m M hm
            rw [put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans free0)]
            exact Nat.le_refl _
          | _ => exact Nat.le_refl _
      · obtain ⟨_, _, _, _, kb, kq⟩ := vaults_stay_coins full coins r R hr
        rcases hv with rfl | rfl <;> assumption
    · intro m M hm poss nd hp; have hm0' := mEq hm
      have drop (g : Pubkey → Rec → Nat) (hz : g pos0 (.position P0) = 0)
          (h0 : ∀ x, g x (at_ pid c' x) = if x = pos0 then 0 else g x (at_ pid c x)) :
          ∃ rest : List Pubkey, rest.Nodup ∧ (∀ p ∈ rest, InMarket (at_ pid c) m p) ∧
            (poss.map fun x => g x (at_ pid c' x)).sum = (rest.map fun x => g x (at_ pid c x)).sum := by
        by_cases hmem : pos0 ∈ poss
        · obtain ⟨rest, ndR, sub, sN⟩ := sum_split (fun x => g x (at_ pid c' x)) pos0 nd hmem
          refine ⟨rest, ndR, fun p hpr => by
            obtain ⟨P, hpp, hpm⟩ := hp p (sub p hpr).1; rw [now, put_other _ _ (sub p hpr).2] at hpp; exact ⟨P, hpp, hpm⟩, ?_⟩
          rw [sN, h0 pos0, ite_eq_left rfl, Nat.add_zero]
          exact sum_same rest fun x hx => by rw [h0 x, ite_eq_right (sub x hx).2]
        · refine ⟨poss, nd, fun p hpr => by
            obtain ⟨P, hpp, hpm⟩ := hp p hpr; rw [now, put_other _ _ (fun e => hmem (by rwa [← e]))] at hpp; exact ⟨P, hpp, hpm⟩,
            sum_same poss fun x hx => by rw [h0 x, ite_eq_right (fun e => hmem (by rwa [← e]))]⟩
      obtain ⟨rP, ndP, hpP, eP⟩ := drop (fun _ r => match r with | .position P => P.passBase.toNat | _ => 0)
        (by simp [zeros.1]) (fun x => by
          rw [now]; by_cases h : x = pos0
          · subst h; rw [put_same, ite_eq_left rfl]; simp [zeros.1]
          · rw [put_other _ _ h, ite_eq_right h])
      obtain ⟨rF, ndF, hpF, eF⟩ := drop (fun _ r => match r with | .position P => P.failBase.toNat | _ => 0)
        (by simp [zeros.2.2.1]) (fun x => by
          rw [now]; by_cases h : x = pos0
          · subst h; rw [put_same, ite_eq_left rfl]; simp [zeros.2.2.1]
          · rw [put_other _ _ h, ite_eq_right h])
      have oP := full.marketBase m M hm0' rP ndP hpP; have oF := full.marketBase m M hm0' rF ndF hpF
      change ClaimOkSide M.outcome M.passBase.toNat M.failBase.toNat M.totalBase.toNat
        (poss.map fun x => match at_ pid c' x with | .position P => P.passBase.toNat | _ => 0).sum
        (poss.map fun x => match at_ pid c' x with | .position P => P.failBase.toNat | _ => 0).sum
      rw [eP, eF]; exact ⟨fun h => ⟨(oP.1 h).1, (oF.1 h).2⟩, fun h => oP.2.1 h, fun h => oF.2.2 h⟩
    · intro m M hm poss nd hp; have hm0' := mEq hm
      have drop (g : Pubkey → Rec → Nat) (hz : g pos0 (.position P0) = 0)
          (h0 : ∀ x, g x (at_ pid c' x) = if x = pos0 then 0 else g x (at_ pid c x)) :
          ∃ rest : List Pubkey, rest.Nodup ∧ (∀ p ∈ rest, InMarket (at_ pid c) m p) ∧
            (poss.map fun x => g x (at_ pid c' x)).sum = (rest.map fun x => g x (at_ pid c x)).sum := by
        by_cases hmem : pos0 ∈ poss
        · obtain ⟨rest, ndR, sub, sN⟩ := sum_split (fun x => g x (at_ pid c' x)) pos0 nd hmem
          refine ⟨rest, ndR, fun p hpr => by
            obtain ⟨P, hpp, hpm⟩ := hp p (sub p hpr).1; rw [now, put_other _ _ (sub p hpr).2] at hpp; exact ⟨P, hpp, hpm⟩, ?_⟩
          rw [sN, h0 pos0, ite_eq_left rfl, Nat.add_zero]
          exact sum_same rest fun x hx => by rw [h0 x, ite_eq_right (sub x hx).2]
        · refine ⟨poss, nd, fun p hpr => by
            obtain ⟨P, hpp, hpm⟩ := hp p hpr; rw [now, put_other _ _ (fun e => hmem (by rwa [← e]))] at hpp; exact ⟨P, hpp, hpm⟩,
            sum_same poss fun x hx => by rw [h0 x, ite_eq_right (fun e => hmem (by rwa [← e]))]⟩
      obtain ⟨rP, ndP, hpP, eP⟩ := drop (fun _ r => match r with | .position P => P.passQuote.toNat | _ => 0)
        (by simp [zeros.2.1]) (fun x => by
          rw [now]; by_cases h : x = pos0
          · subst h; rw [put_same, ite_eq_left rfl]; simp [zeros.2.1]
          · rw [put_other _ _ h, ite_eq_right h])
      obtain ⟨rF, ndF, hpF, eF⟩ := drop (fun _ r => match r with | .position P => P.failQuote.toNat | _ => 0)
        (by simp [zeros.2.2.2]) (fun x => by
          rw [now]; by_cases h : x = pos0
          · subst h; rw [put_same, ite_eq_left rfl]; simp [zeros.2.2.2]
          · rw [put_other _ _ h, ite_eq_right h])
      have oP := full.marketQuote m M hm0' rP ndP hpP; have oF := full.marketQuote m M hm0' rF ndF hpF
      change ClaimOkSide M.outcome M.passQuote.toNat M.failQuote.toNat M.totalQuote.toNat
        (poss.map fun x => match at_ pid c' x with | .position P => P.passQuote.toNat | _ => 0).sum
        (poss.map fun x => match at_ pid c' x with | .position P => P.failQuote.toNat | _ => 0).sum
      rw [eP, eF]; exact ⟨fun h => ⟨(oP.1 h).1, (oF.1 h).2⟩, fun h => oP.2.1 h, fun h => oF.2.2 h⟩
  | @depositBase r0 mkt0 pos0 _ _ _ R0 M0 P0 amt hr0 hm0 hp0 inR0 inM0 sg open0 fP fF fT now paid _ others =>
    have mints : MintsStay c c' := .of_transfer paid others
    have ⟨hVK, hVLe⟩ := vault_keep_in full uns sg.1 paid others
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) (realm_put_ne (by nofun) hs)
    have neMP : mkt0 ≠ pos0 := fun e => by subst e; cases hm0.symm.trans hp0
    have iNew {m p : Pubkey} (h : InMarket (at_ pid c') m p) : InMarket (at_ pid c) m p := by
      obtain ⟨P, hp, hpm⟩ := h; rw [now] at hp
      rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨P0, hp0, hpm⟩
      · exact ⟨P, hp', hpm⟩
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact ⟨R0, by rw [inR0, now, put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hp0)]; exact hr0⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M (mkt_put_ne (by nofun) hm')
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0)]; exact hR⟩
    · intro p P hp; rw [now] at hp; rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨_, by rw [inM0, now, put_same]⟩
      · obtain ⟨M, hM⟩ := full.posMarket p P hp'
        by_cases h : P.market = mkt0
        · exact ⟨_, by rw [h, now, put_same]⟩
        · exact ⟨M, by rw [now, put_other _ _ h, put_other _ _ (fun e => by rw [e] at hM; cases hM.symm.trans hp0)]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; exact hVK r S (rEq hs)
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.seedPair mkt0 M0 hm0
      · exact full.seedPair m M (mkt_put_ne (by nofun) hm')
    · refine covers_inc_one full (mkt := mkt0) (V0 := R0.baseVault) (amt := amt.toNat)
        (fun V m ne => by rw [now]; exact claim_put2_ne hm0 hp0 ne)
        (fun V => by
          unfold mktClaimFor; rw [now, put_same, hm0]; dsimp only; rw [inR0,
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0),
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hp0), hr0, MathAuto.toNat_add_eq fT]
          dsimp only; by_cases h1 : R0.baseVault = V
          · have h2 : R0.quoteVault ≠ V := fun e => full.vaultDistinct r0 R0 hr0 (h1.trans e.symm)
            repeat rw [ite_eq_left h1]
            repeat rw [ite_eq_right h2]
            try rw [ite_eq_left h1.symm]
            try rw [ite_eq_right h2.symm]
            try omega
          · by_cases h2 : R0.quoteVault = V
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_left h2]
              try rw [ite_eq_left h2.symm]
              try rw [ite_eq_right (Ne.symm h1)]
              try omega
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_right h2]
              try rw [ite_eq_right (Ne.symm h1)]
              try rw [ite_eq_right (Ne.symm h2)]
              try omega)
        (by rw [paid.arrived]; exact Nat.le_refl _) (fun V _ hex => hVLe V hex)
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      rcases put_eq hm with ⟨hM, h⟩ | ⟨ne, hm'⟩
      · cases h
        by_cases hmem : pos0 ∈ poss
        · obtain ⟨rest, _, sub, sP, oP⟩ := sum_split2 (posPassBase (at_ pid c')) (posPassBase (at_ pid c)) pos0 nd hmem
          obtain ⟨restF, _, subF, sF, oF⟩ := sum_split2 (posFailBase (at_ pid c')) (posFailBase (at_ pid c)) pos0 nd hmem
          have eqRP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) rest fun x hx => by
            unfold posPassBase; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (sub mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (sub x hx).2]
          have eqRF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) restF fun x hx => by
            unfold posFailBase; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (subF mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (subF x hx).2]
          have mP : posPassBase (at_ pid c') pos0 = P0.passBase.toNat + amt.toNat := by unfold posPassBase; rw [now, put_other _ _ neMP.symm, put_same]; exact MathAuto.toNat_add_eq fP
          have mF : posFailBase (at_ pid c') pos0 = P0.failBase.toNat + amt.toNat := by unfold posFailBase; rw [now, put_other _ _ neMP.symm, put_same]; exact MathAuto.toNat_add_eq fF
          have mPo : posPassBase (at_ pid c) pos0 = P0.passBase.toNat := by unfold posPassBase; rw [hp0]
          have mFo : posFailBase (at_ pid c) pos0 = P0.failBase.toNat := by unfold posFailBase; rw [hp0]
          have old := (full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
          have hT := MathAuto.toNat_add_eq fT
          rw [mPo] at oP; rw [mFo] at oF; rw [hT, sP, sF, eqRP, eqRF, mP, mF]; dsimp only
          refine ⟨fun _ => ⟨?_, ?_⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩ <;> ((try dsimp only); omega)
        · have eqP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x hx => by
            unfold posPassBase; rw [now]; by_cases h : x = mkt0
            · rw [h, put_same, hm0]
            · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
          have eqF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x hx => by
            unfold posFailBase; rw [now]; by_cases h : x = mkt0
            · rw [h, put_same, hm0]
            · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
          have old := full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0'); have hT := MathAuto.toNat_add_eq fT
          rw [hT, eqP, eqF]; exact ⟨fun h => ⟨by dsimp only; have := (old.1 h).1; omega, by dsimp only; have := (old.1 h).2; omega⟩,
            (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩
      · have eqP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x _ => by
          unfold posPassBase; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · exfalso; obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact ne (hpm.symm.trans inM0)
            · rw [put_other _ _ h2]
        have eqF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x hx => by
          unfold posFailBase; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · exfalso; obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact ne (hpm.symm.trans inM0)
            · rw [put_other _ _ h2]
        rw [eqP, eqF]; exact full.marketBase m M (mkt_put_ne (by nofun) hm') poss nd hp0'
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      have eqP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x _ => by
        unfold posPassQuote; rw [now]; by_cases h : x = mkt0
        · rw [h, put_same, hm0]
        · rw [put_other _ _ h]; by_cases h2 : x = pos0
          · subst h2; rw [put_same, hp0]
          · rw [put_other _ _ h2]
      have eqF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x _ => by
        unfold posFailQuote; rw [now]; by_cases h : x = mkt0
        · rw [h, put_same, hm0]
        · rw [put_other _ _ h]; by_cases h2 : x = pos0
          · subst h2; rw [put_same, hp0]
          · rw [put_other _ _ h2]
      rw [eqP, eqF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')
      · exact full.marketQuote m M (mkt_put_ne (by nofun) hm') poss nd hp0'
  | @depositQuote r0 mkt0 pos0 _ _ _ R0 M0 P0 amt hr0 hm0 hp0 inR0 inM0 sg open0 fP fF fT now paid _ others =>
    have mints : MintsStay c c' := .of_transfer paid others
    have ⟨hVK, hVLe⟩ := vault_keep_in full uns sg.1 paid others
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) (realm_put_ne (by nofun) hs)
    have neMP : mkt0 ≠ pos0 := fun e => by subst e; cases hm0.symm.trans hp0
    have iNew {m p : Pubkey} (h : InMarket (at_ pid c') m p) : InMarket (at_ pid c) m p := by
      obtain ⟨P, hp, hpm⟩ := h; rw [now] at hp
      rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨P0, hp0, hpm⟩
      · exact ⟨P, hp', hpm⟩
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact ⟨R0, by rw [inR0, now, put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hp0)]; exact hr0⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M (mkt_put_ne (by nofun) hm')
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0)]; exact hR⟩
    · intro p P hp; rw [now] at hp; rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨_, by rw [inM0, now, put_same]⟩
      · obtain ⟨M, hM⟩ := full.posMarket p P hp'
        by_cases h : P.market = mkt0
        · exact ⟨_, by rw [h, now, put_same]⟩
        · exact ⟨M, by rw [now, put_other _ _ h, put_other _ _ (fun e => by rw [e] at hM; cases hM.symm.trans hp0)]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; exact hVK r S (rEq hs)
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.seedPair mkt0 M0 hm0
      · exact full.seedPair m M (mkt_put_ne (by nofun) hm')
    · refine covers_inc_one full (mkt := mkt0) (V0 := R0.quoteVault) (amt := amt.toNat)
        (fun V m ne => by rw [now]; exact claim_put2_ne hm0 hp0 ne)
        (fun V => by
          unfold mktClaimFor; rw [now, put_same, hm0]; dsimp only; rw [inR0,
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0),
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hp0), hr0, MathAuto.toNat_add_eq fT]
          dsimp only; by_cases h1 : R0.baseVault = V
          · have h2 : R0.quoteVault ≠ V := fun e => full.vaultDistinct r0 R0 hr0 (h1.trans e.symm)
            repeat rw [ite_eq_left h1]
            repeat rw [ite_eq_right h2]
            try rw [ite_eq_left h1.symm]
            try rw [ite_eq_right h2.symm]
            try omega
          · by_cases h2 : R0.quoteVault = V
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_left h2]
              try rw [ite_eq_left h2.symm]
              try rw [ite_eq_right (Ne.symm h1)]
              try omega
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_right h2]
              try rw [ite_eq_right (Ne.symm h1)]
              try rw [ite_eq_right (Ne.symm h2)]
              try omega)
        (by rw [paid.arrived]; exact Nat.le_refl _) (fun V _ hex => hVLe V hex)
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      have eqP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x _ => by
        unfold posPassBase; rw [now]; by_cases h : x = mkt0
        · rw [h, put_same, hm0]
        · rw [put_other _ _ h]; by_cases h2 : x = pos0
          · subst h2; rw [put_same, hp0]
          · rw [put_other _ _ h2]
      have eqF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x _ => by
        unfold posFailBase; rw [now]; by_cases h : x = mkt0
        · rw [h, put_same, hm0]
        · rw [put_other _ _ h]; by_cases h2 : x = pos0
          · subst h2; rw [put_same, hp0]
          · rw [put_other _ _ h2]
      rw [eqP, eqF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')
      · exact full.marketBase m M (mkt_put_ne (by nofun) hm') poss nd hp0'
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      rcases put_eq hm with ⟨hM, h⟩ | ⟨ne, hm'⟩
      · cases h
        by_cases hmem : pos0 ∈ poss
        · obtain ⟨rest, _, sub, sP, oP⟩ := sum_split2 (posPassQuote (at_ pid c')) (posPassQuote (at_ pid c)) pos0 nd hmem
          obtain ⟨restF, _, subF, sF, oF⟩ := sum_split2 (posFailQuote (at_ pid c')) (posFailQuote (at_ pid c)) pos0 nd hmem
          have eqRP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) rest fun x hx => by
            unfold posPassQuote; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (sub mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (sub x hx).2]
          have eqRF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) restF fun x hx => by
            unfold posFailQuote; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (subF mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (subF x hx).2]
          have mP : posPassQuote (at_ pid c') pos0 = P0.passQuote.toNat + amt.toNat := by unfold posPassQuote; rw [now, put_other _ _ neMP.symm, put_same]; exact MathAuto.toNat_add_eq fP
          have mF : posFailQuote (at_ pid c') pos0 = P0.failQuote.toNat + amt.toNat := by unfold posFailQuote; rw [now, put_other _ _ neMP.symm, put_same]; exact MathAuto.toNat_add_eq fF
          have mPo : posPassQuote (at_ pid c) pos0 = P0.passQuote.toNat := by unfold posPassQuote; rw [hp0]
          have mFo : posFailQuote (at_ pid c) pos0 = P0.failQuote.toNat := by unfold posFailQuote; rw [hp0]
          have old := (full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
          have hT := MathAuto.toNat_add_eq fT
          rw [mPo] at oP; rw [mFo] at oF; rw [hT, sP, sF, eqRP, eqRF, mP, mF]; dsimp only
          refine ⟨fun _ => ⟨?_, ?_⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩ <;> ((try dsimp only); omega)
        · have eqP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x hx => by
            unfold posPassQuote; rw [now]; by_cases h : x = mkt0
            · rw [h, put_same, hm0]
            · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
          have eqF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x hx => by
            unfold posFailQuote; rw [now]; by_cases h : x = mkt0
            · rw [h, put_same, hm0]
            · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
          have old := full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0'); have hT := MathAuto.toNat_add_eq fT
          rw [hT, eqP, eqF]; exact ⟨fun h => ⟨by dsimp only; have := (old.1 h).1; omega, by dsimp only; have := (old.1 h).2; omega⟩,
            (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩
      · have eqP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x hx => by
          unfold posPassQuote; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        have eqF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x hx => by
          unfold posFailQuote; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        rw [eqP, eqF]; exact full.marketQuote m M (mkt_put_ne (by nofun) hm') poss nd hp0'
  | @mergeBase r0 mkt0 pos0 _ _ _ R0 M0 P0 amt hr0 hm0 hp0 inR0 inM0 _ open0 leP leF leT now paid _ others =>
    have mints : MintsStay c c' := .of_transfer paid fun k tok neV neD => others k tok neD neV
    have ⟨hVK, hVLe⟩ := vault_keep_out full hr0 (.inl rfl) paid others
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) (realm_put_ne (by nofun) hs)
    have neMP : mkt0 ≠ pos0 := fun e => by subst e; cases hm0.symm.trans hp0
    have iNew {m p : Pubkey} (h : InMarket (at_ pid c') m p) : InMarket (at_ pid c) m p := by
      obtain ⟨P, hp, hpm⟩ := h; rw [now] at hp
      rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨P0, hp0, hpm⟩
      · exact ⟨P, hp', hpm⟩
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact ⟨R0, by rw [inR0, now, put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hp0)]; exact hr0⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M (mkt_put_ne (by nofun) hm')
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0)]; exact hR⟩
    · intro p P hp; rw [now] at hp; rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨_, by rw [inM0, now, put_same]⟩
      · obtain ⟨M, hM⟩ := full.posMarket p P hp'
        by_cases h : P.market = mkt0
        · exact ⟨_, by rw [h, now, put_same]⟩
        · exact ⟨M, by rw [now, put_other _ _ h, put_other _ _ (fun e => by rw [e] at hM; cases hM.symm.trans hp0)]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; exact hVK r S (rEq hs)
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.seedPair mkt0 M0 hm0
      · exact full.seedPair m M (mkt_put_ne (by nofun) hm')
    · refine covers_dec_one full (mkt := mkt0) (V0 := R0.baseVault) (amt := amt.toNat)
        (fun V m ne => by rw [now]; exact claim_put2_ne hm0 hp0 ne)
        (fun V => by
          unfold mktClaimFor; rw [now, put_same, hm0]; dsimp only; rw [inR0,
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0),
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hp0), hr0,
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leT)]
          dsimp only; by_cases h1 : R0.baseVault = V
          · have h2 : R0.quoteVault ≠ V := fun e => full.vaultDistinct r0 R0 hr0 (h1.trans e.symm)
            repeat rw [ite_eq_left h1]
            repeat rw [ite_eq_right h2]
            try rw [ite_eq_left h1.symm]
            try rw [ite_eq_right h2.symm]
            try omega
          · by_cases h2 : R0.quoteVault = V
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_left h2]
              try rw [ite_eq_left h2.symm]
              try rw [ite_eq_right (Ne.symm h1)]
              try omega
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_right h2]
              try rw [ite_eq_right (Ne.symm h1)]
              try rw [ite_eq_right (Ne.symm h2)]
              try omega)
        (by have := paid.left; omega) (fun V hne hex => hVLe V hne hex)
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      rcases put_eq hm with ⟨hM, h⟩ | ⟨ne, hm'⟩
      · cases h; have hT := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leT)
        by_cases hmem : pos0 ∈ poss
        · obtain ⟨rest, _, sub, sP, oP⟩ := sum_split2 (posPassBase (at_ pid c')) (posPassBase (at_ pid c)) pos0 nd hmem
          obtain ⟨restF, _, subF, sF, oF⟩ := sum_split2 (posFailBase (at_ pid c')) (posFailBase (at_ pid c)) pos0 nd hmem
          have eqRP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) rest fun x hx => by
            unfold posPassBase; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (sub mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (sub x hx).2]
          have eqRF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) restF fun x hx => by
            unfold posFailBase; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (subF mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (subF x hx).2]
          have mP : posPassBase (at_ pid c') pos0 = P0.passBase.toNat - amt.toNat := by unfold posPassBase; rw [now, put_other _ _ neMP.symm, put_same]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leP)
          have mF : posFailBase (at_ pid c') pos0 = P0.failBase.toNat - amt.toNat := by unfold posFailBase; rw [now, put_other _ _ neMP.symm, put_same]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leF)
          have mPo : posPassBase (at_ pid c) pos0 = P0.passBase.toNat := by unfold posPassBase; rw [hp0]
          have mFo : posFailBase (at_ pid c) pos0 = P0.failBase.toNat := by unfold posFailBase; rw [hp0]
          have old := (full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
          rw [mPo] at oP; rw [mFo] at oF; rw [hT, sP, sF, eqRP, eqRF, mP, mF]; dsimp only
          refine ⟨fun _ => ⟨?_, ?_⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩ <;> ((try dsimp only); omega)
        · have eqP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x hx => by
            unfold posPassBase; rw [now]; by_cases h : x = mkt0
            · rw [h, put_same, hm0]
            · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
          have eqF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x hx => by
            unfold posFailBase; rw [now]; by_cases h : x = mkt0
            · rw [h, put_same, hm0]
            · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
          have old := (full.marketBase mkt0 M0 hm0 (pos0 :: poss) (List.nodup_cons.mpr ⟨hmem, nd⟩) (by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ⟨P0, hp0, inM0⟩; exact (hM ▸ hp0') x hx)).1 open0
          simp only [List.map_cons, List.sum_cons, show posPassBase (at_ pid c) pos0 = P0.passBase.toNat by unfold posPassBase; rw [hp0],
            show posFailBase (at_ pid c) pos0 = P0.failBase.toNat by unfold posFailBase; rw [hp0]] at old
          rw [hT, eqP, eqF]; refine ⟨fun _ => ⟨?_, ?_⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩ <;> ((try dsimp only); omega)
      · have eqP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x hx => by
          unfold posPassBase; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        have eqF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x hx => by
          unfold posFailBase; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        rw [eqP, eqF]; exact full.marketBase m M (mkt_put_ne (by nofun) hm') poss nd hp0'
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      have eqP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x _ => by
        unfold posPassQuote; rw [now]; by_cases h : x = mkt0
        · rw [h, put_same, hm0]
        · rw [put_other _ _ h]; by_cases h2 : x = pos0
          · subst h2; rw [put_same, hp0]
          · rw [put_other _ _ h2]
      have eqF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x _ => by
        unfold posFailQuote; rw [now]; by_cases h : x = mkt0
        · rw [h, put_same, hm0]
        · rw [put_other _ _ h]; by_cases h2 : x = pos0
          · subst h2; rw [put_same, hp0]
          · rw [put_other _ _ h2]
      rw [eqP, eqF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')
      · exact full.marketQuote m M (mkt_put_ne (by nofun) hm') poss nd hp0'
  | @mergeQuote r0 mkt0 pos0 _ _ _ R0 M0 P0 amt hr0 hm0 hp0 inR0 inM0 _ open0 leP leF leT now paid _ others =>
    have mints : MintsStay c c' := .of_transfer paid fun k tok neV neD => others k tok neD neV
    have ⟨hVK, hVLe⟩ := vault_keep_out full hr0 (.inr rfl) paid others
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) (realm_put_ne (by nofun) hs)
    have neMP : mkt0 ≠ pos0 := fun e => by subst e; cases hm0.symm.trans hp0
    have iNew {m p : Pubkey} (h : InMarket (at_ pid c') m p) : InMarket (at_ pid c) m p := by
      obtain ⟨P, hp, hpm⟩ := h; rw [now] at hp
      rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨P0, hp0, hpm⟩
      · exact ⟨P, hp', hpm⟩
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact ⟨R0, by rw [inR0, now, put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hp0)]; exact hr0⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M (mkt_put_ne (by nofun) hm')
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0)]; exact hR⟩
    · intro p P hp; rw [now] at hp; rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨_, by rw [inM0, now, put_same]⟩
      · obtain ⟨M, hM⟩ := full.posMarket p P hp'
        by_cases h : P.market = mkt0
        · exact ⟨_, by rw [h, now, put_same]⟩
        · exact ⟨M, by rw [now, put_other _ _ h, put_other _ _ (fun e => by rw [e] at hM; cases hM.symm.trans hp0)]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; exact hVK r S (rEq hs)
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.seedPair mkt0 M0 hm0
      · exact full.seedPair m M (mkt_put_ne (by nofun) hm')
    · refine covers_dec_one full (mkt := mkt0) (V0 := R0.quoteVault) (amt := amt.toNat)
        (fun V m ne => by rw [now]; exact claim_put2_ne hm0 hp0 ne)
        (fun V => by
          unfold mktClaimFor; rw [now, put_same, hm0]; dsimp only; rw [inR0,
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0),
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hp0), hr0,
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leT)]
          dsimp only; by_cases h1 : R0.baseVault = V
          · have h2 : R0.quoteVault ≠ V := fun e => full.vaultDistinct r0 R0 hr0 (h1.trans e.symm)
            repeat rw [ite_eq_left h1]
            repeat rw [ite_eq_right h2]
            try rw [ite_eq_left h1.symm]
            try rw [ite_eq_right h2.symm]
            try omega
          · by_cases h2 : R0.quoteVault = V
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_left h2]
              try rw [ite_eq_left h2.symm]
              try rw [ite_eq_right (Ne.symm h1)]
              try omega
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_right h2]
              try rw [ite_eq_right (Ne.symm h1)]
              try rw [ite_eq_right (Ne.symm h2)]
              try omega)
        (by have := paid.left; omega) (fun V hne hex => hVLe V hne hex)
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      have eqP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x _ => by
        unfold posPassBase; rw [now]; by_cases h : x = mkt0
        · rw [h, put_same, hm0]
        · rw [put_other _ _ h]; by_cases h2 : x = pos0
          · subst h2; rw [put_same, hp0]
          · rw [put_other _ _ h2]
      have eqF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x _ => by
        unfold posFailBase; rw [now]; by_cases h : x = mkt0
        · rw [h, put_same, hm0]
        · rw [put_other _ _ h]; by_cases h2 : x = pos0
          · subst h2; rw [put_same, hp0]
          · rw [put_other _ _ h2]
      rw [eqP, eqF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')
      · exact full.marketBase m M (mkt_put_ne (by nofun) hm') poss nd hp0'
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      rcases put_eq hm with ⟨hM, h⟩ | ⟨ne, hm'⟩
      · cases h; have hT := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leT)
        by_cases hmem : pos0 ∈ poss
        · obtain ⟨rest, _, sub, sP, oP⟩ := sum_split2 (posPassQuote (at_ pid c')) (posPassQuote (at_ pid c)) pos0 nd hmem
          obtain ⟨restF, _, subF, sF, oF⟩ := sum_split2 (posFailQuote (at_ pid c')) (posFailQuote (at_ pid c)) pos0 nd hmem
          have eqRP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) rest fun x hx => by
            unfold posPassQuote; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (sub mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (sub x hx).2]
          have eqRF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) restF fun x hx => by
            unfold posFailQuote; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (subF mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (subF x hx).2]
          have mP : posPassQuote (at_ pid c') pos0 = P0.passQuote.toNat - amt.toNat := by unfold posPassQuote; rw [now, put_other _ _ neMP.symm, put_same]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leP)
          have mF : posFailQuote (at_ pid c') pos0 = P0.failQuote.toNat - amt.toNat := by unfold posFailQuote; rw [now, put_other _ _ neMP.symm, put_same]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leF)
          have mPo : posPassQuote (at_ pid c) pos0 = P0.passQuote.toNat := by unfold posPassQuote; rw [hp0]
          have mFo : posFailQuote (at_ pid c) pos0 = P0.failQuote.toNat := by unfold posFailQuote; rw [hp0]
          have old := (full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
          rw [mPo] at oP; rw [mFo] at oF; rw [hT, sP, sF, eqRP, eqRF, mP, mF]; dsimp only
          refine ⟨fun _ => ⟨?_, ?_⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩ <;> ((try dsimp only); omega)
        · have eqP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x hx => by
            unfold posPassQuote; rw [now]; by_cases h : x = mkt0
            · rw [h, put_same, hm0]
            · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
          have eqF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x hx => by
            unfold posFailQuote; rw [now]; by_cases h : x = mkt0
            · rw [h, put_same, hm0]
            · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
          have old := (full.marketQuote mkt0 M0 hm0 (pos0 :: poss) (List.nodup_cons.mpr ⟨hmem, nd⟩) (by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ⟨P0, hp0, inM0⟩; exact (hM ▸ hp0') x hx)).1 open0
          simp only [List.map_cons, List.sum_cons, show posPassQuote (at_ pid c) pos0 = P0.passQuote.toNat by unfold posPassQuote; rw [hp0],
            show posFailQuote (at_ pid c) pos0 = P0.failQuote.toNat by unfold posFailQuote; rw [hp0]] at old
          rw [hT, eqP, eqF]; refine ⟨fun _ => ⟨?_, ?_⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩ <;> ((try dsimp only); omega)
      · have eqP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x hx => by
          unfold posPassQuote; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        have eqF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x hx => by
          unfold posFailQuote; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        rw [eqP, eqF]; exact full.marketQuote m M (mkt_put_ne (by nofun) hm') poss nd hp0'
  | @tradePass mkt0 pos0 M0 P0 nrb nrq npb npq _ _ hm0 hp0 inM0 _ open0 oPB oPQ nPB nPQ cB cQ now coins =>
    have mints := MintsStay.of_coins coins
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) (realm_put_ne (by nofun) hs)
    have neMP : mkt0 ≠ pos0 := fun e => by subst e; cases hm0.symm.trans hp0
    have iNew {m p : Pubkey} (h : InMarket (at_ pid c') m p) : InMarket (at_ pid c) m p := by
      obtain ⟨P, hp, hpm⟩ := h; rw [now] at hp
      rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨P0, hp0, hpm⟩
      · exact ⟨P, hp', hpm⟩
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; obtain ⟨R, hR⟩ := full.marketRealm mkt0 M0 hm0
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0)]; exact hR⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M (mkt_put_ne (by nofun) hm')
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0)]; exact hR⟩
    · intro p P hp; rw [now] at hp; rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨_, by rw [inM0, now, put_same]⟩
      · obtain ⟨M, hM⟩ := full.posMarket p P hp'
        by_cases h : P.market = mkt0
        · exact ⟨_, by rw [h, now, put_same]⟩
        · exact ⟨M, by rw [now, put_other _ _ h, put_other _ _ (fun e => by rw [e] at hM; cases hM.symm.trans hp0)]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; obtain ⟨a, ad, ob, oq, _, _⟩ := vaults_stay_coins full coins r S (rEq hs); exact ⟨a, ad, ob, oq⟩
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; have sp := full.seedPair mkt0 M0 hm0
        have oBne : M0.passBase ≠ 0 := fun z => by rw [z] at oPB; exact absurd oPB (by decide)
        have oQne : M0.passQuote ≠ 0 := fun z => by rw [z] at oPQ; exact absurd oPQ (by decide)
        have nBne : nrb ≠ 0 := fun z => by rw [z] at nPB; exact absurd nPB (by decide)
        have nQne : nrq ≠ 0 := fun z => by rw [z] at nPQ; exact absurd nPQ (by decide)
        exact ⟨⟨fun h => absurd h nBne, fun h => absurd (sp.1.mpr h) oBne⟩, ⟨fun h => absurd h nQne, fun h => absurd (sp.2.mpr h) oQne⟩⟩
      · exact full.seedPair m M (mkt_put_ne (by nofun) hm')
    · refine covers_unchanged full (fun V m => ?_) (fun V ⟨r, R, hr, hv⟩ => ?_) (fun _ _ nd => claim_sum_zero_or_vault nd)
      · by_cases hm : m = mkt0
        · rw [hm]; unfold mktClaimFor; rw [now, put_same, hm0]; dsimp only
          obtain ⟨R, hR⟩ := full.marketRealm mkt0 M0 hm0
          rw [put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0),
            put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0), hR]; exact Nat.le_refl _
        · rw [now, claim_put2_ne hm0 hp0 hm]; exact Nat.le_refl _
      · obtain ⟨_, _, _, _, kb, kq⟩ := vaults_stay_coins full coins r R hr
        rcases hv with rfl | rfl <;> assumption
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      rcases put_eq hm with ⟨hM, h⟩ | ⟨ne, hm'⟩
      · cases h
        have eqF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x hx => by
          unfold posFailBase; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · subst h2; rw [put_same, hp0]
            · rw [put_other _ _ h2]
        by_cases hmem : pos0 ∈ poss
        · obtain ⟨rest, _, sub, sP, oP⟩ := sum_split2 (posPassBase (at_ pid c')) (posPassBase (at_ pid c)) pos0 nd hmem
          have eqRP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) rest fun x hx => by
            unfold posPassBase; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (sub mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (sub x hx).2]
          have mP : posPassBase (at_ pid c') pos0 = npb.toNat := by unfold posPassBase; rw [now, put_other _ _ neMP.symm, put_same]
          have mPo : posPassBase (at_ pid c) pos0 = P0.passBase.toNat := by unfold posPassBase; rw [hp0]
          have old := (full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
          rw [mPo] at oP; rw [sP, eqRP, mP, eqF]; exact ⟨fun _ => ⟨by dsimp only; omega, old.2⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩
        · have eqP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x hx => by
            unfold posPassBase; rw [now]; by_cases h : x = mkt0
            · rw [h, put_same, hm0]
            · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
          have old := (full.marketBase mkt0 M0 hm0 (pos0 :: poss) (List.nodup_cons.mpr ⟨hmem, nd⟩) (by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ⟨P0, hp0, inM0⟩; exact (hM ▸ hp0') x hx)).1 open0
          simp only [List.map_cons, List.sum_cons, show posPassBase (at_ pid c) pos0 = P0.passBase.toNat by unfold posPassBase; rw [hp0]] at old
          have old0 := (full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
          rw [eqP, eqF]; exact ⟨fun _ => ⟨by dsimp only; omega, old0.2⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩
      · have eqP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x hx => by
          unfold posPassBase; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        have eqF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x _ => by
          unfold posFailBase; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · subst h2; rw [put_same, hp0]
            · rw [put_other _ _ h2]
        rw [eqP, eqF]; exact full.marketBase m M (mkt_put_ne (by nofun) hm') poss nd hp0'
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      rcases put_eq hm with ⟨hM, h⟩ | ⟨ne, hm'⟩
      · cases h
        have eqF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x hx => by
          unfold posFailQuote; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · subst h2; rw [put_same, hp0]
            · rw [put_other _ _ h2]
        by_cases hmem : pos0 ∈ poss
        · obtain ⟨rest, _, sub, sP, oP⟩ := sum_split2 (posPassQuote (at_ pid c')) (posPassQuote (at_ pid c)) pos0 nd hmem
          have eqRP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) rest fun x hx => by
            unfold posPassQuote; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (sub mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (sub x hx).2]
          have mP : posPassQuote (at_ pid c') pos0 = npq.toNat := by unfold posPassQuote; rw [now, put_other _ _ neMP.symm, put_same]
          have mPo : posPassQuote (at_ pid c) pos0 = P0.passQuote.toNat := by unfold posPassQuote; rw [hp0]
          have old := (full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
          rw [mPo] at oP; rw [sP, eqRP, mP, eqF]; exact ⟨fun _ => ⟨by dsimp only; omega, old.2⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩
        · have eqP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x hx => by
            unfold posPassQuote; rw [now]; by_cases h : x = mkt0
            · rw [h, put_same, hm0]
            · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
          have old := (full.marketQuote mkt0 M0 hm0 (pos0 :: poss) (List.nodup_cons.mpr ⟨hmem, nd⟩) (by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ⟨P0, hp0, inM0⟩; exact (hM ▸ hp0') x hx)).1 open0
          simp only [List.map_cons, List.sum_cons, show posPassQuote (at_ pid c) pos0 = P0.passQuote.toNat by unfold posPassQuote; rw [hp0]] at old
          have old0 := (full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
          rw [eqP, eqF]; exact ⟨fun _ => ⟨by dsimp only; omega, old0.2⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩
      · have eqP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x hx => by
          unfold posPassQuote; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        have eqF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x _ => by
          unfold posFailQuote; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · subst h2; rw [put_same, hp0]
            · rw [put_other _ _ h2]
        rw [eqP, eqF]; exact full.marketQuote m M (mkt_put_ne (by nofun) hm') poss nd hp0'
  | @tradeFail mkt0 pos0 M0 P0 nrb nrq npb npq _ _ hm0 hp0 inM0 _ open0 oFB oFQ nFB nFQ cB cQ now coins =>
    have mints := MintsStay.of_coins coins
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) (realm_put_ne (by nofun) hs)
    have neMP : mkt0 ≠ pos0 := fun e => by subst e; cases hm0.symm.trans hp0
    have iNew {m p : Pubkey} (h : InMarket (at_ pid c') m p) : InMarket (at_ pid c) m p := by
      obtain ⟨P, hp, hpm⟩ := h; rw [now] at hp
      rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨P0, hp0, hpm⟩
      · exact ⟨P, hp', hpm⟩
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; obtain ⟨R, hR⟩ := full.marketRealm mkt0 M0 hm0
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0)]; exact hR⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M (mkt_put_ne (by nofun) hm')
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0)]; exact hR⟩
    · intro p P hp; rw [now] at hp; rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨_, by rw [inM0, now, put_same]⟩
      · obtain ⟨M, hM⟩ := full.posMarket p P hp'
        by_cases h : P.market = mkt0
        · exact ⟨_, by rw [h, now, put_same]⟩
        · exact ⟨M, by rw [now, put_other _ _ h, put_other _ _ (fun e => by rw [e] at hM; cases hM.symm.trans hp0)]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; obtain ⟨a, ad, ob, oq, _, _⟩ := vaults_stay_coins full coins r S (rEq hs); exact ⟨a, ad, ob, oq⟩
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; have sp := full.seedPair mkt0 M0 hm0
        have oBne : M0.failBase ≠ 0 := fun z => by rw [z] at oFB; exact absurd oFB (by decide)
        have oQne : M0.failQuote ≠ 0 := fun z => by rw [z] at oFQ; exact absurd oFQ (by decide)
        have nBne : nrb ≠ 0 := fun z => by rw [z] at nFB; exact absurd nFB (by decide)
        have nQne : nrq ≠ 0 := fun z => by rw [z] at nFQ; exact absurd nFQ (by decide)
        exact ⟨⟨fun h => absurd (sp.1.mp h) oBne, fun h => absurd h nBne⟩, ⟨fun h => absurd (sp.2.mp h) oQne, fun h => absurd h nQne⟩⟩
      · exact full.seedPair m M (mkt_put_ne (by nofun) hm')
    · refine covers_unchanged full (fun V m => ?_) (fun V ⟨r, R, hr, hv⟩ => ?_) (fun _ _ nd => claim_sum_zero_or_vault nd)
      · by_cases hm : m = mkt0
        · rw [hm]; unfold mktClaimFor; rw [now, put_same, hm0]; dsimp only
          obtain ⟨R, hR⟩ := full.marketRealm mkt0 M0 hm0
          rw [put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0),
            put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0), hR]; exact Nat.le_refl _
        · rw [now, claim_put2_ne hm0 hp0 hm]; exact Nat.le_refl _
      · obtain ⟨_, _, _, _, kb, kq⟩ := vaults_stay_coins full coins r R hr
        rcases hv with rfl | rfl <;> assumption
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      rcases put_eq hm with ⟨hM, h⟩ | ⟨ne, hm'⟩
      · cases h
        have eqP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x _ => by
          unfold posPassBase; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · subst h2; rw [put_same, hp0]
            · rw [put_other _ _ h2]
        by_cases hmem : pos0 ∈ poss
        · obtain ⟨restF, _, subF, sF, oF⟩ := sum_split2 (posFailBase (at_ pid c')) (posFailBase (at_ pid c)) pos0 nd hmem
          have eqRF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) restF fun x hx => by
            unfold posFailBase; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (subF mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (subF x hx).2]
          have mF : posFailBase (at_ pid c') pos0 = npb.toNat := by unfold posFailBase; rw [now, put_other _ _ neMP.symm, put_same]
          have mFo : posFailBase (at_ pid c) pos0 = P0.failBase.toNat := by unfold posFailBase; rw [hp0]
          have old := (full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
          rw [mFo] at oF; rw [sF, eqRF, mF, eqP]; exact ⟨fun _ => ⟨old.1, by dsimp only; omega⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩
        · have eqF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x hx => by
            unfold posFailBase; rw [now]; by_cases h : x = mkt0
            · rw [h, put_same, hm0]
            · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
          have old := (full.marketBase mkt0 M0 hm0 (pos0 :: poss) (List.nodup_cons.mpr ⟨hmem, nd⟩) (by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ⟨P0, hp0, inM0⟩; exact (hM ▸ hp0') x hx)).1 open0
          simp only [List.map_cons, List.sum_cons, show posFailBase (at_ pid c) pos0 = P0.failBase.toNat by unfold posFailBase; rw [hp0]] at old
          have old0 := (full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
          rw [eqP, eqF]; exact ⟨fun _ => ⟨old0.1, by dsimp only; omega⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩
      · have eqP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x _ => by
          unfold posPassBase; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · subst h2; rw [put_same, hp0]
            · rw [put_other _ _ h2]
        have eqF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x hx => by
          unfold posFailBase; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        rw [eqP, eqF]; exact full.marketBase m M (mkt_put_ne (by nofun) hm') poss nd hp0'
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      rcases put_eq hm with ⟨hM, h⟩ | ⟨ne, hm'⟩
      · cases h
        have eqP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x _ => by
          unfold posPassQuote; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · subst h2; rw [put_same, hp0]
            · rw [put_other _ _ h2]
        by_cases hmem : pos0 ∈ poss
        · obtain ⟨restF, _, subF, sF, oF⟩ := sum_split2 (posFailQuote (at_ pid c')) (posFailQuote (at_ pid c)) pos0 nd hmem
          have eqRF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) restF fun x hx => by
            unfold posFailQuote; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (subF mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (subF x hx).2]
          have mF : posFailQuote (at_ pid c') pos0 = npq.toNat := by unfold posFailQuote; rw [now, put_other _ _ neMP.symm, put_same]
          have mFo : posFailQuote (at_ pid c) pos0 = P0.failQuote.toNat := by unfold posFailQuote; rw [hp0]
          have old := (full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
          rw [mFo] at oF; rw [sF, eqRF, mF, eqP]; exact ⟨fun _ => ⟨old.1, by dsimp only; omega⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩
        · have eqF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x hx => by
            unfold posFailQuote; rw [now]; by_cases h : x = mkt0
            · rw [h, put_same, hm0]
            · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
          have old := (full.marketQuote mkt0 M0 hm0 (pos0 :: poss) (List.nodup_cons.mpr ⟨hmem, nd⟩) (by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ⟨P0, hp0, inM0⟩; exact (hM ▸ hp0') x hx)).1 open0
          simp only [List.map_cons, List.sum_cons, show posFailQuote (at_ pid c) pos0 = P0.failQuote.toNat by unfold posFailQuote; rw [hp0]] at old
          have old0 := (full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
          rw [eqP, eqF]; exact ⟨fun _ => ⟨old0.1, by dsimp only; omega⟩, (fun h => by rw [open0] at h; cases h), (fun h => by rw [open0] at h; cases h)⟩
      · have eqP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x _ => by
          unfold posPassQuote; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · subst h2; rw [put_same, hp0]
            · rw [put_other _ _ h2]
        have eqF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x hx => by
          unfold posFailQuote; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        rw [eqP, eqF]; exact full.marketQuote m M (mkt_put_ne (by nofun) hm') poss nd hp0'
  | @finalizeMarket prop0 mkt0 _ M0 wins _ _ _ _ hp0 hm0 _ open0 now coins =>
    have mints := MintsStay.of_coins coins
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) (realm_put_ne (by nofun) hs)
    have pEq {p : Pubkey} {P : TraderPosition} (hp : at_ pid c' p = .position P) : at_ pid c p = .position P := by
      rw [now] at hp; exact pos_put_ne (by nofun) (pos_put_ne (by nofun) hp)
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq (mkt_put_ne (by nofun) hm) with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; obtain ⟨R, hR⟩ := full.marketRealm mkt0 M0 hm0
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0),
          put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0)]; exact hR⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M hm'
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0),
          put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0)]; exact hR⟩
    · intro p P hp; obtain ⟨M, hM⟩ := full.posMarket p P (pEq hp)
      by_cases h : P.market = mkt0
      · exact ⟨_, by rw [h, now, put_other _ _ (fun e => by rw [e] at hm0; cases hm0.symm.trans hp0), put_same]⟩
      · exact ⟨M, by rw [now, put_other _ _ (fun e => by rw [e] at hM; cases hM.symm.trans hp0), put_other _ _ h]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; obtain ⟨a, ad, ob, oq, _, _⟩ := vaults_stay_coins full coins r S (rEq hs); exact ⟨a, ad, ob, oq⟩
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq (mkt_put_ne (by nofun) hm) with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.seedPair mkt0 M0 hm0
      · exact full.seedPair m M hm'
    · refine covers_unchanged full (fun V m => ?_) (fun V ⟨r, R, hr, hv⟩ => ?_) (fun _ _ nd => claim_sum_zero_or_vault nd)
      · unfold mktClaimFor; rw [now]; by_cases h1 : m = prop0
        · rw [h1, put_same, hp0]; exact Nat.le_refl _
        · rw [put_other _ _ h1]; by_cases h2 : m = mkt0
          · rw [h2, put_same, hm0]; dsimp only; obtain ⟨R, hR⟩ := full.marketRealm mkt0 M0 hm0
            rw [put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0),
              put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0), hR]; exact Nat.le_refl _
          · rw [put_other _ _ h2]; cases hm : at_ pid c m with
            | market M =>
              dsimp only
              obtain ⟨R, hR⟩ := full.marketRealm m M hm
              rw [put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0),
                put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0)]; exact Nat.le_refl _
            | _ => exact Nat.le_refl _
      · obtain ⟨_, _, _, _, kb, kq⟩ := vaults_stay_coins full coins r R hr
        rcases hv with rfl | rfl <;> assumption
    · intro m M hm poss nd hp; rw [now] at hm
      have eP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun p _ => by
        unfold posPassBase; rw [now]; by_cases h1 : p = prop0
        · subst h1; rw [put_same, hp0]
        · rw [put_other _ _ h1]; by_cases h2 : p = mkt0
          · rw [h2, put_same, hm0]
          · rw [put_other _ _ h2]
      have eF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun p _ => by
        unfold posFailBase; rw [now]; by_cases h1 : p = prop0
        · subst h1; rw [put_same, hp0]
        · rw [put_other _ _ h1]; by_cases h2 : p = mkt0
          · rw [h2, put_same, hm0]
          · rw [put_other _ _ h2]
      have hp0' : ∀ p ∈ poss, InMarket (at_ pid c) m p := fun p h => by obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
      rw [eP, eF]; rcases put_eq (mkt_put_ne (by nofun) hm) with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; have old := (full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
        cases wins <;> exact ⟨fun h => by simp [OUTCOME_OPEN, OUTCOME_PASS, OUTCOME_FAIL] at h, fun _ => old.1, fun _ => old.2⟩
      · exact full.marketBase m M hm' poss nd hp0'
    · intro m M hm poss nd hp; rw [now] at hm
      have eP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun p _ => by
        unfold posPassQuote; rw [now]; by_cases h1 : p = prop0
        · subst h1; rw [put_same, hp0]
        · rw [put_other _ _ h1]; by_cases h2 : p = mkt0
          · rw [h2, put_same, hm0]
          · rw [put_other _ _ h2]
      have eF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun p _ => by
        unfold posFailQuote; rw [now]; by_cases h1 : p = prop0
        · subst h1; rw [put_same, hp0]
        · rw [put_other _ _ h1]; by_cases h2 : p = mkt0
          · rw [h2, put_same, hm0]
          · rw [put_other _ _ h2]
      have hp0' : ∀ p ∈ poss, InMarket (at_ pid c) m p := fun p h => by obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
      rw [eP, eF]; rcases put_eq (mkt_put_ne (by nofun) hm) with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; have old := (full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')).1 open0
        cases wins <;> exact ⟨fun h => by simp [OUTCOME_OPEN, OUTCOME_PASS, OUTCOME_FAIL] at h, fun _ => old.1, fun _ => old.2⟩
      · exact full.marketQuote m M hm' poss nd hp0'
  | @executeVeto _ _ _ tp0 _ _ _ _ _ htp _ _ _ _ _ _ _ _ now coins =>
    have mints := MintsStay.of_coins coins
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) hs
    have mEq {m : Pubkey} {M : FutarchyMarket} (hm : at_ pid c' m = .market M) : at_ pid c m = .market M := by
      rw [now] at hm; exact mkt_put_ne (by nofun) hm
    have pEq {p : Pubkey} {P : TraderPosition} (hp : at_ pid c' p = .position P) : at_ pid c p = .position P := by
      rw [now] at hp; exact pos_put_ne (by nofun) hp
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; obtain ⟨R, hR⟩ := full.marketRealm m M (mEq hm)
      exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans htp)]; exact hR⟩
    · intro p P hp; obtain ⟨M, hM⟩ := full.posMarket p P (pEq hp)
      exact ⟨M, by rw [now, put_other _ _ (fun e => by subst e; cases hM.symm.trans htp)]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; obtain ⟨a, ad, ob, oq, _, _⟩ := vaults_stay_coins full coins r S (rEq hs); exact ⟨a, ad, ob, oq⟩
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; exact full.seedPair m M (mEq hm)
    · refine covers_unchanged full (fun V m => ?_) (fun V ⟨r, R, hr, hv⟩ => ?_) (fun _ _ nd => claim_sum_zero_or_vault nd)
      · unfold mktClaimFor; rw [now]; by_cases h : m = tp0
        · rw [h, put_same, htp]; exact Nat.le_refl _
        · rw [put_other _ _ h]; cases hm : at_ pid c m with
          | market M =>
            dsimp only
            obtain ⟨R, hR⟩ := full.marketRealm m M hm
            rw [put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans htp)]
            exact Nat.le_refl _
          | _ => exact Nat.le_refl _
      · obtain ⟨_, _, _, _, kb, kq⟩ := vaults_stay_coins full coins r R hr
        rcases hv with rfl | rfl <;> assumption
    · intro m M hm poss nd hp
      have eP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun p _ => by
        unfold posPassBase; rw [now]; by_cases h : p = tp0
        · subst h; rw [put_same, htp]
        · rw [put_other _ _ h]
      have eF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun p _ => by
        unfold posFailBase; rw [now]; by_cases h : p = tp0
        · subst h; rw [put_same, htp]
        · rw [put_other _ _ h]
      rw [eP, eF]; exact full.marketBase m M (mEq hm) poss nd fun p h => by obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
    · intro m M hm poss nd hp
      have eP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun p _ => by
        unfold posPassQuote; rw [now]; by_cases h : p = tp0
        · subst h; rw [put_same, htp]
        · rw [put_other _ _ h]
      have eF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun p _ => by
        unfold posFailQuote; rw [now]; by_cases h : p = tp0
        · subst h; rw [put_same, htp]
        · rw [put_other _ _ h]
      rw [eP, eF]; exact full.marketQuote m M (mEq hm) poss nd fun p h => by obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
  | @redeemBase r0 mkt0 pos0 _ _ _ R0 M0 P0 winAmt hr0 hm0 hp0 inR0 inM0 _ settled winDef leT now paid _ others =>
    have mints : MintsStay c c' := .of_transfer paid fun k tok neV neD => others k tok neD neV
    have ⟨hVK, hVLe⟩ := vault_keep_out full hr0 (.inl rfl) paid others
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) (realm_put_ne (by nofun) hs)
    have neMP : mkt0 ≠ pos0 := fun e => by subst e; cases hm0.symm.trans hp0
    have iNew {m p : Pubkey} (h : InMarket (at_ pid c') m p) : InMarket (at_ pid c) m p := by
      obtain ⟨P, hp, hpm⟩ := h; rw [now] at hp
      rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨P0, hp0, hpm⟩
      · exact ⟨P, hp', hpm⟩
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact ⟨R0, by rw [inR0, now, put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hp0)]; exact hr0⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M (mkt_put_ne (by nofun) hm')
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0)]; exact hR⟩
    · intro p P hp; rw [now] at hp; rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨_, by rw [inM0, now, put_same]⟩
      · obtain ⟨M, hM⟩ := full.posMarket p P hp'
        by_cases h : P.market = mkt0
        · exact ⟨_, by rw [h, now, put_same]⟩
        · exact ⟨M, by rw [now, put_other _ _ h, put_other _ _ (fun e => by rw [e] at hM; cases hM.symm.trans hp0)]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; exact hVK r S (rEq hs)
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.seedPair mkt0 M0 hm0
      · exact full.seedPair m M (mkt_put_ne (by nofun) hm')
    · refine covers_dec_one full (mkt := mkt0) (V0 := R0.baseVault) (amt := winAmt.toNat)
        (fun V m ne => by rw [now]; exact claim_put2_ne hm0 hp0 ne)
        (fun V => by
          unfold mktClaimFor; rw [now, put_same, hm0]; dsimp only; rw [inR0,
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0),
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hp0), hr0,
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leT)]
          dsimp only; by_cases h1 : R0.baseVault = V
          · have h2 : R0.quoteVault ≠ V := fun e => full.vaultDistinct r0 R0 hr0 (h1.trans e.symm)
            repeat rw [ite_eq_left h1]
            repeat rw [ite_eq_right h2]
            try rw [ite_eq_left h1.symm]
            try rw [ite_eq_right h2.symm]
            try omega
          · by_cases h2 : R0.quoteVault = V
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_left h2]
              try rw [ite_eq_left h2.symm]
              try rw [ite_eq_right (Ne.symm h1)]
              try omega
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_right h2]
              try rw [ite_eq_right (Ne.symm h1)]
              try rw [ite_eq_right (Ne.symm h2)]
              try omega)
        (by have := paid.left; omega) (fun V hne hex => hVLe V hne hex)
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      rcases put_eq hm with ⟨hM, h⟩ | ⟨ne, hm'⟩
      · cases h; have hT := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leT)
        have oM := full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')
        have oMC := fun hnd => full.marketBase mkt0 M0 hm0 (pos0 :: poss) hnd (by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨P0, hp0, inM0⟩
          · exact (hM ▸ hp0') x hx)
        rcases settled with hP | hF
        · have hw : winAmt.toNat = P0.passBase.toNat := by rw [winDef, ite_eq_left hP]
          refine ⟨(fun h => by rw [hP] at h; cases h), (fun _ => ?_), (fun h => by rw [hP] at h; cases h)⟩
          rw [hT]; by_cases hmem : pos0 ∈ poss
          · obtain ⟨rest, _, sub, sN, sO⟩ := sum_split2 (posPassBase (at_ pid c')) (posPassBase (at_ pid c)) pos0 nd hmem
            have eqR := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) rest fun x hx => by
              unfold posPassBase; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (sub mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (sub x hx).2]
            have mN : posPassBase (at_ pid c') pos0 = 0 := by unfold posPassBase; rw [now, put_other _ _ neMP.symm, put_same]; rfl
            have mO : posPassBase (at_ pid c) pos0 = P0.passBase.toNat := by unfold posPassBase; rw [hp0]
            have := oM.2.1 hP; rw [mO] at sO; dsimp only; omega
          · have eqA := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x hx => by
              unfold posPassBase; rw [now]
              by_cases h : x = mkt0
              · rw [h, put_same, hm0]
              · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
            have := (oMC (List.nodup_cons.mpr ⟨hmem, nd⟩)).2.1 hP
            simp only [List.map_cons, List.sum_cons, show posPassBase (at_ pid c) pos0 = P0.passBase.toNat by unfold posPassBase; rw [hp0]] at this
            dsimp only; omega
        · have hw : winAmt.toNat = P0.failBase.toNat := by rw [winDef, ite_eq_right (by rw [hF]; decide)]
          refine ⟨(fun h => by rw [hF] at h; cases h), (fun h => by rw [hF] at h; cases h), (fun _ => ?_)⟩
          rw [hT]; by_cases hmem : pos0 ∈ poss
          · obtain ⟨rest, _, sub, sN, sO⟩ := sum_split2 (posFailBase (at_ pid c')) (posFailBase (at_ pid c)) pos0 nd hmem
            have eqR := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) rest fun x hx => by
              unfold posFailBase; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (sub mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (sub x hx).2]
            have mN : posFailBase (at_ pid c') pos0 = 0 := by unfold posFailBase; rw [now, put_other _ _ neMP.symm, put_same]; rfl
            have mO : posFailBase (at_ pid c) pos0 = P0.failBase.toNat := by unfold posFailBase; rw [hp0]
            have := oM.2.2 hF; rw [mO] at sO; dsimp only; omega
          · have eqA := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x hx => by
              unfold posFailBase; rw [now]
              by_cases h : x = mkt0
              · rw [h, put_same, hm0]
              · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
            have := (oMC (List.nodup_cons.mpr ⟨hmem, nd⟩)).2.2 hF
            simp only [List.map_cons, List.sum_cons, show posFailBase (at_ pid c) pos0 = P0.failBase.toNat by unfold posFailBase; rw [hp0]] at this
            dsimp only; omega
      · have eqP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x hx => by
          unfold posPassBase; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        have eqF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x hx => by
          unfold posFailBase; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        rw [eqP, eqF]; exact full.marketBase m M (mkt_put_ne (by nofun) hm') poss nd hp0'
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      have eqP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x _ => by
        unfold posPassQuote; rw [now]; by_cases h : x = mkt0
        · rw [h, put_same, hm0]
        · rw [put_other _ _ h]; by_cases h2 : x = pos0
          · subst h2; rw [put_same, hp0]
          · rw [put_other _ _ h2]
      have eqF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x _ => by
        unfold posFailQuote; rw [now]; by_cases h : x = mkt0
        · rw [h, put_same, hm0]
        · rw [put_other _ _ h]; by_cases h2 : x = pos0
          · subst h2; rw [put_same, hp0]
          · rw [put_other _ _ h2]
      rw [eqP, eqF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')
      · exact full.marketQuote m M (mkt_put_ne (by nofun) hm') poss nd hp0'
  | @redeemQuote r0 mkt0 pos0 _ _ _ R0 M0 P0 winAmt hr0 hm0 hp0 inR0 inM0 _ settled winDef leT now paid _ others =>
    have mints : MintsStay c c' := .of_transfer paid fun k tok neV neD => others k tok neD neV
    have ⟨hVK, hVLe⟩ := vault_keep_out full hr0 (.inr rfl) paid others
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) (realm_put_ne (by nofun) hs)
    have neMP : mkt0 ≠ pos0 := fun e => by subst e; cases hm0.symm.trans hp0
    have iNew {m p : Pubkey} (h : InMarket (at_ pid c') m p) : InMarket (at_ pid c) m p := by
      obtain ⟨P, hp, hpm⟩ := h; rw [now] at hp
      rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨P0, hp0, hpm⟩
      · exact ⟨P, hp', hpm⟩
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact ⟨R0, by rw [inR0, now, put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hp0)]; exact hr0⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M (mkt_put_ne (by nofun) hm')
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0),
          put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hp0)]; exact hR⟩
    · intro p P hp; rw [now] at hp; rcases put_eq (pos_put_ne (by nofun) hp) with ⟨rfl, h⟩ | ⟨_, hp'⟩
      · cases h; exact ⟨_, by rw [inM0, now, put_same]⟩
      · obtain ⟨M, hM⟩ := full.posMarket p P hp'
        by_cases h : P.market = mkt0
        · exact ⟨_, by rw [h, now, put_same]⟩
        · exact ⟨M, by rw [now, put_other _ _ h, put_other _ _ (fun e => by rw [e] at hM; cases hM.symm.trans hp0)]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; exact hVK r S (rEq hs)
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.seedPair mkt0 M0 hm0
      · exact full.seedPair m M (mkt_put_ne (by nofun) hm')
    · refine covers_dec_one full (mkt := mkt0) (V0 := R0.quoteVault) (amt := winAmt.toNat)
        (fun V m ne => by rw [now]; exact claim_put2_ne hm0 hp0 ne)
        (fun V => by
          unfold mktClaimFor; rw [now, put_same, hm0]; dsimp only; rw [inR0,
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0),
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hp0), hr0,
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leT)]
          dsimp only; by_cases h1 : R0.baseVault = V
          · have h2 : R0.quoteVault ≠ V := fun e => full.vaultDistinct r0 R0 hr0 (h1.trans e.symm)
            repeat rw [ite_eq_left h1]
            repeat rw [ite_eq_right h2]
            try rw [ite_eq_left h1.symm]
            try rw [ite_eq_right h2.symm]
            try omega
          · by_cases h2 : R0.quoteVault = V
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_left h2]
              try rw [ite_eq_left h2.symm]
              try rw [ite_eq_right (Ne.symm h1)]
              try omega
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_right h2]
              try rw [ite_eq_right (Ne.symm h1)]
              try rw [ite_eq_right (Ne.symm h2)]
              try omega)
        (by have := paid.left; omega) (fun V hne hex => hVLe V hne hex)
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      have eqP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun x _ => by
        unfold posPassBase; rw [now]; by_cases h : x = mkt0
        · rw [h, put_same, hm0]
        · rw [put_other _ _ h]; by_cases h2 : x = pos0
          · subst h2; rw [put_same, hp0]
          · rw [put_other _ _ h2]
      have eqF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun x _ => by
        unfold posFailBase; rw [now]; by_cases h : x = mkt0
        · rw [h, put_same, hm0]
        · rw [put_other _ _ h]; by_cases h2 : x = pos0
          · subst h2; rw [put_same, hp0]
          · rw [put_other _ _ h2]
      rw [eqP, eqF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')
      · exact full.marketBase m M (mkt_put_ne (by nofun) hm') poss nd hp0'
    · intro m M hm poss nd hp; rw [now] at hm; have hp0' := fun p h => iNew (hp p h)
      rcases put_eq hm with ⟨hM, h⟩ | ⟨ne, hm'⟩
      · cases h; have hT := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leT)
        have oM := full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')
        have oMC := fun hnd => full.marketQuote mkt0 M0 hm0 (pos0 :: poss) hnd (by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ⟨P0, hp0, inM0⟩; exact (hM ▸ hp0') x hx)
        rcases settled with hP | hF
        · have hw : winAmt.toNat = P0.passQuote.toNat := by rw [winDef, ite_eq_left hP]
          refine ⟨(fun h => by rw [hP] at h; cases h), (fun _ => ?_), (fun h => by rw [hP] at h; cases h)⟩
          rw [hT]; by_cases hmem : pos0 ∈ poss
          · obtain ⟨rest, _, sub, sN, sO⟩ := sum_split2 (posPassQuote (at_ pid c')) (posPassQuote (at_ pid c)) pos0 nd hmem
            have eqR := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) rest fun x hx => by
              unfold posPassQuote; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (sub mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (sub x hx).2]
            have mN : posPassQuote (at_ pid c') pos0 = 0 := by unfold posPassQuote; rw [now, put_other _ _ neMP.symm, put_same]; rfl
            have mO : posPassQuote (at_ pid c) pos0 = P0.passQuote.toNat := by unfold posPassQuote; rw [hp0]
            have := oM.2.1 hP; rw [mO] at sO; dsimp only; omega
          · have eqA := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x hx => by
              unfold posPassQuote; rw [now]
              by_cases h : x = mkt0
              · rw [h, put_same, hm0]
              · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
            have := (oMC (List.nodup_cons.mpr ⟨hmem, nd⟩)).2.1 hP
            simp only [List.map_cons, List.sum_cons, show posPassQuote (at_ pid c) pos0 = P0.passQuote.toNat by unfold posPassQuote; rw [hp0]] at this
            dsimp only; omega
        · have hw : winAmt.toNat = P0.failQuote.toNat := by rw [winDef, ite_eq_right (by rw [hF]; decide)]
          refine ⟨(fun h => by rw [hF] at h; cases h), (fun h => by rw [hF] at h; cases h), (fun _ => ?_)⟩
          rw [hT]; by_cases hmem : pos0 ∈ poss
          · obtain ⟨rest, _, sub, sN, sO⟩ := sum_split2 (posFailQuote (at_ pid c')) (posFailQuote (at_ pid c)) pos0 nd hmem
            have eqR := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) rest fun x hx => by
              unfold posFailQuote; rw [now, put_other _ _ (fun e => by obtain ⟨P, hpp, _⟩ := hp mkt0 (sub mkt0 (by rwa [← e])).1; rw [now, put_same] at hpp; cases hpp), put_other _ _ (sub x hx).2]
            have mN : posFailQuote (at_ pid c') pos0 = 0 := by unfold posFailQuote; rw [now, put_other _ _ neMP.symm, put_same]; rfl
            have mO : posFailQuote (at_ pid c) pos0 = P0.failQuote.toNat := by unfold posFailQuote; rw [hp0]
            have := oM.2.2 hF; rw [mO] at sO; dsimp only; omega
          · have eqA := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x hx => by
              unfold posFailQuote; rw [now]
              by_cases h : x = mkt0
              · rw [h, put_same, hm0]
              · rw [put_other _ _ h, put_other _ _ (fun e => hmem (by rwa [← e]))]
            have := (oMC (List.nodup_cons.mpr ⟨hmem, nd⟩)).2.2 hF
            simp only [List.map_cons, List.sum_cons, show posFailQuote (at_ pid c) pos0 = P0.failQuote.toNat by unfold posFailQuote; rw [hp0]] at this
            dsimp only; omega
      · have eqP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun x hx => by
          unfold posPassQuote; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        have eqF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun x hx => by
          unfold posFailQuote; rw [now]; by_cases h : x = mkt0
          · rw [h, put_same, hm0]
          · rw [put_other _ _ h]; by_cases h2 : x = pos0
            · obtain ⟨P, hpp, hpm⟩ := hp pos0 (by rwa [← h2]); rw [now, put_other _ _ neMP.symm, put_same] at hpp; cases hpp; exact absurd (hpm.symm.trans inM0) ne
            · rw [put_other _ _ h2]
        rw [eqP, eqF]; exact full.marketQuote m M (mkt_put_ne (by nofun) hm') poss nd hp0'
  | @redeemLpBase r0 mkt0 _ _ _ R0 M0 winAmt hr0 hm0 inR0 settled winDef leT now paid _ others =>
    have mints : MintsStay c c' := .of_transfer paid fun k tok neV neD => others k tok neD neV
    have ⟨hVK, hVLe⟩ := vault_keep_out full hr0 (.inl rfl) paid others
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) hs
    have pEq {p : Pubkey} {P : TraderPosition} (hp : at_ pid c' p = .position P) : at_ pid c p = .position P := by
      rw [now] at hp; exact pos_put_ne (by nofun) hp
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact ⟨R0, by rw [inR0, now, put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0)]; exact hr0⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M hm'
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0)]; exact hR⟩
    · intro p P hp; obtain ⟨M, hM⟩ := full.posMarket p P (pEq hp)
      by_cases h : P.market = mkt0
      · exact ⟨_, by rw [h, now, put_same]⟩
      · exact ⟨M, by rw [now, put_other _ _ h]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; exact hVK r S (rEq hs)
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact ⟨by simp, (full.seedPair mkt0 M0 hm0).2⟩
      · exact full.seedPair m M hm'
    · refine covers_dec_one full (mkt := mkt0) (V0 := R0.baseVault) (amt := winAmt.toNat)
        (fun V m ne => by rw [now]; exact claim_put_mkt_ne hm0 ne)
        (fun V => by
          unfold mktClaimFor; rw [now, put_same, hm0]; dsimp only; rw [inR0,
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0), hr0,
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leT)]
          dsimp only; by_cases h1 : R0.baseVault = V
          · have h2 : R0.quoteVault ≠ V := fun e => full.vaultDistinct r0 R0 hr0 (h1.trans e.symm)
            repeat rw [ite_eq_left h1]
            repeat rw [ite_eq_right h2]
            try rw [ite_eq_left h1.symm]
            try rw [ite_eq_right h2.symm]
            try omega
          · by_cases h2 : R0.quoteVault = V
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_left h2]
              try rw [ite_eq_left h2.symm]
              try rw [ite_eq_right (Ne.symm h1)]
              try omega
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_right h2]
              try rw [ite_eq_right (Ne.symm h1)]
              try rw [ite_eq_right (Ne.symm h2)]
              try omega)
        (by have := paid.left; omega) (fun V hne hex => hVLe V hne hex)
    · intro m M hm poss nd hp; rw [now] at hm
      have eP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun p _ => by
        unfold posPassBase; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have eF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun p _ => by
        unfold posFailBase; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have hp0' : ∀ p ∈ poss, InMarket (at_ pid c) m p := fun p h => by obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
      rw [eP, eF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; have hT := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leT)
        have oM := full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')
        rcases settled with hP | hF
        · have hw : winAmt.toNat = M0.passBase.toNat := by rw [winDef, ite_eq_left hP]
          have := oM.2.1 hP; exact ⟨(fun h => by rw [hP] at h; cases h), (fun _ => by simp [hT]; omega), (fun h => by rw [hP] at h; cases h)⟩
        · have hw : winAmt.toNat = M0.failBase.toNat := by rw [winDef, ite_eq_right (by rw [hF]; decide)]
          have := oM.2.2 hF; exact ⟨(fun h => by rw [hF] at h; cases h), (fun h => by rw [hF] at h; cases h), (fun _ => by simp [hT]; omega)⟩
      · exact full.marketBase m M hm' poss nd hp0'
    · intro m M hm poss nd hp; rw [now] at hm
      have eP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun p _ => by
        unfold posPassQuote; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have eF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun p _ => by
        unfold posFailQuote; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have hp0' : ∀ p ∈ poss, InMarket (at_ pid c) m p := fun p h => by obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
      rw [eP, eF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')
      · exact full.marketQuote m M hm' poss nd hp0'
  | @redeemLpQuote r0 mkt0 _ _ _ R0 M0 winAmt hr0 hm0 inR0 settled winDef leT now paid _ others =>
    have mints : MintsStay c c' := .of_transfer paid fun k tok neV neD => others k tok neD neV
    have ⟨hVK, hVLe⟩ := vault_keep_out full hr0 (.inr rfl) paid others
    have rEq {x : Pubkey} {S : FutarchyRealm} (hs : at_ pid c' x = .realm S) : at_ pid c x = .realm S := by
      rw [now] at hs; exact realm_put_ne (by nofun) hs
    have pEq {p : Pubkey} {P : TraderPosition} (hp : at_ pid c' p = .position P) : at_ pid c p = .position P := by
      rw [now] at hp; exact pos_put_ne (by nofun) hp
    refine ⟨?_, ?_, ?_, ?_, mints.funded full.funded, ?_, ?_, ?_, ?_, ?_⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact ⟨R0, by rw [inR0, now, put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0)]; exact hr0⟩
      · obtain ⟨R, hR⟩ := full.marketRealm m M hm'
        exact ⟨R, by rw [now, put_other _ _ (fun e => by rw [e] at hR; cases hR.symm.trans hm0)]; exact hR⟩
    · intro p P hp; obtain ⟨M, hM⟩ := full.posMarket p P (pEq hp)
      by_cases h : P.market = mkt0
      · exact ⟨_, by rw [h, now, put_same]⟩
      · exact ⟨M, by rw [now, put_other _ _ h]; exact hM⟩
    · intro r S hs; exact full.vaultDistinct r S (rEq hs)
    · intro r S hs; exact hVK r S (rEq hs)
    · intro r S hs; exact ⟨mints.noFreeze (full.mint r S (rEq hs)).1, mints.noFreeze (full.mint r S (rEq hs)).2⟩
    · intro m M hm; rw [now] at hm; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact ⟨(full.seedPair mkt0 M0 hm0).1, by simp⟩
      · exact full.seedPair m M hm'
    · refine covers_dec_one full (mkt := mkt0) (V0 := R0.quoteVault) (amt := winAmt.toNat)
        (fun V m ne => by rw [now]; exact claim_put_mkt_ne hm0 ne)
        (fun V => by
          unfold mktClaimFor; rw [now, put_same, hm0]; dsimp only; rw [inR0,
            put_other _ _ (fun e => by rw [e] at hr0; cases hr0.symm.trans hm0), hr0,
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leT)]
          dsimp only; by_cases h1 : R0.baseVault = V
          · have h2 : R0.quoteVault ≠ V := fun e => full.vaultDistinct r0 R0 hr0 (h1.trans e.symm)
            repeat rw [ite_eq_left h1]
            repeat rw [ite_eq_right h2]
            try rw [ite_eq_left h1.symm]
            try rw [ite_eq_right h2.symm]
            try omega
          · by_cases h2 : R0.quoteVault = V
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_left h2]
              try rw [ite_eq_left h2.symm]
              try rw [ite_eq_right (Ne.symm h1)]
              try omega
            · repeat rw [ite_eq_right h1]
              repeat rw [ite_eq_right h2]
              try rw [ite_eq_right (Ne.symm h1)]
              try rw [ite_eq_right (Ne.symm h2)]
              try omega)
        (by have := paid.left; omega) (fun V hne hex => hVLe V hne hex)
    · intro m M hm poss nd hp; rw [now] at hm
      have eP := sum_same (h1 := posPassBase (at_ pid c')) (h2 := posPassBase (at_ pid c)) poss fun p _ => by
        unfold posPassBase; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have eF := sum_same (h1 := posFailBase (at_ pid c')) (h2 := posFailBase (at_ pid c)) poss fun p _ => by
        unfold posFailBase; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have hp0' : ∀ p ∈ poss, InMarket (at_ pid c) m p := fun p h => by obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
      rw [eP, eF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; exact full.marketBase mkt0 M0 hm0 poss nd (hM ▸ hp0')
      · exact full.marketBase m M hm' poss nd hp0'
    · intro m M hm poss nd hp; rw [now] at hm
      have eP := sum_same (h1 := posPassQuote (at_ pid c')) (h2 := posPassQuote (at_ pid c)) poss fun p _ => by
        unfold posPassQuote; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have eF := sum_same (h1 := posFailQuote (at_ pid c')) (h2 := posFailQuote (at_ pid c)) poss fun p _ => by
        unfold posFailQuote; rw [now]; by_cases h : p = mkt0
        · subst h; rw [put_same, hm0]
        · rw [put_other _ _ h]
      have hp0' : ∀ p ∈ poss, InMarket (at_ pid c) m p := fun p h => by obtain ⟨P, hpp, hpm⟩ := hp p h; exact ⟨P, pEq hpp, hpm⟩
      rw [eP, eF]; rcases put_eq hm with ⟨hM, h⟩ | ⟨_, hm'⟩
      · cases h; have hT := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr leT)
        have oM := full.marketQuote mkt0 M0 hm0 poss nd (hM ▸ hp0')
        rcases settled with hP | hF
        · have hw : winAmt.toNat = M0.passQuote.toNat := by rw [winDef, ite_eq_left hP]
          have := oM.2.1 hP; exact ⟨(fun h => by rw [hP] at h; cases h), (fun _ => by simp [hT]; omega), (fun h => by rw [hP] at h; cases h)⟩
        · have hw : winAmt.toNat = M0.failQuote.toNat := by rw [winDef, ite_eq_right (by rw [hF]; decide)]
          have := oM.2.2 hF; exact ⟨(fun h => by rw [hF] at h; cases h), (fun h => by rw [hF] at h; cases h), (fun _ => by simp [hT]; omega)⟩
      · exact full.marketQuote m M hm' poss nd hp0'

/-! ### External steps, reaping, time, and final theorem -/

theorem Full.kept (full : Full pid c) (same : at_ pid c' = at_ pid c) (funded : MintsFunded c')
    (mints : ∀ k, NobodyCanFreeze (c.acctOrEmpty k) → NobodyCanFreeze (c'.acctOrEmpty k))
    (vaults : ∀ r R auth, at_ pid c r = .realm R → AtCanonical (vaultSeeds r) pid auth →
      OnlyFor (c.acctOrEmpty R.baseVault) R.baseMint auth →
      OnlyFor (c.acctOrEmpty R.quoteVault) R.quoteMint auth →
      Kept (c.acctOrEmpty R.baseVault) (c'.acctOrEmpty R.baseVault) ∧
      Kept (c.acctOrEmpty R.quoteVault) (c'.acctOrEmpty R.quoteVault)) : Full pid c' := by
  refine ⟨by rw [same]; exact full.marketRealm, by rw [same]; exact full.posMarket,
    by rw [same]; exact full.vaultDistinct, ?_, funded,
    by rw [same]; exact fun r R hr => ⟨mints _ (full.mint r R hr).1, mints _ (full.mint r R hr).2⟩,
    by rw [same]; exact full.seedPair, ?_,
    by rw [same]; exact full.marketBase, by rw [same]; exact full.marketQuote⟩
  · rw [same]; intro r R hr
    obtain ⟨auth, addr, ob, oq⟩ := full.vault r R hr
    obtain ⟨kb, kq⟩ := vaults r R auth hr addr ob oq
    exact ⟨auth, addr, kb.1 _ _ ob, kq.1 _ _ oq⟩
  · rw [same]; intro V mkts nd
    have old := full.covers V mkts nd
    rcases claim_sum_zero_or_vault (f := at_ pid c) (V := V) nd with hz | ⟨r, R, hr, hv⟩
    · rw [hz]; exact Nat.zero_le _
    · obtain ⟨auth, addr, ob, oq⟩ := full.vault r R hr
      obtain ⟨kb, kq⟩ := vaults r R auth hr addr ob oq
      rcases hv with rfl | rfl
      · exact Nat.le_trans old kb.2
      · exact Nat.le_trans old kq.2

theorem unsigned {dep : Deployment} (alone : OnlyItSignsForTheVaults dep c) (live : Live dep.progId c)
    {ms : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (step : EntryStep dep c (.ours ms sg data calls) c') : Unsigned dep.progId sg c := by
  cases step with
  | ours _ signed =>
    intro realm R k is address listed
    obtain ⟨offCurve, -, never, -⟩ := (alone realm k (of_realm_at live is).1 address).1
    rcases signed k listed with ⟨-, on⟩ | ⟨signs, -⟩
    · exact on offCurve
    · exact never signs

theorem full_of_path {dep : Deployment} (prog : dep.entrypoint = dispatch) (notSys : dep.progId ≠ systemProgId)
    (notTok : dep.progId ≠ splTokenProgId) {entries : List TxEntry}
    (path : HistoryPath (fun a e b => OnlyItSignsForTheVaults dep a ∧ EntryStep dep a e b) c entries c')
    (live : Live dep.progId c) (full : Full dep.progId c) : Full dep.progId c' := by
  induction path with
  | nil => exact full
  | @entry a b _ e _ both _ ih =>
    obtain ⟨alone, step⟩ := both
    cases e with
    | ours ms sg data calls =>
      obtain ⟨ch, after⟩ := ours_step prog notTok notSys step live
      exact ih after (full.after ch (unsigned alone live step))
    | other p =>
      obtain ⟨same, after⟩ := other_step notSys step live
      have rules : AgaveExternalIxStep p dep.isOffCurve dep.isProgPda dep.userSigns a b := by
        cases step with | other _ rules _ => exact rules
      refine ih after (full.kept same (full.funded.other rules) (fun _ => other_mint rules)
        fun r R auth is addr ob oq => ?_)
      obtain ⟨ours, single⟩ := alone r auth (of_realm_at live is).1 addr
      exact ⟨other_vault step ours single (full.mint r R is).1 ob,
        other_vault step ours single (full.mint r R is).2 oq⟩
  | @reap a _ _ _ ih =>
    obtain ⟨same, after⟩ := reap_step live
    refine ih after (full.kept same (.reap a) (fun _ => reap_mint full.funded) fun _ _ _ _ _ ob oq =>
      ⟨.of_untouched (.same (reap_same ob.2.1)), .of_untouched (.same (reap_same oq.2.1))⟩)
  | @time a b _ _ _ accts _ ih =>
    have same (k : Pubkey) : b.acctOrEmpty k = a.acctOrEmpty k := by simp only [Chain.acctOrEmpty, accts]
    have all : at_ dep.progId b = at_ dep.progId a := funext fun k => congrArg (look dep.progId) (same k)
    refine ih (fun k there => by rw [all] at there; rw [same k]; exact live k there)
      (full.kept all (fun k => by rw [same k]; exact full.funded k) (fun k => by rw [same k]; exact id) fun _ _ _ _ _ _ _ =>
        ⟨.of_untouched (.same (same _)), .of_untouched (.same (same _))⟩)

/-! ### Promise 3: `TheVaultsHoldEveryClaim` & Combined `HistoryPromises` -/

theorem theVaultsHoldEveryClaim : TheVaultsHoldEveryClaim := by
  intro dep c mktKey on isMkt
  obtain ⟨prog, notSys, notTok, c₀, _, fresh, path⟩ := on
  have none_ (k : Pubkey) : at_ dep.progId c₀ k = .none := look_foreign (fresh.unowned k)
  have start : Full dep.progId c₀ := by
    constructor
    · intro m _ h; cases h.symm.trans (none_ m)
    · intro p _ h; cases h.symm.trans (none_ p)
    · intro r _ h; cases h.symm.trans (none_ r)
    · intro r _ h; cases h.symm.trans (none_ r)
    · exact fresh.mintsFunded
    · intro r _ h; cases h.symm.trans (none_ r)
    · intro m _ h; cases h.symm.trans (none_ m)
    rotate_left
    · intro m _ h; cases h.symm.trans (none_ m)
    · intro m _ h; cases h.symm.trans (none_ m)
    intro V mkts nd
    have hz : (mkts.map (mktClaimFor (at_ dep.progId c₀) V)).sum = 0 := by
      induction mkts with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih (List.nodup_cons.mp nd).2, Nat.add_zero]
        unfold mktClaimFor; rw [none_ x]
    rw [hz]; exact Nat.zero_le _
  have full : Full dep.progId c := full_of_path prog notSys notTok path
    (fun k there => absurd (none_ k) there) start
  have live : Live dep.progId c := by
    have forget : ∀ {a b : Chain} {es : List TxEntry},
        HistoryPath (fun x e y => OnlyItSignsForTheVaults dep x ∧ EntryStep dep x e y) a es b →
        ∃ fs, HistoryPath (EntryStep dep) a fs b := by
      intro a b es hp
      induction hp with
      | nil => exact ⟨_, .nil _⟩
      | entry both _ ih => obtain ⟨_, r⟩ := ih; exact ⟨_, .entry both.2 r⟩
      | reap _ ih => obtain ⟨_, r⟩ := ih; exact ⟨_, .reap r⟩
      | time s a _ ih => obtain ⟨_, r⟩ := ih; exact ⟨_, .time s a r⟩
    obtain ⟨_, p2⟩ := forget path
    exact (carry prog notSys notTok (fun _ _ => True) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) p2 (fun k there => absurd (none_ k) there) trivial).1
  have hm : at_ dep.progId c mktKey = .market (marketAt c mktKey) := look_market (Is.of_record isMkt)
  obtain ⟨r, hr⟩ := full.marketRealm mktKey _ hm
  have ⟨isR, rEq⟩ := of_realm_at live hr
  rw [← rEq] at hr
  have distV := full.vaultDistinct _ _ hr
  have covB : (marketAt c mktKey).totalBase.toNat ≤ (c.acctOrEmpty (realmAt c (marketAt c mktKey).realm).baseVault).splAmount.toNat := by
    have h := full.covers (realmAt c (marketAt c mktKey).realm).baseVault [mktKey] (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    unfold mktClaimFor at h; rw [hm] at h; dsimp only at h; rw [hr] at h
    change (if (realmAt c (marketAt c mktKey).realm).baseVault = _ then _ else 0) +
      (if (realmAt c (marketAt c mktKey).realm).quoteVault = _ then _ else 0) ≤ _ at h
    rw [ite_eq_left rfl, ite_eq_right distV.symm] at h; omega
  have covQ : (marketAt c mktKey).totalQuote.toNat ≤ (c.acctOrEmpty (realmAt c (marketAt c mktKey).realm).quoteVault).splAmount.toNat := by
    have h := full.covers (realmAt c (marketAt c mktKey).realm).quoteVault [mktKey] (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    unfold mktClaimFor at h; rw [hm] at h; dsimp only at h; rw [hr] at h
    change (if (realmAt c (marketAt c mktKey).realm).baseVault = _ then _ else 0) +
      (if (realmAt c (marketAt c mktKey).realm).quoteVault = _ then _ else 0) ≤ _ at h
    rw [ite_eq_right distV, ite_eq_left rfl] at h; omega
  refine ⟨isR, full.vault _ _ hr, (full.mint _ _ hr).1, (full.mint _ _ hr).2, covB, covQ, ?_⟩
  intro positions nd each
  have inM : ∀ p ∈ positions, InMarket (at_ dep.progId c) mktKey p := fun p hp =>
    ⟨posAt c p, look_position (Is.of_record (each p hp).1), (each p hp).2⟩
  have ePB : (positions.map fun k => (posAt c k).passBase.toNat).sum = (positions.map (posPassBase (at_ dep.progId c))).sum :=
    sum_same (h1 := fun k => (posAt c k).passBase.toNat) (h2 := posPassBase (at_ dep.progId c)) positions fun k hk => by
      have hp : at_ dep.progId c k = .position (posAt c k) := look_position (Is.of_record (each k hk).1)
      unfold posPassBase; rw [hp]
  have eFB : (positions.map fun k => (posAt c k).failBase.toNat).sum = (positions.map (posFailBase (at_ dep.progId c))).sum :=
    sum_same (h1 := fun k => (posAt c k).failBase.toNat) (h2 := posFailBase (at_ dep.progId c)) positions fun k hk => by
      have hp : at_ dep.progId c k = .position (posAt c k) := look_position (Is.of_record (each k hk).1)
      unfold posFailBase; rw [hp]
  have ePQ : (positions.map fun k => (posAt c k).passQuote.toNat).sum = (positions.map (posPassQuote (at_ dep.progId c))).sum :=
    sum_same (h1 := fun k => (posAt c k).passQuote.toNat) (h2 := posPassQuote (at_ dep.progId c)) positions fun k hk => by
      have hp : at_ dep.progId c k = .position (posAt c k) := look_position (Is.of_record (each k hk).1)
      unfold posPassQuote; rw [hp]
  have eFQ : (positions.map fun k => (posAt c k).failQuote.toNat).sum = (positions.map (posFailQuote (at_ dep.progId c))).sum :=
    sum_same (h1 := fun k => (posAt c k).failQuote.toNat) (h2 := posFailQuote (at_ dep.progId c)) positions fun k hk => by
      have hp : at_ dep.progId c k = .position (posAt c k) := look_position (Is.of_record (each k hk).1)
      unfold posFailQuote; rw [hp]
  have mB := full.marketBase mktKey _ hm positions nd inM
  have mQ := full.marketQuote mktKey _ hm positions nd inM
  rw [ePB, eFB, ePQ, eFQ]
  exact ⟨fun h => ⟨(mB.1 h).1, (mB.1 h).2, (mQ.1 h).1, (mQ.1 h).2⟩,
    fun h => ⟨mB.2.1 h, mQ.2.1 h⟩,
    fun h => ⟨mB.2.2 h, mQ.2.2 h⟩⟩

/-- All seven history-level audit promises hold simultaneously for `futarchy_gov.so`. -/
theorem historyPromises : HistoryPromises :=
  ⟨described, onlyTheOwnerChangesAPosition, theVaultsHoldEveryClaim,
    oneProposalPerNumber, whatPassedStays, aVetoHitsItsTarget, kindsAreKnown⟩

end Futarchy.Proofs.History
