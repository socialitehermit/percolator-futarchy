import Futarchy
import LeanSVM.Verify.Hygiene

/-!
# Futarchy.AxiomAudit

Verifies that every main theorem in `Futarchy.Proofs.*` depends ONLY on standard Lean 4 axioms
(`[propext, Classical.choice, Quot.sound]`). Zero `sorry`, zero custom axioms.
-/
#print axioms Futarchy.govProposal_size_eq
#print axioms Futarchy.Proofs.sellBase_k_mono
#print axioms Futarchy.Proofs.sellQuote_k_mono
#print axioms Futarchy.Proofs.sellBase_reserves_pos
#print axioms Futarchy.Proofs.sellQuote_reserves_pos
#print axioms Futarchy.Proofs.sellBase_conservation
#print axioms Futarchy.Proofs.sellQuote_conservation
#print axioms Futarchy.Proofs.tradePass_preserves_fail
#print axioms Futarchy.Proofs.tradeFail_preserves_pass
#print axioms Futarchy.Proofs.computeTrade_sound
#print axioms Futarchy.Proofs.empty_market_solvent
#print axioms Futarchy.Proofs.open_position_solvent
#print axioms Futarchy.Proofs.seed_solvent
#print axioms Futarchy.Proofs.deposit_solvent
#print axioms Futarchy.Proofs.merge_solvent
#print axioms Futarchy.Proofs.tradePass_solvent
#print axioms Futarchy.Proofs.tradeFail_solvent
#print axioms Futarchy.Proofs.finalize_winning_solvent
#print axioms Futarchy.Proofs.redeem_winning_solvent
#print axioms Futarchy.Proofs.redeemLp_winning_solvent
#print axioms Futarchy.Proofs.full_redemption_zero_locked
#print axioms Futarchy.Proofs.passWinsNat_iff_div
#print axioms Futarchy.Proofs.passWinsU64_iff_nat
#print axioms Futarchy.Proofs.finalize_decision_sound
#print axioms Futarchy.Proofs.finalize_unseeded_fails
#print axioms Futarchy.Proofs.clampedSpotPrice_le_max
#print axioms Futarchy.Proofs.twap_window_no_overflow
#print axioms Futarchy.Proofs.propose_id_strictly_monotonic
#print axioms Futarchy.Proofs.one_proposal_per_number
#print axioms Futarchy.Proofs.setByte4_preserves_header
#print axioms Futarchy.Proofs.setByte4_reads_back

-- Buffer bounds & serialized-chain HistoryPath proofs
#print axioms Futarchy.Proofs.ChecksInside.futarchyChecksInside
#print axioms Futarchy.Proofs.History.described
#print axioms Futarchy.Proofs.History.onlyTheOwnerChangesAPosition
#print axioms Futarchy.Proofs.History.theVaultsHoldEveryClaim
#print axioms Futarchy.Proofs.History.oneProposalPerNumber
#print axioms Futarchy.Proofs.History.whatPassedStays
#print axioms Futarchy.Proofs.History.aVetoHitsItsTarget
#print axioms Futarchy.Proofs.History.kindsAreKnown
#print axioms Futarchy.Proofs.History.historyPromises

-- Exit liveness proofs
#print axioms Futarchy.Proofs.Exit.finalize_liveness_checked
#print axioms Futarchy.Proofs.Exit.finalize_bounded_window_liveness
#print axioms Futarchy.Proofs.Exit.traderBaseExitLiveness
#print axioms Futarchy.Proofs.Exit.traderQuoteExitLiveness
#print axioms Futarchy.Proofs.Exit.lpBaseExitLiveness
#print axioms Futarchy.Proofs.Exit.lpQuoteExitLiveness
#print axioms Futarchy.Proofs.Exit.exitPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Futarchy.Audit."
#eval LeanSVM.Verify.Hygiene.auditNamespace "Futarchy.Proofs."
