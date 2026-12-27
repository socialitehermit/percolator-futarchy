import LeanSVM.Verify.DslAuto
import Futarchy.Audit.ChecksInside

/-!
# Futarchy.Proofs.ChecksInside

Machine-checked proof that every one of the 18 instruction handlers in
`Futarchy.GovernanceModule.dispatch` has bounded reads (`ChecksInside`).
-/
set_option autoImplicit false

namespace Futarchy.Proofs.ChecksInside
open LeanSVM LeanSVM.Verify Futarchy Futarchy.GovernanceModule Futarchy.Audit

theorem dispatch_eq : dispatch = CheckedDispatch.dispatchRows rows FErr.badOp :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem initRealm_bounded (signer : DslPdaExt.PdaSigner (Fin InitRealm.count)) (now : UInt64) :
    (InitRealm.handler signer now).toUpdateN.Bounded := by
  dsl_bounded InitRealm.handler signer now

theorem propose_bounded (now : UInt64) : (proposeHandler now).toUpdateN.Bounded := by
  dsl_bounded proposeHandler now

theorem openMarket_bounded (now : UInt64) : (openMarketHandler now).toUpdateN.Bounded := by
  dsl_bounded openMarketHandler now

theorem seedBase_bounded (now : UInt64) : (seedBaseHandler now).toUpdateN.Bounded := by
  dsl_bounded seedBaseHandler now

theorem seedQuote_bounded (now : UInt64) : (seedQuoteHandler now).toUpdateN.Bounded := by
  dsl_bounded seedQuoteHandler now

theorem openPos_bounded (now : UInt64) : (openPosHandler now).toUpdateN.Bounded := by
  dsl_bounded openPosHandler now

theorem depositBase_bounded (now : UInt64) : (depositBaseHandler now).toUpdateN.Bounded := by
  dsl_bounded depositBaseHandler now

theorem depositQuote_bounded (now : UInt64) : (depositQuoteHandler now).toUpdateN.Bounded := by
  dsl_bounded depositQuoteHandler now

theorem mergeBase_bounded (now : UInt64) : (mergeBaseHandler now).toUpdateN.Bounded := by
  dsl_bounded mergeBaseHandler now

theorem mergeQuote_bounded (now : UInt64) : (mergeQuoteHandler now).toUpdateN.Bounded := by
  dsl_bounded mergeQuoteHandler now

theorem tradePass_bounded (now : UInt64) : (tradePassHandler now).toUpdateN.Bounded := by
  dsl_bounded tradePassHandler now

theorem tradeFail_bounded (now : UInt64) : (tradeFailHandler now).toUpdateN.Bounded := by
  dsl_bounded tradeFailHandler now

theorem finalize_bounded (now : UInt64) : (finalizeHandler now).toUpdateN.Bounded := by
  dsl_bounded finalizeHandler now

theorem executeVeto_bounded (now : UInt64) : (executeVetoHandler now).toUpdateN.Bounded := by
  dsl_bounded executeVetoHandler now

theorem redeemBase_bounded (now : UInt64) : (redeemBaseHandler now).toUpdateN.Bounded := by
  dsl_bounded redeemBaseHandler now

theorem redeemQuote_bounded (now : UInt64) : (redeemQuoteHandler now).toUpdateN.Bounded := by
  dsl_bounded redeemQuoteHandler now

theorem redeemLpBase_bounded (now : UInt64) : (redeemLpBaseHandler now).toUpdateN.Bounded := by
  dsl_bounded redeemLpBaseHandler now

theorem redeemLpQuote_bounded (now : UInt64) : (redeemLpQuoteHandler now).toUpdateN.Bounded := by
  dsl_bounded redeemLpQuoteHandler now

theorem initRealmRow : ChecksInside handleInitRealm := by
  have same : handleInitRealm = CheckedDispatch.exactly InitRealm.count
      (Handler.entryPda InitRealm.vaultAuthority InitRealm.handler FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.signed _ _ _ rfl initRealm_bounded)

theorem createProposalRow : ChecksInside handleCreateProposal := by
  have same : handleCreateProposal = CheckedDispatch.exactly Propose.count
      (Handler.entry proposeHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ propose_bounded)

theorem openMarketRow : ChecksInside handleOpenMarket := by
  have same : handleOpenMarket = CheckedDispatch.exactly OpenMarket.count
      (Handler.createEntry marketCreate openMarketHandler FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.create _ _ _ openMarket_bounded)

theorem seedBaseRow : ChecksInside handleSeedBase := by
  have same : handleSeedBase = CheckedDispatch.exactly SeedBase.count
      (Handler.entry seedBaseHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ seedBase_bounded)

theorem seedQuoteRow : ChecksInside handleSeedQuote := by
  have same : handleSeedQuote = CheckedDispatch.exactly SeedQuote.count
      (Handler.entry seedQuoteHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ seedQuote_bounded)

theorem openPosRow : ChecksInside handleOpenPosition := by
  have same : handleOpenPosition = CheckedDispatch.exactly OpenPos.count
      (Handler.createEntry positionCreate openPosHandler FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.create _ _ _ openPos_bounded)

theorem depositBaseRow : ChecksInside handleDepositBase := by
  have same : handleDepositBase = CheckedDispatch.exactly DepositBase.count
      (Handler.entry depositBaseHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ depositBase_bounded)

theorem depositQuoteRow : ChecksInside handleDepositQuote := by
  have same : handleDepositQuote = CheckedDispatch.exactly DepositQuote.count
      (Handler.entry depositQuoteHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ depositQuote_bounded)

theorem mergeBaseRow : ChecksInside handleMergeBase := by
  have same : handleMergeBase = CheckedDispatch.exactly MergeBase.count
      (Handler.entry mergeBaseHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ mergeBase_bounded)

theorem mergeQuoteRow : ChecksInside handleMergeQuote := by
  have same : handleMergeQuote = CheckedDispatch.exactly MergeQuote.count
      (Handler.entry mergeQuoteHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ mergeQuote_bounded)

theorem tradePassRow : ChecksInside handleTradePass := by
  have same : handleTradePass = CheckedDispatch.exactly TradeAcc.count
      (Handler.entry tradePassHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ tradePass_bounded)

theorem tradeFailRow : ChecksInside handleTradeFail := by
  have same : handleTradeFail = CheckedDispatch.exactly TradeAcc.count
      (Handler.entry tradeFailHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ tradeFail_bounded)

theorem finalizeRow : ChecksInside handleFinalizeMarket := by
  have same : handleFinalizeMarket = CheckedDispatch.exactly FinalizeAcc.count
      (Handler.entry finalizeHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ finalize_bounded)

theorem executeVetoRow : ChecksInside handleExecuteVeto := by
  have same : handleExecuteVeto = CheckedDispatch.exactly VetoAcc.count
      (Handler.entry executeVetoHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ executeVeto_bounded)

theorem redeemBaseRow : ChecksInside handleRedeemBase := by
  have same : handleRedeemBase = CheckedDispatch.exactly RedeemBase.count
      (Handler.entry redeemBaseHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ redeemBase_bounded)

theorem redeemQuoteRow : ChecksInside handleRedeemQuote := by
  have same : handleRedeemQuote = CheckedDispatch.exactly RedeemQuote.count
      (Handler.entry redeemQuoteHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ redeemQuote_bounded)

theorem redeemLpBaseRow : ChecksInside handleRedeemLpBase := by
  have same : handleRedeemLpBase = CheckedDispatch.exactly RedeemLpBase.count
      (Handler.entry redeemLpBaseHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ redeemLpBase_bounded)

theorem redeemLpQuoteRow : ChecksInside handleRedeemLpQuote := by
  have same : handleRedeemLpQuote = CheckedDispatch.exactly RedeemLpQuote.count
      (Handler.entry redeemLpQuoteHandler getClockSlot FErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [same]
  exact .exactly _ _ (.handler _ _ redeemLpQuote_bounded)

/-- Every check across all 18 handlers of `Futarchy.GovernanceModule.dispatch` reads strictly in bounds. -/
theorem futarchyChecksInside : FutarchyChecksInside := by
  unfold FutarchyChecksInside
  rw [dispatch_eq]
  refine .table _ _ fun r member => ?_
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact initRealmRow
  · exact createProposalRow
  · exact openMarketRow
  · exact seedBaseRow
  · exact seedQuoteRow
  · exact openPosRow
  · exact depositBaseRow
  · exact depositQuoteRow
  · exact mergeBaseRow
  · exact mergeQuoteRow
  · exact tradePassRow
  · exact tradeFailRow
  · exact finalizeRow
  · exact executeVetoRow
  · exact redeemBaseRow
  · exact redeemQuoteRow
  · exact redeemLpBaseRow
  · exact redeemLpQuoteRow

end Futarchy.Proofs.ChecksInside
