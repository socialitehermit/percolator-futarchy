import LeanSVM.Verify.DispatchRows
import Futarchy.Impl.InitRealm
import Futarchy.Impl.Propose
import Futarchy.Impl.Seed
import Futarchy.Impl.Position
import Futarchy.Impl.Trade
import Futarchy.Impl.Decide
import Futarchy.Impl.Redeem

/-!
# Futarchy.GovernanceModule

Entrypoint and opcode dispatch table for `futarchy_gov.so`, a Lean-4-verified, `--certify`-clean
Futarchy (Decision-Market) Governance Module drop-in compatible with unmodified `IncentivesModule`.

Opcodes (first instruction byte):
  0  `InitRealm`       open realm (base/quote mints without freeze auth, canonical `["futv", realm]` vaults)
  1  `CreateProposal`  create exact 144-byte `GovProposal` (`"GVRP"`), strictly increment `nextProposalId`
  2  `OpenMarket`      create canonical `FutarchyMarket` PDA `["futm", realm, proposal]` (`"FUTM"`)
  3  `SeedBase`        lpOwner-signed `TransferChecked` seeding Pass & Fail base reserves
  4  `SeedQuote`       lpOwner-signed `TransferChecked` seeding Pass & Fail quote reserves
  5  `OpenPosition`    create canonical `TraderPosition` PDA `["futp", market, owner]` (`"FUTP"`)
  6  `DepositBase`     owner-signed `TransferChecked` minting 1:1 Pass+Fail base conditional tokens
  7  `DepositQuote`    owner-signed `TransferChecked` minting 1:1 Pass+Fail quote conditional tokens
  8  `MergeBase`       owner-signed burn of 1:1 Pass+Fail base, PDA-signed `TransferChecked` withdrawal
  9  `MergeQuote`      owner-signed burn of 1:1 Pass+Fail quote, PDA-signed `TransferChecked` withdrawal
  10 `TradePass`       TWAP flush + zero-CPI constant-product swap in Pass world
  11 `TradeFail`       TWAP flush + zero-CPI constant-product swap in Fail world
  12 `FinalizeMarket`  permissionless TWAP decision settlement updating `GovProposal.passed` & `yesVotes`
  13 `ExecuteVeto`     permissionless veto marking `targetProposal.passed := 2` after a winning VETO market
  14 `RedeemBase`      post-settlement 1:1 winning base redemption for trader
  15 `RedeemQuote`     post-settlement 1:1 winning quote redemption for trader
  16 `RedeemLpBase`    post-settlement 1:1 winning pool base redemption for `lpOwner`
  17 `RedeemLpQuote`   post-settlement 1:1 winning pool quote redemption for `lpOwner`
-/
namespace Futarchy.GovernanceModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Verify
open LeanSVM.Verify.DslGenericEntry

def handleInitRealm (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly InitRealm.count
    (fun i => Handler.entryPda InitRealm.vaultAuthority InitRealm.handler FErr.aliased (input := i))
    Err.invalidArgument input)

def handleCreateProposal (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Propose.count
    (fun i => Handler.entry proposeHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleOpenMarket (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly OpenMarket.count
    (fun i => Handler.createEntry marketCreate openMarketHandler FErr.aliased (input := i))
    Err.invalidArgument input)

def handleSeedBase (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly SeedBase.count
    (fun i => Handler.entry seedBaseHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleSeedQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly SeedQuote.count
    (fun i => Handler.entry seedQuoteHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleOpenPosition (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly OpenPos.count
    (fun i => Handler.createEntry positionCreate openPosHandler FErr.aliased (input := i))
    Err.invalidArgument input)

def handleDepositBase (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly DepositBase.count
    (fun i => Handler.entry depositBaseHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleDepositQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly DepositQuote.count
    (fun i => Handler.entry depositQuoteHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleMergeBase (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly MergeBase.count
    (fun i => Handler.entry mergeBaseHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleMergeQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly MergeQuote.count
    (fun i => Handler.entry mergeQuoteHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleTradePass (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly TradeAcc.count
    (fun i => Handler.entry tradePassHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleTradeFail (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly TradeAcc.count
    (fun i => Handler.entry tradeFailHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleFinalizeMarket (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly FinalizeAcc.count
    (fun i => Handler.entry finalizeHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleExecuteVeto (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly VetoAcc.count
    (fun i => Handler.entry executeVetoHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleRedeemBase (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly RedeemBase.count
    (fun i => Handler.entry redeemBaseHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleRedeemQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly RedeemQuote.count
    (fun i => Handler.entry redeemQuoteHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleRedeemLpBase (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly RedeemLpBase.count
    (fun i => Handler.entry redeemLpBaseHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def handleRedeemLpQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly RedeemLpQuote.count
    (fun i => Handler.entry redeemLpQuoteHandler getClockSlot FErr.aliased (input := i))
    Err.invalidArgument input)

def rows : LeanSVM.Verify.CheckedDispatch.OpcodeRows := [
  (0,  handleInitRealm),
  (1,  handleCreateProposal),
  (2,  handleOpenMarket),
  (3,  handleSeedBase),
  (4,  handleSeedQuote),
  (5,  handleOpenPosition),
  (6,  handleDepositBase),
  (7,  handleDepositQuote),
  (8,  handleMergeBase),
  (9,  handleMergeQuote),
  (10, handleTradePass),
  (11, handleTradeFail),
  (12, handleFinalizeMarket),
  (13, handleExecuteVeto),
  (14, handleRedeemBase),
  (15, handleRedeemQuote),
  (16, handleRedeemLpBase),
  (17, handleRedeemLpQuote)
]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (LeanSVM.Verify.CheckedDispatch.dispatchRows rows FErr.badOp input)

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Futarchy.GovernanceModule
