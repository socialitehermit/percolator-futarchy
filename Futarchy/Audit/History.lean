import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.MintsFunded
import Futarchy.GovernanceModule

/-!
# Futarchy.Audit.History

Public audit specification of all on-chain invariants for `Futarchy.GovernanceModule.dispatch`
(`futarchy_gov.so`) over arbitrary Solana transaction histories (`HistoryPath (EntryStep dep)`),
mirroring `percolator-lean/Percolator/Governance/Audit/History.lean`.
-/
set_option autoImplicit false

namespace Futarchy.Audit
open LeanSVM LeanSVM.Verify Futarchy Futarchy.GovernanceModule

/-! ### Program-specific constants & helpers -/

/-- Only this program signs for `address`: off-curve PDA derived by this program, no external
    program signer, and neither the System program nor the SPL incinerator. -/
def OnlyItSigns (dep : Deployment) (address : Pubkey) : Prop :=
  dep.isOffCurve address ∧ dep.isProgPda address ∧ ¬ dep.pdaSigns address ∧
  address ≠ systemProgId ∧ address ≠ incineratorId

/-- A token account of `mint` whose coins belong solely to `authority`: initialized v1, non-zero
    lamports, no delegate, no close authority, and not native wrapped SOL. -/
def OnlyFor (vault : ChainAcct) (mint authority : Pubkey) : Prop :=
  vault.isInitSplTokenV1 ∧ vault.lamports ≠ 0 ∧ vault.splMint = mint ∧ vault.splOwner = authority ∧
  vault.splDelegateOpt = 0 ∧ vault.splCloseAuthOpt = 0 ∧ vault.splIsNative = 0

/-- Canonical PDA seed bytes for realm vault authority `["futv", realm]`. -/
def vaultSeeds (realm : Pubkey) : List UInt8 :=
  u32ToLeBytes TAG_FUT_VAULT ++ pubkeyToBytes realm

/-- Canonical PDA seed bytes for decision market `["futm", realm, proposal]`. -/
def marketSeeds (realm proposal : Pubkey) : List UInt8 :=
  u32ToLeBytes TAG_FUT_MARKET ++ pubkeyToBytes realm ++ pubkeyToBytes proposal

/-- Canonical PDA seed bytes for trader position `["futp", market, owner]`. -/
def posSeeds (market owner : Pubkey) : List UInt8 :=
  u32ToLeBytes TAG_FUT_POS ++ pubkeyToBytes market ++ pubkeyToBytes owner

/-- Known proposal action kinds (`ADD_TARGET = 0`, `SET_WEIGHT = 1`, `SET_RATE = 2`, `VETO = 3`). -/
def IsKind (k : UInt8) : Prop := k ≤ VETO

instance (k : UInt8) : Decidable (IsKind k) := inferInstanceAs (Decidable (k ≤ VETO))

/-! ### Typed on-chain calls for all 18 opcodes -/

svm_call InitRealmCall accounts Futarchy.InitRealm entry dispatch opcode 0
  records realm : FutarchyRealm
svm_call CreateProposalCall accounts Futarchy.Propose entry dispatch opcode 1
  records realm : FutarchyRealm, proposal : GovProposal
svm_call OpenMarketCall accounts Futarchy.OpenMarket entry dispatch opcode 2
  records realm : FutarchyRealm, proposal : GovProposal, market : FutarchyMarket
svm_call SeedBaseCall accounts Futarchy.SeedBase entry dispatch opcode 3
  records realm : FutarchyRealm, market : FutarchyMarket
svm_call SeedQuoteCall accounts Futarchy.SeedQuote entry dispatch opcode 4
  records realm : FutarchyRealm, market : FutarchyMarket
svm_call OpenPosCall accounts Futarchy.OpenPos entry dispatch opcode 5
  records market : FutarchyMarket, position : TraderPosition
svm_call DepositBaseCall accounts Futarchy.DepositBase entry dispatch opcode 6
  records realm : FutarchyRealm, market : FutarchyMarket, position : TraderPosition
svm_call DepositQuoteCall accounts Futarchy.DepositQuote entry dispatch opcode 7
  records realm : FutarchyRealm, market : FutarchyMarket, position : TraderPosition
svm_call MergeBaseCall accounts Futarchy.MergeBase entry dispatch opcode 8
  records realm : FutarchyRealm, market : FutarchyMarket, position : TraderPosition
svm_call MergeQuoteCall accounts Futarchy.MergeQuote entry dispatch opcode 9
  records realm : FutarchyRealm, market : FutarchyMarket, position : TraderPosition
svm_call TradePassCall accounts Futarchy.TradeAcc entry dispatch opcode 10
  records market : FutarchyMarket, position : TraderPosition
svm_call TradeFailCall accounts Futarchy.TradeAcc entry dispatch opcode 11
  records market : FutarchyMarket, position : TraderPosition
svm_call FinalizeMarketCall accounts Futarchy.FinalizeAcc entry dispatch opcode 12
  records realm : FutarchyRealm, proposal : GovProposal, market : FutarchyMarket
svm_call ExecuteVetoCall accounts Futarchy.VetoAcc entry dispatch opcode 13
  records realm : FutarchyRealm, vetoProp : GovProposal, vetoMarket : FutarchyMarket, targetProp : GovProposal
svm_call RedeemBaseCall accounts Futarchy.RedeemBase entry dispatch opcode 14
  records realm : FutarchyRealm, market : FutarchyMarket, position : TraderPosition
svm_call RedeemQuoteCall accounts Futarchy.RedeemQuote entry dispatch opcode 15
  records realm : FutarchyRealm, market : FutarchyMarket, position : TraderPosition
svm_call RedeemLpBaseCall accounts Futarchy.RedeemLpBase entry dispatch opcode 16
  records realm : FutarchyRealm, market : FutarchyMarket
svm_call RedeemLpQuoteCall accounts Futarchy.RedeemLpQuote entry dispatch opcode 17
  records realm : FutarchyRealm, market : FutarchyMarket

/-! ### Chain predicates & record decoders -/

def OnChain (dep : Deployment) (c : Chain) : Prop :=
  Reached dispatch dep c ∧ dep.progId ≠ splTokenProgId

def Leads (dep : Deployment) (c c' : Chain) : Prop :=
  ∃ between, HistoryPath (EntryStep dep) c between c'

def IsRealm (c : Chain) (pid k : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty k) pid FutarchyRealm.size FUT_REALM_MAGIC
def IsProposal (c : Chain) (pid k : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty k) pid GovProposal.size GOV_PROP_MAGIC
def IsMarket (c : Chain) (pid k : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty k) pid FutarchyMarket.size FUT_MARKET_MAGIC
def IsPosition (c : Chain) (pid k : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty k) pid TraderPosition.size FUT_POS_MAGIC

def realmAt (c : Chain) (k : Pubkey) : FutarchyRealm :=
  FutarchyRealm.readBytes (c.acctOrEmpty k).data
def proposalAt (c : Chain) (k : Pubkey) : GovProposal :=
  GovProposal.readBytes (c.acctOrEmpty k).data
def marketAt (c : Chain) (k : Pubkey) : FutarchyMarket :=
  FutarchyMarket.readBytes (c.acctOrEmpty k).data
def posAt (c : Chain) (k : Pubkey) : TraderPosition :=
  TraderPosition.readBytes (c.acctOrEmpty k).data

/-- Only this program signs for the vault authorities of all realms on `c`. -/
def OnlyItSignsForTheVaults (dep : Deployment) (c : Chain) : Prop :=
  ∀ realm k, IsRealm c dep.progId realm → AtCanonical (vaultSeeds realm) dep.progId k →
    OnlyItSigns dep k ∧ ¬ MultisigShaped (c.acctOrEmpty k)

/-- `OnChain` along a history where `OnlyItSignsForTheVaults` holds before every step, starting
    from a chain where this program owns no account. -/
def OnChainAlone (dep : Deployment) (c : Chain) : Prop :=
  dep.entrypoint = dispatch ∧ dep.progId ≠ systemProgId ∧ dep.progId ≠ splTokenProgId ∧
  ∃ c₀ history, StartsNew dep.progId c₀ ∧
    HistoryPath (fun a e b => OnlyItSignsForTheVaults dep a ∧ EntryStep dep a e b) c₀ history c

/-- `d` is the entry that moved `c` to `c'`. -/
def Ran {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (dep : Deployment) (c : Chain)
    (entry : TxEntry) (c' : Chain) : Prop :=
  d.ok ∧ d.pid = dep.progId ∧ d.c = c ∧ d.committed = c' ∧ entry = .ours d.metas d.sg d.ix d.calls

/-! ### Promise 1: Every succeeding call is one of Ops 0..17 -/

def EveryCallIsDescribed : Prop :=
  ∀ (dep : Deployment) (c c' : Chain) (ms : List TxAccMeta) (signers : List Pubkey)
    (data : ByteArray) (calls : List CpiCall),
    dep.entrypoint = dispatch →
    EntryStep dep c (.ours ms signers data calls) c' →
    let entry : TxEntry := .ours ms signers data calls
    (∃ d : InitRealmCall,      Ran d dep c entry c') ∨
    (∃ d : CreateProposalCall, Ran d dep c entry c') ∨
    (∃ d : OpenMarketCall,     Ran d dep c entry c') ∨
    (∃ d : SeedBaseCall,       Ran d dep c entry c') ∨
    (∃ d : SeedQuoteCall,      Ran d dep c entry c') ∨
    (∃ d : OpenPosCall,        Ran d dep c entry c') ∨
    (∃ d : DepositBaseCall,    Ran d dep c entry c') ∨
    (∃ d : DepositQuoteCall,   Ran d dep c entry c') ∨
    (∃ d : MergeBaseCall,      Ran d dep c entry c') ∨
    (∃ d : MergeQuoteCall,     Ran d dep c entry c') ∨
    (∃ d : TradePassCall,      Ran d dep c entry c') ∨
    (∃ d : TradeFailCall,      Ran d dep c entry c') ∨
    (∃ d : FinalizeMarketCall, Ran d dep c entry c') ∨
    (∃ d : ExecuteVetoCall,    Ran d dep c entry c') ∨
    (∃ d : RedeemBaseCall,     Ran d dep c entry c') ∨
    (∃ d : RedeemQuoteCall,    Ran d dep c entry c') ∨
    (∃ d : RedeemLpBaseCall,   Ran d dep c entry c') ∨
    (∃ d : RedeemLpQuoteCall,  Ran d dep c entry c')

/-! ### Promise 2: Only a position's owner can alter it -/

def OnlyTheOwnerChangesAPosition : Prop :=
  ∀ (dep : Deployment) (c c' : Chain) (entry : TxEntry) (k : Pubkey),
    OnChain dep c → EntryStep dep c entry c' → IsPosition c dep.progId k →
    (IsPosition c' dep.progId k ∧ posAt c' k = posAt c k) ∨
    ∃ ms signers data calls, entry = .ours ms signers data calls ∧ (posAt c k).owner ∈ signers

/-! ### Promise 3: Full-reserve serialized-chain vault solvency (`HistoryVault`) -/

def TheVaultsHoldEveryClaim : Prop :=
  ∀ (dep : Deployment) (c : Chain) (mktKey : Pubkey),
    OnChainAlone dep c → IsMarket c dep.progId mktKey →
    let m := marketAt c mktKey
    let r := realmAt c m.realm
    let bv := c.acctOrEmpty r.baseVault
    let qv := c.acctOrEmpty r.quoteVault
    IsRealm c dep.progId m.realm ∧
    (∃ authority, AtCanonical (vaultSeeds m.realm) dep.progId authority ∧
      OnlyFor bv r.baseMint authority ∧
      OnlyFor qv r.quoteMint authority) ∧
    NobodyCanFreeze (c.acctOrEmpty r.baseMint) ∧
    NobodyCanFreeze (c.acctOrEmpty r.quoteMint) ∧
    m.totalBase.toNat ≤ bv.splAmount.toNat ∧
    m.totalQuote.toNat ≤ qv.splAmount.toNat ∧
    (∀ positions : List Pubkey, positions.Nodup →
      (∀ k ∈ positions, IsPosition c dep.progId k ∧ (posAt c k).market = mktKey) →
      (m.outcome = OUTCOME_OPEN →
        m.passBase.toNat + (positions.map fun k => (posAt c k).passBase.toNat).sum ≤ m.totalBase.toNat ∧
        m.failBase.toNat + (positions.map fun k => (posAt c k).failBase.toNat).sum ≤ m.totalBase.toNat ∧
        m.passQuote.toNat + (positions.map fun k => (posAt c k).passQuote.toNat).sum ≤ m.totalQuote.toNat ∧
        m.failQuote.toNat + (positions.map fun k => (posAt c k).failQuote.toNat).sum ≤ m.totalQuote.toNat) ∧
      (m.outcome = OUTCOME_PASS →
        m.passBase.toNat + (positions.map fun k => (posAt c k).passBase.toNat).sum ≤ m.totalBase.toNat ∧
        m.passQuote.toNat + (positions.map fun k => (posAt c k).passQuote.toNat).sum ≤ m.totalQuote.toNat) ∧
      (m.outcome = OUTCOME_FAIL →
        m.failBase.toNat + (positions.map fun k => (posAt c k).failBase.toNat).sum ≤ m.totalBase.toNat ∧
        m.failQuote.toNat + (positions.map fun k => (posAt c k).failQuote.toNat).sum ≤ m.totalQuote.toNat))

/-! ### Promises 4–7: Governance / `IncentivesModule` compatibility over any history -/

/-- `b` is a valid later state of proposal `a`: immutable metadata stays identical,
    `passed` moves only `0 → 1 → 2`, and a `VETO` proposal is never vetoed. -/
structure Continues (a b : GovProposal) : Prop where
  same : b = { a with passed := b.passed, snapshotSupply := b.snapshotSupply, yesVotes := b.yesVotes }
  passed : b.passed = a.passed ∨ (a.passed = 0 ∧ b.passed = 1) ∨
    (a.passed = 1 ∧ b.passed = 2 ∧ a.actionKind ≠ VETO) ∨
    (a.passed = 0 ∧ b.passed = 2 ∧ a.actionKind ≠ VETO)
  finalized_locked : a.passed ≠ 0 →
    b.snapshotSupply = a.snapshotSupply ∧ b.yesVotes = a.yesVotes

/-- No realm ever assigns the same `proposalId` twice. -/
def OneProposalPerNumber : Prop :=
  ∀ (dep : Deployment) (c c' : Chain) (k k' : Pubkey),
    OnChain dep c → Leads dep c c' →
    IsProposal c dep.progId k → IsProposal c' dep.progId k' →
    (proposalAt c k).realm = (proposalAt c' k').realm →
    (proposalAt c k).proposalId = (proposalAt c' k').proposalId →
    k = k' ∧ Continues (proposalAt c k) (proposalAt c' k')

/-- A proposal that passed stays on chain forever (and can only transition `1 → 2` via veto). -/
def WhatPassedStays : Prop :=
  ∀ (dep : Deployment) (c c' : Chain) (k : Pubkey),
    OnChain dep c → Leads dep c c' →
    IsProposal c dep.progId k → (proposalAt c k).passed ≠ 0 →
    IsProposal c' dep.progId k ∧ Continues (proposalAt c k) (proposalAt c' k)

/-- An `ExecuteVeto` can only mark the unique proposal matching `(veto.realm, veto.newValue)`
    (and `veto.targetKey`). -/
def AVetoHitsItsTarget : Prop :=
  ∀ (dep : Deployment) (c : Chain) (k : Pubkey) (d : ExecuteVetoCall),
    OnChain dep c → Leads dep c d.c → Stepped dep d → d.ok →
    IsProposal c dep.progId k →
    (proposalAt c k).realm = d.vetoProp.before.realm →
    (proposalAt c k).proposalId = d.vetoProp.before.newValue →
    d.targetProp.key = k ∧ Continues (proposalAt c k) d.targetProp.before

/-- Every `GovProposal` on chain has a valid `actionKind ∈ {0, 1, 2, 3}`. -/
def KindsAreKnown : Prop :=
  ∀ (dep : Deployment) (c : Chain) (k : Pubkey),
    OnChain dep c → IsProposal c dep.progId k → IsKind (proposalAt c k).actionKind

def HistoryPromises : Prop :=
  EveryCallIsDescribed ∧
  OnlyTheOwnerChangesAPosition ∧
  TheVaultsHoldEveryClaim ∧
  OneProposalPerNumber ∧
  WhatPassedStays ∧
  AVetoHitsItsTarget ∧
  KindsAreKnown

end Futarchy.Audit
