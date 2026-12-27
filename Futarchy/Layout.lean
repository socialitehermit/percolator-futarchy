import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedRecordForm
import LeanSVM.Verify.TypedMath
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.VerifiedHandler

/-!
# Futarchy.Layout

Constants, error codes, typed `svm_struct` account layouts, and pure TWAP / constant-product
swap helpers for the Lean-4-verified Futarchy (Decision-Market) Governance Module
(`futarchy_gov.so`).

Drop-in ABI compatible with unmodified `Percolator.IncentivesModule`:
`GovProposal` is EXACTLY 144 bytes with magic `0x50525647` (`"GVRP"`).
-/
set_option autoImplicit false

namespace Futarchy

open LeanSVM
open LeanSVM.Verify

abbrev FUT_REALM_MAGIC  : UInt32 := 0x4C525446 -- "FTRL"
abbrev GOV_PROP_MAGIC   : UInt32 := 0x50525647 -- "GVRP" (IncentivesModule ABI)
abbrev FUT_MARKET_MAGIC : UInt32 := 0x4D545546 -- "FUTM"
abbrev FUT_POS_MAGIC    : UInt32 := 0x50545546 -- "FUTP"

abbrev TAG_FUT_VAULT  : UInt32 := 0x76747566 -- "futv" (vault authority PDA seed: ["futv", realm])
abbrev TAG_FUT_MARKET : UInt32 := 0x6D747566 -- "futm" (market PDA seed: ["futm", realm, proposal])
abbrev TAG_FUT_POS    : UInt32 := 0x70747566 -- "futp" (position PDA seed: ["futp", market, owner])

abbrev TWAP_SCALE         : UInt64 := 1000000
abbrev BPS_SCALE          : UInt64 := 10000
abbrev MAX_TRADING_PERIOD : UInt64 := 10000000
abbrev MAX_TWAP_RATIO     : UInt64 := 100000
abbrev MAX_TWAP_PRICE     : UInt64 := 100000000000

def ADD_TARGET : UInt8 := 0
def SET_WEIGHT : UInt8 := 1
def SET_RATE   : UInt8 := 2
def VETO       : UInt8 := 3

def OUTCOME_OPEN : UInt8 := 0
def OUTCOME_PASS : UInt8 := 1
def OUTCOME_FAIL : UInt8 := 2

def LP_BASE_CLAIMED  : UInt8 := 1
def LP_QUOTE_CLAIMED : UInt8 := 2

namespace FErr
  def aliased         : UInt64 := 800
  def badMagic        : UInt64 := 801
  def realmMismatch   : UInt64 := 802
  def mintMismatch    : UInt64 := 803
  def vaultMismatch   : UInt64 := 804
  def pdaMismatch     : UInt64 := 805
  def badOp           : UInt64 := 806
  def badParams       : UInt64 := 807
  def notOwner        : UInt64 := 808
  def marketMismatch  : UInt64 := 809
  def marketClosed    : UInt64 := 810
  def marketNotReady  : UInt64 := 811
  def marketOpen      : UInt64 := 812
  def alreadySeeded   : UInt64 := 813
  def alreadyFinalized : UInt64 := 814
  def alreadyClaimed  : UInt64 := 815
  def insufficient    : UInt64 := 816
  def zeroOutput      : UInt64 := 817
  def proposalInvalid : UInt64 := 818
  def slotRegression  : UInt64 := 819
end FErr

/-- Futarchy realm root (`160` bytes). Every field except `nextProposalId` is frozen at `InitRealm`. -/
svm_struct FutarchyRealm where
  magic              : u32    @ 0
  vaultAuthBump      : u8     @ 4
  baseMint           : pubkey @ 8
  quoteMint          : pubkey @ 40
  baseVault          : pubkey @ 72
  quoteVault         : pubkey @ 104
  tradingPeriodSlots : u64    @ 136
  passThresholdBps   : u64    @ 144
  nextProposalId     : u64    @ 152

/-- Canonical 144-byte `GovProposal` account read directly by unmodified `IncentivesModule`. -/
svm_struct GovProposal where
  magic          : u32    @ 0
  passed         : u8     @ 4
  actionKind     : u8     @ 5
  targetKind     : u8     @ 6
  realm          : pubkey @ 8
  proposalId     : u64    @ 40
  targetKey      : pubkey @ 48
  receiptProgram : pubkey @ 80
  newValue       : u64    @ 112
  votingEndSlot  : u64    @ 120
  snapshotSupply : u64    @ 128
  yesVotes       : u64    @ 136

/-- Conditional decision market (`200` bytes) at canonical PDA `["futm", realm, proposal]`. -/
svm_struct FutarchyMarket where
  magic        : u32    @ 0
  outcome      : u8     @ 4
  lpSettled    : u8     @ 5
  realm        : pubkey @ 8
  proposal     : pubkey @ 40
  lpOwner      : pubkey @ 72
  startSlot    : u64    @ 104
  endSlot      : u64    @ 112
  lastTwapSlot : u64    @ 120
  thresholdBps : u64    @ 128
  passBase     : u64    @ 136
  passQuote    : u64    @ 144
  failBase     : u64    @ 152
  failQuote    : u64    @ 160
  passTwapNum  : u64    @ 168
  failTwapNum  : u64    @ 176
  totalBase    : u64    @ 184
  totalQuote   : u64    @ 192

/-- Per-proposal trader position (`104` bytes) at canonical PDA `["futp", market, owner]`. -/
svm_struct TraderPosition where
  magic        : u32    @ 0
  claimedBase  : u8     @ 4
  claimedQuote : u8     @ 5
  market       : pubkey @ 8
  owner        : pubkey @ 40
  passBase     : u64    @ 72
  passQuote    : u64    @ 80
  failBase     : u64    @ 88
  failQuote    : u64    @ 96

/-! ### Head-word bit helpers -/

@[inline] def setByte4 (word : UInt64) (b : UInt8) : UInt64 :=
  (word &&& ~~~((0xFF : UInt64) <<< 32)) ||| b.toUInt64 <<< 32

@[inline] def setByte5 (word : UInt64) (b : UInt8) : UInt64 :=
  (word &&& ~~~((0xFF : UInt64) <<< 40)) ||| b.toUInt64 <<< 40

@[inline] def realmHeadWord (bump : UInt8) : UInt64 :=
  FUT_REALM_MAGIC.toUInt64 ||| bump.toUInt64 <<< 32

@[inline] def proposalOpenWord (actionKind targetKind : UInt8) : UInt64 :=
  GOV_PROP_MAGIC.toUInt64 ||| actionKind.toUInt64 <<< 40 ||| targetKind.toUInt64 <<< 48

@[inline] def marketHeadWord : UInt64 :=
  FUT_MARKET_MAGIC.toUInt64

@[inline] def posHeadWord : UInt64 :=
  FUT_POS_MAGIC.toUInt64

/-! ### Shared AccountSpec helpers -/

@[inline] def realmSpec {ι : Type} : LeanSVM.Verify.VerifiedHandler.AccountSpec ι where
  owner := .program
  minSize := FutarchyRealm.size
  exactSize := some FutarchyRealm.size
  tag := some (FutarchyRealm.magicOff, FUT_REALM_MAGIC)
  errTag := FErr.badMagic

@[inline] def proposalSpec {ι : Type} (writable : Bool := false) : LeanSVM.Verify.VerifiedHandler.AccountSpec ι where
  writable := writable
  owner := .program
  minSize := GovProposal.size
  exactSize := some GovProposal.size
  tag := some (GovProposal.magicOff, GOV_PROP_MAGIC)
  errTag := FErr.badMagic

@[inline] def marketSpec {ι : Type} (writable : Bool := true) : LeanSVM.Verify.VerifiedHandler.AccountSpec ι where
  writable := writable
  owner := .program
  minSize := FutarchyMarket.size
  exactSize := some FutarchyMarket.size
  tag := some (FutarchyMarket.magicOff, FUT_MARKET_MAGIC)
  errTag := FErr.badMagic

@[inline] def posSpec {ι : Type} (writable : Bool := true) : LeanSVM.Verify.VerifiedHandler.AccountSpec ι where
  writable := writable
  owner := .program
  minSize := TraderPosition.size
  exactSize := some TraderPosition.size
  tag := some (TraderPosition.magicOff, FUT_POS_MAGIC)
  errTag := FErr.badMagic

/-! ### Pure Nat specification helpers (used by `Proofs/`) -/

/-- Constant-product zero-fee swap output (in `Nat`): `⌊amt * resOut / (resIn + amt)⌋`. -/
def cpmmOutNat (resIn resOut amt : Nat) : Nat :=
  (amt * resOut) / (resIn + amt)

/-- Scaled spot price (in `Nat`): `⌊quote * 1_000_000 / base⌋`. -/
def spotPriceNat (base quote : Nat) : Nat :=
  (quote * 1_000_000) / base

/-- Exact TWAP pass condition (in `Nat`): `passAvg * 10000 > failAvg * (10000 + thresholdBps)`. -/
def passWinsNat (passAvg failAvg thresholdBps : Nat) : Prop :=
  passAvg * 10000 > failAvg * (10000 + thresholdBps)

instance (passAvg failAvg thresholdBps : Nat) : Decidable (passWinsNat passAvg failAvg thresholdBps) :=
  inferInstanceAs (Decidable (passAvg * 10000 > failAvg * (10000 + thresholdBps)))

/-- Overflow-safe clamped spot price (`quote * TWAP_SCALE / base`, capped at `MAX_TWAP_PRICE`). -/
@[inline] def clampedSpotPrice (base quote : UInt64) : LeanSVM.Verify.Query.Scalar UInt64 := do
  LeanSVM.Verify.Query.Scalar.require (base > 0) FErr.marketNotReady
  if quote / base >= MAX_TWAP_RATIO then
    Pure.pure MAX_TWAP_PRICE
  else do
    let raw ← LeanSVM.Verify.Query.Scalar.mulDiv quote TWAP_SCALE base
    Pure.pure (if raw > MAX_TWAP_PRICE then MAX_TWAP_PRICE else raw)

/-- Overflow-safe `UInt64` decision test equivalent to `passWinsNat`. -/
@[inline] def passWinsU64 (passAvg failAvg thresholdBps : UInt64) : LeanSVM.Verify.Query.Scalar Bool := do
  let mult ← LeanSVM.Verify.Query.Scalar.add BPS_SCALE thresholdBps
  let req ← LeanSVM.Verify.Query.Scalar.mulDiv failAvg mult BPS_SCALE
  return passAvg > req

/-- Exact size sanity checks matching unmodified `IncentivesModule`. -/
theorem govProposal_size_eq : GovProposal.size = 144 := rfl
theorem futarchyRealm_size_eq : FutarchyRealm.size = 160 := rfl
theorem futarchyMarket_size_eq : FutarchyMarket.size = 200 := rfl
theorem traderPosition_size_eq : TraderPosition.size = 104 := rfl

end Futarchy
