# Futarchy Governance Module: Audit Summary

`futarchy_gov.so` is a Lean 4 verified, `lean-svm --certify`-checked drop-in replacement for `percolator-lean`'s test `GovernanceModule`. It emits 144-byte `GovProposal` records (`magic = 0x50525647`, `"GVRP"`) read directly by unmodified `incentives_module.so`.

## Artifact

| Field | Value |
| --- | --- |
| Entrypoint | `Futarchy.GovernanceModule.entrypoint` |
| Binary | `build/futarchy_gov.so` |
| Size | `69672` bytes |
| SHA-256 | `d7cc78788c318fca32cfe70ef3434edc3fc12f055f5cf94e8c6c2531f8981e75` |
| Toolchain | `leanprover/lean4:v4.36.0`, `aeyakovenko/lean-svm@f2dc7945` |
| Certification | `lean-svm build Futarchy.GovernanceModule Futarchy.GovernanceModule.entrypoint -o build/futarchy_gov.so --certify` (`refinement: CERTIFIED`, 8,667 instructions) |
| Pin manifest | [programs.json](programs.json) |

## What a human has to read

A reviewer checking whether the module matches the intended design only needs to read the runtime and audit specs:

| Layer | Files | Lines |
| --- | --- | ---: |
| Layout & ABI | `Futarchy/Layout.lean` | 225 |
| Dispatch table | `Futarchy/GovernanceModule.lean` | 160 |
| Instruction handlers (`0..17`) | `Futarchy/Impl/{InitRealm,Propose,Seed,Position,Trade,Decide,Redeem}.lean` | 1,289 |
| **Runtime subtotal** | | **1,674** |
| Audit promises | `Futarchy/Audit/{ChecksInside,History,Exit}.lean` | 413 |
| Proofs (checked by Lean, not trusted) | `Futarchy/Proofs/{AxiomAudit,ChecksInside,DecisionProofs,Exit,HistoryBase,HistoryStep,HistoryVault,SolvencyProofs,SwapProofs}.lean` | 6,977 |
| Root imports | `Futarchy.lean` | 13 |
| **Total** | | **9,077** |

Every instruction is defined via declarative `lean-svm` `Handler` / `VerifiedHandlerN` / `SplTransferCall` / `CreateCall` records (100% structurally compatible with `lean-svm#173` `calls_clear`).

## Instructions and live-measured compute units

Measured on stock `LiteSVM` (`0.18.5`, `sigverify = true`) via `bench_all_18_ops_compute_units` in `litesvm-tests/src/lib.rs`:

| Op | Instruction | CPIs | Measured CU | Notes |
| ---: | --- | ---: | ---: | --- |
| 0 | `InitRealm` | 0 | 11,435 | Runs `find_program_address` bump search; varies with realm keypair (observed 3,935–11,435 CU) |
| 1 | `CreateProposal` | 0 | 584 | Writes 144-byte `GovProposal`, increments `realm.nextProposalId` |
| 2 | `OpenMarket` | 1 | 5,997 | Creates canonical `["futm", realm, proposal]` PDA via System Program CPI |
| 3 | `SeedBase` | 1 | 1,976 | LP deposits base reserve (`TransferChecked`), sets `passBase = failBase = amt` |
| 4 | `SeedQuote` | 1 | 1,976 | LP deposits quote reserve (`TransferChecked`), sets `passQuote = failQuote = amt` |
| 5 | `OpenPosition` | 1 | 5,879 | Creates canonical `["futp", market, owner]` PDA via System Program CPI |
| 6 | `DepositBase` | 1 | 2,093 | Mints 1:1 conditional base set (`passBase += amt`, `failBase += amt`) |
| 7 | `DepositQuote` | 1 | 2,094 | Mints 1:1 conditional quote set (`passQuote += amt`, `failQuote += amt`) |
| 8 | `MergeBase` | 1 | 2,158 | Burns `amt <= min(passBase, failBase)`, PDA-transfers base out (`dstBase != baseVault`) |
| 9 | `MergeQuote` | 1 | 2,159 | Burns `amt <= min(passQuote, failQuote)`, PDA-transfers quote out (`dstQuote != quoteVault`) |
| 10 | `TradePass` | 0 | 781 | Updates both TWAPs (clamped), constant-product swap in Pass pool only |
| 11 | `TradeFail` | 0 | 758 | Updates both TWAPs (clamped), constant-product swap in Fail pool only |
| 12 | `FinalizeMarket` | 0 | 852 | Permissionless; unseeded/half-seeded markets settle cleanly to `OUTCOME_FAIL` |
| 13 | `ExecuteVeto` | 0 | 739 | Permissionless; marks non-`VETO` passed target `passed := 2` |
| 14 | `RedeemBase` | 1 | 2,160 | Post-settlement trader base redemption (`dstBase != baseVault`) |
| 15 | `RedeemQuote` | 1 | 2,161 | Post-settlement trader quote redemption (`dstQuote != quoteVault`) |
| 16 | `RedeemLpBase` | 1 | 2,051 | Post-settlement LP base reserve redemption (`dstBase != baseVault`) |
| 17 | `RedeemLpQuote` | 1 | 2,052 | Post-settlement LP quote reserve redemption (`dstQuote != quoteVault`) |

Max CPI depth/count per instruction is 1.

## Proven promises

Verified by `lake build --wfail Futarchy` (743 jobs, 0 errors, 0 warnings) and `lake env lean Futarchy/Proofs/AxiomAudit.lean`:

- **Axiom & hygiene audit:**
  - 47 top-level `#print axioms` checks: strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom axioms, zero `bv_decide`, zero `native_decide`.
  - `LeanSVM.Verify.Hygiene.auditNamespace "Futarchy.Audit."`: **4 theorems**, 0 unconstrained existentials.
  - `LeanSVM.Verify.Hygiene.auditNamespace "Futarchy.Proofs."`: **3,079 theorems**, 0 unconstrained existentials.
- **Bounds (`Futarchy/Audit/ChecksInside.lean`):**
  - `futarchyChecksInside`: no instruction check reads past the end of any account or instruction data buffer.
- **On-chain history invariants (`Futarchy/Audit/History.lean`, over arbitrary `HistoryPath`):**
  - `described` (`EveryCallIsDescribed`): every succeeding call to `dispatch` is one of Ops `0..17`.
  - `onlyTheOwnerChangesAPosition` (`OnlyTheOwnerChangesAPosition`): no call by this or any other program alters a `TraderPosition` without the position owner's signature.
  - `theVaultsHoldEveryClaim` (`TheVaultsHoldEveryClaim`): for every `FutarchyMarket` reached along `OnChainAlone`, both vaults are initialized SPL Token accounts owned solely by canonical PDA `["futv", realm]` on mints with freeze authority revoked (`NobodyCanFreeze`), `market.total* <= vault.splAmount` holds across any duplicate-free list of markets (including cross-realm shared vaults, via combined `mktClaimFor` with zero hash-collision assumption), and `poolRes + Σ posRes <= market.total*` holds for both worlds while open and for the winning world after settlement.
  - `oneProposalPerNumber` (`OneProposalPerNumber`): no realm ever assigns the same `proposalId` twice.
  - `whatPassedStays` (`WhatPassedStays`): once `passed != 0`, a proposal stays on chain forever and obeys `Continues` (`0 -> 1`, `1 -> 2` if `actionKind != VETO`, and the transitive `0 -> 2` if `actionKind != VETO`).
  - `aVetoHitsItsTarget` (`AVetoHitsItsTarget`): `ExecuteVeto` can only mark the unique proposal matching `(veto.realm, veto.newValue)`.
  - `kindsAreKnown` (`KindsAreKnown`): every `GovProposal` has `actionKind <= VETO`.
- **Exit liveness (`Futarchy/Audit/Exit.lean`):**
  - `finalize_liveness_checked` and `finalize_bounded_window_liveness`: once `slot >= endSlot` and `startSlot < endSlot` (with `thresholdBps <= 10000`), `finalizeHandler.compute` always succeeds on unseeded/half-seeded markets and on any window `<= MAX_TRADING_PERIOD` (`10_000_000` slots) with clamped TWAP history.
  - `traderBaseExitLiveness`, `traderQuoteExitLiveness`, `lpBaseExitLiveness`, `lpQuoteExitLiveness`: on any finalized market reached along `OnChainAlone`, the winning claim is covered 1:1 by a non-freezable PDA-owned vault and `redeem*Handler.compute` succeeds without underflow.
- **Swap, solvency, and decision math (`SwapProofs.lean`, `SolvencyProofs.lean`, `DecisionProofs.lean`):**
  - Constant-product monotonicity (`k' >= k`), strictly positive reserves, exact per-world conservation, cross-world non-interference, `clampedSpotPrice <= MAX_TWAP_PRICE` (`10^11`), `twap_window_no_overflow`, `finalize_decision_sound`, `finalize_unseeded_fails`, and `setByte4` header preservation/readback.

## What is assumed about Solana

Inherited from `lean-svm`'s chain model (`LeanSVM.Verify.HistoryPath`, `EntryStep`, `AgaveExternalIxStep`):

- Classic SPL Token (`Tokenkeg...`) semantics, including `TransferChecked` respecting source authority, mint match, decimals, and frozen state, and revoked freeze authorities remaining revoked.
- `OnlyItSignsForTheVaults`: canonical PDA `["futv", realm]` is off-curve, not multisig-shaped, and no other program can sign for it.
- System Program creates new accounts only with zeroed data at unowned addresses and enforces signer/lamport rules.
- Agave runtime enforces transaction signatures, account mutability/ownership checks, and non-overlapping CPI write rules.
- `MintsFunded`: initialized SPL mints remain rent-funded across account reaping.

## What is not covered

- **No kernel bytes-chain theorem yet** (`lean-svm#173`): proofs cover `dispatch` against `lean-svm`'s `EntryStep` / `HistoryPath` model plus `--certify` ELF refinement, not an end-to-end kernel bytes-to-Agave theorem.
- **`read-bounds` is not certified** at the SBPF binary level; bounds checking is proved at the Lean `dispatch` level (`futarchyChecksInside`).
- **Transaction-level `Exit.Works`:** `Futarchy/Proofs/Exit.lean` proves `compute` termination/no-underflow and on-chain vault solvency (`TheVaultsHoldEveryClaim` + `NobodyCanFreeze`). It does not prove full Agave `d.ok` under arbitrary CU/rent/missing-ATA failures.
- **Single-LP per market (v1):** one `lpOwner` seeds the market and redeems residual pool reserves; no multi-LP share tokens.
- **0% swap fee:** `TradePass` and `TradeFail` charge zero swap fee (`out = floor(amt * resOut / (resIn + amt))`).
- **Slot-based trading window:** `tradingPeriodSlots` uses raw Solana slots (`Clock::slot`), not wall-clock timestamps (cf. `percolator-lean#491` ~216ms mainnet slot drift).
- **Cross-module `IncentivesModule` Bug 1 (reproduced live):** unmodified `incentives_module.so` overloads `IncentiveTarget.pendingPropId`. If `AddTarget` (`P_add`) is followed by `ApplyWeight` (`P_wt`) on the same target, `ApplyWeight` overwrites `pendingPropId` from `P_add.id` to `P_wt.id`, causing `Incentives::VetoAdd` on a Futarchy-vetoed `P_add` to fail with `InstructionError(0, InvalidArgument)`. Reproduced in `test_futarchy_incentives_cross_module_seam_bug1`.
