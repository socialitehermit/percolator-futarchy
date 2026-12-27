# Percolator Futarchy (`futarchy_gov.so`)

**Research software. No independent production audit is claimed.** Provided under the [Apache License 2.0](LICENSE), "AS IS", without warranty.

A decision-market (futarchy) governance module for [Percolator](https://github.com/aeyakovenko/percolator-lean), written in Lean 4 and compiled to Solana sBPF v3 with [`lean-svm`](https://github.com/aeyakovenko/lean-svm) (pinned at `f2dc7945dbd2af8a30c18a4a1fa6e33911d49995`).

It swaps directly in for Percolator's test token-voting `GovernanceModule`. It emits the exact 144-byte `GovProposal` account layout (`magic = "GVRP"`) and supports all four Percolator governance actions (`AddTarget`, `SetWeight`, `SetRate`, `Veto`) against Percolator's unmodified certified `incentives_module.so`, with no external MetaDAO or Squads dependency.

## How it works

1. **Any non-freezable token pair.** `InitRealm` binds a `(baseMint, quoteMint)` pair and rejects mints that still hold a freeze authority, so no token issuer can freeze vault exits.
2. **Permissionless decision markets.** Anyone can open a proposal market (`OpenMarket`) and seed initial pass/fail liquidity (`SeedBase`, `SeedQuote`). Traders deposit collateral once (`DepositBase`, `DepositQuote`), receive equal pass and fail conditional balances inside their position account, and can merge matched pairs back to SPL tokens at any time before settlement (`MergeBase`, `MergeQuote`).
3. **Zero-CPI conditional swaps.** `TradePass` and `TradeFail` execute constant-product swaps strictly inside the conditional ledger while updating a clamped slot-weighted TWAP. Because no SPL tokens move during trading, each swap runs in **758 to 781 CU** (6x cheaper than `lean-svm`'s SPL-token AMM example at 4,761 CU, and 2.7x cheaper than a basic SPL token transfer).
4. **Permissionless settlement and redemption.** After the trading window ends, anyone can call `FinalizeMarket` (`852 CU`). If the pass TWAP beats the fail TWAP by the configured basis-point threshold, the program writes `GovProposal.passed = 1` for Percolator's `IncentivesModule` to consume. Unseeded or half-seeded markets finalize cleanly to `OUTCOME_FAIL` so LPs and early depositors recover 100% of their collateral.

## Key numbers

All measurements come from stock `LiteSVM` (`0.18.5`, `sigverify = true`) and `lean-svm --certify`:

- **Binary:** `build/futarchy_gov.so` (`69,672` bytes, `8,667` sBPF v3 instructions, `0` heap allocation, `refinement: CERTIFIED`, SHA-256 pinned in [programs.json](programs.json))
- **Core 0-CPI compute units:** `CreateProposal` `584 CU`, `TradePass` `781 CU`, `TradeFail` `758 CU`, `FinalizeMarket` `852 CU`, `ExecuteVeto` `739 CU`
- **SPL-token 1-CPI compute units:** `SeedBase`/`SeedQuote` `1,976 CU`, `DepositBase`/`DepositQuote` `2,093–2,094 CU`, `MergeBase`/`MergeQuote` `2,158–2,159 CU`, `RedeemBase`/`RedeemQuote` `2,160–2,161 CU`, `RedeemLpBase`/`RedeemLpQuote` `2,051–2,052 CU`
- **Formal verification:** `3,079` proof theorems + `4` audit theorems checked by Lean 4 (`lake build --wfail Futarchy`, `0` errors, `0` warnings, `0` `sorry`, strictly `[propext, Classical.choice, Quot.sound]`, `Hygiene.auditNamespace` passing)
- **Integration suite:** `10/10` stock `LiteSVM` tests passing against unmodified certified `incentives_module.so` (`f2673806...`)

## What is proved

A human reviewer only needs to read **1,674 lines** of runtime code and **413 lines** of audit specs ([AUDIT.md](AUDIT.md)); Lean checks the remaining **6,977 lines** of proofs:

- **Full-history vault solvency ([Futarchy/Audit/History.lean](Futarchy/Audit/History.lean)):** Over any sequence of Solana transactions (`HistoryPath (EntryStep dep)`), both vaults stay owned solely by the realm's canonical PDA on non-freezable mints, and vault balances cover 100% of LP reserves plus trader claims across all markets (with no SHA-256 collision assumption).
- **Governance compatibility ([Futarchy/Audit/History.lean](Futarchy/Audit/History.lean)):** Every succeeding call is one of Ops `0..17`, only a position's owner can change their position, proposal IDs never repeat, passed proposals stay on chain forever, and `ExecuteVeto` hits only its named target.
- **Buffer bounds ([Futarchy/Audit/ChecksInside.lean](Futarchy/Audit/ChecksInside.lean)):** No instruction's checks read past the end of any account or instruction data.
- **Exit liveness ([Futarchy/Audit/Exit.lean](Futarchy/Audit/Exit.lean)):** Unseeded/half-seeded markets and bounded-window markets (`<= 10,000,000` slots) always finalize without `u64` TWAP overflow (`clampedSpotPrice <= 10^11`), and winning trader and LP claims remain covered by non-freezable vaults.
- **AMM and TWAP math ([SwapProofs.lean](Futarchy/Proofs/SwapProofs.lean), [DecisionProofs.lean](Futarchy/Proofs/DecisionProofs.lean)):** Constant-product `k' >= k`, positive reserves, exact per-world conservation, cross-world non-interference, and exact `Nat` equivalence of the overflow-safe `u64` decision check.

Every instruction is built with declarative `lean-svm` `Handler` / `VerifiedHandlerN` forms (no hand-rolled pointer dispatch), matching the structure required by `lean-svm#173` `calls_clear`.

## Cross-module finding in Percolator's `IncentivesModule`

Running `futarchy_gov.so` live against unmodified `incentives_module.so` reproduces a cross-module bug inside `IncentivesModule` (`test_futarchy_incentives_cross_module_seam_bug1` in [litesvm-tests/src/lib.rs](litesvm-tests/src/lib.rs)):

- If a passed `AddTarget` proposal (`P_add`) is followed by a passed `SetWeight` proposal (`P_wt`) on the same target before activation, `Incentives::ApplyWeight` overwrites `IncentiveTarget.pendingPropId` from `P_add.id` to `P_wt.id`.
- Even after a Futarchy `VETO` market passes and `ExecuteVeto` marks `P_add.passed = 2`, calling `Incentives::VetoAdd` fails with `InvalidArgument` because `pendingPropId` no longer matches `P_add.id`.

This affects both Percolator's original token-voting `GovernanceModule` and any Futarchy swap-in until `IncentivesModule` separates `pendingAddPropId` from `pendingWeightPropId`.

## Scope limits (what is not covered)

See [AUDIT.md](AUDIT.md) for the full list of assumptions and uncovered boundaries:

- **Bytes-chain theorem:** Proofs cover the Lean `dispatch` model plus `lean-svm --certify` ELF refinement; there is not yet an end-to-end kernel theorem tying source promises to compiled bytes (tracked upstream in `lean-svm#173`).
- **`read-bounds` certificate:** Bounds safety is proved at the Lean `dispatch` level (`ChecksInside`), not certified at the sBPF binary level.
- **Single-LP v1, 0% swap fee:** One `lpOwner` seeds and redeems pool reserves per proposal market, and swaps charge 0% fee.
- **Slot-based window:** Trading periods count Solana slots (`Clock::slot`), not wall-clock seconds (cf. `percolator-lean#491`).

## Reproduce

Requires `leanprover/lean4:v4.36.0` (via `elan`) and Rust/Cargo.

```bash
# 1. Build all runtime, audit, and proof modules (0 errors, 0 warnings)
lake build --wfail Futarchy

# 2. Verify all 47 top-level axiom prints + Hygiene audits (3,083 theorems)
lake env lean Futarchy/Proofs/AxiomAudit.lean

# 3. Compile and certify the sBPF v3 ELF (must match programs.json bit-for-bit)
lake --dir=.lake/packages/lean-svm build lean-svm
lake env .lake/packages/lean-svm/.lake/build/bin/lean-svm build \
  Futarchy.GovernanceModule Futarchy.GovernanceModule.entrypoint \
  -o build/futarchy_gov.so --certify
sha256sum build/futarchy_gov.so
# d7cc78788c318fca32cfe70ef3434edc3fc12f055f5cf94e8c6c2531f8981e75  build/futarchy_gov.so

# 4. Run all 10 stock LiteSVM integration tests & the 18-op CU benchmark
cargo test --manifest-path litesvm-tests/Cargo.toml --release -- --nocapture
```

To test against your own locally compiled `percolator-lean/build/incentives_module.so`, pass `INCENTIVES_ELF=/path/to/incentives_module.so`.

## Repository layout

- `Futarchy/Layout.lean` - Record layouts (`FutarchyRealm`, `GovProposal`, `FutarchyMarket`, `TraderPosition`), constants, clamped TWAP price helper, error codes.
- `Futarchy/Impl/` - 18 declarative `lean-svm` instruction handlers (`0..17`), max 1 CPI per instruction.
- `Futarchy/GovernanceModule.lean` - Dispatch table and sBPF entrypoint.
- `Futarchy/Audit/` - Plain-English promise specs (`ChecksInside`, `History`, `Exit`).
- `Futarchy/Proofs/` - Machine-checked Lean 4 proofs and `AxiomAudit.lean`.
- `build/futarchy_gov.so` & `programs.json` - Certified sBPF v3 binary and SHA-256 manifest.
- `fixtures/incentives_module.so` - Unmodified certified `IncentivesModule` from `percolator-lean@8504f03c` (SHA-256 verified at test runtime).
- `litesvm-tests/` - 10 stock `LiteSVM` integration, regression, seam, and CU-benchmark tests.
