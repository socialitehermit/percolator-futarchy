#![cfg(test)]

use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const TOKEN_PROGRAM_ID: Address =
    Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const SYSTEM_PROGRAM_ID: Address =
    Address::from_str_const("11111111111111111111111111111111");
const NATIVE_MINT: Address =
    Address::from_str_const("So11111111111111111111111111111111111111112");
const SPL_TOKEN_RENT_MIN: u64 = 2_039_280;

const REALM_SIZE: usize = 160;
const PROP_SIZE: usize = 144;

const REALM_MAGIC: u32 = 0x4C525446; // "FTRL"
const PROP_MAGIC: u32 = 0x50525647; // "GVRP"
const MKT_MAGIC: u32 = 0x4D545546; // "FUTM"
const POS_MAGIC: u32 = 0x50545546; // "FUTP"

const TAG_FUTV: [u8; 4] = 0x76747566u32.to_le_bytes(); // "futv"
const TAG_FUTM: [u8; 4] = 0x6D747566u32.to_le_bytes(); // "futm"
const TAG_FUTP: [u8; 4] = 0x70747566u32.to_le_bytes(); // "futp"

const SET_RATE: u8 = 2;
const VETO: u8 = 3;

const EXPECTED_FUTARCHY_SHA256: &str =
    "d7cc78788c318fca32cfe70ef3434edc3fc12f055f5cf94e8c6c2531f8981e75";
const EXPECTED_INCENTIVES_SHA256: &str =
    "f2673806f4453375fffeb4320de7bd0bf233f88a46b91967ab9697278054214e";

fn sha256_hex(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update(bytes);
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

fn futarchy_elf() -> Vec<u8> {
    let bytes = std::fs::read("../build/futarchy_gov.so").expect("missing ../build/futarchy_gov.so");
    assert_eq!(
        sha256_hex(&bytes),
        EXPECTED_FUTARCHY_SHA256,
        "build/futarchy_gov.so SHA-256 mismatch vs programs.json"
    );
    bytes
}

fn incentives_elf() -> Vec<u8> {
    let path = std::env::var("INCENTIVES_ELF")
        .unwrap_or_else(|_| "../fixtures/incentives_module.so".to_string());
    let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("missing {path}: {e}"));
    assert_eq!(
        sha256_hex(&bytes),
        EXPECTED_INCENTIVES_SHA256,
        "{path} SHA-256 mismatch vs percolator-lean@8504f03c programs.json"
    );
    bytes
}

fn mainnet_svm() -> LiteSVM {
    LiteSVM::new()
        .with_builtins()
        .with_sigverify(true)
        .with_sysvars()
}

fn set_slot(svm: &mut LiteSVM, slot: u64) {
    let mut clock = svm.get_sysvar::<Clock>();
    clock.slot = slot;
    svm.set_sysvar(&clock);
    svm.expire_blockhash();
}

fn make_spl_mint(decimals: u8, supply: u64, mint_auth: &Address, freeze_auth: Option<&Address>) -> Vec<u8> {
    let mut data = vec![0u8; 82];
    data[0..4].copy_from_slice(&1u32.to_le_bytes());
    data[4..36].copy_from_slice(mint_auth.as_ref());
    data[36..44].copy_from_slice(&supply.to_le_bytes());
    data[44] = decimals;
    data[45] = 1;
    if let Some(fa) = freeze_auth {
        data[46..50].copy_from_slice(&1u32.to_le_bytes());
        data[50..82].copy_from_slice(fa.as_ref());
    }
    data
}

fn create_mint(svm: &mut LiteSVM, mint: Address, decimals: u8, supply: u64, auth: &Address, freeze: Option<&Address>) {
    svm.set_account(
        mint,
        Account {
            lamports: SPL_TOKEN_RENT_MIN,
            data: make_spl_mint(decimals, supply, auth, freeze),
            owner: TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
}

fn create_tok_acc(svm: &mut LiteSVM, mint: &Address, owner: &Address, amount: u64) -> Address {
    let addr = Keypair::new().pubkey();
    let mut data = vec![0u8; 165];
    data[0..32].copy_from_slice(mint.as_ref());
    data[32..64].copy_from_slice(owner.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1;
    svm.set_account(
        addr,
        Account {
            lamports: SPL_TOKEN_RENT_MIN,
            data,
            owner: TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    addr
}

fn create_prog_acc_kp(svm: &mut LiteSVM, owner: &Address, size: usize) -> Keypair {
    let kp = Keypair::new();
    svm.set_account(
        kp.pubkey(),
        Account {
            lamports: 100_000_000,
            data: vec![0u8; size],
            owner: *owner,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    kp
}

fn tok_balance(svm: &LiteSVM, acc: &Address) -> u64 {
    read_u64(svm, acc, 64)
}

fn read_u8(svm: &LiteSVM, acc: &Address, off: usize) -> u8 {
    svm.get_account(acc).expect("account missing").data[off]
}

fn read_u32(svm: &LiteSVM, acc: &Address, off: usize) -> u32 {
    let d = &svm.get_account(acc).expect("account missing").data;
    u32::from_le_bytes(d[off..off + 4].try_into().unwrap())
}

fn read_u64(svm: &LiteSVM, acc: &Address, off: usize) -> u64 {
    let d = &svm.get_account(acc).expect("account missing").data;
    u64::from_le_bytes(d[off..off + 8].try_into().unwrap())
}

fn send_tx(
    svm: &mut LiteSVM,
    ix: Instruction,
    payer: &Keypair,
    signers: &[&Keypair],
) -> Result<(), String> {
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, svm.latest_blockhash());
    svm.send_transaction(tx)
        .map(|_| ())
        .map_err(|e| format!("{:?}", e.err))
}

fn send_ok(svm: &mut LiteSVM, ix: Instruction, payer: &Keypair, signers: &[&Keypair]) {
    if let Err(e) = send_tx(svm, ix, payer, signers) {
        panic!("expected tx ok, got error: {e}");
    }
}

fn send_err(svm: &mut LiteSVM, ix: Instruction, payer: &Keypair, signers: &[&Keypair]) {
    if send_tx(svm, ix, payer, signers).is_ok() {
        panic!("expected tx error, but transaction succeeded");
    }
}

// PDA helpers
fn vault_auth_pda(gov: Address, realm: Address) -> Address {
    Address::find_program_address(&[&TAG_FUTV, realm.as_ref()], &gov).0
}
fn market_pda(gov: Address, realm: Address, prop: Address) -> Address {
    Address::find_program_address(&[&TAG_FUTM, realm.as_ref(), prop.as_ref()], &gov).0
}
fn pos_pda(gov: Address, market: Address, owner: Address) -> Address {
    Address::find_program_address(&[&TAG_FUTP, market.as_ref(), owner.as_ref()], &gov).0
}

// Incentives PDA helpers
fn inc_mint_auth(inc: Address, cfg: Address) -> Address {
    Address::find_program_address(&[b"incm", cfg.as_ref()], &inc).0
}
fn inc_target_pda(inc: Address, cfg: Address, key: Address) -> Address {
    Address::find_program_address(&[b"inct", cfg.as_ref(), key.as_ref()], &inc).0
}
fn inc_pool_pda(inc: Address, target: Address, epoch: u64) -> Address {
    Address::find_program_address(&[b"incp", target.as_ref(), &epoch.to_le_bytes()], &inc).0
}
fn inc_applied_pda(inc: Address, cfg: Address, prop: Address) -> Address {
    Address::find_program_address(&[b"inca", cfg.as_ref(), prop.as_ref()], &inc).0
}

// Futarchy instruction builders
fn ix_init_realm(
    gov: Address,
    realm: Address,
    base_mint: Address,
    quote_mint: Address,
    base_vault: Address,
    quote_vault: Address,
    period: u64,
    threshold_bps: u64,
) -> Instruction {
    let mut data = vec![0u8];
    data.extend_from_slice(&period.to_le_bytes());
    data.extend_from_slice(&threshold_bps.to_le_bytes());
    Instruction::new_with_bytes(
        gov,
        &data,
        vec![
            AccountMeta::new(realm, true),
            AccountMeta::new_readonly(base_mint, false),
            AccountMeta::new_readonly(quote_mint, false),
            AccountMeta::new_readonly(base_vault, false),
            AccountMeta::new_readonly(quote_vault, false),
            AccountMeta::new_readonly(vault_auth_pda(gov, realm), false),
        ],
    )
}

fn ix_create_proposal(
    gov: Address,
    realm: Address,
    prop: Address,
    base_mint: Address,
    action_kind: u8,
    target_kind: u8,
    new_value: u64,
    target_key: Address,
    receipt_prog: Address,
) -> Instruction {
    let mut data = vec![1u8, action_kind, target_kind];
    data.extend_from_slice(&new_value.to_le_bytes());
    data.extend_from_slice(target_key.as_ref());
    data.extend_from_slice(receipt_prog.as_ref());
    Instruction::new_with_bytes(
        gov,
        &data,
        vec![
            AccountMeta::new(realm, false),
            AccountMeta::new(prop, true),
            AccountMeta::new_readonly(base_mint, false),
        ],
    )
}

fn ix_open_market(gov: Address, realm: Address, prop: Address, creator: Address) -> Instruction {
    Instruction::new_with_bytes(
        gov,
        &[2u8],
        vec![
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new_readonly(prop, false),
            AccountMeta::new(market_pda(gov, realm, prop), false),
            AccountMeta::new(creator, true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    )
}

fn ix_seed_base(
    gov: Address,
    realm: Address,
    market: Address,
    lp: Address,
    lp_base: Address,
    base_mint: Address,
    base_vault: Address,
    amount: u64,
) -> Instruction {
    let mut data = vec![3u8];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction::new_with_bytes(
        gov,
        &data,
        vec![
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new(market, false),
            AccountMeta::new_readonly(lp, true),
            AccountMeta::new(lp_base, false),
            AccountMeta::new_readonly(base_mint, false),
            AccountMeta::new(base_vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
    )
}

fn ix_seed_quote(
    gov: Address,
    realm: Address,
    market: Address,
    lp: Address,
    lp_quote: Address,
    quote_mint: Address,
    quote_vault: Address,
    amount: u64,
) -> Instruction {
    let mut data = vec![4u8];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction::new_with_bytes(
        gov,
        &data,
        vec![
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new(market, false),
            AccountMeta::new_readonly(lp, true),
            AccountMeta::new(lp_quote, false),
            AccountMeta::new_readonly(quote_mint, false),
            AccountMeta::new(quote_vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
    )
}

fn ix_open_position(gov: Address, market: Address, owner: Address) -> Instruction {
    Instruction::new_with_bytes(
        gov,
        &[5u8],
        vec![
            AccountMeta::new_readonly(market, false),
            AccountMeta::new(pos_pda(gov, market, owner), false),
            AccountMeta::new(owner, true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    )
}

fn ix_deposit(
    op: u8,
    gov: Address,
    realm: Address,
    market: Address,
    owner: Address,
    src: Address,
    mint: Address,
    vault: Address,
    amount: u64,
) -> Instruction {
    let mut data = vec![op];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction::new_with_bytes(
        gov,
        &data,
        vec![
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new(market, false),
            AccountMeta::new(pos_pda(gov, market, owner), false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new(src, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
    )
}

fn ix_merge(
    op: u8,
    gov: Address,
    realm: Address,
    market: Address,
    owner: Address,
    dst: Address,
    mint: Address,
    vault: Address,
    amount: u64,
) -> Instruction {
    let mut data = vec![op];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction::new_with_bytes(
        gov,
        &data,
        vec![
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new(market, false),
            AccountMeta::new(pos_pda(gov, market, owner), false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new(dst, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(vault_auth_pda(gov, realm), false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
    )
}

fn ix_trade(op: u8, gov: Address, market: Address, owner: Address, dir: u8, amount: u64) -> Instruction {
    let mut data = vec![op, dir];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction::new_with_bytes(
        gov,
        &data,
        vec![
            AccountMeta::new(market, false),
            AccountMeta::new(pos_pda(gov, market, owner), false),
            AccountMeta::new_readonly(owner, true),
        ],
    )
}

fn ix_finalize(gov: Address, realm: Address, prop: Address, market: Address) -> Instruction {
    Instruction::new_with_bytes(
        gov,
        &[12u8],
        vec![
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new(prop, false),
            AccountMeta::new(market, false),
        ],
    )
}

fn ix_execute_veto(
    gov: Address,
    realm: Address,
    veto_prop: Address,
    veto_market: Address,
    target_prop: Address,
) -> Instruction {
    Instruction::new_with_bytes(
        gov,
        &[13u8],
        vec![
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new_readonly(veto_prop, false),
            AccountMeta::new_readonly(veto_market, false),
            AccountMeta::new(target_prop, false),
        ],
    )
}

fn ix_redeem(
    op: u8,
    gov: Address,
    realm: Address,
    market: Address,
    owner: Address,
    dst: Address,
    mint: Address,
    vault: Address,
) -> Instruction {
    Instruction::new_with_bytes(
        gov,
        &[op],
        vec![
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new(market, false),
            AccountMeta::new(pos_pda(gov, market, owner), false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new(dst, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(vault_auth_pda(gov, realm), false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
    )
}

fn ix_redeem_lp(
    op: u8,
    gov: Address,
    realm: Address,
    market: Address,
    lp: Address,
    dst: Address,
    mint: Address,
    vault: Address,
) -> Instruction {
    Instruction::new_with_bytes(
        gov,
        &[op],
        vec![
            AccountMeta::new_readonly(realm, false),
            AccountMeta::new(market, false),
            AccountMeta::new_readonly(lp, true),
            AccountMeta::new(dst, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(vault_auth_pda(gov, realm), false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
    )
}

// Incentives instruction builders
fn ix_inc_init(
    inc: Address,
    cfg: Address,
    mint: Address,
    init_mint: u64,
    ramp: u64,
    terminal: u64,
    epoch_len: u64,
    delay: u64,
    max_targets: u64,
    gov: Address,
    realm: Address,
) -> Instruction {
    let mut data = vec![0u8];
    for v in [init_mint, ramp, terminal, epoch_len, delay, max_targets] {
        data.extend_from_slice(&v.to_le_bytes());
    }
    data.extend_from_slice(gov.as_ref());
    data.extend_from_slice(realm.as_ref());
    Instruction::new_with_bytes(
        inc,
        &data,
        vec![
            AccountMeta::new(cfg, true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(inc_mint_auth(inc, cfg), false),
        ],
    )
}

fn ix_inc_add_first(
    inc: Address,
    cfg: Address,
    payer: Address,
    target_key: Address,
    receipt_prog: Address,
    weight: u64,
    last: bool,
) -> Instruction {
    let mut data = vec![5u8, 0u8];
    data.extend_from_slice(receipt_prog.as_ref());
    data.extend_from_slice(&weight.to_le_bytes());
    data.push(u8::from(last));
    Instruction::new_with_bytes(
        inc,
        &data,
        vec![
            AccountMeta::new(cfg, true),
            AccountMeta::new(inc_target_pda(inc, cfg, target_key), false),
            AccountMeta::new(payer, true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            AccountMeta::new_readonly(target_key, false),
        ],
    )
}

fn ix_inc_apply_rate(inc: Address, cfg: Address, prop: Address, payer: Address) -> Instruction {
    Instruction::new_with_bytes(
        inc,
        &[4u8],
        vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new_readonly(prop, false),
            AccountMeta::new(inc_applied_pda(inc, cfg, prop), false),
            AccountMeta::new(payer, true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    )
}

fn ix_inc_veto_rate(inc: Address, cfg: Address, prop: Address) -> Instruction {
    Instruction::new_with_bytes(
        inc,
        &[8u8],
        vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new_readonly(prop, false),
        ],
    )
}

fn ix_inc_open_pool(inc: Address, cfg: Address, target: Address, payer: Address, epoch: u64) -> Instruction {
    let mut data = vec![1u8];
    data.extend_from_slice(&epoch.to_le_bytes());
    Instruction::new_with_bytes(
        inc,
        &data,
        vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new(target, false),
            AccountMeta::new(inc_pool_pda(inc, target, epoch), false),
            AccountMeta::new(payer, true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
    )
}

struct Env {
    svm: LiteSVM,
    gov: Address,
    inc: Address,
    payer: Keypair,
    realm: Address,
    cfg: Address,
    target_key: Address,
    base_mint: Address,
    quote_mint: Address,
    base_vault: Address,
    quote_vault: Address,
}

fn setup_env(period: u64, threshold_bps: u64) -> Env {
    let mut svm = mainnet_svm();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();

    let gov = Keypair::new().pubkey();
    let inc = Keypair::new().pubkey();
    svm.add_program(gov, &futarchy_elf()).expect("load futarchy_gov.so");
    svm.add_program(inc, &incentives_elf()).expect("load incentives_module.so");

    set_slot(&mut svm, 100);

    let cfg_kp = create_prog_acc_kp(&mut svm, &inc, 208);
    let base_mint = Keypair::new().pubkey();
    let quote_mint = Keypair::new().pubkey();
    let mint_auth = inc_mint_auth(inc, cfg_kp.pubkey());
    create_mint(&mut svm, base_mint, 6, 100_000_000, &mint_auth, None);
    create_mint(&mut svm, quote_mint, 6, 100_000_000, &Keypair::new().pubkey(), None);

    let realm_kp = create_prog_acc_kp(&mut svm, &gov, REALM_SIZE);
    let vauth = vault_auth_pda(gov, realm_kp.pubkey());
    let base_vault = create_tok_acc(&mut svm, &base_mint, &vauth, 0);
    let quote_vault = create_tok_acc(&mut svm, &quote_mint, &vauth, 0);

    send_ok(
        &mut svm,
        ix_init_realm(gov, realm_kp.pubkey(), base_mint, quote_mint, base_vault, quote_vault, period, threshold_bps),
        &payer,
        &[&payer, &realm_kp],
    );
    assert_eq!(read_u32(&svm, &realm_kp.pubkey(), 0), REALM_MAGIC);

    // Initialize unmodified IncentivesModule pointing at our Futarchy governance program & realm
    let target_key = Keypair::new().pubkey();
    let receipt_prog = Keypair::new().pubkey();
    send_ok(
        &mut svm,
        ix_inc_init(inc, cfg_kp.pubkey(), base_mint, 1_000_000, 0, 1_000_000, 100, 2, 8, gov, realm_kp.pubkey()),
        &payer,
        &[&payer, &cfg_kp],
    );
    send_ok(
        &mut svm,
        ix_inc_add_first(inc, cfg_kp.pubkey(), payer.pubkey(), target_key, receipt_prog, 10_000, true),
        &payer,
        &[&payer, &cfg_kp],
    );

    Env {
        svm,
        gov,
        inc,
        payer,
        realm: realm_kp.pubkey(),
        cfg: cfg_kp.pubkey(),
        target_key,
        base_mint,
        quote_mint,
        base_vault,
        quote_vault,
    }
}

#[test]
fn e2e_passing_futarchy_set_rate_and_incentives_mint() {
    let mut env = setup_env(50, 500); // 50-slot window (ends at slot 150 => epoch 0, activates at epoch 2!), 5% TWAP hurdle

    // Create SET_RATE(5000) proposal (id = 0) and open its Futarchy market
    let prop_kp = create_prog_acc_kp(&mut env.svm, &env.gov, PROP_SIZE);
    let prop = prop_kp.pubkey();
    send_ok(
        &mut env.svm,
        ix_create_proposal(env.gov, env.realm, prop, env.base_mint, SET_RATE, 0, 5000, Address::default(), Address::default()),
        &env.payer,
        &[&env.payer, &prop_kp],
    );
    assert_eq!(read_u32(&env.svm, &prop, 0), PROP_MAGIC);
    assert_eq!(read_u64(&env.svm, &prop, 40), 0); // proposalId == 0
    assert_eq!(read_u64(&env.svm, &env.realm, 152), 1); // nextProposalId == 1

    let mkt = market_pda(env.gov, env.realm, prop);
    send_ok(
        &mut env.svm,
        ix_open_market(env.gov, env.realm, prop, env.payer.pubkey()),
        &env.payer,
        &[&env.payer],
    );
    assert_eq!(read_u32(&env.svm, &mkt, 0), MKT_MAGIC);

    // Seed LP: 10M base, 10M quote (initial spot = 1.00 = 1_000_000)
    let lp_base = create_tok_acc(&mut env.svm, &env.base_mint, &env.payer.pubkey(), 10_000_000);
    let lp_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &env.payer.pubkey(), 10_000_000);
    send_ok(&mut env.svm, ix_seed_base(env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault, 10_000_000), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_seed_quote(env.gov, env.realm, mkt, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault, 10_000_000), &env.payer, &[&env.payer]);

    // Trader A opens position, deposits 5M quote, buys Pass Base (4M quote -> pushes Pass TWAP way > Fail TWAP)
    let trader_a = Keypair::new();
    env.svm.airdrop(&trader_a.pubkey(), 10_000_000_000).unwrap();
    let a_base = create_tok_acc(&mut env.svm, &env.base_mint, &trader_a.pubkey(), 0);
    let a_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &trader_a.pubkey(), 5_000_000);
    send_ok(&mut env.svm, ix_open_position(env.gov, mkt, trader_a.pubkey()), &trader_a, &[&trader_a]);
    let pos_a = pos_pda(env.gov, mkt, trader_a.pubkey());
    assert_eq!(read_u32(&env.svm, &pos_a, 0), POS_MAGIC);

    send_ok(&mut env.svm, ix_deposit(7, env.gov, env.realm, mkt, trader_a.pubkey(), a_quote, env.quote_mint, env.quote_vault, 5_000_000), &trader_a, &[&trader_a]);
    set_slot(&mut env.svm, 110);
    send_ok(&mut env.svm, ix_trade(10, env.gov, mkt, trader_a.pubkey(), 1, 4_000_000), &trader_a, &[&trader_a]);

    // Warp past endSlot (150) and finalize market permissionlessly (epoch 0 -> activate epoch 2)
    set_slot(&mut env.svm, 150);
    send_ok(&mut env.svm, ix_finalize(env.gov, env.realm, prop, mkt), &env.payer, &[&env.payer]);
    assert_eq!(read_u8(&env.svm, &mkt, 4), 1, "Pass outcome must win");
    assert_eq!(read_u8(&env.svm, &prop, 4), 1, "GovProposal.passed must be 1");
    let pass_twap = read_u64(&env.svm, &prop, 136);
    assert!(pass_twap > 1_050_000, "Pass TWAP ({pass_twap}) must beat 1.00 by >5%");

    // Unmodified IncentivesModule::ApplyRate accepts our Futarchy GovProposal!
    send_ok(&mut env.svm, ix_inc_apply_rate(env.inc, env.cfg, prop, env.payer.pubkey()), &env.payer, &[&env.payer]);
    assert_eq!(read_u64(&env.svm, &env.cfg, 168), 5000, "pendingMintBps == 5000");
    assert_eq!(read_u64(&env.svm, &env.cfg, 176), 2, "pendingMintActivateEpoch == 2");

    // Warp to Epoch 1 (slot 200): still at 100% (1_000_000) before delay elapses
    let target_pda = inc_target_pda(env.inc, env.cfg, env.target_key);
    set_slot(&mut env.svm, 200);
    send_ok(&mut env.svm, ix_inc_open_pool(env.inc, env.cfg, target_pda, env.payer.pubkey(), 1), &env.payer, &[&env.payer]);
    let pool1 = inc_pool_pda(env.inc, target_pda, 1);
    assert_eq!(read_u64(&env.svm, &pool1, 48), 1_000_000, "Epoch 1 cap must remain 100% (1_000_000)");

    // Warp to Epoch 2 (genesis=100, epochLen=100 -> slot 300 is epoch 2) and open pool
    set_slot(&mut env.svm, 300);
    send_ok(&mut env.svm, ix_inc_open_pool(env.inc, env.cfg, target_pda, env.payer.pubkey(), 2), &env.payer, &[&env.payer]);
    let pool2 = inc_pool_pda(env.inc, target_pda, 2);
    assert_eq!(read_u64(&env.svm, &pool2, 48), 500_000, "Epoch 2 cap must be exact 50% (500_000)");

    // Trader A and LP redeem 100% of winning Pass collateral 1:1 -> vaults return to EXACT 0
    send_ok(&mut env.svm, ix_redeem(14, env.gov, env.realm, mkt, trader_a.pubkey(), a_base, env.base_mint, env.base_vault), &trader_a, &[&trader_a]);
    send_ok(&mut env.svm, ix_redeem(15, env.gov, env.realm, mkt, trader_a.pubkey(), a_quote, env.quote_mint, env.quote_vault), &trader_a, &[&trader_a]);
    send_ok(&mut env.svm, ix_redeem_lp(16, env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_redeem_lp(17, env.gov, env.realm, mkt, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault), &env.payer, &[&env.payer]);

    assert_eq!(tok_balance(&env.svm, &env.base_vault), 0, "baseVault must drain to exact 0");
    assert_eq!(tok_balance(&env.svm, &env.quote_vault), 0, "quoteVault must drain to exact 0");
    assert_eq!(read_u64(&env.svm, &mkt, 184), 0, "totalBase == 0");
    assert_eq!(read_u64(&env.svm, &mkt, 192), 0, "totalQuote == 0");
    // Exact conservation between LP + Trader A
    assert_eq!(tok_balance(&env.svm, &lp_base) + tok_balance(&env.svm, &a_base), 10_000_000);
    assert_eq!(tok_balance(&env.svm, &lp_quote) + tok_balance(&env.svm, &a_quote), 15_000_000);
    println!("PASS e2e_passing_futarchy_set_rate_and_incentives_mint: pass_twap={pass_twap}, epoch2_cap=500000");
}

#[test]
fn e2e_failing_futarchy_proposal_and_fail_redemption() {
    let mut env = setup_env(100, 500);

    let prop_kp = create_prog_acc_kp(&mut env.svm, &env.gov, PROP_SIZE);
    let prop = prop_kp.pubkey();
    send_ok(
        &mut env.svm,
        ix_create_proposal(env.gov, env.realm, prop, env.base_mint, SET_RATE, 0, 2500, Address::default(), Address::default()),
        &env.payer,
        &[&env.payer, &prop_kp],
    );
    let mkt = market_pda(env.gov, env.realm, prop);
    send_ok(&mut env.svm, ix_open_market(env.gov, env.realm, prop, env.payer.pubkey()), &env.payer, &[&env.payer]);

    let lp_base = create_tok_acc(&mut env.svm, &env.base_mint, &env.payer.pubkey(), 10_000_000);
    let lp_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &env.payer.pubkey(), 10_000_000);
    send_ok(&mut env.svm, ix_seed_base(env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault, 10_000_000), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_seed_quote(env.gov, env.realm, mkt, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault, 10_000_000), &env.payer, &[&env.payer]);

    // Trader B pushes Fail TWAP above Pass TWAP
    let trader_b = Keypair::new();
    env.svm.airdrop(&trader_b.pubkey(), 10_000_000_000).unwrap();
    let b_base = create_tok_acc(&mut env.svm, &env.base_mint, &trader_b.pubkey(), 0);
    let b_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &trader_b.pubkey(), 5_000_000);
    send_ok(&mut env.svm, ix_open_position(env.gov, mkt, trader_b.pubkey()), &trader_b, &[&trader_b]);
    send_ok(&mut env.svm, ix_deposit(7, env.gov, env.realm, mkt, trader_b.pubkey(), b_quote, env.quote_mint, env.quote_vault, 5_000_000), &trader_b, &[&trader_b]);
    set_slot(&mut env.svm, 110);
    send_ok(&mut env.svm, ix_trade(11, env.gov, mkt, trader_b.pubkey(), 1, 4_000_000), &trader_b, &[&trader_b]);

    set_slot(&mut env.svm, 200);
    send_ok(&mut env.svm, ix_finalize(env.gov, env.realm, prop, mkt), &env.payer, &[&env.payer]);
    assert_eq!(read_u8(&env.svm, &mkt, 4), 2, "Fail outcome must win");
    assert_eq!(read_u8(&env.svm, &prop, 4), 0, "GovProposal.passed must stay 0");

    // Unmodified IncentivesModule::ApplyRate MUST reject failed proposal!
    send_err(&mut env.svm, ix_inc_apply_rate(env.inc, env.cfg, prop, env.payer.pubkey()), &env.payer, &[&env.payer]);

    // Fail-side trader & LP redeem 100% 1:1 -> vaults return to exact 0
    send_ok(&mut env.svm, ix_redeem(14, env.gov, env.realm, mkt, trader_b.pubkey(), b_base, env.base_mint, env.base_vault), &trader_b, &[&trader_b]);
    send_ok(&mut env.svm, ix_redeem(15, env.gov, env.realm, mkt, trader_b.pubkey(), b_quote, env.quote_mint, env.quote_vault), &trader_b, &[&trader_b]);
    send_ok(&mut env.svm, ix_redeem_lp(16, env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_redeem_lp(17, env.gov, env.realm, mkt, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault), &env.payer, &[&env.payer]);

    assert_eq!(tok_balance(&env.svm, &env.base_vault), 0);
    assert_eq!(tok_balance(&env.svm, &env.quote_vault), 0);
    assert_eq!(read_u64(&env.svm, &mkt, 184), 0);
    assert_eq!(read_u64(&env.svm, &mkt, 192), 0);
    println!("PASS e2e_failing_futarchy_proposal_and_fail_redemption");
}

#[test]
fn e2e_futarchy_veto_cancels_pending_incentives_rate() {
    let mut env = setup_env(40, 500); // short 40-slot trading windows so veto finishes before epoch 2

    // 1. Pass SET_RATE(2000) proposal (id = 0)
    let prop0_kp = create_prog_acc_kp(&mut env.svm, &env.gov, PROP_SIZE);
    let prop0 = prop0_kp.pubkey();
    send_ok(
        &mut env.svm,
        ix_create_proposal(env.gov, env.realm, prop0, env.base_mint, SET_RATE, 0, 2000, Address::default(), Address::default()),
        &env.payer,
        &[&env.payer, &prop0_kp],
    );
    let mkt0 = market_pda(env.gov, env.realm, prop0);
    send_ok(&mut env.svm, ix_open_market(env.gov, env.realm, prop0, env.payer.pubkey()), &env.payer, &[&env.payer]);
    let lp_base = create_tok_acc(&mut env.svm, &env.base_mint, &env.payer.pubkey(), 20_000_000);
    let lp_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &env.payer.pubkey(), 20_000_000);
    send_ok(&mut env.svm, ix_seed_base(env.gov, env.realm, mkt0, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault, 10_000_000), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_seed_quote(env.gov, env.realm, mkt0, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault, 10_000_000), &env.payer, &[&env.payer]);

    let trader = Keypair::new();
    env.svm.airdrop(&trader.pubkey(), 10_000_000_000).unwrap();
    let t_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &trader.pubkey(), 10_000_000);
    send_ok(&mut env.svm, ix_open_position(env.gov, mkt0, trader.pubkey()), &trader, &[&trader]);
    send_ok(&mut env.svm, ix_deposit(7, env.gov, env.realm, mkt0, trader.pubkey(), t_quote, env.quote_mint, env.quote_vault, 5_000_000), &trader, &[&trader]);
    set_slot(&mut env.svm, 105);
    send_ok(&mut env.svm, ix_trade(10, env.gov, mkt0, trader.pubkey(), 1, 4_000_000), &trader, &[&trader]);
    set_slot(&mut env.svm, 140);
    send_ok(&mut env.svm, ix_finalize(env.gov, env.realm, prop0, mkt0), &env.payer, &[&env.payer]);
    assert_eq!(read_u8(&env.svm, &prop0, 4), 1);

    // Apply in unmodified IncentivesModule (slot 140 => epoch 0, activates at epoch 2)
    send_ok(&mut env.svm, ix_inc_apply_rate(env.inc, env.cfg, prop0, env.payer.pubkey()), &env.payer, &[&env.payer]);
    assert_eq!(read_u64(&env.svm, &env.cfg, 168), 2000);

    // 2. Open VETO proposal (id = 1, actionKind = 3, targetKey = prop0, newValue = 0)
    let veto_kp = create_prog_acc_kp(&mut env.svm, &env.gov, PROP_SIZE);
    let veto_prop = veto_kp.pubkey();
    send_ok(
        &mut env.svm,
        ix_create_proposal(env.gov, env.realm, veto_prop, env.base_mint, VETO, 0, 0, prop0, Address::default()),
        &env.payer,
        &[&env.payer, &veto_kp],
    );
    assert_eq!(read_u64(&env.svm, &veto_prop, 40), 1); // monotonic proposalId == 1
    let mkt_v = market_pda(env.gov, env.realm, veto_prop);
    send_ok(&mut env.svm, ix_open_market(env.gov, env.realm, veto_prop, env.payer.pubkey()), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_seed_base(env.gov, env.realm, mkt_v, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault, 10_000_000), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_seed_quote(env.gov, env.realm, mkt_v, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault, 10_000_000), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_open_position(env.gov, mkt_v, trader.pubkey()), &trader, &[&trader]);
    send_ok(&mut env.svm, ix_deposit(7, env.gov, env.realm, mkt_v, trader.pubkey(), t_quote, env.quote_mint, env.quote_vault, 5_000_000), &trader, &[&trader]);
    set_slot(&mut env.svm, 145);
    send_ok(&mut env.svm, ix_trade(10, env.gov, mkt_v, trader.pubkey(), 1, 4_000_000), &trader, &[&trader]);
    set_slot(&mut env.svm, 180);

    // Mismatched/premature ExecuteVeto must fail before finalization
    send_err(&mut env.svm, ix_execute_veto(env.gov, env.realm, veto_prop, mkt_v, prop0), &env.payer, &[&env.payer]);
    env.svm.expire_blockhash();

    send_ok(&mut env.svm, ix_finalize(env.gov, env.realm, veto_prop, mkt_v), &env.payer, &[&env.payer]);
    assert_eq!(read_u8(&env.svm, &veto_prop, 4), 1);

    // ExecuteVeto marks prop0.passed == 2
    env.svm.expire_blockhash();
    send_ok(&mut env.svm, ix_execute_veto(env.gov, env.realm, veto_prop, mkt_v, prop0), &env.payer, &[&env.payer]);
    assert_eq!(read_u8(&env.svm, &prop0, 4), 2, "prop0.passed must be 2 (vetoed)");

    // Unmodified IncentivesModule::VetoRate clears pending rate cleanly!
    send_ok(&mut env.svm, ix_inc_veto_rate(env.inc, env.cfg, prop0), &env.payer, &[&env.payer]);
    assert_eq!(read_u64(&env.svm, &env.cfg, 168), 0, "pendingMintBps cleared");
    assert_eq!(read_u64(&env.svm, &env.cfg, 176), 0, "pendingMintActivateEpoch cleared");
    assert_eq!(read_u64(&env.svm, &env.cfg, 192), 0, "pendingMintPropId cleared");
    println!("PASS e2e_futarchy_veto_cancels_pending_incentives_rate");
}

#[test]
fn split_merge_and_negative_security_controls() {
    let mut env = setup_env(100, 500);

    // Reject InitRealm with freeze authority present
    let frozen_mint = Keypair::new().pubkey();
    let bad_realm = create_prog_acc_kp(&mut env.svm, &env.gov, REALM_SIZE);
    let bad_vauth = vault_auth_pda(env.gov, bad_realm.pubkey());
    let fa = Keypair::new().pubkey();
    create_mint(&mut env.svm, frozen_mint, 6, 1_000, &fa, Some(&fa));
    let bv = create_tok_acc(&mut env.svm, &frozen_mint, &bad_vauth, 0);
    let qv = create_tok_acc(&mut env.svm, &env.quote_mint, &bad_vauth, 0);
    send_err(
        &mut env.svm,
        ix_init_realm(env.gov, bad_realm.pubkey(), frozen_mint, env.quote_mint, bv, qv, 100, 500),
        &env.payer,
        &[&env.payer, &bad_realm],
    );

    // Reject InitRealm with wrapped SOL mint
    let bad_realm2 = create_prog_acc_kp(&mut env.svm, &env.gov, REALM_SIZE);
    let bad_vauth2 = vault_auth_pda(env.gov, bad_realm2.pubkey());
    create_mint(&mut env.svm, NATIVE_MINT, 9, 0, &fa, None);
    let wv = create_tok_acc(&mut env.svm, &NATIVE_MINT, &bad_vauth2, 0);
    let qv2 = create_tok_acc(&mut env.svm, &env.quote_mint, &bad_vauth2, 0);
    send_err(
        &mut env.svm,
        ix_init_realm(env.gov, bad_realm2.pubkey(), NATIVE_MINT, env.quote_mint, wv, qv2, 100, 500),
        &env.payer,
        &[&env.payer, &bad_realm2],
    );

    // Setup open market
    let prop_kp = create_prog_acc_kp(&mut env.svm, &env.gov, PROP_SIZE);
    let prop = prop_kp.pubkey();
    send_ok(
        &mut env.svm,
        ix_create_proposal(env.gov, env.realm, prop, env.base_mint, SET_RATE, 0, 5000, Address::default(), Address::default()),
        &env.payer,
        &[&env.payer, &prop_kp],
    );
    let mkt = market_pda(env.gov, env.realm, prop);
    send_ok(&mut env.svm, ix_open_market(env.gov, env.realm, prop, env.payer.pubkey()), &env.payer, &[&env.payer]);

    let lp_base = create_tok_acc(&mut env.svm, &env.base_mint, &env.payer.pubkey(), 10_000_000);
    let lp_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &env.payer.pubkey(), 10_000_000);
    send_ok(&mut env.svm, ix_seed_base(env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault, 1_000_000), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_seed_quote(env.gov, env.realm, mkt, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault, 1_000_000), &env.payer, &[&env.payer]);

    let trader = Keypair::new();
    let attacker = Keypair::new();
    env.svm.airdrop(&trader.pubkey(), 10_000_000_000).unwrap();
    env.svm.airdrop(&attacker.pubkey(), 10_000_000_000).unwrap();
    let t_base = create_tok_acc(&mut env.svm, &env.base_mint, &trader.pubkey(), 500_000);
    let t_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &trader.pubkey(), 500_000);
    send_ok(&mut env.svm, ix_open_position(env.gov, mkt, trader.pubkey()), &trader, &[&trader]);

    // Pre-settlement Deposit + Merge round-trip
    send_ok(&mut env.svm, ix_deposit(6, env.gov, env.realm, mkt, trader.pubkey(), t_base, env.base_mint, env.base_vault, 500_000), &trader, &[&trader]);
    send_ok(&mut env.svm, ix_deposit(7, env.gov, env.realm, mkt, trader.pubkey(), t_quote, env.quote_mint, env.quote_vault, 500_000), &trader, &[&trader]);
    assert_eq!(tok_balance(&env.svm, &t_base), 0);
    assert_eq!(tok_balance(&env.svm, &t_quote), 0);

    // Wrong signer on MergeBase must fail
    let mut bad_merge = ix_merge(8, env.gov, env.realm, mkt, trader.pubkey(), t_base, env.base_mint, env.base_vault, 500_000);
    bad_merge.accounts[3] = AccountMeta::new_readonly(attacker.pubkey(), true);
    send_err(&mut env.svm, bad_merge, &attacker, &[&attacker]);

    send_ok(&mut env.svm, ix_merge(8, env.gov, env.realm, mkt, trader.pubkey(), t_base, env.base_mint, env.base_vault, 500_000), &trader, &[&trader]);
    send_ok(&mut env.svm, ix_merge(9, env.gov, env.realm, mkt, trader.pubkey(), t_quote, env.quote_mint, env.quote_vault, 500_000), &trader, &[&trader]);
    assert_eq!(tok_balance(&env.svm, &t_base), 500_000);
    assert_eq!(tok_balance(&env.svm, &t_quote), 500_000);

    // Reject early FinalizeMarket
    set_slot(&mut env.svm, 150);
    send_err(&mut env.svm, ix_finalize(env.gov, env.realm, prop, mkt), &env.payer, &[&env.payer]);

    // Warp to endSlot: reject zero-amount deposit and trading after endSlot
    set_slot(&mut env.svm, 200);
    send_err(&mut env.svm, ix_deposit(6, env.gov, env.realm, mkt, trader.pubkey(), t_base, env.base_mint, env.base_vault, 0), &trader, &[&trader]);
    send_err(&mut env.svm, ix_trade(10, env.gov, mkt, trader.pubkey(), 0, 100), &trader, &[&trader]);
    send_err(&mut env.svm, ix_trade(11, env.gov, mkt, trader.pubkey(), 1, 100), &trader, &[&trader]);

    // Finalize (tie => Fail wins since threshold > 0)
    send_ok(&mut env.svm, ix_finalize(env.gov, env.realm, prop, mkt), &env.payer, &[&env.payer]);
    assert_eq!(read_u8(&env.svm, &mkt, 4), 2);

    // Wrong signer on RedeemLpBase must fail
    let mut bad_redeem = ix_redeem_lp(16, env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault);
    bad_redeem.accounts[2] = AccountMeta::new_readonly(attacker.pubkey(), true);
    send_err(&mut env.svm, bad_redeem, &attacker, &[&attacker]);

    // Valid LP redeem succeeds, double-redeem MUST fail!
    send_ok(&mut env.svm, ix_redeem_lp(16, env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault), &env.payer, &[&env.payer]);
    send_err(&mut env.svm, ix_redeem_lp(16, env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_redeem_lp(17, env.gov, env.realm, mkt, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault), &env.payer, &[&env.payer]);
    send_err(&mut env.svm, ix_redeem_lp(17, env.gov, env.realm, mkt, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault), &env.payer, &[&env.payer]);
    assert_eq!(tok_balance(&env.svm, &env.base_vault), 0);
    assert_eq!(tok_balance(&env.svm, &env.quote_vault), 0);
    println!("PASS split_merge_and_negative_security_controls");
}

#[test]
fn test_half_seeded_market_recovers_lp_funds() {
    let mut env = setup_env(100, 500);

    let prop_kp = create_prog_acc_kp(&mut env.svm, &env.gov, PROP_SIZE);
    let prop = prop_kp.pubkey();
    send_ok(
        &mut env.svm,
        ix_create_proposal(env.gov, env.realm, prop, env.base_mint, SET_RATE, 0, 5000, Address::default(), Address::default()),
        &env.payer,
        &[&env.payer, &prop_kp],
    );
    let mkt = market_pda(env.gov, env.realm, prop);
    send_ok(&mut env.svm, ix_open_market(env.gov, env.realm, prop, env.payer.pubkey()), &env.payer, &[&env.payer]);

    // Seed ONLY base (never call SeedQuote)
    let lp_base = create_tok_acc(&mut env.svm, &env.base_mint, &env.payer.pubkey(), 7_500_000);
    send_ok(&mut env.svm, ix_seed_base(env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault, 7_500_000), &env.payer, &[&env.payer]);
    assert_eq!(tok_balance(&env.svm, &env.base_vault), 7_500_000);

    // Also let an early depositor deposit base before endSlot
    let trader = Keypair::new();
    env.svm.airdrop(&trader.pubkey(), 10_000_000_000).unwrap();
    let t_base = create_tok_acc(&mut env.svm, &env.base_mint, &trader.pubkey(), 2_500_000);
    send_ok(&mut env.svm, ix_open_position(env.gov, mkt, trader.pubkey()), &trader, &[&trader]);
    send_ok(&mut env.svm, ix_deposit(6, env.gov, env.realm, mkt, trader.pubkey(), t_base, env.base_mint, env.base_vault, 2_500_000), &trader, &[&trader]);
    assert_eq!(tok_balance(&env.svm, &env.base_vault), 10_000_000);

    // Warp past endSlot (200) -> SeedQuote rejected, FinalizeMarket MUST succeed with outcome=2, passed=0
    set_slot(&mut env.svm, 200);
    send_ok(&mut env.svm, ix_finalize(env.gov, env.realm, prop, mkt), &env.payer, &[&env.payer]);
    assert_eq!(read_u8(&env.svm, &mkt, 4), 2, "half-seeded market must finalize to OUTCOME_FAIL (2)");
    assert_eq!(read_u8(&env.svm, &prop, 4), 0, "GovProposal.passed must be 0");
    assert_eq!(read_u64(&env.svm, &prop, 128), 0, "snapshotSupply must be 0");
    assert_eq!(read_u64(&env.svm, &prop, 136), 0, "yesVotes must be 0");

    // LP and early depositor both recover 100% of their tokens
    send_ok(&mut env.svm, ix_redeem_lp(16, env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_redeem(14, env.gov, env.realm, mkt, trader.pubkey(), t_base, env.base_mint, env.base_vault), &trader, &[&trader]);
    assert_eq!(tok_balance(&env.svm, &lp_base), 7_500_000);
    assert_eq!(tok_balance(&env.svm, &t_base), 2_500_000);
    assert_eq!(tok_balance(&env.svm, &env.base_vault), 0);
    assert_eq!(read_u64(&env.svm, &mkt, 184), 0);
    println!("PASS test_half_seeded_market_recovers_lp_funds");
}

#[test]
fn test_extreme_price_skew_twap_clamped_no_overflow() {
    // Reject period > MAX_TRADING_PERIOD (10_000_000) in InitRealm
    let mut env = setup_env(10_000, 500);
    let bad_realm = create_prog_acc_kp(&mut env.svm, &env.gov, REALM_SIZE);
    let bad_vauth = vault_auth_pda(env.gov, bad_realm.pubkey());
    let bv = create_tok_acc(&mut env.svm, &env.base_mint, &bad_vauth, 0);
    let qv = create_tok_acc(&mut env.svm, &env.quote_mint, &bad_vauth, 0);
    send_err(
        &mut env.svm,
        ix_init_realm(env.gov, bad_realm.pubkey(), env.base_mint, env.quote_mint, bv, qv, 10_000_001, 500),
        &env.payer,
        &[&env.payer, &bad_realm],
    );

    let prop_kp = create_prog_acc_kp(&mut env.svm, &env.gov, PROP_SIZE);
    let prop = prop_kp.pubkey();
    send_ok(
        &mut env.svm,
        ix_create_proposal(env.gov, env.realm, prop, env.base_mint, SET_RATE, 0, 5000, Address::default(), Address::default()),
        &env.payer,
        &[&env.payer, &prop_kp],
    );
    let mkt = market_pda(env.gov, env.realm, prop);
    send_ok(&mut env.svm, ix_open_market(env.gov, env.realm, prop, env.payer.pubkey()), &env.payer, &[&env.payer]);

    // Seed small base (1_000) and quote (1_000_000)
    let lp_base = create_tok_acc(&mut env.svm, &env.base_mint, &env.payer.pubkey(), 1_000);
    let lp_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &env.payer.pubkey(), 1_000_000);
    send_ok(&mut env.svm, ix_seed_base(env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault, 1_000), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_seed_quote(env.gov, env.realm, mkt, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault, 1_000_000), &env.payer, &[&env.payer]);

    // Trader drains passBase all the way down to 1 against ~10^12 passQuote!
    // Unclamped passPrice = ~10^18, so over 9_990 slots unclamped dt * passPrice ≈ 10^22 >> u64::MAX!
    let whale = Keypair::new();
    env.svm.airdrop(&whale.pubkey(), 10_000_000_000).unwrap();
    let w_base = create_tok_acc(&mut env.svm, &env.base_mint, &whale.pubkey(), 0);
    let w_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &whale.pubkey(), 999_000_000_000);
    send_ok(&mut env.svm, ix_open_position(env.gov, mkt, whale.pubkey()), &whale, &[&whale]);
    send_ok(&mut env.svm, ix_deposit(7, env.gov, env.realm, mkt, whale.pubkey(), w_quote, env.quote_mint, env.quote_vault, 999_000_000_000), &whale, &[&whale]);
    set_slot(&mut env.svm, 110);
    send_ok(&mut env.svm, ix_trade(10, env.gov, mkt, whale.pubkey(), 1, 999_000_000_000), &whale, &[&whale]);
    assert_eq!(read_u64(&env.svm, &mkt, 136), 1, "passBase drained to 1");

    // Warp to endSlot (10_100) and finalize: MUST succeed cleanly without overflow!
    set_slot(&mut env.svm, 10_100);
    send_ok(&mut env.svm, ix_finalize(env.gov, env.realm, prop, mkt), &env.payer, &[&env.payer]);
    assert_eq!(read_u8(&env.svm, &mkt, 4), 1, "Pass outcome wins");
    let pass_twap = read_u64(&env.svm, &prop, 136);
    assert!(pass_twap <= 100_000_000_000, "pass_twap ({pass_twap}) must be <= MAX_TWAP_PRICE (1e11)");

    // Full redemption drains both vaults to exact 0
    send_ok(&mut env.svm, ix_redeem(14, env.gov, env.realm, mkt, whale.pubkey(), w_base, env.base_mint, env.base_vault), &whale, &[&whale]);
    send_ok(&mut env.svm, ix_redeem_lp(16, env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_redeem_lp(17, env.gov, env.realm, mkt, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault), &env.payer, &[&env.payer]);
    assert_eq!(tok_balance(&env.svm, &env.base_vault), 0);
    assert_eq!(tok_balance(&env.svm, &env.quote_vault), 0);
    println!("PASS test_extreme_price_skew_twap_clamped_no_overflow: pass_twap={pass_twap}");
}

#[test]
fn test_dst_vault_aliasing_rejected() {
    let mut env = setup_env(100, 500);

    let prop_kp = create_prog_acc_kp(&mut env.svm, &env.gov, PROP_SIZE);
    let prop = prop_kp.pubkey();
    send_ok(
        &mut env.svm,
        ix_create_proposal(env.gov, env.realm, prop, env.base_mint, SET_RATE, 0, 5000, Address::default(), Address::default()),
        &env.payer,
        &[&env.payer, &prop_kp],
    );
    let mkt = market_pda(env.gov, env.realm, prop);
    send_ok(&mut env.svm, ix_open_market(env.gov, env.realm, prop, env.payer.pubkey()), &env.payer, &[&env.payer]);

    let lp_base = create_tok_acc(&mut env.svm, &env.base_mint, &env.payer.pubkey(), 1_000_000);
    let lp_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &env.payer.pubkey(), 1_000_000);
    send_ok(&mut env.svm, ix_seed_base(env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault, 1_000_000), &env.payer, &[&env.payer]);
    send_ok(&mut env.svm, ix_seed_quote(env.gov, env.realm, mkt, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault, 1_000_000), &env.payer, &[&env.payer]);

    let trader = Keypair::new();
    env.svm.airdrop(&trader.pubkey(), 10_000_000_000).unwrap();
    let t_base = create_tok_acc(&mut env.svm, &env.base_mint, &trader.pubkey(), 500_000);
    send_ok(&mut env.svm, ix_open_position(env.gov, mkt, trader.pubkey()), &trader, &[&trader]);
    send_ok(&mut env.svm, ix_deposit(6, env.gov, env.realm, mkt, trader.pubkey(), t_base, env.base_mint, env.base_vault, 500_000), &trader, &[&trader]);

    // MergeBase with dstBase == baseVault MUST fail with Custom(800) (FErr.aliased)
    let err_merge = send_tx(
        &mut env.svm,
        ix_merge(8, env.gov, env.realm, mkt, trader.pubkey(), env.base_vault, env.base_mint, env.base_vault, 500_000),
        &trader,
        &[&trader],
    )
    .expect_err("MergeBase with dstBase == baseVault must be rejected");
    assert!(err_merge.contains("Custom(800)"), "expected Custom(800) aliased, got {err_merge}");

    // Finalize and test RedeemBase with dstBase == baseVault MUST fail with Custom(800)
    set_slot(&mut env.svm, 200);
    send_ok(&mut env.svm, ix_finalize(env.gov, env.realm, prop, mkt), &env.payer, &[&env.payer]);

    let err_redeem = send_tx(
        &mut env.svm,
        ix_redeem(14, env.gov, env.realm, mkt, trader.pubkey(), env.base_vault, env.base_mint, env.base_vault),
        &trader,
        &[&trader],
    )
    .expect_err("RedeemBase with dstBase == baseVault must be rejected");
    assert!(err_redeem.contains("Custom(800)"), "expected Custom(800) aliased, got {err_redeem}");

    // Valid RedeemLpBase with dstBase == baseVault MUST fail with Custom(800)
    let err_redeem_lp = send_tx(
        &mut env.svm,
        ix_redeem_lp(16, env.gov, env.realm, mkt, env.payer.pubkey(), env.base_vault, env.base_mint, env.base_vault),
        &env.payer,
        &[&env.payer],
    )
    .expect_err("RedeemLpBase with dstBase == baseVault must be rejected");
    assert!(err_redeem_lp.contains("Custom(800)"), "expected Custom(800) aliased, got {err_redeem_lp}");

    // Legitimate non-aliased redemptions still succeed cleanly
    send_ok(&mut env.svm, ix_redeem(14, env.gov, env.realm, mkt, trader.pubkey(), t_base, env.base_mint, env.base_vault), &trader, &[&trader]);
    send_ok(&mut env.svm, ix_redeem_lp(16, env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault), &env.payer, &[&env.payer]);
    assert_eq!(tok_balance(&env.svm, &env.base_vault), 0);
    println!("PASS test_dst_vault_aliasing_rejected");
}

fn send_cu(svm: &mut LiteSVM, ix: Instruction, payer: &Keypair, signers: &[&Keypair]) -> u64 {
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, svm.latest_blockhash());
    match svm.send_transaction(tx) {
        Ok(meta) => meta.compute_units_consumed,
        Err(e) => panic!("expected tx ok, got error: {:?}", e.err),
    }
}

fn ix_inc_add_target(
    inc: Address,
    cfg: Address,
    prop: Address,
    payer: Address,
    rewarded: Address,
) -> Instruction {
    Instruction::new_with_bytes(
        inc,
        &[9u8],
        vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new_readonly(prop, false),
            AccountMeta::new(payer, true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            AccountMeta::new(inc_target_pda(inc, cfg, rewarded), false),
            AccountMeta::new_readonly(rewarded, false),
        ],
    )
}

fn ix_inc_apply_weight(
    inc: Address,
    cfg: Address,
    prop: Address,
    payer: Address,
    target: Address,
) -> Instruction {
    Instruction::new_with_bytes(
        inc,
        &[12u8],
        vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new_readonly(prop, false),
            AccountMeta::new(inc_applied_pda(inc, cfg, prop), false),
            AccountMeta::new(payer, true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            AccountMeta::new(target, false),
        ],
    )
}

fn ix_inc_veto_add(
    inc: Address,
    cfg: Address,
    prop: Address,
    target: Address,
    payer: Address,
) -> Instruction {
    Instruction::new_with_bytes(
        inc,
        &[11u8],
        vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new_readonly(prop, false),
            AccountMeta::new(target, false),
            AccountMeta::new(payer, false),
        ],
    )
}

#[test]
fn bench_all_18_ops_compute_units() {
    let mut env = mainnet_svm();
    let payer = Keypair::new();
    env.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    let gov = Keypair::new().pubkey();
    env.add_program(gov, &futarchy_elf()).unwrap();

    let base_mint = Keypair::new().pubkey();
    let quote_mint = Keypair::new().pubkey();
    let mint_auth = Keypair::new().pubkey();
    create_mint(&mut env, base_mint, 6, 100_000_000_000, &mint_auth, None);
    create_mint(&mut env, quote_mint, 6, 100_000_000_000, &mint_auth, None);

    let realm_kp = create_prog_acc_kp(&mut env, &gov, REALM_SIZE);
    let realm = realm_kp.pubkey();
    let vauth = vault_auth_pda(gov, realm);
    let base_vault = create_tok_acc(&mut env, &base_mint, &vauth, 0);
    let quote_vault = create_tok_acc(&mut env, &quote_mint, &vauth, 0);

    set_slot(&mut env, 100);
    let mut cus: Vec<(u8, &'static str, u8, u64)> = Vec::new();

    // Op 0: InitRealm
    let cu = send_cu(
        &mut env,
        ix_init_realm(gov, realm, base_mint, quote_mint, base_vault, quote_vault, 100, 500),
        &payer,
        &[&payer, &realm_kp],
    );
    cus.push((0, "InitRealm", 0, cu));

    // Op 1: CreateProposal (target SET_RATE proposal)
    let prop_kp = create_prog_acc_kp(&mut env, &gov, PROP_SIZE);
    let prop = prop_kp.pubkey();
    let cu = send_cu(
        &mut env,
        ix_create_proposal(gov, realm, prop, base_mint, SET_RATE, 0, 5000, Address::default(), Address::default()),
        &payer,
        &[&payer, &prop_kp],
    );
    cus.push((1, "CreateProposal", 0, cu));

    // Op 2: OpenMarket
    let mkt = market_pda(gov, realm, prop);
    let cu = send_cu(&mut env, ix_open_market(gov, realm, prop, payer.pubkey()), &payer, &[&payer]);
    cus.push((2, "OpenMarket", 1, cu));

    // Op 3: SeedBase & Op 4: SeedQuote
    let lp_base = create_tok_acc(&mut env, &base_mint, &payer.pubkey(), 10_000_000);
    let lp_quote = create_tok_acc(&mut env, &quote_mint, &payer.pubkey(), 10_000_000);
    let cu = send_cu(&mut env, ix_seed_base(gov, realm, mkt, payer.pubkey(), lp_base, base_mint, base_vault, 1_000_000), &payer, &[&payer]);
    cus.push((3, "SeedBase", 1, cu));
    let cu = send_cu(&mut env, ix_seed_quote(gov, realm, mkt, payer.pubkey(), lp_quote, quote_mint, quote_vault, 1_000_000), &payer, &[&payer]);
    cus.push((4, "SeedQuote", 1, cu));

    // Op 5: OpenPosition
    let trader = Keypair::new();
    env.airdrop(&trader.pubkey(), 10_000_000_000).unwrap();
    let t_base = create_tok_acc(&mut env, &base_mint, &trader.pubkey(), 5_000_000);
    let t_quote = create_tok_acc(&mut env, &quote_mint, &trader.pubkey(), 5_000_000);
    let cu = send_cu(&mut env, ix_open_position(gov, mkt, trader.pubkey()), &trader, &[&trader]);
    cus.push((5, "OpenPosition", 1, cu));

    // Op 6: DepositBase & Op 7: DepositQuote
    let cu = send_cu(&mut env, ix_deposit(6, gov, realm, mkt, trader.pubkey(), t_base, base_mint, base_vault, 1_000_000), &trader, &[&trader]);
    cus.push((6, "DepositBase", 1, cu));
    let cu = send_cu(&mut env, ix_deposit(7, gov, realm, mkt, trader.pubkey(), t_quote, quote_mint, quote_vault, 1_000_000), &trader, &[&trader]);
    cus.push((7, "DepositQuote", 1, cu));

    // Op 8: MergeBase & Op 9: MergeQuote
    let cu = send_cu(&mut env, ix_merge(8, gov, realm, mkt, trader.pubkey(), t_base, base_mint, base_vault, 200_000), &trader, &[&trader]);
    cus.push((8, "MergeBase", 1, cu));
    let cu = send_cu(&mut env, ix_merge(9, gov, realm, mkt, trader.pubkey(), t_quote, quote_mint, quote_vault, 200_000), &trader, &[&trader]);
    cus.push((9, "MergeQuote", 1, cu));

    // Op 10: TradePass & Op 11: TradeFail
    set_slot(&mut env, 110);
    let cu = send_cu(&mut env, ix_trade(10, gov, mkt, trader.pubkey(), 1, 500_000), &trader, &[&trader]);
    cus.push((10, "TradePass", 0, cu));
    let cu = send_cu(&mut env, ix_trade(11, gov, mkt, trader.pubkey(), 1, 100_000), &trader, &[&trader]);
    cus.push((11, "TradeFail", 0, cu));

    // Op 12: FinalizeMarket
    set_slot(&mut env, 200);
    let cu = send_cu(&mut env, ix_finalize(gov, realm, prop, mkt), &payer, &[&payer]);
    cus.push((12, "FinalizeMarket", 0, cu));
    assert_eq!(read_u8(&env, &prop, 4), 1, "target proposal must pass");

    // Op 14: RedeemBase, Op 15: RedeemQuote, Op 16: RedeemLpBase, Op 17: RedeemLpQuote
    let cu = send_cu(&mut env, ix_redeem(14, gov, realm, mkt, trader.pubkey(), t_base, base_mint, base_vault), &trader, &[&trader]);
    cus.push((14, "RedeemBase", 1, cu));
    let cu = send_cu(&mut env, ix_redeem(15, gov, realm, mkt, trader.pubkey(), t_quote, quote_mint, quote_vault), &trader, &[&trader]);
    cus.push((15, "RedeemQuote", 1, cu));
    let cu = send_cu(&mut env, ix_redeem_lp(16, gov, realm, mkt, payer.pubkey(), lp_base, base_mint, base_vault), &payer, &[&payer]);
    cus.push((16, "RedeemLpBase", 1, cu));
    let cu = send_cu(&mut env, ix_redeem_lp(17, gov, realm, mkt, payer.pubkey(), lp_quote, quote_mint, quote_vault), &payer, &[&payer]);
    cus.push((17, "RedeemLpQuote", 1, cu));

    // Pass a VETO proposal targeting prop to measure Op 13: ExecuteVeto
    let vprop_kp = create_prog_acc_kp(&mut env, &gov, PROP_SIZE);
    let vprop = vprop_kp.pubkey();
    send_ok(&mut env, ix_create_proposal(gov, realm, vprop, base_mint, VETO, 0, 0, prop, Address::default()), &payer, &[&payer, &vprop_kp]);
    let vmkt = market_pda(gov, realm, vprop);
    send_ok(&mut env, ix_open_market(gov, realm, vprop, payer.pubkey()), &payer, &[&payer]);
    send_ok(&mut env, ix_seed_base(gov, realm, vmkt, payer.pubkey(), lp_base, base_mint, base_vault, 1_000_000), &payer, &[&payer]);
    send_ok(&mut env, ix_seed_quote(gov, realm, vmkt, payer.pubkey(), lp_quote, quote_mint, quote_vault, 1_000_000), &payer, &[&payer]);
    send_ok(&mut env, ix_open_position(gov, vmkt, trader.pubkey()), &trader, &[&trader]);
    send_ok(&mut env, ix_deposit(7, gov, realm, vmkt, trader.pubkey(), t_quote, quote_mint, quote_vault, 500_000), &trader, &[&trader]);
    set_slot(&mut env, 210);
    send_ok(&mut env, ix_trade(10, gov, vmkt, trader.pubkey(), 1, 500_000), &trader, &[&trader]);
    set_slot(&mut env, 300);
    send_ok(&mut env, ix_finalize(gov, realm, vprop, vmkt), &payer, &[&payer]);
    assert_eq!(read_u8(&env, &vprop, 4), 1, "veto proposal must pass");
    let cu = send_cu(&mut env, ix_execute_veto(gov, realm, vprop, vmkt, prop), &payer, &[&payer]);
    cus.push((13, "ExecuteVeto", 0, cu));
    assert_eq!(read_u8(&env, &prop, 4), 2, "target proposal must be vetoed");

    cus.sort_by_key(|(op, _, _, _)| *op);
    assert_eq!(cus.len(), 18, "must benchmark all 18 ops");
    println!("\n=== futarchy_gov.so LiteSVM Compute Units (sigverify=true) ===");
    println!("{:<4} {:<16} {:<5} {:>10}", "Op", "Instruction", "CPIs", "CU");
    for (op, name, cpis, cu) in &cus {
        println!("{:<4} {:<16} {:<5} {:>10}", op, name, cpis, cu);
    }
    println!("PASS bench_all_18_ops_compute_units");
}

#[test]
fn test_freeze_authority_mint_rejected() {
    let mut env = setup_env(100, 500);
    let freeze_auth = Keypair::new().pubkey();

    // baseMint with freeze authority MUST be rejected
    let bad_base = Keypair::new().pubkey();
    create_mint(&mut env.svm, bad_base, 6, 1_000_000, &env.payer.pubkey(), Some(&freeze_auth));
    let r1 = create_prog_acc_kp(&mut env.svm, &env.gov, REALM_SIZE);
    let va1 = vault_auth_pda(env.gov, r1.pubkey());
    let bv1 = create_tok_acc(&mut env.svm, &bad_base, &va1, 0);
    let qv1 = create_tok_acc(&mut env.svm, &env.quote_mint, &va1, 0);
    send_err(
        &mut env.svm,
        ix_init_realm(env.gov, r1.pubkey(), bad_base, env.quote_mint, bv1, qv1, 100, 500),
        &env.payer,
        &[&env.payer, &r1],
    );

    // quoteMint with freeze authority MUST be rejected
    let bad_quote = Keypair::new().pubkey();
    create_mint(&mut env.svm, bad_quote, 6, 1_000_000, &env.payer.pubkey(), Some(&freeze_auth));
    let r2 = create_prog_acc_kp(&mut env.svm, &env.gov, REALM_SIZE);
    let va2 = vault_auth_pda(env.gov, r2.pubkey());
    let bv2 = create_tok_acc(&mut env.svm, &env.base_mint, &va2, 0);
    let qv2 = create_tok_acc(&mut env.svm, &bad_quote, &va2, 0);
    send_err(
        &mut env.svm,
        ix_init_realm(env.gov, r2.pubkey(), env.base_mint, bad_quote, bv2, qv2, 100, 500),
        &env.payer,
        &[&env.payer, &r2],
    );
    println!("PASS test_freeze_authority_mint_rejected");
}

#[test]
fn test_futarchy_incentives_cross_module_seam_bug1() {
    // Reproduces IncentivesModule's overloaded pendingPropId Bug 1 using Futarchy proposals:
    // 1. Pass P_add (ADD_TARGET) via Futarchy -> Incentives::AddTarget creates target (pendingPropId = P_add.id)
    // 2. Pass P_wt (SET_WEIGHT) via Futarchy -> Incentives::ApplyWeight overwrites target.pendingPropId = P_wt.id
    // 3. Pass P_veto (VETO targeting P_add) via Futarchy -> Futarchy::ExecuteVeto marks P_add.passed = 2
    // 4. Call Incentives::VetoAdd with P_add -> REJECTED because target.pendingPropId != P_add.id!
    let mut svm = mainnet_svm();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    let gov = Keypair::new().pubkey();
    let inc = Keypair::new().pubkey();
    svm.add_program(gov, &futarchy_elf()).unwrap();
    svm.add_program(inc, &incentives_elf()).unwrap();
    set_slot(&mut svm, 100);

    let cfg_kp = create_prog_acc_kp(&mut svm, &inc, 208);
    let cfg = cfg_kp.pubkey();
    let base_mint = Keypair::new().pubkey();
    let quote_mint = Keypair::new().pubkey();
    let mint_auth = inc_mint_auth(inc, cfg);
    create_mint(&mut svm, base_mint, 6, 100_000_000_000, &mint_auth, None);
    create_mint(&mut svm, quote_mint, 6, 100_000_000_000, &Keypair::new().pubkey(), None);

    let realm_kp = create_prog_acc_kp(&mut svm, &gov, REALM_SIZE);
    let realm = realm_kp.pubkey();
    let vauth = vault_auth_pda(gov, realm);
    let base_vault = create_tok_acc(&mut svm, &base_mint, &vauth, 0);
    let quote_vault = create_tok_acc(&mut svm, &quote_mint, &vauth, 0);
    send_ok(&mut svm, ix_init_realm(gov, realm, base_mint, quote_mint, base_vault, quote_vault, 100, 500), &payer, &[&payer, &realm_kp]);

    let first_target = Keypair::new().pubkey();
    let receipt_prog = Keypair::new().pubkey();
    send_ok(&mut svm, ix_inc_init(inc, cfg, base_mint, 1_000_000, 0, 1_000_000, 100, 2, 8, gov, realm), &payer, &[&payer, &cfg_kp]);
    // Reserve only 3000 bps so P_add(3000) and P_wt(4000) fit under 10000 bps!
    send_ok(&mut svm, ix_inc_add_first(inc, cfg, payer.pubkey(), first_target, receipt_prog, 3_000, true), &payer, &[&payer, &cfg_kp]);

    let mut env = Env {
        svm,
        gov,
        inc,
        payer,
        realm,
        cfg,
        target_key: first_target,
        base_mint,
        quote_mint,
        base_vault,
        quote_vault,
    };

    let lp_base = create_tok_acc(&mut env.svm, &env.base_mint, &env.payer.pubkey(), 100_000_000);
    let lp_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &env.payer.pubkey(), 100_000_000);
    let trader = Keypair::new();
    env.svm.airdrop(&trader.pubkey(), 10_000_000_000).unwrap();
    let t_quote = create_tok_acc(&mut env.svm, &env.quote_mint, &trader.pubkey(), 100_000_000);

    let pass_prop = |env: &mut Env, slot: u64, kind: u8, tkind: u8, val: u64, tkey: Address, rprog: Address| -> Address {
        set_slot(&mut env.svm, slot);
        let p_kp = create_prog_acc_kp(&mut env.svm, &env.gov, PROP_SIZE);
        let p = p_kp.pubkey();
        send_ok(&mut env.svm, ix_create_proposal(env.gov, env.realm, p, env.base_mint, kind, tkind, val, tkey, rprog), &env.payer, &[&env.payer, &p_kp]);
        let mkt = market_pda(env.gov, env.realm, p);
        send_ok(&mut env.svm, ix_open_market(env.gov, env.realm, p, env.payer.pubkey()), &env.payer, &[&env.payer]);
        send_ok(&mut env.svm, ix_seed_base(env.gov, env.realm, mkt, env.payer.pubkey(), lp_base, env.base_mint, env.base_vault, 1_000_000), &env.payer, &[&env.payer]);
        send_ok(&mut env.svm, ix_seed_quote(env.gov, env.realm, mkt, env.payer.pubkey(), lp_quote, env.quote_mint, env.quote_vault, 1_000_000), &env.payer, &[&env.payer]);
        send_ok(&mut env.svm, ix_open_position(env.gov, mkt, trader.pubkey()), &trader, &[&trader]);
        send_ok(&mut env.svm, ix_deposit(7, env.gov, env.realm, mkt, trader.pubkey(), t_quote, env.quote_mint, env.quote_vault, 500_000), &trader, &[&trader]);
        set_slot(&mut env.svm, slot + 10);
        send_ok(&mut env.svm, ix_trade(10, env.gov, mkt, trader.pubkey(), 1, 500_000), &trader, &[&trader]);
        set_slot(&mut env.svm, slot + 100);
        send_ok(&mut env.svm, ix_finalize(env.gov, env.realm, p, mkt), &env.payer, &[&env.payer]);
        assert_eq!(read_u8(&env.svm, &p, 4), 1, "proposal must pass via futarchy");
        p
    };

    let rewarded = Keypair::new().pubkey();
    let target = inc_target_pda(env.inc, env.cfg, rewarded);

    // 1. P_add (actionKind = 0, proposalId = 0)
    let p_add = pass_prop(&mut env, 100, 0, 0, 3000, rewarded, receipt_prog);
    let p_add_id = read_u64(&env.svm, &p_add, 40);
    send_ok(&mut env.svm, ix_inc_add_target(env.inc, env.cfg, p_add, env.payer.pubkey(), rewarded), &env.payer, &[&env.payer]);
    assert_eq!(read_u64(&env.svm, &target, 128), p_add_id, "target.pendingPropId must be P_add.id");

    // 2. P_wt (actionKind = 1, proposalId = 1) targeting the newly added target PDA
    let p_wt = pass_prop(&mut env, 300, 1, 0, 4000, target, Address::default());
    let p_wt_id = read_u64(&env.svm, &p_wt, 40);
    assert!(p_wt_id > p_add_id);
    send_ok(&mut env.svm, ix_inc_apply_weight(env.inc, env.cfg, p_wt, env.payer.pubkey(), target), &env.payer, &[&env.payer]);
    let after_wt_pending = read_u64(&env.svm, &target, 128);
    assert_eq!(after_wt_pending, p_wt_id, "ApplyWeight overwrote pendingPropId from P_add.id to P_wt.id");

    // 3. P_veto (actionKind = 3) targeting P_add
    let p_veto = pass_prop(&mut env, 500, VETO, 0, p_add_id, p_add, Address::default());
    let vmkt = market_pda(env.gov, env.realm, p_veto);
    send_ok(&mut env.svm, ix_execute_veto(env.gov, env.realm, p_veto, vmkt, p_add), &env.payer, &[&env.payer]);
    assert_eq!(read_u8(&env.svm, &p_add, 4), 2, "Futarchy::ExecuteVeto marked P_add.passed = 2");

    // 4. Incentives::VetoAdd with vetoed P_add MUST fail due to pendingPropId overwrite!
    let err = send_tx(
        &mut env.svm,
        ix_inc_veto_add(env.inc, env.cfg, p_add, target, env.payer.pubkey()),
        &env.payer,
        &[&env.payer],
    )
    .expect_err("Incentives::VetoAdd must fail because pendingPropId was overwritten by ApplyWeight");
    assert!(err.contains("InvalidArgument"), "expected InvalidArgument, got {err}");
    println!("PASS test_futarchy_incentives_cross_module_seam_bug1 (p_add_id={p_add_id}, p_wt_id={p_wt_id}, pending={after_wt_pending}, err={err})");
}
