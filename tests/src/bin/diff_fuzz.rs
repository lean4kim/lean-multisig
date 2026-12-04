use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::collections::HashMap;
use std::io::{self, BufRead};

const SQUADS_V4_PROGRAM_ID: Address =
    Address::from_str_const("SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf");
const SYSTEM_PROGRAM_ID: Address = Address::from_str_const("11111111111111111111111111111111");

fn disc(ns: &str, name: &str) -> [u8; 8] {
    let mut h = Sha256::new();
    h.update(format!("{ns}:{name}").as_bytes());
    let out = h.finalize();
    out[..8].try_into().unwrap()
}

fn program_config_pda() -> (Address, u8) {
    Address::find_program_address(&[b"multisig", b"program_config"], &SQUADS_V4_PROGRAM_ID)
}

fn multisig_pda(create_key: &Address) -> (Address, u8) {
    Address::find_program_address(
        &[b"multisig", b"multisig", create_key.as_ref()],
        &SQUADS_V4_PROGRAM_ID,
    )
}

fn vault_pda(multisig: &Address, vault_index: u8) -> (Address, u8) {
    Address::find_program_address(
        &[b"multisig", multisig.as_ref(), b"vault", &[vault_index]],
        &SQUADS_V4_PROGRAM_ID,
    )
}

fn tx_pda(multisig: &Address, tx_index: u64) -> (Address, u8) {
    Address::find_program_address(
        &[
            b"multisig",
            multisig.as_ref(),
            b"transaction",
            &tx_index.to_le_bytes(),
        ],
        &SQUADS_V4_PROGRAM_ID,
    )
}

fn batch_tx_pda(multisig: &Address, batch_idx: u64, tx_sub_idx: u32) -> (Address, u8) {
    Address::find_program_address(
        &[
            b"multisig",
            multisig.as_ref(),
            b"transaction",
            &batch_idx.to_le_bytes(),
            b"batch_transaction",
            &tx_sub_idx.to_le_bytes(),
        ],
        &SQUADS_V4_PROGRAM_ID,
    )
}

fn spending_limit_pda(multisig: &Address, create_key: &Address) -> (Address, u8) {
    Address::find_program_address(
        &[
            b"multisig",
            multisig.as_ref(),
            b"spending_limit",
            create_key.as_ref(),
        ],
        &SQUADS_V4_PROGRAM_ID,
    )
}

fn proposal_pda(multisig: &Address, tx_index: u64) -> (Address, u8) {
    Address::find_program_address(
        &[
            b"multisig",
            multisig.as_ref(),
            b"transaction",
            &tx_index.to_le_bytes(),
            b"proposal",
        ],
        &SQUADS_V4_PROGRAM_ID,
    )
}

const COMPUTE_BUDGET_ID: Address =
    Address::from_str_const("ComputeBudget111111111111111111111111111111");

fn send_ix(
    svm: &mut LiteSVM,
    payer: &Keypair,
    extra_signers: &[&Keypair],
    ix: Instruction,
) -> Result<u64, String> {
    let mut signers: Vec<&Keypair> = vec![payer];
    for s in extra_signers {
        if s.pubkey() != payer.pubkey() {
            signers.push(s);
        }
    }
    let mut cu_data = vec![2u8];
    cu_data.extend_from_slice(&1_400_000u32.to_le_bytes());
    let cu_ix = Instruction {
        program_id: COMPUTE_BUDGET_ID,
        accounts: vec![],
        data: cu_data,
    };
    let bh = svm.latest_blockhash();
    let msg = Message::new_with_blockhash(&[cu_ix, ix], Some(&payer.pubkey()), &bh);
    let tx = Transaction::new(&signers, msg, bh);
    match svm.send_transaction(tx) {
        Ok(meta) => Ok(meta.compute_units_consumed),
        Err(e) => Err(format!("{:?}", e.err)),
    }
}

fn read_u16_le(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes(b[off..off + 2].try_into().unwrap())
}

fn read_u32_le(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(b[off..off + 4].try_into().unwrap())
}

fn read_u64_le(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(b[off..off + 8].try_into().unwrap())
}

struct RunEnv {
    svm: LiteSVM,
    actors: Vec<Keypair>, // 0..4
    multisig: Address,
    vault0: Address,
    recipient: Address,
    tx_kinds: HashMap<u64, bool>, // true = config, false = vault
    batch_sizes: HashMap<u64, u32>,
    batch_execs: HashMap<u64, u32>,
    sl_create_key: Address,
    now: i64,
}

impl RunEnv {
    fn new(so_bytes: &[u8], controlled: bool) -> Self {
        let mut svm = LiteSVM::new();
        svm.add_program(SQUADS_V4_PROGRAM_ID, so_bytes)
            .expect("failed to load lean_multisig.so");

        let mut clock = svm.get_sysvar::<Clock>();
        clock.unix_timestamp = 1000;
        svm.set_sysvar(&clock);

        let actors: Vec<Keypair> = (0..5).map(|_| Keypair::new()).collect();
        for a in &actors {
            svm.airdrop(&a.pubkey(), 20_000_000_000).unwrap();
        }
        let treasury = Keypair::new();
        svm.airdrop(&treasury.pubkey(), 1_000_000_000).unwrap();
        let recipient = Keypair::new();

        // Seed ProgramConfig
        let (pc_pda, _) = program_config_pda();
        let mut pc_data = vec![0u8; 144];
        pc_data[0..8].copy_from_slice(&disc("account", "ProgramConfig"));
        pc_data[8..40].copy_from_slice(actors[0].pubkey().as_ref());
        pc_data[48..80].copy_from_slice(treasury.pubkey().as_ref());
        svm.set_account(
            pc_pda,
            solana_account::Account {
                lamports: 1_000_000_000,
                data: pc_data,
                owner: SQUADS_V4_PROGRAM_ID,
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();

        let create_key = Keypair::new();
        let (multisig, _) = multisig_pda(&create_key.pubkey());
        let (vault0, _) = vault_pda(&multisig, 0);
        svm.airdrop(&vault0, 10_000_000_000).unwrap();

        let mut init_members = vec![
            (actors[0].pubkey(), 7u8),
            (actors[1].pubkey(), 2u8),
            (actors[2].pubkey(), 7u8),
        ];
        init_members.sort_by(|a, b| a.0.to_bytes().cmp(&b.0.to_bytes()));

        let mut ix_data = Vec::new();
        ix_data.extend_from_slice(&disc("global", "multisig_create_v2"));
        if controlled {
            ix_data.push(1);
            ix_data.extend_from_slice(actors[0].pubkey().as_ref());
        } else {
            ix_data.push(0); // config_authority = None (autonomous)
        }
        ix_data.extend_from_slice(&2u16.to_le_bytes()); // threshold = 2
        ix_data.extend_from_slice(&(init_members.len() as u32).to_le_bytes());
        for (pk, mask) in &init_members {
            ix_data.extend_from_slice(pk.as_ref());
            ix_data.push(*mask);
        }
        ix_data.extend_from_slice(&0u32.to_le_bytes()); // time_lock = 0
        ix_data.push(0); // rent_collector = None
        ix_data.push(0); // memo = None

        send_ix(
            &mut svm,
            &actors[0],
            &[&create_key],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(pc_pda, false),
                    AccountMeta::new(treasury.pubkey(), false),
                    AccountMeta::new(multisig, false),
                    AccountMeta::new_readonly(create_key.pubkey(), true),
                    AccountMeta::new(actors[0].pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: ix_data,
            },
        )
        .expect("multisig_create_v2 failed");

        Self {
            svm,
            actors,
            multisig,
            vault0,
            recipient: recipient.pubkey(),
            tx_kinds: HashMap::new(),
            batch_sizes: HashMap::new(),
            batch_execs: HashMap::new(),
            sl_create_key: Keypair::new().pubkey(),
            now: 1000,
        }
    }

    fn next_tx_idx(&self) -> u64 {
        let ms = self.svm.get_account(&self.multisig).unwrap();
        read_u64_le(&ms.data, 78) + 1
    }

    fn verify_snapshot(
        &self,
        step_id: usize,
        op_line: &str,
        tx_idx: u64,
        res: &Result<u64, String>,
        exp: &[u64],
    ) {
        let actual_ok = res.is_ok();
        let exp_ok = exp[0] == 1;
        assert_eq!(
            actual_ok, exp_ok,
            "step {step_id} ({op_line}): ok mismatch: actual={actual_ok} ({res:?}), oracle={exp_ok}"
        );
        let ms = self.svm.get_account(&self.multisig).unwrap();
        assert_eq!(ms.owner, SQUADS_V4_PROGRAM_ID, "step {step_id} ({op_line}): ms owner");
        let threshold = read_u16_le(&ms.data, 72) as u64;
        let time_lock = read_u32_le(&ms.data, 74) as u64;
        let tx_index = read_u64_le(&ms.data, 78);
        let stale_tx_index = read_u64_le(&ms.data, 86);
        let rc_tag = ms.data[94];
        let mem_off = if rc_tag == 1 { 128 } else { 96 };
        let num_members = read_u32_le(&ms.data, mem_off) as u64;
        assert!(
            ms.data.len() >= mem_off + 4 + (num_members as usize) * 33,
            "step {step_id} ({op_line}): ms data len {} < needed",
            ms.data.len()
        );

        assert_eq!(threshold, exp[1], "step {step_id} ({op_line}): threshold");
        assert_eq!(time_lock, exp[2], "step {step_id} ({op_line}): time_lock");
        assert_eq!(tx_index, exp[3], "step {step_id} ({op_line}): tx_index");
        assert_eq!(stale_tx_index, exp[4], "step {step_id} ({op_line}): stale_tx_index");
        assert_eq!(num_members, exp[5], "step {step_id} ({op_line}): num_members");

        if tx_idx > 0 {
            let (prop_pda, _) = proposal_pda(&self.multisig, tx_idx);
            if let Some(prop) = self.svm.get_account(&prop_pda) {
                assert_eq!(prop.owner, SQUADS_V4_PROGRAM_ID, "step {step_id} ({op_line}): prop owner");
                let d = &prop.data;
                let st = d[48] as u64;
                let app_len = read_u32_le(d, 58) as u64;
                let rej_off = 62 + (app_len as usize) * 32;
                let rej_len = read_u32_le(d, rej_off) as u64;
                let can_off = rej_off + 4 + (rej_len as usize) * 32;
                let can_len = read_u32_le(d, can_off) as u64;
                assert!(
                    d.len() >= can_off + 4 + (can_len as usize) * 32,
                    "step {step_id} ({op_line}): prop data len {} < needed",
                    d.len()
                );
                let mut app_keys = Vec::with_capacity(app_len as usize);
                for i in 0..(app_len as usize) {
                    let k = &d[62 + i * 32..62 + (i + 1) * 32];
                    assert!(!app_keys.contains(&k), "step {step_id} ({op_line}): duplicate approved voter");
                    app_keys.push(k);
                }
                let mut rej_keys = Vec::with_capacity(rej_len as usize);
                for i in 0..(rej_len as usize) {
                    let k = &d[rej_off + 4 + i * 32..rej_off + 4 + (i + 1) * 32];
                    assert!(!rej_keys.contains(&k), "step {step_id} ({op_line}): duplicate rejected voter");
                    assert!(!app_keys.contains(&k), "step {step_id} ({op_line}): voter in both approved and rejected");
                    rej_keys.push(k);
                }
                assert_eq!(st, exp[6], "step {step_id} ({op_line}): prop status");
                assert_eq!(app_len, exp[7], "step {step_id} ({op_line}): prop approved.len");
                assert_eq!(rej_len, exp[8], "step {step_id} ({op_line}): prop rejected.len");
                assert_eq!(can_len, exp[9], "step {step_id} ({op_line}): prop cancelled.len");
            } else {
                assert_eq!(exp[6], 255, "step {step_id} ({op_line}): expected proposal to exist");
            }
        }
    }
}

fn main() {
    let so_path = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "build/lean_multisig.so".to_string());
    let so_bytes = std::fs::read(&so_path).expect("failed to read .so");

    let stdin = io::stdin();
    let mut env: Option<RunEnv> = None;
    let mut step_id = 0usize;
    let mut runs = 0usize;

    for line_res in stdin.lock().lines() {
        let line = line_res.unwrap();
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with("NEW_RUN") {
            env = Some(RunEnv::new(&so_bytes, false));
            runs += 1;
            continue;
        }
        if line.starts_with("NEW_CTRL_RUN") {
            env = Some(RunEnv::new(&so_bytes, true));
            runs += 1;
            continue;
        }
        let env = env.as_mut().expect("missing NEW_RUN");
        let parts: Vec<&str> = line.split('|').collect();
        assert_eq!(parts.len(), 2, "bad line: {line}");
        let cmd: Vec<&str> = parts[0].split_whitespace().collect();
        let exp: Vec<u64> = parts[1]
            .split_whitespace()
            .map(|s| s.parse::<u64>().unwrap())
            .collect();
        step_id += 1;

        match cmd[0] {
            "CFG_THRESH" | "CFG_TIMELOCK" | "CFG_ADD" | "CFG_REM" => {
                let actor_idx: usize = cmd[1].parse().unwrap();
                let arg: u64 = cmd[2].parse().unwrap();
                let next_idx = env.next_tx_idx();
                let (tx_acc, _) = tx_pda(&env.multisig, next_idx);

                let mut data = Vec::new();
                data.extend_from_slice(&disc("global", "config_transaction_create"));
                data.extend_from_slice(&1u32.to_le_bytes()); // actions.len = 1
                match cmd[0] {
                    "CFG_THRESH" => {
                        data.push(2); // ChangeThreshold
                        data.extend_from_slice(&(arg as u16).to_le_bytes());
                    }
                    "CFG_TIMELOCK" => {
                        data.push(3); // SetTimeLock
                        data.extend_from_slice(&(arg as u32).to_le_bytes());
                    }
                    "CFG_ADD" => {
                        data.push(0); // AddMember
                        data.extend_from_slice(env.actors[arg as usize].pubkey().as_ref());
                        data.push(7u8);
                    }
                    "CFG_REM" => {
                        data.push(1); // RemoveMember
                        data.extend_from_slice(env.actors[arg as usize].pubkey().as_ref());
                    }
                    _ => unreachable!(),
                }
                data.push(0); // memo = None

                let res = send_ix(
                    &mut env.svm,
                    &env.actors[actor_idx],
                    &[],
                    Instruction {
                        program_id: SQUADS_V4_PROGRAM_ID,
                        accounts: vec![
                            AccountMeta::new(env.multisig, false),
                            AccountMeta::new(tx_acc, false),
                            AccountMeta::new_readonly(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                        ],
                        data,
                    },
                );
                if res.is_ok() {
                    env.tx_kinds.insert(next_idx, true);
                }
                let cur_idx = if res.is_ok() { next_idx } else { next_idx - 1 };
                env.verify_snapshot(step_id, line, cur_idx, &res, &exp);
            }
            "VAULT_CREATE" => {
                let actor_idx: usize = cmd[1].parse().unwrap();
                let next_idx = env.next_tx_idx();
                let (tx_acc, _) = tx_pda(&env.multisig, next_idx);

                let mut vt_msg = Vec::new();
                vt_msg.push(1); // num_signers
                vt_msg.push(1); // num_writable_signers
                vt_msg.push(1); // num_writable_non_signers
                vt_msg.push(3); // account_keys.len
                vt_msg.extend_from_slice(env.vault0.as_ref());
                vt_msg.extend_from_slice(env.recipient.as_ref());
                vt_msg.extend_from_slice(SYSTEM_PROGRAM_ID.as_ref());
                vt_msg.push(1); // instructions.len
                vt_msg.push(2); // program_id_index
                vt_msg.push(2); // account_indexes.len
                vt_msg.push(0);
                vt_msg.push(1);
                let mut sys_data = Vec::new();
                sys_data.extend_from_slice(&2u32.to_le_bytes());
                sys_data.extend_from_slice(&1_000_000u64.to_le_bytes());
                vt_msg.extend_from_slice(&(sys_data.len() as u16).to_le_bytes());
                vt_msg.extend_from_slice(&sys_data);
                vt_msg.push(0); // address_table_lookups.len = 0

                let mut data = Vec::new();
                data.extend_from_slice(&disc("global", "vault_transaction_create"));
                data.push(0);
                data.push(0);
                data.extend_from_slice(&(vt_msg.len() as u32).to_le_bytes());
                data.extend_from_slice(&vt_msg);
                data.push(0);

                let res = send_ix(
                    &mut env.svm,
                    &env.actors[actor_idx],
                    &[],
                    Instruction {
                        program_id: SQUADS_V4_PROGRAM_ID,
                        accounts: vec![
                            AccountMeta::new(env.multisig, false),
                            AccountMeta::new(tx_acc, false),
                            AccountMeta::new_readonly(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                        ],
                        data,
                    },
                );
                if res.is_ok() {
                    env.tx_kinds.insert(next_idx, false);
                }
                let cur_idx = if res.is_ok() { next_idx } else { next_idx - 1 };
                env.verify_snapshot(step_id, line, cur_idx, &res, &exp);
            }
            "PROP_CREATE" => {
                let actor_idx: usize = cmd[1].parse().unwrap();
                let tx_idx: u64 = cmd[2].parse().unwrap();
                let draft: u8 = cmd[3].parse().unwrap();
                let (prop_acc, _) = proposal_pda(&env.multisig, tx_idx);
                let mut data = Vec::new();
                data.extend_from_slice(&disc("global", "proposal_create"));
                data.extend_from_slice(&tx_idx.to_le_bytes());
                data.push(draft);

                let res = send_ix(
                    &mut env.svm,
                    &env.actors[actor_idx],
                    &[],
                    Instruction {
                        program_id: SQUADS_V4_PROGRAM_ID,
                        accounts: vec![
                            AccountMeta::new_readonly(env.multisig, false),
                            AccountMeta::new(prop_acc, false),
                            AccountMeta::new_readonly(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                        ],
                        data,
                    },
                );
                env.verify_snapshot(step_id, line, tx_idx, &res, &exp);
            }
            "PROP_ACTIVATE" | "PROP_APPROVE" | "PROP_REJECT" | "PROP_CANCEL" => {
                let actor_idx: usize = cmd[1].parse().unwrap();
                let tx_idx: u64 = cmd[2].parse().unwrap();
                let (prop_acc, _) = proposal_pda(&env.multisig, tx_idx);
                let ix_name = match cmd[0] {
                    "PROP_ACTIVATE" => "proposal_activate",
                    "PROP_APPROVE" => "proposal_approve",
                    "PROP_REJECT" => "proposal_reject",
                    "PROP_CANCEL" => "proposal_cancel",
                    _ => unreachable!(),
                };
                let mut data = Vec::new();
                data.extend_from_slice(&disc("global", ix_name));
                if cmd[0] != "PROP_ACTIVATE" {
                    data.push(0); // memo = None
                }
                let res = send_ix(
                    &mut env.svm,
                    &env.actors[actor_idx],
                    &[],
                    Instruction {
                        program_id: SQUADS_V4_PROGRAM_ID,
                        accounts: vec![
                            AccountMeta::new_readonly(env.multisig, false),
                            AccountMeta::new(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new(prop_acc, false),
                        ],
                        data,
                    },
                );
                env.verify_snapshot(step_id, line, tx_idx, &res, &exp);
            }
            "EXEC_TX" => {
                let dt: i64 = cmd[1].parse().unwrap();
                let actor_idx: usize = cmd[2].parse().unwrap();
                let tx_idx: u64 = cmd[3].parse().unwrap();
                env.now += dt;
                let mut clock = env.svm.get_sysvar::<Clock>();
                clock.unix_timestamp = env.now;
                env.svm.set_sysvar(&clock);

                let (tx_acc, _) = tx_pda(&env.multisig, tx_idx);
                let (prop_acc, _) = proposal_pda(&env.multisig, tx_idx);
                let is_cfg = *env.tx_kinds.get(&tx_idx).unwrap_or(&true);
                let res = if is_cfg {
                    send_ix(
                        &mut env.svm,
                        &env.actors[actor_idx],
                        &[],
                        Instruction {
                            program_id: SQUADS_V4_PROGRAM_ID,
                            accounts: vec![
                                AccountMeta::new(env.multisig, false),
                                AccountMeta::new_readonly(env.actors[actor_idx].pubkey(), true),
                                AccountMeta::new(prop_acc, false),
                                AccountMeta::new_readonly(tx_acc, false),
                                AccountMeta::new(env.actors[actor_idx].pubkey(), true),
                                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                            ],
                            data: disc("global", "config_transaction_execute").to_vec(),
                        },
                    )
                } else {
                    send_ix(
                        &mut env.svm,
                        &env.actors[actor_idx],
                        &[],
                        Instruction {
                            program_id: SQUADS_V4_PROGRAM_ID,
                            accounts: vec![
                                AccountMeta::new_readonly(env.multisig, false),
                                AccountMeta::new(prop_acc, false),
                                AccountMeta::new_readonly(tx_acc, false),
                                AccountMeta::new_readonly(env.actors[actor_idx].pubkey(), true),
                                AccountMeta::new(env.vault0, false),
                                AccountMeta::new(env.recipient, false),
                                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                            ],
                            data: disc("global", "vault_transaction_execute").to_vec(),
                        },
                    )
                };
                env.verify_snapshot(step_id, line, tx_idx, &res, &exp);
            }
            "CTRL_THRESH" => {
                let actor_idx: usize = cmd[1].parse().unwrap();
                let new_t: u16 = cmd[2].parse().unwrap();
                let mut data = disc("global", "multisig_change_threshold").to_vec();
                data.extend_from_slice(&new_t.to_le_bytes());
                data.push(0); // memo = None
                let res = send_ix(
                    &mut env.svm,
                    &env.actors[actor_idx],
                    &[],
                    Instruction {
                        program_id: SQUADS_V4_PROGRAM_ID,
                        accounts: vec![
                            AccountMeta::new(env.multisig, false),
                            AccountMeta::new_readonly(env.actors[actor_idx].pubkey(), true),
                        ],
                        data,
                    },
                );
                env.verify_snapshot(step_id, line, 0, &res, &exp);
            }
            "CTRL_TIMELOCK" => {
                let actor_idx: usize = cmd[1].parse().unwrap();
                let new_tl: u32 = cmd[2].parse().unwrap();
                let mut data = disc("global", "multisig_set_time_lock").to_vec();
                data.extend_from_slice(&new_tl.to_le_bytes());
                data.push(0); // memo = None
                let res = send_ix(
                    &mut env.svm,
                    &env.actors[actor_idx],
                    &[],
                    Instruction {
                        program_id: SQUADS_V4_PROGRAM_ID,
                        accounts: vec![
                            AccountMeta::new(env.multisig, false),
                            AccountMeta::new_readonly(env.actors[actor_idx].pubkey(), true),
                        ],
                        data,
                    },
                );
                env.verify_snapshot(step_id, line, 0, &res, &exp);
            }
            "BATCH_CREATE" => {
                let actor_idx: usize = cmd[1].parse().unwrap();
                let next_idx = env.next_tx_idx();
                let (batch_acc, _) = tx_pda(&env.multisig, next_idx);
                let mut data = disc("global", "batch_create").to_vec();
                data.push(0); // vault_index = 0
                data.push(0); // memo = None
                let res = send_ix(
                    &mut env.svm,
                    &env.actors[actor_idx],
                    &[],
                    Instruction {
                        program_id: SQUADS_V4_PROGRAM_ID,
                        accounts: vec![
                            AccountMeta::new(env.multisig, false),
                            AccountMeta::new(batch_acc, false),
                            AccountMeta::new_readonly(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                        ],
                        data,
                    },
                );
                if res.is_ok() {
                    env.batch_sizes.insert(next_idx, 0);
                    env.batch_execs.insert(next_idx, 0);
                }
                let cur_idx = if res.is_ok() { next_idx } else { next_idx - 1 };
                env.verify_snapshot(step_id, line, cur_idx, &res, &exp);
            }
            "BATCH_ADD" => {
                let actor_idx: usize = cmd[1].parse().unwrap();
                let batch_idx: u64 = cmd[2].parse().unwrap();
                let (batch_acc, _) = tx_pda(&env.multisig, batch_idx);
                let (prop_acc, _) = proposal_pda(&env.multisig, batch_idx);
                let next_sub = env.batch_sizes.get(&batch_idx).copied().unwrap_or(0) + 1;
                let (btx_acc, _) = batch_tx_pda(&env.multisig, batch_idx, next_sub);

                let mut vt_msg = Vec::new();
                vt_msg.push(1); vt_msg.push(1); vt_msg.push(1); vt_msg.push(3);
                vt_msg.extend_from_slice(env.vault0.as_ref());
                vt_msg.extend_from_slice(env.recipient.as_ref());
                vt_msg.extend_from_slice(SYSTEM_PROGRAM_ID.as_ref());
                vt_msg.push(1); vt_msg.push(2); vt_msg.push(2); vt_msg.push(0); vt_msg.push(1);
                let mut sys_data = Vec::new();
                sys_data.extend_from_slice(&2u32.to_le_bytes());
                sys_data.extend_from_slice(&100_000u64.to_le_bytes());
                vt_msg.extend_from_slice(&(sys_data.len() as u16).to_le_bytes());
                vt_msg.extend_from_slice(&sys_data);
                vt_msg.push(0);

                let mut data = disc("global", "batch_add_transaction").to_vec();
                data.push(0); // ephemeral_signers = 0
                data.extend_from_slice(&(vt_msg.len() as u32).to_le_bytes());
                data.extend_from_slice(&vt_msg);

                let res = send_ix(
                    &mut env.svm,
                    &env.actors[actor_idx],
                    &[],
                    Instruction {
                        program_id: SQUADS_V4_PROGRAM_ID,
                        accounts: vec![
                            AccountMeta::new_readonly(env.multisig, false),
                            AccountMeta::new_readonly(prop_acc, false),
                            AccountMeta::new(batch_acc, false),
                            AccountMeta::new(btx_acc, false),
                            AccountMeta::new_readonly(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                        ],
                        data,
                    },
                );
                if res.is_ok() {
                    env.batch_sizes.insert(batch_idx, next_sub);
                }
                env.verify_snapshot(step_id, line, batch_idx, &res, &exp);
            }
            "BATCH_EXEC" => {
                let dt: i64 = cmd[1].parse().unwrap();
                let actor_idx: usize = cmd[2].parse().unwrap();
                let batch_idx: u64 = cmd[3].parse().unwrap();
                env.now += dt;
                let mut clock = env.svm.get_sysvar::<Clock>();
                clock.unix_timestamp = env.now;
                env.svm.set_sysvar(&clock);

                let (batch_acc, _) = tx_pda(&env.multisig, batch_idx);
                let (prop_acc, _) = proposal_pda(&env.multisig, batch_idx);
                let next_exec = env.batch_execs.get(&batch_idx).copied().unwrap_or(0) + 1;
                let (btx_acc, _) = batch_tx_pda(&env.multisig, batch_idx, next_exec);

                let res = send_ix(
                    &mut env.svm,
                    &env.actors[actor_idx],
                    &[],
                    Instruction {
                        program_id: SQUADS_V4_PROGRAM_ID,
                        accounts: vec![
                            AccountMeta::new_readonly(env.multisig, false),
                            AccountMeta::new_readonly(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new(prop_acc, false),
                            AccountMeta::new(batch_acc, false),
                            AccountMeta::new_readonly(btx_acc, false),
                            AccountMeta::new(env.vault0, false),
                            AccountMeta::new(env.recipient, false),
                            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                        ],
                        data: disc("global", "batch_execute_transaction").to_vec(),
                    },
                );
                if res.is_ok() {
                    env.batch_execs.insert(batch_idx, next_exec);
                }
                env.verify_snapshot(step_id, line, batch_idx, &res, &exp);
            }
            "SL_ADD" => {
                let actor_idx: usize = cmd[1].parse().unwrap();
                let amt: u64 = cmd[2].parse().unwrap();
                let (sl_acc, _) = spending_limit_pda(&env.multisig, &env.sl_create_key);
                let mut data = disc("global", "multisig_add_spending_limit").to_vec();
                data.extend_from_slice(env.sl_create_key.as_ref());
                data.push(0); // vault_index = 0
                data.extend_from_slice(&[0u8; 32]); // SOL
                data.extend_from_slice(&amt.to_le_bytes());
                data.push(1); // Period::Day
                data.extend_from_slice(&1u32.to_le_bytes()); // members.len = 1
                data.extend_from_slice(env.actors[1].pubkey().as_ref());
                data.extend_from_slice(&1u32.to_le_bytes()); // destinations.len = 1
                data.extend_from_slice(env.recipient.as_ref());
                data.push(0); // memo = None

                let res = send_ix(
                    &mut env.svm,
                    &env.actors[actor_idx],
                    &[],
                    Instruction {
                        program_id: SQUADS_V4_PROGRAM_ID,
                        accounts: vec![
                            AccountMeta::new_readonly(env.multisig, false),
                            AccountMeta::new_readonly(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new(sl_acc, false),
                            AccountMeta::new(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                        ],
                        data,
                    },
                );
                env.verify_snapshot(step_id, line, 0, &res, &exp);
            }
            "SL_USE" => {
                let dt: i64 = cmd[1].parse().unwrap();
                let actor_idx: usize = cmd[2].parse().unwrap();
                let use_amt: u64 = cmd[3].parse().unwrap();
                env.now += dt;
                let mut clock = env.svm.get_sysvar::<Clock>();
                clock.unix_timestamp = env.now;
                env.svm.set_sysvar(&clock);
                env.svm.expire_blockhash();

                let (sl_acc, _) = spending_limit_pda(&env.multisig, &env.sl_create_key);
                let mut data = disc("global", "spending_limit_use").to_vec();
                data.extend_from_slice(&use_amt.to_le_bytes());
                data.push(9); // SOL decimals
                data.push(0); // memo = None

                let res = send_ix(
                    &mut env.svm,
                    &env.actors[actor_idx],
                    &[],
                    Instruction {
                        program_id: SQUADS_V4_PROGRAM_ID,
                        accounts: vec![
                            AccountMeta::new_readonly(env.multisig, false),
                            AccountMeta::new_readonly(env.actors[actor_idx].pubkey(), true),
                            AccountMeta::new(sl_acc, false),
                            AccountMeta::new(env.vault0, false),
                            AccountMeta::new(env.recipient, false),
                            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                            AccountMeta::new_readonly(SQUADS_V4_PROGRAM_ID, false),
                            AccountMeta::new_readonly(SQUADS_V4_PROGRAM_ID, false),
                            AccountMeta::new_readonly(SQUADS_V4_PROGRAM_ID, false),
                            AccountMeta::new_readonly(SQUADS_V4_PROGRAM_ID, false),
                        ],
                        data,
                    },
                );
                env.verify_snapshot(step_id, line, 0, &res, &exp);
            }
            other => panic!("unknown op {other}"),
        }
    }

    println!("[PASS] Differential fuzzer: {step_id} randomized steps across {runs} runs matched LeanMultisig.Model 1:1!");
}
