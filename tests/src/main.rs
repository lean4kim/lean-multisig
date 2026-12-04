use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const SYSTEM_PROGRAM_ID: Address = Address::from_str_const("11111111111111111111111111111111");
const SQUADS_V4_PROGRAM_ID: Address =
    Address::from_str_const("SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf");

fn disc(domain: &str, name: &str) -> [u8; 8] {
    let mut h = Sha256::new();
    h.update(format!("{domain}:{name}").as_bytes());
    let out = h.finalize();
    out[..8].try_into().unwrap()
}

fn multisig_pda(create_key: &Address) -> (Address, u8) {
    Address::find_program_address(
        &[b"multisig", b"multisig", create_key.as_ref()],
        &SQUADS_V4_PROGRAM_ID,
    )
}

fn program_config_pda() -> (Address, u8) {
    Address::find_program_address(&[b"multisig", b"program_config"], &SQUADS_V4_PROGRAM_ID)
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

fn vault_pda(multisig: &Address, vault_index: u8) -> (Address, u8) {
    Address::find_program_address(
        &[b"multisig", multisig.as_ref(), b"vault", &[vault_index]],
        &SQUADS_V4_PROGRAM_ID,
    )
}

const COMPUTE_BUDGET_ID: Address =
    Address::from_str_const("ComputeBudget111111111111111111111111111111");

fn send_ix(
    svm: &mut LiteSVM,
    payer: &Keypair,
    signers: &[&Keypair],
    ix: Instruction,
) -> Result<u64, String> {
    let mut cu_data = vec![2u8];
    cu_data.extend_from_slice(&1_400_000u32.to_le_bytes());
    let cu_ix = Instruction {
        program_id: COMPUTE_BUDGET_ID,
        accounts: vec![],
        data: cu_data,
    };
    let blockhash = svm.latest_blockhash();
    let msg = Message::new(&[cu_ix, ix], Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, blockhash);
    match svm.send_transaction(tx) {
        Ok(meta) => Ok(meta.compute_units_consumed),
        Err(e) => Err(format!("{:?} | logs: {:?}", e.err, e.meta.logs)),
    }
}

fn main() {
    let so_env = std::env::var("LEAN_MULTISIG_SO").unwrap_or_else(|_| "build/lean_multisig.so".to_string());
    let so_path = std::path::Path::new(&so_env);
    assert!(
        so_path.exists(),
        "build/lean_multisig.so not found; run `make` first"
    );

    let mut svm = LiteSVM::new();
    svm.add_program_from_file(SQUADS_V4_PROGRAM_ID, so_path)
        .expect("failed to load lean_multisig.so");

    let creator = Keypair::new();
    let m1 = Keypair::new();
    let m2 = Keypair::new();
    let m3 = Keypair::new();
    let create_key = Keypair::new();
    let treasury = Keypair::new();
    let recipient = Keypair::new();

    for kp in [&creator, &m1, &m2, &m3, &treasury, &recipient] {
        svm.airdrop(&kp.pubkey(), 10_000_000_000).unwrap();
    }

    let (program_config, _) = program_config_pda();
    let is_full_build = !so_env.contains("core") && !so_env.contains("geppetto");
    if std::env::var("LEAN_MULTISIG_VERIFY_REJECT_DEV_INIT").is_ok() {
        let dev_test_init = Keypair::new_from_array([7u8; 32]);
        svm.airdrop(&dev_test_init.pubkey(), 1_000_000_000).unwrap();
        let mut test_key_init = Vec::new();
        test_key_init.extend_from_slice(&disc("global", "program_config_init"));
        test_key_init.extend_from_slice(creator.pubkey().as_ref());
        test_key_init.extend_from_slice(&0u64.to_le_bytes());
        test_key_init.extend_from_slice(treasury.pubkey().as_ref());
        assert!(send_ix(
            &mut svm,
            &dev_test_init,
            &[&dev_test_init],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new(program_config, false),
                    AccountMeta::new(dev_test_init.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: test_key_init,
            },
        )
        .is_err());
        println!("[PASS] Operator release ELF rejected dev/test ProgramConfig initializer");
        return;
    }
    if is_full_build {
        let dev_test_init = Keypair::new_from_array([7u8; 32]);
        let is_release_init = std::env::var("LEAN_MULTISIG_RELEASE_INIT").is_ok();
        let pc_init = if is_release_init {
            Keypair::new_from_array([99u8; 32])
        } else {
            Keypair::new_from_array([7u8; 32])
        };
        svm.airdrop(&pc_init.pubkey(), 1_000_000_000).unwrap();

        if is_release_init {
            svm.airdrop(&dev_test_init.pubkey(), 1_000_000_000).unwrap();
            let mut test_key_init = Vec::new();
            test_key_init.extend_from_slice(&disc("global", "program_config_init"));
            test_key_init.extend_from_slice(creator.pubkey().as_ref());
            test_key_init.extend_from_slice(&0u64.to_le_bytes());
            test_key_init.extend_from_slice(treasury.pubkey().as_ref());
            assert!(send_ix(
                &mut svm,
                &dev_test_init,
                &[&dev_test_init],
                Instruction {
                    program_id: SQUADS_V4_PROGRAM_ID,
                    accounts: vec![
                        AccountMeta::new(program_config, false),
                        AccountMeta::new(dev_test_init.pubkey(), true),
                        AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                    ],
                    data: test_key_init,
                },
            )
            .is_err());
            println!("[PASS] Release ELF rejected dev/test ProgramConfig initializer");
        }

        // H4: Unauthorized program_config_init must be rejected
        let mut bad_pc_init = Vec::new();
        bad_pc_init.extend_from_slice(&disc("global", "program_config_init"));
        bad_pc_init.extend_from_slice(creator.pubkey().as_ref());
        bad_pc_init.extend_from_slice(&0u64.to_le_bytes());
        bad_pc_init.extend_from_slice(treasury.pubkey().as_ref());
        assert!(send_ix(
            &mut svm,
            &creator,
            &[&creator],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new(program_config, false),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: bad_pc_init,
            },
        )
        .is_err());
        println!("[PASS] H4: unauthorized program_config_init rejected");

        // Initialize ProgramConfig with pinned initializer
        let mut pc_init_data = Vec::new();
        pc_init_data.extend_from_slice(&disc("global", "program_config_init"));
        pc_init_data.extend_from_slice(creator.pubkey().as_ref());
        pc_init_data.extend_from_slice(&0u64.to_le_bytes());
        pc_init_data.extend_from_slice(treasury.pubkey().as_ref());
        send_ix(
            &mut svm,
            &pc_init,
            &[&pc_init],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new(program_config, false),
                    AccountMeta::new(pc_init.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: pc_init_data,
            },
        )
        .expect("program_config_init failed");
        println!("[PASS] program_config_init (pinned initializer)");
    }

    let (multisig, ms_bump) = multisig_pda(&create_key.pubkey());
    let (vault0, _) = vault_pda(&multisig, 0);

    // 1. multisig_create_v2 (2-of-3)
    let mut create_data = Vec::new();
    create_data.extend_from_slice(&disc("global", "multisig_create_v2"));
    create_data.push(0); // config_authority = None (autonomous)
    create_data.extend_from_slice(&2u16.to_le_bytes()); // threshold = 2
    create_data.extend_from_slice(&3u32.to_le_bytes()); // members.len = 3
    for m in [&m1, &m2, &m3] {
        create_data.extend_from_slice(m.pubkey().as_ref());
        create_data.push(7); // Initiate | Vote | Execute
    }
    create_data.extend_from_slice(&0u32.to_le_bytes()); // time_lock = 0
    create_data.push(0); // rent_collector = None
    create_data.push(0); // memo = None

    let cu = send_ix(
        &mut svm,
        &creator,
        &[&creator, &create_key],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(program_config, false),
                AccountMeta::new(treasury.pubkey(), false),
                AccountMeta::new(multisig, false),
                AccountMeta::new_readonly(create_key.pubkey(), true),
                AccountMeta::new(creator.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: create_data,
        },
    )
    .expect("multisig_create_v2 failed");
    println!("[PASS] multisig_create_v2 ({cu} CUs)");

    let ms_acc = svm.get_account(&multisig).unwrap();
    assert_eq!(&ms_acc.data[..8], &disc("account", "Multisig"));
    assert_eq!(ms_acc.data[95], ms_bump);

    // Fund vault 0 with 2 SOL
    svm.airdrop(&vault0, 2_000_000_000).unwrap();

    // 2. vault_transaction_create (tx_index = 1): transfer 0.5 SOL from vault0 -> recipient
    let (tx1, _) = tx_pda(&multisig, 1);
    let mut vt_msg = Vec::new();
    vt_msg.push(1); // num_signers = 1 (vault0)
    vt_msg.push(1); // num_writable_signers = 1
    vt_msg.push(1); // num_writable_non_signers = 1 (recipient)
    vt_msg.push(3); // account_keys.len = 3
    vt_msg.extend_from_slice(vault0.as_ref());
    vt_msg.extend_from_slice(recipient.pubkey().as_ref());
    vt_msg.extend_from_slice(SYSTEM_PROGRAM_ID.as_ref());
    vt_msg.push(1); // instructions.len = 1
    vt_msg.push(2); // program_id_index = 2 (SystemProgram)
    vt_msg.push(2); // account_indexes.len = 2
    vt_msg.push(0); // vault0
    vt_msg.push(1); // recipient
    let mut sys_transfer_data = Vec::new();
    sys_transfer_data.extend_from_slice(&2u32.to_le_bytes()); // Transfer
    sys_transfer_data.extend_from_slice(&500_000_000u64.to_le_bytes()); // 0.5 SOL
    vt_msg.extend_from_slice(&(sys_transfer_data.len() as u16).to_le_bytes());
    vt_msg.extend_from_slice(&sys_transfer_data);
    vt_msg.push(0); // address_table_lookups.len = 0

    let mut vt_create_data = Vec::new();
    vt_create_data.extend_from_slice(&disc("global", "vault_transaction_create"));
    vt_create_data.push(0); // vault_index = 0
    vt_create_data.push(0); // ephemeral_signers = 0
    vt_create_data.extend_from_slice(&(vt_msg.len() as u32).to_le_bytes());
    vt_create_data.extend_from_slice(&vt_msg);
    vt_create_data.push(0); // memo = None

    let cu = send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(multisig, false),
                AccountMeta::new(tx1, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(m1.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: vt_create_data,
        },
    )
    .expect("vault_transaction_create failed");
    println!("[PASS] vault_transaction_create ({cu} CUs)");

    // 3. proposal_create (tx_index = 1, active)
    let (prop1, _) = proposal_pda(&multisig, 1);
    let mut pc_data = Vec::new();
    pc_data.extend_from_slice(&disc("global", "proposal_create"));
    pc_data.extend_from_slice(&1u64.to_le_bytes());
    pc_data.push(0); // draft = false
    let cu = send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop1, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(m1.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: pc_data,
        },
    )
    .expect("proposal_create failed");
    println!("[PASS] proposal_create ({cu} CUs)");

    // 4. proposal_approve by m1 and m2 (reaches threshold = 2)
    for (idx, voter) in [&m1, &m2].iter().enumerate() {
        let mut pa_data = Vec::new();
        pa_data.extend_from_slice(&disc("global", "proposal_approve"));
        pa_data.push(0); // memo = None
        let cu = send_ix(
            &mut svm,
            voter,
            &[voter],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(multisig, false),
                    AccountMeta::new(voter.pubkey(), true),
                    AccountMeta::new(prop1, false),
                ],
                data: pa_data,
            },
        )
        .expect("proposal_approve failed");
        println!("[PASS] proposal_approve #{idx} ({cu} CUs)");
    }

    // 5. vault_transaction_execute (transfers 0.5 SOL from vault0 -> recipient via CPI!)
    let mut vte_data = Vec::new();
    vte_data.extend_from_slice(&disc("global", "vault_transaction_execute"));
    let pre_recip = svm.get_account(&recipient.pubkey()).unwrap().lamports;
    let cu = send_ix(
        &mut svm,
        &m3,
        &[&m3],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop1, false),
                AccountMeta::new_readonly(tx1, false),
                AccountMeta::new_readonly(m3.pubkey(), true),
                // remaining_accounts matching message.account_keys:
                AccountMeta::new(vault0, false),
                AccountMeta::new(recipient.pubkey(), false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: vte_data.clone(),
        },
    )
    .expect("vault_transaction_execute failed");
    let post_recip = svm.get_account(&recipient.pubkey()).unwrap().lamports;
    assert_eq!(post_recip - pre_recip, 500_000_000);
    println!("[PASS] vault_transaction_execute CPI transfer 0.5 SOL ({cu} CUs)");

    // 6. Negative test: replay vault_transaction_execute must fail at program level (InvalidProposalStatus = 6008)
    svm.expire_blockhash();
    let replay_err = send_ix(
        &mut svm,
        &m3,
        &[&m3],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop1, false),
                AccountMeta::new_readonly(tx1, false),
                AccountMeta::new_readonly(m3.pubkey(), true),
                AccountMeta::new(vault0, false),
                AccountMeta::new(recipient.pubkey(), false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: vte_data,
        },
    )
    .expect_err("replay must fail");
    assert!(replay_err.contains("Custom(6008)"), "expected Custom(6008), got: {replay_err}");
    println!("[PASS] replay rejected by program: Custom(6008)");

    // 7. Config transaction: ChangeThreshold(3) -> invalidates prior transactions
    let (tx2, _) = tx_pda(&multisig, 2);
    let (prop2, _) = proposal_pda(&multisig, 2);
    let mut ct_data = Vec::new();
    ct_data.extend_from_slice(&disc("global", "config_transaction_create"));
    ct_data.extend_from_slice(&1u32.to_le_bytes()); // actions.len = 1
    ct_data.push(2); // ConfigAction::ChangeThreshold
    ct_data.extend_from_slice(&3u16.to_le_bytes()); // new_threshold = 3
    ct_data.push(0); // memo = None
    let cu = send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(multisig, false),
                AccountMeta::new(tx2, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(m1.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: ct_data,
        },
    )
    .expect("config_transaction_create failed");
    println!("[PASS] config_transaction_create ({cu} CUs)");

    let mut pc2 = Vec::new();
    pc2.extend_from_slice(&disc("global", "proposal_create"));
    pc2.extend_from_slice(&2u64.to_le_bytes());
    pc2.push(0);
    send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop2, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(m1.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: pc2,
        },
    )
    .unwrap();

    for voter in [&m1, &m2] {
        let mut pa = Vec::new();
        pa.extend_from_slice(&disc("global", "proposal_approve"));
        pa.push(0);
        send_ix(
            &mut svm,
            voter,
            &[voter],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(multisig, false),
                    AccountMeta::new(voter.pubkey(), true),
                    AccountMeta::new(prop2, false),
                ],
                data: pa,
            },
        )
        .unwrap();
    }

    let mut cte = Vec::new();
    cte.extend_from_slice(&disc("global", "config_transaction_execute"));
    let cu = send_ix(
        &mut svm,
        &m3,
        &[&m3],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(multisig, false),
                AccountMeta::new_readonly(m3.pubkey(), true),
                AccountMeta::new(prop2, false),
                AccountMeta::new_readonly(tx2, false),
            ],
            data: cte,
        },
    )
    .expect("config_transaction_execute failed");
    let ms_after = svm.get_account(&multisig).unwrap();
    assert_eq!(u16::from_le_bytes(ms_after.data[72..74].try_into().unwrap()), 3);
    assert_eq!(u64::from_le_bytes(ms_after.data[86..94].try_into().unwrap()), 2); // stale_transaction_index == 2
    println!("[PASS] config_transaction_execute ChangeThreshold(3) + stale_tx_index=2 ({cu} CUs)");

    // 8. Negative test: non-member unauthorized
    let outsider = Keypair::new();
    svm.airdrop(&outsider.pubkey(), 1_000_000_000).unwrap();
    let mut pa_out = Vec::new();
    pa_out.extend_from_slice(&disc("global", "proposal_approve"));
    pa_out.push(0);
    let out_err = send_ix(
        &mut svm,
        &outsider,
        &[&outsider],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(outsider.pubkey(), true),
                AccountMeta::new(prop2, false),
            ],
            data: pa_out,
        },
    )
    .expect_err("outsider must fail");
    assert!(out_err.contains("Custom(6005)"), "expected Custom(6005), got: {out_err}");
    println!("[PASS] outsider rejected: Custom(6005)");

    // 9. Proposal reject & cancel lifecycle (tx3 = vault tx, threshold is now 3, cutoff = 3 - 3 + 1 = 1)
    let (tx3, _) = tx_pda(&multisig, 3);
    let (prop3, _) = proposal_pda(&multisig, 3);
    let mut vt3_data = Vec::new();
    vt3_data.extend_from_slice(&disc("global", "vault_transaction_create"));
    vt3_data.push(0);
    vt3_data.push(0);
    vt3_data.extend_from_slice(&(vt_msg.len() as u32).to_le_bytes());
    vt3_data.extend_from_slice(&vt_msg);
    vt3_data.push(0);
    send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(multisig, false),
                AccountMeta::new(tx3, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(m1.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: vt3_data,
        },
    )
    .unwrap();

    let mut pc3 = Vec::new();
    pc3.extend_from_slice(&disc("global", "proposal_create"));
    pc3.extend_from_slice(&3u64.to_le_bytes());
    pc3.push(1); // draft = true
    send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop3, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(m1.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: pc3,
        },
    )
    .unwrap();

    // Activate draft proposal
    send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(m1.pubkey(), true),
                AccountMeta::new(prop3, false),
            ],
            data: disc("global", "proposal_activate").to_vec(),
        },
    )
    .unwrap();

    // Reject by m1 -> immediately hits cutoff (1) -> Rejected
    let mut pr3 = Vec::new();
    pr3.extend_from_slice(&disc("global", "proposal_reject"));
    pr3.push(0);
    let cu = send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(m1.pubkey(), true),
                AccountMeta::new(prop3, false),
            ],
            data: pr3,
        },
    )
    .expect("proposal_reject failed");
    println!("[PASS] proposal_activate + proposal_reject cutoff=1 ({cu} CUs)");

    // Approving a rejected proposal must fail with InvalidProposalStatus (6008)
    let mut pa3 = Vec::new();
    pa3.extend_from_slice(&disc("global", "proposal_approve"));
    pa3.push(0);
    let rej_err = send_ix(
        &mut svm,
        &m2,
        &[&m2],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(m2.pubkey(), true),
                AccountMeta::new(prop3, false),
            ],
            data: pa3,
        },
    )
    .expect_err("approve on rejected must fail");
    assert!(rej_err.contains("Custom(6008)"), "expected Custom(6008), got: {rej_err}");
    println!("[PASS] approve on rejected proposal blocked: Custom(6008)");

    // 10. SetRentCollector(Some(collector)) via config tx #4, then close tx1/prop1 & tx2/prop2
    let collector = Keypair::new();
    svm.airdrop(&collector.pubkey(), 1_000_000).unwrap();
    let (tx4, _) = tx_pda(&multisig, 4);
    let (prop4, _) = proposal_pda(&multisig, 4);
    let mut ct4 = Vec::new();
    ct4.extend_from_slice(&disc("global", "config_transaction_create"));
    ct4.extend_from_slice(&1u32.to_le_bytes());
    ct4.push(6); // ConfigAction::SetRentCollector
    ct4.push(1); // Some
    ct4.extend_from_slice(collector.pubkey().as_ref());
    ct4.push(0); // memo = None
    send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(multisig, false),
                AccountMeta::new(tx4, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(m1.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: ct4,
        },
    )
    .unwrap();

    let mut pc4 = Vec::new();
    pc4.extend_from_slice(&disc("global", "proposal_create"));
    pc4.extend_from_slice(&4u64.to_le_bytes());
    pc4.push(0);
    send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop4, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(m1.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: pc4,
        },
    )
    .unwrap();

    for voter in [&m1, &m2, &m3] {
        let mut pa = Vec::new();
        pa.extend_from_slice(&disc("global", "proposal_approve"));
        pa.push(0);
        send_ix(
            &mut svm,
            voter,
            &[voter],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(multisig, false),
                    AccountMeta::new(voter.pubkey(), true),
                    AccountMeta::new(prop4, false),
                ],
                data: pa,
            },
        )
        .unwrap();
    }

    send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(multisig, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(prop4, false),
                AccountMeta::new_readonly(tx4, false),
            ],
            data: disc("global", "config_transaction_execute").to_vec(),
        },
    )
    .expect("SetRentCollector config_transaction_execute failed");
    println!("[PASS] SetRentCollector(Some(collector)) executed");

    // Close executed VaultTransaction (tx1 + prop1) -> rent goes to collector
    let pre_col = svm.get_account(&collector.pubkey()).unwrap().lamports;
    let cu = send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop1, false),
                AccountMeta::new(tx1, false),
                AccountMeta::new(collector.pubkey(), false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: disc("global", "vault_transaction_accounts_close").to_vec(),
        },
    )
    .expect("vault_transaction_accounts_close failed");
    let mid_col = svm.get_account(&collector.pubkey()).unwrap().lamports;
    assert!(mid_col > pre_col, "rent must be reclaimed to collector");
    println!("[PASS] vault_transaction_accounts_close reclaimed {} lamports ({cu} CUs)", mid_col - pre_col);

    // Close executed ConfigTransaction (tx2 + prop2) -> rent goes to collector
    let cu = send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop2, false),
                AccountMeta::new(tx2, false),
                AccountMeta::new(collector.pubkey(), false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: disc("global", "config_transaction_accounts_close").to_vec(),
        },
    )
    .expect("config_transaction_accounts_close failed");
    let post_col = svm.get_account(&collector.pubkey()).unwrap().lamports;
    assert!(post_col > mid_col, "rent must be reclaimed to collector");
    println!("[PASS] config_transaction_accounts_close reclaimed {} lamports ({cu} CUs)", post_col - mid_col);

    // 11. ProtectedAccount check: VaultTransaction trying to pass Proposal as writable in CPI must fail (6029)
    let (tx5, _) = tx_pda(&multisig, 5);
    let (prop5, _) = proposal_pda(&multisig, 5);
    let mut prot_msg = Vec::new();
    prot_msg.push(1); // num_signers = 1 (vault0)
    prot_msg.push(1); // num_writable_signers = 1
    prot_msg.push(1); // num_writable_non_signers = 1 (prop5!)
    prot_msg.push(3); // account_keys.len = 3
    prot_msg.extend_from_slice(vault0.as_ref());
    prot_msg.extend_from_slice(prop5.as_ref());
    prot_msg.extend_from_slice(SYSTEM_PROGRAM_ID.as_ref());
    prot_msg.push(1);
    prot_msg.push(2);
    prot_msg.push(2);
    prot_msg.push(0);
    prot_msg.push(1);
    prot_msg.extend_from_slice(&(sys_transfer_data.len() as u16).to_le_bytes());
    prot_msg.extend_from_slice(&sys_transfer_data);
    prot_msg.push(0); // address_table_lookups.len = 0

    let mut vt5 = Vec::new();
    vt5.extend_from_slice(&disc("global", "vault_transaction_create"));
    vt5.push(0);
    vt5.push(0);
    vt5.extend_from_slice(&(prot_msg.len() as u32).to_le_bytes());
    vt5.extend_from_slice(&prot_msg);
    vt5.push(0);
    send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(multisig, false),
                AccountMeta::new(tx5, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(m1.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: vt5,
        },
    )
    .unwrap();

    let mut pc5 = Vec::new();
    pc5.extend_from_slice(&disc("global", "proposal_create"));
    pc5.extend_from_slice(&5u64.to_le_bytes());
    pc5.push(0);
    send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop5, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(m1.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: pc5,
        },
    )
    .unwrap();

    for voter in [&m1, &m2, &m3] {
        let mut pa = Vec::new();
        pa.extend_from_slice(&disc("global", "proposal_approve"));
        pa.push(0);
        send_ix(
            &mut svm,
            voter,
            &[voter],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(multisig, false),
                    AccountMeta::new(voter.pubkey(), true),
                    AccountMeta::new(prop5, false),
                ],
                data: pa,
            },
        )
        .unwrap();
    }

    let prot_err = send_ix(
        &mut svm,
        &m1,
        &[&m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop5, false),
                AccountMeta::new_readonly(tx5, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(vault0, false),
                AccountMeta::new(prop5, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: disc("global", "vault_transaction_execute").to_vec(),
        },
    )
    .expect_err("ProtectedAccount must fail");
    assert!(prot_err.contains("Custom(6029)"), "expected Custom(6029), got: {prot_err}");
    println!("[PASS] ProtectedAccount rejected writable proposal CPI: Custom(6029)");

    // 12. Controlled multisig: create with config_authority -> multisig_change_threshold(1)
    let ctrl_key = Keypair::new();
    let ctrl_auth = Keypair::new();
    svm.airdrop(&ctrl_auth.pubkey(), 1_000_000_000).unwrap();
    let (ctrl_ms, _) = multisig_pda(&ctrl_key.pubkey());
    let mut ctrl_create = Vec::new();
    ctrl_create.extend_from_slice(&disc("global", "multisig_create_v2"));
    ctrl_create.push(1); // Some(config_authority)
    ctrl_create.extend_from_slice(ctrl_auth.pubkey().as_ref());
    ctrl_create.extend_from_slice(&2u16.to_le_bytes());
    ctrl_create.extend_from_slice(&2u32.to_le_bytes());
    for m in [&m1, &m2] {
        ctrl_create.extend_from_slice(m.pubkey().as_ref());
        ctrl_create.push(7);
    }
    ctrl_create.extend_from_slice(&0u32.to_le_bytes());
    ctrl_create.push(0);
    ctrl_create.push(0);
    send_ix(
        &mut svm,
        &creator,
        &[&creator, &ctrl_key],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(program_config, false),
                AccountMeta::new(treasury.pubkey(), false),
                AccountMeta::new(ctrl_ms, false),
                AccountMeta::new_readonly(ctrl_key.pubkey(), true),
                AccountMeta::new(creator.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: ctrl_create,
        },
    )
    .unwrap();

    let mut mct = Vec::new();
    mct.extend_from_slice(&disc("global", "multisig_change_threshold"));
    mct.extend_from_slice(&1u16.to_le_bytes());
    mct.push(0);
    let cu = send_ix(
        &mut svm,
        &ctrl_auth,
        &[&ctrl_auth],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(ctrl_ms, false),
                AccountMeta::new_readonly(ctrl_auth.pubkey(), true),
            ],
            data: mct,
        },
    )
    .expect("multisig_change_threshold failed");
    let ctrl_acc = svm.get_account(&ctrl_ms).unwrap();
    assert_eq!(u16::from_le_bytes(ctrl_acc.data[72..74].try_into().unwrap()), 1);
    println!("[PASS] controlled multisig_change_threshold(1) ({cu} CUs)");

    // === Security Review Regression Tests (C1-C4, H1-H5) ===

    // C3: Reinitializing live multisig with original create_key must fail
    let mut reinit_ms = Vec::new();
    reinit_ms.extend_from_slice(&disc("global", "multisig_create_v2"));
    reinit_ms.push(0);
    reinit_ms.extend_from_slice(&1u16.to_le_bytes());
    reinit_ms.extend_from_slice(&1u32.to_le_bytes());
    reinit_ms.extend_from_slice(recipient.pubkey().as_ref());
    reinit_ms.push(7);
    reinit_ms.extend_from_slice(&0u32.to_le_bytes());
    reinit_ms.push(0);
    reinit_ms.push(0);
    assert!(send_ix(
        &mut svm,
        &creator,
        &[&creator, &create_key],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(program_config, false),
                AccountMeta::new(treasury.pubkey(), false),
                AccountMeta::new(multisig, false),
                AccountMeta::new_readonly(create_key.pubkey(), true),
                AccountMeta::new(creator.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: reinit_ms,
        },
    )
    .is_err());
    println!("[PASS] C3: multisig_create_v2 reinit on live multisig rejected");

    // H2: Recreating an existing proposal must fail
    let (prop1, _) = proposal_pda(&multisig, 1);
    let mut dup_prop = Vec::new();
    dup_prop.extend_from_slice(&disc("global", "proposal_create"));
    dup_prop.extend_from_slice(&1u64.to_le_bytes());
    dup_prop.push(0);
    assert!(send_ix(
        &mut svm,
        &creator,
        &[&creator, &m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop1, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(creator.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: dup_prop,
        },
    )
    .is_err());
    println!("[PASS] H2: duplicate proposal_create rejected");

    // C1: vault_transaction_execute with substituted static account key must fail
    // Create tx #3: transfer 1000 lamports from vault0 to recipient, approve it, then try to execute with `treasury` instead of `recipient`.
    let mut vtx3_msg = Vec::new();
    vtx3_msg.push(1); // num_signers
    vtx3_msg.push(1); // num_writable_signed
    vtx3_msg.push(1); // num_writable_unsigned
    vtx3_msg.push(3); // account_keys.len = 3
    vtx3_msg.extend_from_slice(vault0.as_ref());
    vtx3_msg.extend_from_slice(recipient.pubkey().as_ref());
    vtx3_msg.extend_from_slice(SYSTEM_PROGRAM_ID.as_ref());
    vtx3_msg.push(1); // instructions.len = 1
    vtx3_msg.push(2);
    vtx3_msg.push(2); // account_indexes.len = 2
    vtx3_msg.push(0);
    vtx3_msg.push(1);
    let mut ix_d = Vec::new();
    ix_d.extend_from_slice(&2u32.to_le_bytes());
    ix_d.extend_from_slice(&1000u64.to_le_bytes());
    vtx3_msg.extend_from_slice(&(ix_d.len() as u16).to_le_bytes());
    vtx3_msg.extend_from_slice(&ix_d);
    vtx3_msg.push(0); // address_table_lookups.len = 0

    let (vtx3, _) = tx_pda(&multisig, 6);
    let (prop3, _) = proposal_pda(&multisig, 6);
    let mut vtx3_create = Vec::new();
    vtx3_create.extend_from_slice(&disc("global", "vault_transaction_create"));
    vtx3_create.push(0);
    vtx3_create.push(0);
    vtx3_create.extend_from_slice(&(vtx3_msg.len() as u32).to_le_bytes());
    vtx3_create.extend_from_slice(&vtx3_msg);
    vtx3_create.push(0);
    send_ix(
        &mut svm,
        &creator,
        &[&creator, &m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(multisig, false),
                AccountMeta::new(vtx3, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(creator.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: vtx3_create,
        },
    )
    .expect("vault_transaction_create #3 failed");

    let mut prop3_create = Vec::new();
    prop3_create.extend_from_slice(&disc("global", "proposal_create"));
    prop3_create.extend_from_slice(&6u64.to_le_bytes());
    prop3_create.push(0);
    send_ix(
        &mut svm,
        &creator,
        &[&creator, &m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop3, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(creator.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: prop3_create,
        },
    )
    .expect("proposal_create #3 failed");

    for voter in [&m1, &m2, &m3] {
        let mut app = Vec::new();
        app.extend_from_slice(&disc("global", "proposal_approve"));
        app.push(0);
        send_ix(
            &mut svm,
            &creator,
            &[&creator, voter],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(multisig, false),
                    AccountMeta::new_readonly(voter.pubkey(), true),
                    AccountMeta::new(prop3, false),
                ],
                data: app,
            },
        )
        .expect("proposal_approve #3 failed");
    }

    // Attempt execute with `treasury` substituted for `recipient`!
    assert!(send_ix(
        &mut svm,
        &creator,
        &[&creator, &m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop3, false),
                AccountMeta::new_readonly(vtx3, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(vault0, false),
                AccountMeta::new(treasury.pubkey(), false), // WRONG static account!
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: disc("global", "vault_transaction_execute").to_vec(),
        },
    )
    .is_err());
    println!("[PASS] C1: vault_transaction_execute with substituted static account rejected");

    // H5: Attempt to close stale/non-stale Approved vault tx #3 with a fake empty proposal account
    let fake_empty_prop = Keypair::new();
    assert!(send_ix(
        &mut svm,
        &creator,
        &[&creator],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(fake_empty_prop.pubkey(), false),
                AccountMeta::new(vtx3, false),
                AccountMeta::new(creator.pubkey(), false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: disc("global", "vault_transaction_accounts_close").to_vec(),
        },
    )
    .is_err());
    println!("[PASS] H5: vault_transaction_accounts_close with non-PDA empty proposal rejected");

    // L1: Strict Borsh bool (reject non-0/1) & trailing-byte rejection
    let (tx_l1, _) = tx_pda(&multisig, 7);
    let mut cfg_l1 = Vec::new();
    cfg_l1.extend_from_slice(&disc("global", "config_transaction_create"));
    cfg_l1.extend_from_slice(&1u32.to_le_bytes()); // actions.len = 1
    cfg_l1.push(2); // ChangeThreshold
    cfg_l1.extend_from_slice(&2u16.to_le_bytes());
    cfg_l1.push(0); // memo = None
    send_ix(
        &mut svm,
        &creator,
        &[&creator, &m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(multisig, false),
                AccountMeta::new(tx_l1, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(creator.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: cfg_l1,
        },
    )
    .expect("config_transaction_create L1 failed");

    let (prop_l1, _) = proposal_pda(&multisig, 7);
    let mut prop_l1_bad_bool = Vec::new();
    prop_l1_bad_bool.extend_from_slice(&disc("global", "proposal_create"));
    prop_l1_bad_bool.extend_from_slice(&7u64.to_le_bytes());
    prop_l1_bad_bool.push(2); // invalid bool (must be 0 or 1)
    assert!(send_ix(
        &mut svm,
        &creator,
        &[&creator, &m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop_l1, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(creator.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: prop_l1_bad_bool,
        },
    )
    .is_err());

    let mut prop_l1_ok = Vec::new();
    prop_l1_ok.extend_from_slice(&disc("global", "proposal_create"));
    prop_l1_ok.extend_from_slice(&7u64.to_le_bytes());
    prop_l1_ok.push(0);
    send_ix(
        &mut svm,
        &creator,
        &[&creator, &m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(prop_l1, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(creator.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: prop_l1_ok,
        },
    )
    .expect("proposal_create L1 failed");

    let mut app_trailing = Vec::new();
    app_trailing.extend_from_slice(&disc("global", "proposal_approve"));
    app_trailing.push(0); // memo = None
    app_trailing.push(0xaa); // unexpected trailing byte
    assert!(send_ix(
        &mut svm,
        &creator,
        &[&creator, &m1],
        Instruction {
            program_id: SQUADS_V4_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new_readonly(m1.pubkey(), true),
                AccountMeta::new(prop_l1, false),
            ],
            data: app_trailing,
        },
    )
    .is_err());
    println!("[PASS] L1: non-0/1 bool and trailing instruction bytes rejected");

    if is_full_build {
        // Create controlled multisig B (1 member, config_authority = m1) for M6, C2, C4
        let create_key_b = Keypair::new();
        let (multisig_b, _) = multisig_pda(&create_key_b.pubkey());
        let (vault0_b, _) = vault_pda(&multisig_b, 0);
        let mut create_b = Vec::new();
        create_b.extend_from_slice(&disc("global", "multisig_create_v2"));
        create_b.push(1); // config_authority = Some(m1)
        create_b.extend_from_slice(m1.pubkey().as_ref());
        create_b.extend_from_slice(&1u16.to_le_bytes()); // threshold = 1
        create_b.extend_from_slice(&1u32.to_le_bytes()); // members.len = 1
        create_b.extend_from_slice(m1.pubkey().as_ref());
        create_b.push(7);
        create_b.extend_from_slice(&0u32.to_le_bytes()); // time_lock = 0
        create_b.push(0); // rent_collector = None
        create_b.push(0); // memo = None
        send_ix(
            &mut svm,
            &creator,
            &[&creator, &create_key_b],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(program_config, false),
                    AccountMeta::new(treasury.pubkey(), false),
                    AccountMeta::new(multisig_b, false),
                    AccountMeta::new_readonly(create_key_b.pubkey(), true),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: create_b,
            },
        )
        .expect("multisig_create_v2 B failed");

        // M6: multisig_add_member grows multisig account capacity
        let len_before = svm.get_account(&multisig_b).unwrap().data.len();
        let mut add_mem = Vec::new();
        add_mem.extend_from_slice(&disc("global", "multisig_add_member"));
        add_mem.extend_from_slice(m2.pubkey().as_ref());
        add_mem.push(7);
        add_mem.push(0); // memo = None
        send_ix(
            &mut svm,
            &creator,
            &[&creator, &m1],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new(multisig_b, false),
                    AccountMeta::new_readonly(m1.pubkey(), true),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: add_mem,
            },
        )
        .expect("multisig_add_member failed");
        let len_after = svm.get_account(&multisig_b).unwrap().data.len();
        assert!(len_after > len_before);
        let mut add_mem3 = Vec::new();
        add_mem3.extend_from_slice(&disc("global", "multisig_add_member"));
        add_mem3.extend_from_slice(m3.pubkey().as_ref());
        add_mem3.push(7);
        add_mem3.push(0); // memo = None
        send_ix(
            &mut svm,
            &creator,
            &[&creator, &m1],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new(multisig_b, false),
                    AccountMeta::new_readonly(m1.pubkey(), true),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: add_mem3,
            },
        )
        .expect("multisig_add_member #3 failed");
        let len_after_3 = svm.get_account(&multisig_b).unwrap().data.len();
        assert_eq!(len_after_3, len_after + 33);
        println!("[PASS] M6: multisig_add_member grew account capacity ({len_before} -> {len_after} -> {len_after_3} bytes)");

        // Add spending limit on multisig_b for C2 & C4
        let sl_create_key = Keypair::new();
        let (sl_b, _) = Address::find_program_address(
            &[
                b"multisig",
                multisig_b.as_ref(),
                b"spending_limit",
                sl_create_key.pubkey().as_ref(),
            ],
            &SQUADS_V4_PROGRAM_ID,
        );
        let mut add_sl = Vec::new();
        add_sl.extend_from_slice(&disc("global", "multisig_add_spending_limit"));
        add_sl.extend_from_slice(sl_create_key.pubkey().as_ref());
        add_sl.push(0); // vault_index = 0
        add_sl.extend_from_slice(SYSTEM_PROGRAM_ID.as_ref()); // mint = SOL (SystemProgram)
        add_sl.extend_from_slice(&1_000_000_000u64.to_le_bytes()); // amount = 1 SOL
        add_sl.push(0); // period = OneTime
        add_sl.extend_from_slice(&1u32.to_le_bytes()); // members.len = 1
        add_sl.extend_from_slice(m1.pubkey().as_ref());
        add_sl.extend_from_slice(&0u32.to_le_bytes()); // destinations.len = 0
        add_sl.push(0); // memo = None
        send_ix(
            &mut svm,
            &creator,
            &[&creator, &m1],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(multisig_b, false),
                    AccountMeta::new_readonly(m1.pubkey(), true),
                    AccountMeta::new(sl_b, false),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: add_sl,
            },
        )
        .expect("multisig_add_spending_limit failed");

        // C2: multisig A attempts autonomous ConfigAction::RemoveSpendingLimit on multisig_b's sl_b
        let sl_b_before = svm.get_account(&sl_b).unwrap();
        let (tx_c2, _) = tx_pda(&multisig, 8);
        let mut cfg_c2 = Vec::new();
        cfg_c2.extend_from_slice(&disc("global", "config_transaction_create"));
        cfg_c2.extend_from_slice(&1u32.to_le_bytes()); // actions.len = 1
        cfg_c2.push(5); // ConfigAction::RemoveSpendingLimit
        cfg_c2.extend_from_slice(sl_b.as_ref());
        cfg_c2.push(0); // memo = None
        send_ix(
            &mut svm,
            &creator,
            &[&creator, &m1],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new(multisig, false),
                    AccountMeta::new(tx_c2, false),
                    AccountMeta::new_readonly(m1.pubkey(), true),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: cfg_c2,
            },
        )
        .expect("config_transaction_create C2 failed");

        let (prop_c2, _) = proposal_pda(&multisig, 8);
        let mut prop_c2_create = Vec::new();
        prop_c2_create.extend_from_slice(&disc("global", "proposal_create"));
        prop_c2_create.extend_from_slice(&8u64.to_le_bytes());
        prop_c2_create.push(0);
        send_ix(
            &mut svm,
            &creator,
            &[&creator, &m1],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(multisig, false),
                    AccountMeta::new(prop_c2, false),
                    AccountMeta::new_readonly(m1.pubkey(), true),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: prop_c2_create,
            },
        )
        .expect("proposal_create C2 failed");

        for voter in [&m1, &m2, &m3] {
            let mut app = Vec::new();
            app.extend_from_slice(&disc("global", "proposal_approve"));
            app.push(0);
            send_ix(
                &mut svm,
                &creator,
                &[&creator, voter],
                Instruction {
                    program_id: SQUADS_V4_PROGRAM_ID,
                    accounts: vec![
                        AccountMeta::new_readonly(multisig, false),
                        AccountMeta::new_readonly(voter.pubkey(), true),
                        AccountMeta::new(prop_c2, false),
                    ],
                    data: app,
                },
            )
            .expect("proposal_approve C2 failed");
        }

        assert!(send_ix(
            &mut svm,
            &creator,
            &[&creator, &m1],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new(multisig, false),
                    AccountMeta::new_readonly(m1.pubkey(), true),
                    AccountMeta::new(prop_c2, false),
                    AccountMeta::new_readonly(tx_c2, false),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                    AccountMeta::new(sl_b, false), // cross-multisig target!
                ],
                data: disc("global", "config_transaction_execute").to_vec(),
            },
        )
        .is_err());
        let sl_b_after = svm.get_account(&sl_b).unwrap();
        assert_eq!(sl_b_after.lamports, sl_b_before.lamports);
        assert_eq!(sl_b_after.data, sl_b_before.data);
        println!("[PASS] C2: cross-multisig RemoveSpendingLimit rejected & target unchanged");

        // C4: spending_limit_use with unvalidated transfer program rejected & vault balance unchanged
        svm.airdrop(&vault0_b, 1_000_000_000).unwrap();
        let vault0_b_before = svm.get_account(&vault0_b).unwrap().lamports;
        let mut use_sl = Vec::new();
        use_sl.extend_from_slice(&disc("global", "spending_limit_use"));
        use_sl.extend_from_slice(&100_000u64.to_le_bytes());
        use_sl.push(9); // decimals
        use_sl.push(0); // memo = None
        assert!(send_ix(
            &mut svm,
            &creator,
            &[&creator, &m1],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(multisig_b, false),
                    AccountMeta::new_readonly(m1.pubkey(), true),
                    AccountMeta::new(sl_b, false),
                    AccountMeta::new(vault0_b, false),
                    AccountMeta::new(recipient.pubkey(), false),
                    AccountMeta::new_readonly(SQUADS_V4_PROGRAM_ID, false), // fake transfer program!
                ],
                data: use_sl,
            },
        )
        .is_err());
        let vault0_b_after = svm.get_account(&vault0_b).unwrap().lamports;
        assert_eq!(vault0_b_after, vault0_b_before);
        println!("[PASS] C4: spending_limit_use with invalid transfer program rejected & vault unchanged");

        // Deterministic buffered-vault CU regression test (fixed seeds, no random bump variance)
        let create_key_cu = Keypair::new_from_array([0x42u8; 32]);
        let m_cu = Keypair::new_from_array([0x43u8; 32]);
        svm.airdrop(&m_cu.pubkey(), 1_000_000_000).unwrap();
        let (ms_cu, _) = multisig_pda(&create_key_cu.pubkey());
        let (vault0_cu, _) = vault_pda(&ms_cu, 0);
        let mut create_cu = Vec::new();
        create_cu.extend_from_slice(&disc("global", "multisig_create_v2"));
        create_cu.push(0); // config_authority = None
        create_cu.extend_from_slice(&1u16.to_le_bytes()); // threshold = 1
        create_cu.extend_from_slice(&1u32.to_le_bytes()); // members.len = 1
        create_cu.extend_from_slice(m_cu.pubkey().as_ref());
        create_cu.push(7);
        create_cu.extend_from_slice(&0u32.to_le_bytes());
        create_cu.push(0);
        create_cu.push(0);
        send_ix(
            &mut svm,
            &creator,
            &[&creator, &create_key_cu],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(program_config, false),
                    AccountMeta::new(treasury.pubkey(), false),
                    AccountMeta::new(ms_cu, false),
                    AccountMeta::new_readonly(create_key_cu.pubkey(), true),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: create_cu,
            },
        )
        .expect("multisig_create_v2 CU failed");

        let (tx_buf_cu, _) = Address::find_program_address(
            &[
                b"multisig",
                ms_cu.as_ref(),
                b"transaction_buffer",
                m_cu.pubkey().as_ref(),
                &[0u8],
            ],
            &SQUADS_V4_PROGRAM_ID,
        );
        let mut buf_msg = Vec::new();
        buf_msg.push(1);
        buf_msg.push(1);
        buf_msg.push(1);
        buf_msg.push(3);
        buf_msg.extend_from_slice(vault0_cu.as_ref());
        buf_msg.extend_from_slice(recipient.pubkey().as_ref());
        buf_msg.extend_from_slice(SYSTEM_PROGRAM_ID.as_ref());
        buf_msg.push(1);
        buf_msg.push(2);
        buf_msg.push(2);
        buf_msg.push(0);
        buf_msg.push(1);
        let mut st_data = Vec::new();
        st_data.extend_from_slice(&2u32.to_le_bytes());
        st_data.extend_from_slice(&1000u64.to_le_bytes());
        buf_msg.extend_from_slice(&(st_data.len() as u16).to_le_bytes());
        buf_msg.extend_from_slice(&st_data);
        buf_msg.push(0);

        let mut h = Sha256::new();
        h.update(&buf_msg);
        let msg_hash: [u8; 32] = h.finalize().into();

        let mut tb_create = Vec::new();
        tb_create.extend_from_slice(&disc("global", "transaction_buffer_create"));
        tb_create.push(0); // buffer_index
        tb_create.push(0); // vault_index
        tb_create.extend_from_slice(&msg_hash);
        tb_create.extend_from_slice(&(buf_msg.len() as u16).to_le_bytes());
        tb_create.extend_from_slice(&(buf_msg.len() as u32).to_le_bytes());
        tb_create.extend_from_slice(&buf_msg);
        send_ix(
            &mut svm,
            &creator,
            &[&creator, &m_cu],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(ms_cu, false),
                    AccountMeta::new(tx_buf_cu, false),
                    AccountMeta::new_readonly(m_cu.pubkey(), true),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: tb_create,
            },
        )
        .expect("transaction_buffer_create CU failed");

        let (tx_cu, _) = tx_pda(&ms_cu, 1);
        let mut vt_from_buf = Vec::new();
        vt_from_buf.extend_from_slice(&disc("global", "vault_transaction_create_from_buffer"));
        vt_from_buf.push(0); // vault_index
        vt_from_buf.push(0); // ephemeral_signers
        vt_from_buf.extend_from_slice(&6u32.to_le_bytes()); // placeholder 6 zero bytes
        vt_from_buf.extend_from_slice(&[0u8; 6]);
        vt_from_buf.push(0); // memo = None
        let cu_from_buf = send_ix(
            &mut svm,
            &creator,
            &[&creator, &m_cu],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new(ms_cu, false),
                    AccountMeta::new(tx_cu, false),
                    AccountMeta::new_readonly(m_cu.pubkey(), true),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                    AccountMeta::new(tx_buf_cu, false),
                    AccountMeta::new(m_cu.pubkey(), false),
                ],
                data: vt_from_buf,
            },
        )
        .expect("vault_transaction_create_from_buffer CU failed");
        assert!(
            cu_from_buf < 1_000_000,
            "vault_transaction_create_from_buffer exceeded 1M CUs: {cu_from_buf}"
        );
        println!("[PASS] Deterministic buffered-vault CU regression ({cu_from_buf} CUs < 1M)");

        // Deterministic controlled multisig + addSpendingLimit CU regression
        let ctrl_cu_key = Keypair::new_from_array([0x44u8; 32]);
        let sl_cu_key = Keypair::new_from_array([0x45u8; 32]);
        let (ctrl_ms_cu, _) = multisig_pda(&ctrl_cu_key.pubkey());
        let (sl_cu_pda, _) = Address::find_program_address(
            &[
                b"multisig",
                ctrl_ms_cu.as_ref(),
                b"spending_limit",
                sl_cu_key.pubkey().as_ref(),
            ],
            &SQUADS_V4_PROGRAM_ID,
        );
        let mut ctrl_create_data = Vec::new();
        ctrl_create_data.extend_from_slice(&disc("global", "multisig_create_v2"));
        ctrl_create_data.push(1); // config_authority = Some(m_cu)
        ctrl_create_data.extend_from_slice(m_cu.pubkey().as_ref());
        ctrl_create_data.extend_from_slice(&1u16.to_le_bytes());
        ctrl_create_data.extend_from_slice(&1u32.to_le_bytes());
        ctrl_create_data.extend_from_slice(m_cu.pubkey().as_ref());
        ctrl_create_data.push(7);
        ctrl_create_data.extend_from_slice(&0u32.to_le_bytes());
        ctrl_create_data.push(0);
        ctrl_create_data.push(0);
        let cu_ms = send_ix(
            &mut svm,
            &creator,
            &[&creator, &ctrl_cu_key],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(program_config, false),
                    AccountMeta::new(treasury.pubkey(), false),
                    AccountMeta::new(ctrl_ms_cu, false),
                    AccountMeta::new_readonly(ctrl_cu_key.pubkey(), true),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: ctrl_create_data,
            },
        )
        .expect("controlled multisig_create_v2 CU failed");

        let mut add_sl_cu = Vec::new();
        add_sl_cu.extend_from_slice(&disc("global", "multisig_add_spending_limit"));
        add_sl_cu.extend_from_slice(sl_cu_key.pubkey().as_ref());
        add_sl_cu.push(0);
        add_sl_cu.extend_from_slice(SYSTEM_PROGRAM_ID.as_ref());
        add_sl_cu.extend_from_slice(&100_000_000u64.to_le_bytes());
        add_sl_cu.push(1); // Day
        add_sl_cu.extend_from_slice(&1u32.to_le_bytes());
        add_sl_cu.extend_from_slice(m_cu.pubkey().as_ref());
        add_sl_cu.extend_from_slice(&0u32.to_le_bytes());
        add_sl_cu.push(0);
        let cu_sl = send_ix(
            &mut svm,
            &creator,
            &[&creator, &m_cu],
            Instruction {
                program_id: SQUADS_V4_PROGRAM_ID,
                accounts: vec![
                    AccountMeta::new_readonly(ctrl_ms_cu, false),
                    AccountMeta::new_readonly(m_cu.pubkey(), true),
                    AccountMeta::new(sl_cu_pda, false),
                    AccountMeta::new(creator.pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: add_sl_cu,
            },
        )
        .expect("multisig_add_spending_limit CU failed");
        assert!(
            cu_ms + cu_sl < 1_000_000,
            "controlled multisig + addSpendingLimit exceeded 1M combined CUs: {cu_ms} + {cu_sl}"
        );
        println!("[PASS] Deterministic controlled multisig + addSpendingLimit CU regression ({cu_ms} + {cu_sl} CUs < 1M)");
    }

    println!("\nAll Squads v4 drop-in LiteSVM compatibility tests PASSED!");
}
