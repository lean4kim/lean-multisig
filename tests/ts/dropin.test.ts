import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  AccountInfo,
  AddressLookupTableAccount,
  AddressLookupTableProgram,
  ComputeBudgetProgram,
  Connection,
  Keypair,
  LAMPORTS_PER_SOL,
  PublicKey,
  SystemProgram,
  Transaction,
  TransactionInstruction,
  TransactionMessage,
} from "@solana/web3.js";
import * as multisig from "@sqds/multisig";
import { FailedTransactionMetadata, LiteSVM } from "litesvm";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const SO_PATH = path.resolve(__dirname, "../../build/lean_multisig.so");

const { Permission, Permissions } = multisig.types;
const { Multisig, Proposal, VaultTransaction, ConfigTransaction } =
  multisig.accounts;

type Address = Parameters<LiteSVM["getAccount"]>[0];
type KitTx = Parameters<LiteSVM["sendTransaction"]>[0];

const addr = (pk: PublicKey): Address => pk.toBase58() as Address;

function toKitTx(tx: Transaction): KitTx {
  const messageBytes = new Uint8Array(tx.serializeMessage());
  const signatures: Record<string, Uint8Array> = {};
  for (const sig of tx.signatures) {
    if (!sig.signature) {
      throw new Error(`Missing signature for ${sig.publicKey.toBase58()}`);
    }
    signatures[sig.publicKey.toBase58()] = new Uint8Array(sig.signature);
  }
  return { messageBytes, signatures } as unknown as KitTx;
}

function makeConnectionShim(svm: LiteSVM): Connection {
  return {
    async getAccountInfo(
      publicKey: PublicKey
    ): Promise<AccountInfo<Buffer> | null> {
      const acc = svm.getAccount(addr(publicKey));
      if (!acc.exists) return null;
      return {
        data: Buffer.from(acc.data),
        executable: acc.executable,
        lamports: Number(acc.lamports),
        owner: new PublicKey(acc.programAddress),
        rentEpoch: 0,
      };
    },
    async getAddressLookupTable(accountKey: PublicKey) {
      const acc = svm.getAccount(addr(accountKey));
      if (!acc.exists) return { context: { slot: 0 }, value: null };
      return {
        context: { slot: 0 },
        value: new AddressLookupTableAccount({
          key: accountKey,
          state: AddressLookupTableAccount.deserialize(Uint8Array.from(acc.data)),
        }),
      };
    },
    async getMultipleAccountsInfo(
      publicKeys: PublicKey[]
    ): Promise<(AccountInfo<Buffer> | null)[]> {
      return Promise.all(
        publicKeys.map(async (pk) => {
          const acc = svm.getAccount(addr(pk));
          if (!acc.exists) return null;
          return {
            data: Buffer.from(acc.data),
            executable: acc.executable,
            lamports: Number(acc.lamports),
            owner: new PublicKey(acc.programAddress),
            rentEpoch: 0,
          };
        })
      );
    },
  } as unknown as Connection;
}

function sendIx(
  svm: LiteSVM,
  payer: Keypair,
  signers: Keypair[],
  ixs: TransactionInstruction[],
  label: string
) {
  const tx = new Transaction();
  tx.recentBlockhash = svm.latestBlockhash() as string;
  tx.feePayer = payer.publicKey;
  tx.add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs);
  tx.sign(payer, ...signers);
  const res = svm.sendTransaction(toKitTx(tx));
  if (res instanceof FailedTransactionMetadata) {
    const logs = res.meta().logs().join("\n  ");
    throw new Error(`[${label}] failed: ${res.toString()}\n  ${logs}`);
  }
  return res;
}

function sendIxExpectFail(
  svm: LiteSVM,
  payer: Keypair,
  signers: Keypair[],
  ixs: TransactionInstruction[],
  label: string
): FailedTransactionMetadata {
  const tx = new Transaction();
  tx.recentBlockhash = svm.latestBlockhash() as string;
  tx.feePayer = payer.publicKey;
  tx.add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs);
  tx.sign(payer, ...signers);
  const res = svm.sendTransaction(toKitTx(tx));
  if (!(res instanceof FailedTransactionMetadata)) {
    throw new Error(`[${label}] unexpectedly succeeded`);
  }
  return res;
}

async function main() {
  const svm = new LiteSVM();
  svm.addProgramFromFile(addr(multisig.PROGRAM_ID), SO_PATH);
  const connection = makeConnectionShim(svm);

  const creator = Keypair.generate();
  const programConfigInitializer = Keypair.fromSeed(new Uint8Array(32).fill(7));
  const alice = Keypair.generate();
  const bob = Keypair.generate();
  const charlie = Keypair.generate();
  const treasury = Keypair.generate();
  const recipient = Keypair.generate();
  const createKey = Keypair.generate();

  for (const kp of [creator, programConfigInitializer, alice, bob, charlie, treasury]) {
    svm.airdrop(addr(kp.publicKey), BigInt(10 * LAMPORTS_PER_SOL) as never);
  }

  const [programConfigPda] = multisig.getProgramConfigPda({});
  // 0. Initialize & configure ProgramConfig via @sqds/multisig
  sendIx(
    svm,
    creator,
    [programConfigInitializer],
    [
      multisig.generated.createProgramConfigInitInstruction(
        {
          programConfig: programConfigPda,
          initializer: programConfigInitializer.publicKey,
        },
        {
          args: {
            authority: creator.publicKey,
            multisigCreationFee: 0,
            treasury: treasury.publicKey,
          },
        }
      ),
      multisig.generated.createProgramConfigSetMultisigCreationFeeInstruction(
        {
          programConfig: programConfigPda,
          authority: creator.publicKey,
        },
        {
          args: { newMultisigCreationFee: 0 },
        }
      ),
      multisig.generated.createProgramConfigSetTreasuryInstruction(
        {
          programConfig: programConfigPda,
          authority: creator.publicKey,
        },
        {
          args: { newTreasury: treasury.publicKey },
        }
      ),
    ],
    "programConfigInit + setters"
  );
  const pcAcc = await multisig.accounts.ProgramConfig.fromAccountAddress(
    connection,
    programConfigPda
  );
  assert.equal(
    pcAcc.authority.toBase58(),
    creator.publicKey.toBase58(),
    "programConfig authority"
  );
  console.log("[PASS] @sqds/multisig programConfigInit + setters + ProgramConfig.fromAccountAddress");

  const [multisigPda] = multisig.getMultisigPda({
    createKey: createKey.publicKey,
  });

  // 1. multisigCreateV2 via @sqds/multisig
  const createIx = multisig.instructions.multisigCreateV2({
    treasury: treasury.publicKey,
    creator: creator.publicKey,
    multisigPda,
    configAuthority: null,
    threshold: 2,
    members: [
      { key: alice.publicKey, permissions: Permissions.all() },
      {
        key: bob.publicKey,
        permissions: Permissions.fromPermissions([Permission.Vote]),
      },
      { key: charlie.publicKey, permissions: Permissions.all() },
    ],
    timeLock: 0,
    createKey: createKey.publicKey,
    rentCollector: null,
    memo: "lean-multisig drop-in",
  });

  sendIx(svm, creator, [createKey], [createIx], "multisigCreateV2");

  const msAcc = await Multisig.fromAccountAddress(connection, multisigPda);
  assert.equal(msAcc.threshold, 2, "threshold == 2");
  assert.equal(msAcc.members.length, 3, "members.length == 3");
  assert.equal(BigInt(msAcc.transactionIndex.toString()), 0n, "txIndex == 0");
  assert.equal(msAcc.timeLock, 0, "timeLock == 0");
  console.log("[PASS] @sqds/multisig multisigCreateV2 + Multisig.fromAccountAddress");

  // 2. VaultTransactionCreate + ProposalCreate + Approve x2 + VaultTransactionExecute + Close
  const [vaultPda] = multisig.getVaultPda({ multisigPda, index: 0 });
  svm.airdrop(addr(vaultPda), BigInt(5 * LAMPORTS_PER_SOL) as never);

  const transferAmount = 1_000_000_000;
  const transferIx = SystemProgram.transfer({
    fromPubkey: vaultPda,
    toPubkey: recipient.publicKey,
    lamports: transferAmount,
  });

  const txMsg = new TransactionMessage({
    payerKey: vaultPda,
    recentBlockhash: svm.latestBlockhash() as string,
    instructions: [transferIx],
  });

  const txIndex1 = 1n;
  const [tx1Pda] = multisig.getTransactionPda({
    multisigPda,
    index: txIndex1,
  });
  const [prop1Pda] = multisig.getProposalPda({
    multisigPda,
    transactionIndex: txIndex1,
  });

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.vaultTransactionCreate({
        multisigPda,
        transactionIndex: txIndex1,
        creator: alice.publicKey,
        vaultIndex: 0,
        ephemeralSigners: 0,
        transactionMessage: txMsg,
        memo: "pay recipient",
      }),
    ],
    "vaultTransactionCreate"
  );

  const vtAcc = await VaultTransaction.fromAccountAddress(connection, tx1Pda);
  assert.equal(vtAcc.vaultIndex, 0);
  assert.equal(BigInt(vtAcc.index.toString()), 1n);

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.proposalCreate({
        multisigPda,
        creator: alice.publicKey,
        transactionIndex: txIndex1,
      }),
    ],
    "proposalCreate(1)"
  );

  let prop1 = await Proposal.fromAccountAddress(connection, prop1Pda);
  assert.equal(prop1.status.__kind, "Active");

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.proposalApprove({
        multisigPda,
        member: alice.publicKey,
        transactionIndex: txIndex1,
      }),
    ],
    "proposalApprove(1, alice)"
  );

  sendIx(
    svm,
    bob,
    [],
    [
      multisig.instructions.proposalApprove({
        multisigPda,
        member: bob.publicKey,
        transactionIndex: txIndex1,
      }),
    ],
    "proposalApprove(1, bob)"
  );

  prop1 = await Proposal.fromAccountAddress(connection, prop1Pda);
  assert.equal(prop1.status.__kind, "Approved");
  assert.equal(prop1.approved.length, 2);

  const { instruction: execVaultIx } =
    await multisig.instructions.vaultTransactionExecute({
      connection,
      multisigPda,
      transactionIndex: txIndex1,
      member: alice.publicKey,
    });

  sendIx(svm, alice, [], [execVaultIx], "vaultTransactionExecute(1)");

  assert.equal(
    svm.getBalance(addr(recipient.publicKey)),
    BigInt(transferAmount),
    "recipient received 1 SOL"
  );
  prop1 = await Proposal.fromAccountAddress(connection, prop1Pda);
  assert.equal(prop1.status.__kind, "Executed");
  console.log("[PASS] @sqds/multisig VaultTransaction full flow + VaultTransaction.fromAccountAddress");

  // Closing with rentCollector == null must fail with Custom(6032) (RentReclamationDisabled)
  sendIxExpectFail(
    svm,
    alice,
    [],
    [
      multisig.instructions.vaultTransactionAccountsClose({
        multisigPda,
        rentCollector: alice.publicKey,
        transactionIndex: txIndex1,
      }),
    ],
    "vaultTransactionAccountsClose(1) without rentCollector"
  );
  console.log("[PASS] @sqds/multisig RentReclamationDisabled (6032) enforced");

  // 3. ConfigTransactionCreate (ChangeThreshold + SetTimeLock + SetRentCollector) + Approve x2 + Execute + Close
  const txIndex2 = 2n;
  const [tx2Pda] = multisig.getTransactionPda({
    multisigPda,
    index: txIndex2,
  });
  const [prop2Pda] = multisig.getProposalPda({
    multisigPda,
    transactionIndex: txIndex2,
  });

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.configTransactionCreate({
        multisigPda,
        transactionIndex: txIndex2,
        creator: alice.publicKey,
        actions: [
          { __kind: "ChangeThreshold", newThreshold: 1 },
          { __kind: "SetTimeLock", newTimeLock: 5 },
          { __kind: "SetRentCollector", newRentCollector: alice.publicKey },
        ],
      }),
    ],
    "configTransactionCreate(2)"
  );

  const ctAcc = await ConfigTransaction.fromAccountAddress(connection, tx2Pda);
  assert.equal(ctAcc.actions.length, 3);

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.proposalCreate({
        multisigPda,
        creator: alice.publicKey,
        transactionIndex: txIndex2,
      }),
      multisig.instructions.proposalApprove({
        multisigPda,
        member: alice.publicKey,
        transactionIndex: txIndex2,
      }),
    ],
    "proposalCreate + approve(alice) for tx2"
  );
  sendIx(
    svm,
    bob,
    [],
    [
      multisig.instructions.proposalApprove({
        multisigPda,
        member: bob.publicKey,
        transactionIndex: txIndex2,
      }),
    ],
    "proposalApprove(bob) for tx2"
  );

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.configTransactionExecute({
        multisigPda,
        member: alice.publicKey,
        transactionIndex: txIndex2,
      }),
    ],
    "configTransactionExecute(2)"
  );

  const msAfterConfig = await Multisig.fromAccountAddress(
    connection,
    multisigPda
  );
  assert.equal(msAfterConfig.threshold, 1, "threshold updated to 1");
  assert.equal(msAfterConfig.timeLock, 5, "timeLock updated to 5");
  assert.equal(
    BigInt(msAfterConfig.staleTransactionIndex.toString()),
    2n,
    "staleTransactionIndex == 2"
  );

  svm.expireBlockhash();
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.vaultTransactionAccountsClose({
        multisigPda,
        rentCollector: alice.publicKey,
        transactionIndex: txIndex1,
      }),
    ],
    "vaultTransactionAccountsClose(1)"
  );
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.configTransactionAccountsClose({
        multisigPda,
        rentCollector: alice.publicKey,
        transactionIndex: txIndex2,
      }),
    ],
    "configTransactionAccountsClose(2)"
  );
  assert.equal(svm.getAccount(addr(tx1Pda)).exists, false, "tx1Pda closed");
  assert.equal(svm.getAccount(addr(prop1Pda)).exists, false, "prop1Pda closed");
  assert.equal(svm.getAccount(addr(tx2Pda)).exists, false, "tx2Pda closed");
  assert.equal(svm.getAccount(addr(prop2Pda)).exists, false, "prop2Pda closed");
  console.log("[PASS] @sqds/multisig ConfigTransaction + Vault/Config AccountsClose");

  // 4. Draft -> Activate -> Execute permission check -> Approve -> Cancel
  const txIndex3 = 3n;
  const [prop3Pda] = multisig.getProposalPda({
    multisigPda,
    transactionIndex: txIndex3,
  });
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.configTransactionCreate({
        multisigPda,
        transactionIndex: txIndex3,
        creator: alice.publicKey,
        actions: [{ __kind: "SetTimeLock", newTimeLock: 0 }],
      }),
      multisig.instructions.proposalCreate({
        multisigPda,
        creator: alice.publicKey,
        transactionIndex: txIndex3,
        isDraft: true,
      }),
    ],
    "draft proposal(3)"
  );

  let prop3 = await Proposal.fromAccountAddress(connection, prop3Pda);
  assert.equal(prop3.status.__kind, "Draft");

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.proposalActivate({
        multisigPda,
        member: alice.publicKey,
        transactionIndex: txIndex3,
      }),
    ],
    "proposalActivate(3)"
  );
  prop3 = await Proposal.fromAccountAddress(connection, prop3Pda);
  assert.equal(prop3.status.__kind, "Active");

  // Bob cannot execute (lacks Execute permission)
  sendIxExpectFail(
    svm,
    bob,
    [],
    [
      multisig.instructions.configTransactionExecute({
        multisigPda,
        member: bob.publicKey,
        transactionIndex: txIndex3,
      }),
    ],
    "bob cannot execute"
  );

  // Approve by Alice -> Approved (threshold=1), then Cancel by Alice -> Cancelled
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.proposalApprove({
        multisigPda,
        member: alice.publicKey,
        transactionIndex: txIndex3,
      }),
      multisig.instructions.proposalCancel({
        multisigPda,
        member: alice.publicKey,
        transactionIndex: txIndex3,
      }),
    ],
    "approve + cancel(3)"
  );
  prop3 = await Proposal.fromAccountAddress(connection, prop3Pda);
  assert.equal(prop3.status.__kind, "Cancelled");
  console.log("[PASS] @sqds/multisig Draft -> Activate -> Approve -> Cancel");

  // 5. Ephemeral Signer + Address Lookup Table (LUT) in VaultTransaction
  const txIndex4 = 4n;
  const [tx4Pda] = multisig.getTransactionPda({
    multisigPda,
    index: txIndex4,
  });
  const [ephem0Pda] = multisig.getEphemeralSignerPda({
    transactionPda: tx4Pda,
    ephemeralSignerIndex: 0,
  });
  svm.airdrop(addr(ephem0Pda), BigInt(2 * LAMPORTS_PER_SOL) as never);

  const lutRecipient = Keypair.generate();
  const lutKey = Keypair.generate().publicKey;
  // Seed a valid AddressLookupTable account owned by AddressLookupTab1e1111111111111111111111111
  const lutData = Buffer.alloc(56 + 32);
  lutData.writeUInt32LE(1, 0); // LookupTable type discriminator = 1
  lutData.writeBigUInt64LE(0xffffffffffffffffn, 4); // deactivationSlot = u64::MAX
  lutRecipient.publicKey.toBuffer().copy(lutData, 56);
  svm.setAccount({
    address: addr(lutKey),
    lamports: 1_000_000_000n as never,
    data: new Uint8Array(lutData),
    executable: false,
    programAddress: addr(AddressLookupTableProgram.programId),
    space: BigInt(lutData.length),
  });
  const lutAccount = new AddressLookupTableAccount({
    key: lutKey,
    state: {
      deactivationSlot: 0xffffffffffffffffn,
      lastExtendedSlot: 0,
      lastExtendedSlotStartIndex: 0,
      authority: undefined,
      addresses: [lutRecipient.publicKey],
    },
  });

  const ephemTransferIx = SystemProgram.transfer({
    fromPubkey: ephem0Pda,
    toPubkey: lutRecipient.publicKey,
    lamports: 500_000_000,
  });
  const tx4Msg = new TransactionMessage({
    payerKey: vaultPda,
    recentBlockhash: svm.latestBlockhash() as string,
    instructions: [ephemTransferIx],
  });

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.vaultTransactionCreate({
        multisigPda,
        transactionIndex: txIndex4,
        creator: alice.publicKey,
        vaultIndex: 0,
        ephemeralSigners: 1,
        transactionMessage: tx4Msg,
        addressLookupTableAccounts: [lutAccount],
      }),
    ],
    "vaultTransactionCreate(4) with ephem + LUT"
  );
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.proposalCreate({
        multisigPda,
        creator: alice.publicKey,
        transactionIndex: txIndex4,
      }),
      multisig.instructions.proposalApprove({
        multisigPda,
        member: alice.publicKey,
        transactionIndex: txIndex4,
      }),
    ],
    "proposalCreate + approve(4)"
  );

  const vt4 = await VaultTransaction.fromAccountAddress(connection, tx4Pda);
  assert.equal(vt4.ephemeralSignerBumps.length, 1, "1 ephemeral signer bump");
  assert.equal(vt4.message.addressTableLookups.length, 1, "1 LUT lookup");

  // Advance clock past timeLock (5s)
  const clk = svm.getClock();
  clk.unixTimestamp += 6n;
  svm.setClock(clk);

  const { instruction: execLutIx } =
    await multisig.instructions.vaultTransactionExecute({
      connection,
      multisigPda,
      transactionIndex: txIndex4,
      member: alice.publicKey,
    });
  sendIx(svm, alice, [], [execLutIx], "vaultTransactionExecute(4) ephem + LUT");
  assert.equal(
    svm.getBalance(addr(lutRecipient.publicKey)),
    500_000_000n,
    "lutRecipient received 0.5 SOL signed by ephemeral signer PDA via LUT"
  );
  console.log("[PASS] @sqds/multisig Ephemeral Signer + Address Lookup Table (LUT) VaultTransaction");

  // 6. Batch lifecycle via @sqds/multisig: batchCreate -> draft proposal -> batchAddTransaction x2 -> activate -> approve -> execute x2 -> close
  const batchIdx = 5n;
  const [batchPda] = multisig.getTransactionPda({
    multisigPda,
    index: batchIdx,
  });
  const [batchPropPda] = multisig.getProposalPda({
    multisigPda,
    transactionIndex: batchIdx,
  });
  const [btx1Pda] = multisig.getBatchTransactionPda({
    multisigPda,
    batchIndex: batchIdx,
    transactionIndex: 1,
  });
  const [btx2Pda] = multisig.getBatchTransactionPda({
    multisigPda,
    batchIndex: batchIdx,
    transactionIndex: 2,
  });
  const batchRecip1 = Keypair.generate().publicKey;
  const batchRecip2 = Keypair.generate().publicKey;

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.batchCreate({
        multisigPda,
        batchIndex: batchIdx,
        creator: alice.publicKey,
        vaultIndex: 0,
      }),
    ],
    "batchCreate"
  );
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.proposalCreate({
        multisigPda,
        creator: alice.publicKey,
        transactionIndex: batchIdx,
        isDraft: true,
      }),
    ],
    "proposalCreate(draft)"
  );

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.batchAddTransaction({
        multisigPda,
        batchIndex: batchIdx,
        vaultIndex: 0,
        transactionIndex: 1,
        member: alice.publicKey,
        ephemeralSigners: 0,
        transactionMessage: new TransactionMessage({
          payerKey: vaultPda,
          recentBlockhash: svm.latestBlockhash() as string,
          instructions: [
            SystemProgram.transfer({
              fromPubkey: vaultPda,
              toPubkey: batchRecip1,
              lamports: 100_000_000,
            }),
          ],
        }),
      }),
    ],
    "batchAddTransaction(1)"
  );
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.batchAddTransaction({
        multisigPda,
        batchIndex: batchIdx,
        vaultIndex: 0,
        transactionIndex: 2,
        member: alice.publicKey,
        ephemeralSigners: 0,
        transactionMessage: new TransactionMessage({
          payerKey: vaultPda,
          recentBlockhash: svm.latestBlockhash() as string,
          instructions: [
            SystemProgram.transfer({
              fromPubkey: vaultPda,
              toPubkey: batchRecip2,
              lamports: 200_000_000,
            }),
          ],
        }),
      }),
    ],
    "batchAddTransaction(2)"
  );

  const batchAcc = await multisig.accounts.Batch.fromAccountAddress(
    connection,
    batchPda
  );
  assert.equal(batchAcc.size, 2, "batch.size == 2");

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.proposalActivate({
        multisigPda,
        member: alice.publicKey,
        transactionIndex: batchIdx,
      }),
      multisig.instructions.proposalApprove({
        multisigPda,
        member: alice.publicKey,
        transactionIndex: batchIdx,
      }),
    ],
    "activate + approve batch(5)"
  );

  const clk2 = svm.getClock();
  clk2.unixTimestamp += 6n;
  svm.setClock(clk2);

  const { instruction: execBatch1 } =
    await multisig.instructions.batchExecuteTransaction({
      connection,
      multisigPda,
      batchIndex: batchIdx,
      transactionIndex: 1,
      member: alice.publicKey,
    });
  sendIx(svm, alice, [], [execBatch1], "batchExecuteTransaction(1)");

  const { instruction: execBatch2 } =
    await multisig.instructions.batchExecuteTransaction({
      connection,
      multisigPda,
      batchIndex: batchIdx,
      transactionIndex: 2,
      member: alice.publicKey,
    });
  sendIx(svm, alice, [], [execBatch2], "batchExecuteTransaction(2)");

  assert.equal(svm.getBalance(addr(batchRecip1)), 100_000_000n);
  assert.equal(svm.getBalance(addr(batchRecip2)), 200_000_000n);
  const batchPropAfter = await Proposal.fromAccountAddress(
    connection,
    batchPropPda
  );
  assert.equal(batchPropAfter.status.__kind, "Executed");

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.vaultBatchTransactionAccountClose({
        multisigPda,
        batchIndex: batchIdx,
        transactionIndex: 2,
        rentCollector: alice.publicKey,
      }),
      multisig.instructions.vaultBatchTransactionAccountClose({
        multisigPda,
        batchIndex: batchIdx,
        transactionIndex: 1,
        rentCollector: alice.publicKey,
      }),
      multisig.instructions.batchAccountsClose({
        multisigPda,
        batchIndex: batchIdx,
        rentCollector: alice.publicKey,
      }),
    ],
    "close batch accounts"
  );
  assert.equal(svm.getAccount(addr(btx1Pda)).exists, false);
  assert.equal(svm.getAccount(addr(btx2Pda)).exists, false);
  assert.equal(svm.getAccount(addr(batchPda)).exists, false);
  assert.equal(svm.getAccount(addr(batchPropPda)).exists, false);
  console.log("[PASS] @sqds/multisig Batch full lifecycle (create, add x2, exec x2, close)");

  // 7. SpendingLimit lifecycle via @sqds/multisig (controlled multisig)
  const ctrlCreateKey = Keypair.generate();
  const [ctrlMsPda] = multisig.getMultisigPda({
    createKey: ctrlCreateKey.publicKey,
  });
  const [ctrlVaultPda] = multisig.getVaultPda({
    multisigPda: ctrlMsPda,
    index: 0,
  });
  svm.airdrop(addr(ctrlVaultPda), BigInt(5 * LAMPORTS_PER_SOL) as never);

  const slCreateKey = Keypair.generate().publicKey;
  const [slPda] = multisig.getSpendingLimitPda({
    multisigPda: ctrlMsPda,
    createKey: slCreateKey,
  });
  const slDest = Keypair.generate().publicKey;

  sendIx(
    svm,
    alice,
    [ctrlCreateKey],
    [
      multisig.instructions.multisigCreateV2({
        treasury: treasury.publicKey,
        creator: alice.publicKey,
        multisigPda: ctrlMsPda,
        configAuthority: alice.publicKey,
        threshold: 1,
        members: [{ key: alice.publicKey, permissions: Permissions.all() }],
        timeLock: 0,
        createKey: ctrlCreateKey.publicKey,
        rentCollector: alice.publicKey,
      }),
    ],
    "controlled multisigCreateV2"
  );
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.multisigAddSpendingLimit({
        multisigPda: ctrlMsPda,
        configAuthority: alice.publicKey,
        spendingLimit: slPda,
        rentPayer: alice.publicKey,
        createKey: slCreateKey,
        vaultIndex: 0,
        mint: PublicKey.default,
        amount: BigInt(100_000_000),
        period: multisig.generated.Period.Day,
        members: [bob.publicKey],
        destinations: [slDest],
      }),
    ],
    "controlled multisigAddSpendingLimit"
  );

  const slAcc = await multisig.accounts.SpendingLimit.fromAccountAddress(
    connection,
    slPda
  );
  assert.equal(BigInt(slAcc.remainingAmount.toString()), 100_000_000n);

  sendIx(
    svm,
    bob,
    [],
    [
      multisig.instructions.spendingLimitUse({
        multisigPda: ctrlMsPda,
        member: bob.publicKey,
        spendingLimit: slPda,
        vaultIndex: 0,
        amount: 60_000_000,
        decimals: 9,
        destination: slDest,
      }),
    ],
    "spendingLimitUse(0.06 SOL)"
  );
  assert.equal(svm.getBalance(addr(slDest)), 60_000_000n);

  // Exceeding remaining 0.04 SOL must fail with SpendingLimitExceeded (6026)
  sendIxExpectFail(
    svm,
    bob,
    [],
    [
      multisig.instructions.spendingLimitUse({
        multisigPda: ctrlMsPda,
        member: bob.publicKey,
        spendingLimit: slPda,
        vaultIndex: 0,
        amount: 50_000_000,
        decimals: 9,
        destination: slDest,
      }),
    ],
    "spendingLimitUse exceeded"
  );

  // Advance clock by > 1 day (86401s) -> limit resets!
  const clk3 = svm.getClock();
  clk3.unixTimestamp += 86401n;
  svm.setClock(clk3);
  svm.expireBlockhash();
  sendIx(
    svm,
    bob,
    [],
    [
      multisig.instructions.spendingLimitUse({
        multisigPda: ctrlMsPda,
        member: bob.publicKey,
        spendingLimit: slPda,
        vaultIndex: 0,
        amount: 50_000_000,
        decimals: 9,
        destination: slDest,
      }),
    ],
    "spendingLimitUse after Day reset"
  );
  assert.equal(svm.getBalance(addr(slDest)), 110_000_000n);

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.multisigRemoveSpendingLimit({
        multisigPda: ctrlMsPda,
        configAuthority: alice.publicKey,
        spendingLimit: slPda,
        rentCollector: alice.publicKey,
      }),
    ],
    "multisigRemoveSpendingLimit"
  );
  assert.equal(svm.getAccount(addr(slPda)).exists, false);
  console.log("[PASS] @sqds/multisig SpendingLimit (add, use, exceeded, Day reset, remove)");

  // 8. TransactionBuffer lifecycle via @sqds/multisig (create -> extend -> createFromBuffer -> execute, and close)
  const bufDest = Keypair.generate().publicKey;
  const bufMsgBytes = Buffer.from(
    multisig.utils.transactionMessageToMultisigTransactionMessageBytes({
      message: new TransactionMessage({
        payerKey: vaultPda,
        recentBlockhash: svm.latestBlockhash() as string,
        instructions: [
          SystemProgram.transfer({
            fromPubkey: vaultPda,
            toPubkey: bufDest,
            lamports: 250_000_000,
          }),
        ],
      }),
      vaultPda,
    })
  );
  const bufHash = Array.from(createHash("sha256").update(bufMsgBytes).digest());
  const half = Math.floor(bufMsgBytes.length / 2);
  const [txBufPda] = PublicKey.findProgramAddressSync(
    [
      Buffer.from("multisig"),
      multisigPda.toBuffer(),
      Buffer.from("transaction_buffer"),
      alice.publicKey.toBuffer(),
      Buffer.from([1]),
    ],
    multisig.PROGRAM_ID
  );

  sendIx(
    svm,
    alice,
    [],
    [
      multisig.generated.createTransactionBufferCreateInstruction(
        {
          multisig: multisigPda,
          transactionBuffer: txBufPda,
          creator: alice.publicKey,
          rentPayer: alice.publicKey,
        },
        {
          args: {
            bufferIndex: 1,
            vaultIndex: 0,
            finalBufferHash: bufHash,
            finalBufferSize: bufMsgBytes.length,
            buffer: bufMsgBytes.subarray(0, half),
          },
        }
      ),
    ],
    "transactionBufferCreate"
  );
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.generated.createTransactionBufferExtendInstruction(
        {
          multisig: multisigPda,
          transactionBuffer: txBufPda,
          creator: alice.publicKey,
        },
        {
          args: {
            buffer: bufMsgBytes.subarray(half),
          },
        }
      ),
    ],
    "transactionBufferExtend"
  );

  const txIndex6 = 6n;
  const [tx6Pda] = multisig.getTransactionPda({
    multisigPda,
    index: txIndex6,
  });
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.generated.createVaultTransactionCreateFromBufferInstruction(
        {
          vaultTransactionCreateItemMultisig: multisigPda,
          vaultTransactionCreateItemTransaction: tx6Pda,
          vaultTransactionCreateItemCreator: alice.publicKey,
          vaultTransactionCreateItemRentPayer: alice.publicKey,
          vaultTransactionCreateItemSystemProgram: SystemProgram.programId,
          transactionBuffer: txBufPda,
          creator: alice.publicKey,
        },
        {
          args: {
            vaultIndex: 0,
            ephemeralSigners: 0,
            transactionMessage: Buffer.alloc(6),
            memo: null,
          },
        }
      ),
    ],
    "vaultTransactionCreateFromBuffer"
  );
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.proposalCreate({
        multisigPda,
        creator: alice.publicKey,
        transactionIndex: txIndex6,
      }),
      multisig.instructions.proposalApprove({
        multisigPda,
        member: alice.publicKey,
        transactionIndex: txIndex6,
      }),
    ],
    "proposalCreate + approve (buffer)"
  );
  assert.equal(svm.getAccount(addr(txBufPda)).exists, false, "buffer closed");

  const clkBuf = svm.getClock();
  clkBuf.unixTimestamp += 6n;
  svm.setClock(clkBuf);
  const { instruction: execBufIx } =
    await multisig.instructions.vaultTransactionExecute({
      connection,
      multisigPda,
      transactionIndex: txIndex6,
      member: alice.publicKey,
    });
  sendIx(svm, alice, [], [execBufIx], "execute tx from buffer");
  assert.equal(svm.getBalance(addr(bufDest)), 250_000_000n);

  // Also test transactionBufferClose directly
  const [txBuf2Pda] = PublicKey.findProgramAddressSync(
    [
      Buffer.from("multisig"),
      multisigPda.toBuffer(),
      Buffer.from("transaction_buffer"),
      alice.publicKey.toBuffer(),
      Buffer.from([2]),
    ],
    multisig.PROGRAM_ID
  );
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.generated.createTransactionBufferCreateInstruction(
        {
          multisig: multisigPda,
          transactionBuffer: txBuf2Pda,
          creator: alice.publicKey,
          rentPayer: alice.publicKey,
        },
        {
          args: {
            bufferIndex: 2,
            vaultIndex: 0,
            finalBufferHash: bufHash,
            finalBufferSize: bufMsgBytes.length,
            buffer: bufMsgBytes.subarray(0, half),
          },
        }
      ),
      multisig.generated.createTransactionBufferCloseInstruction({
        multisig: multisigPda,
        transactionBuffer: txBuf2Pda,
        creator: alice.publicKey,
      }),
    ],
    "transactionBufferClose"
  );
  assert.equal(svm.getAccount(addr(txBuf2Pda)).exists, false);
  console.log("[PASS] @sqds/multisig TransactionBuffer (create, extend, createFromBuffer, execute, close)");

  // 9. Autonomous ConfigAction::{Add,Remove}SpendingLimit + SPL Token spendingLimitUse
  const TOKEN_PROGRAM_ID = new PublicKey(
    "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
  );
  const ASSOCIATED_TOKEN_PROGRAM_ID = new PublicKey(
    "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"
  );
  const getAta = (mint: PublicKey, owner: PublicKey) =>
    PublicKey.findProgramAddressSync(
      [owner.toBuffer(), TOKEN_PROGRAM_ID.toBuffer(), mint.toBuffer()],
      ASSOCIATED_TOKEN_PROGRAM_ID
    )[0];

  const splMint = Keypair.generate().publicKey;
  const mintData = Buffer.alloc(82);
  mintData.writeUInt32LE(1, 0); // mintAuthorityOption = Some
  alice.publicKey.toBuffer().copy(mintData, 4);
  mintData.writeBigUInt64LE(1_000_000_000n, 36); // supply
  mintData.writeUInt8(6, 44); // decimals = 6
  mintData.writeUInt8(1, 45); // isInitialized = true
  svm.setAccount({
    address: addr(splMint),
    lamports: 10_000_000n as never,
    data: new Uint8Array(mintData),
    executable: false,
    programAddress: addr(TOKEN_PROGRAM_ID),
    space: BigInt(mintData.length),
  });

  const makeTokenAcc = (pk: PublicKey, owner: PublicKey, amount: bigint) => {
    const d = Buffer.alloc(165);
    splMint.toBuffer().copy(d, 0);
    owner.toBuffer().copy(d, 32);
    d.writeBigUInt64LE(amount, 64);
    d.writeUInt8(1, 108); // AccountState::Initialized
    svm.setAccount({
      address: addr(pk),
      lamports: 10_000_000n as never,
      data: new Uint8Array(d),
      executable: false,
      programAddress: addr(TOKEN_PROGRAM_ID),
      space: BigInt(d.length),
    });
  };

  const splDest = Keypair.generate().publicKey;
  const vaultAta = getAta(splMint, vaultPda);
  const destAta = getAta(splMint, splDest);
  makeTokenAcc(vaultAta, vaultPda, 1_000_000n);
  makeTokenAcc(destAta, splDest, 0n);

  const autoSlCreateKey = Keypair.generate().publicKey;
  const [autoSlPda] = multisig.getSpendingLimitPda({
    multisigPda,
    createKey: autoSlCreateKey,
  });

  const txIndex7 = 7n;
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.configTransactionCreate({
        multisigPda,
        transactionIndex: txIndex7,
        creator: alice.publicKey,
        actions: [
          {
            __kind: "AddSpendingLimit",
            createKey: autoSlCreateKey,
            vaultIndex: 0,
            mint: splMint,
            amount: 500_000n,
            period: multisig.generated.Period.OneTime,
            members: [bob.publicKey],
            destinations: [splDest],
          },
        ],
      }),
      multisig.instructions.proposalCreate({
        multisigPda,
        creator: alice.publicKey,
        transactionIndex: txIndex7,
      }),
      multisig.instructions.proposalApprove({
        multisigPda,
        member: alice.publicKey,
        transactionIndex: txIndex7,
      }),
    ],
    "configTx(7) AddSpendingLimit"
  );

  const clkSpl = svm.getClock();
  clkSpl.unixTimestamp += 6n;
  svm.setClock(clkSpl);
  const execAddSlIx = multisig.instructions.configTransactionExecute({
    multisigPda,
    member: alice.publicKey,
    transactionIndex: txIndex7,
    rentPayer: alice.publicKey,
  });
  execAddSlIx.keys.push({
    pubkey: autoSlPda,
    isSigner: false,
    isWritable: true,
  });
  sendIx(svm, alice, [], [execAddSlIx], "exec configTx(7) AddSpendingLimit");

  sendIx(
    svm,
    bob,
    [],
    [
      multisig.instructions.spendingLimitUse({
        multisigPda,
        member: bob.publicKey,
        spendingLimit: autoSlPda,
        mint: splMint,
        vaultIndex: 0,
        amount: 250_000,
        decimals: 6,
        destination: splDest,
      }),
    ],
    "SPL spendingLimitUse"
  );
  const destAtaAcc = svm.getAccount(addr(destAta));
  assert.equal(destAtaAcc.exists, true);
  assert.equal(
    Buffer.from(destAtaAcc.data).readBigUInt64LE(64),
    250_000n,
    "SPL destAta received 250,000 tokens"
  );

  // RemoveSpendingLimit via autonomous ConfigTransaction
  const txIndex8 = 8n;
  sendIx(
    svm,
    alice,
    [],
    [
      multisig.instructions.configTransactionCreate({
        multisigPda,
        transactionIndex: txIndex8,
        creator: alice.publicKey,
        actions: [
          {
            __kind: "RemoveSpendingLimit",
            spendingLimit: autoSlPda,
          },
        ],
      }),
      multisig.instructions.proposalCreate({
        multisigPda,
        creator: alice.publicKey,
        transactionIndex: txIndex8,
      }),
      multisig.instructions.proposalApprove({
        multisigPda,
        member: alice.publicKey,
        transactionIndex: txIndex8,
      }),
    ],
    "configTx(8) RemoveSpendingLimit"
  );
  const clkSpl2 = svm.getClock();
  clkSpl2.unixTimestamp += 6n;
  svm.setClock(clkSpl2);
  const execRemSlIx = multisig.instructions.configTransactionExecute({
    multisigPda,
    member: alice.publicKey,
    transactionIndex: txIndex8,
    rentPayer: alice.publicKey,
  });
  execRemSlIx.keys.push({
    pubkey: autoSlPda,
    isSigner: false,
    isWritable: true,
  });
  sendIx(svm, alice, [], [execRemSlIx], "exec configTx(8) RemoveSpendingLimit");
  assert.equal(svm.getAccount(addr(autoSlPda)).exists, false);
  console.log("[PASS] @sqds/multisig Autonomous ConfigAction::{Add,Remove}SpendingLimit + SPL TransferChecked");

  console.log("\nAll @sqds/multisig TypeScript drop-in tests PASSED!");
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
