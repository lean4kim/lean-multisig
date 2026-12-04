/-
  LeanMultisig.Model.StateMachine
  Pure executable state transition functions aligned 1:1 with `Squads-Protocol/v4`.
-/
import LeanMultisig.Model.Types

namespace LeanMultisig.Model

/-- Sort a list of members by key using insertion sort (deterministic, total). -/
def sortMembers : List Member → List Member
  | []      => []
  | m :: ms => insertMemberSorted m (sortMembers ms)

/-- Create a new multisig (`multisig_create_v2`). -/
def multisigCreate
    (createKey configAuthority : Pubkey)
    (threshold timeLock : Nat)
    (rentCollector : Option Pubkey)
    (members : List Member) : Except MultisigError Multisig :=
  let m : Multisig := {
    createKey             := createKey
    configAuthority       := configAuthority
    threshold             := threshold
    timeLock              := timeLock
    transactionIndex      := 0
    staleTransactionIndex := 0
    rentCollector         := rentCollector
    members               := sortMembers members
  }
  if m.checkInvariant then .ok m else .error .invalidInvariant

/-- Create a proposal (`proposal_create`) in Draft or Active state. -/
def proposalCreate
    (m : Multisig)
    (multisigKey creator : Pubkey)
    (txIndex : Nat)
    (draft : Bool)
    (now : Int) : Except MultisigError Proposal :=
  if !m.isMember creator then
    .error .notAMember
  else if !(m.memberHasPermission creator .initiate || m.memberHasPermission creator .vote) then
    .error .unauthorized
  else if txIndex == 0 || txIndex > m.transactionIndex then
    .error .invalidTransactionIndex
  else if txIndex ≤ m.staleTransactionIndex then
    .error .staleProposal
  else
    .ok {
      multisig         := multisigKey
      transactionIndex := txIndex
      status           := if draft then .draft now else .active now
      approved         := []
      rejected         := []
      cancelled        := []
    }

/-- Activate a Draft proposal (`proposal_activate`). -/
def proposalActivate
    (m : Multisig)
    (p : Proposal)
    (member : Pubkey)
    (now : Int) : Except MultisigError Proposal :=
  if !m.isMember member then
    .error .notAMember
  else if !m.memberHasPermission member .initiate then
    .error .unauthorized
  else if p.transactionIndex ≤ m.staleTransactionIndex then
    .error .staleProposal
  else
    match p.status with
    | .draft _ => .ok { p with status := .active now }
    | _        => .error .invalidProposalStatus

/-- Approve an Active proposal (`proposal_approve`). -/
def proposalApprove
    (m : Multisig)
    (p : Proposal)
    (member : Pubkey)
    (now : Int) : Except MultisigError Proposal :=
  if !m.isMember member then
    .error .notAMember
  else if !m.memberHasPermission member .vote then
    .error .unauthorized
  else
    match p.status with
    | .active _ =>
        if p.transactionIndex ≤ m.staleTransactionIndex then
          .error .staleProposal
        else if p.approved.contains member then
          .error .alreadyApproved
        else
          let rejected' := removeKey member p.rejected
          let approved' := insertKeySorted member p.approved
          let status' :=
            if approved'.length ≥ m.threshold then
              ProposalStatus.approved now
            else
              p.status
          .ok { p with approved := approved', rejected := rejected', status := status' }
    | _ => .error .invalidProposalStatus

/-- Reject an Active proposal (`proposal_reject`). -/
def proposalReject
    (m : Multisig)
    (p : Proposal)
    (member : Pubkey)
    (now : Int) : Except MultisigError Proposal :=
  if !m.isMember member then
    .error .notAMember
  else if !m.memberHasPermission member .vote then
    .error .unauthorized
  else
    match p.status with
    | .active _ =>
        if p.transactionIndex ≤ m.staleTransactionIndex then
          .error .staleProposal
        else if p.rejected.contains member then
          .error .alreadyRejected
        else
          let approved' := removeKey member p.approved
          let rejected' := insertKeySorted member p.rejected
          let status' :=
            if rejected'.length ≥ m.cutoff then
              ProposalStatus.rejected now
            else
              p.status
          .ok { p with approved := approved', rejected := rejected', status := status' }
    | _ => .error .invalidProposalStatus

/-- Cancel an Approved proposal (`proposal_cancel`). -/
def proposalCancel
    (m : Multisig)
    (p : Proposal)
    (member : Pubkey)
    (now : Int) : Except MultisigError Proposal :=
  if !m.isMember member then
    .error .notAMember
  else if !m.memberHasPermission member .vote then
    .error .unauthorized
  else
    match p.status with
    | .approved _ =>
        if p.cancelled.contains member then
          .error .alreadyCancelled
        else
          let cancelled' := insertKeySorted member p.cancelled
          let effectiveCancels := (cancelled'.filter (fun k => m.memberHasPermission k .vote)).length
          let status' :=
            if effectiveCancels ≥ m.threshold then
              ProposalStatus.cancelled now
            else
              p.status
          .ok { p with cancelled := cancelled', status := status' }
    | _ => .error .invalidProposalStatus

/-- Apply a single `ConfigAction` to a `Multisig` (mirrors `config_transaction_execute` loop). -/
def applyConfigAction (m : Multisig) (action : ConfigAction) : Except MultisigError Multisig :=
  match action with
  | .addMember newMember =>
      let m' := { m with
        members               := insertMemberSorted newMember m.members
        staleTransactionIndex := m.transactionIndex
      }
      .ok m'
  | .removeMember oldMember =>
      if !m.isMember oldMember then
        .error .notAMember
      else
        let m' := { m with
          members               := removeMemberByKey oldMember m.members
          staleTransactionIndex := m.transactionIndex
        }
        .ok m'
  | .changeThreshold newThreshold =>
      .ok { m with
        threshold             := newThreshold
        staleTransactionIndex := m.transactionIndex
      }
  | .setTimeLock newTimeLock =>
      .ok { m with
        timeLock              := newTimeLock
        staleTransactionIndex := m.transactionIndex
      }
  | .setRentCollector newRentCollector =>
      .ok { m with rentCollector := newRentCollector }

/-- Apply a sequence of `ConfigAction`s left-to-right. -/
def applyConfigActions (m : Multisig) : List ConfigAction → Except MultisigError Multisig
  | []      => .ok m
  | a :: as => do
      let m' ← applyConfigAction m a
      applyConfigActions m' as

/-- Execute an Approved `ConfigTransaction` (`config_transaction_execute`). -/
def configTransactionExecute
    (m : Multisig)
    (p : Proposal)
    (member : Pubkey)
    (actions : List ConfigAction)
    (now : Int) : Except MultisigError (Multisig × Proposal) :=
  if !m.isMember member then
    .error .notAMember
  else if !m.memberHasPermission member .execute then
    .error .unauthorized
  else
    match p.status with
    | .approved approvedTs =>
        if now - approvedTs < Int.ofNat m.timeLock then
          .error .timeLockNotReleased
        else if p.transactionIndex ≤ m.staleTransactionIndex then
          .error .staleProposal
        else do
          let m' ← applyConfigActions m actions
          if !m'.checkInvariant then
            .error .invalidInvariant
          else
            .ok (m', { p with status := .executed now })
    | _ => .error .invalidProposalStatus

/-- Execute an Approved `VaultTransaction` (`vault_transaction_execute`). -/
def vaultTransactionExecute
    (m : Multisig)
    (p : Proposal)
    (member : Pubkey)
    (now : Int) : Except MultisigError Proposal :=
  if !m.isMember member then
    .error .notAMember
  else if !m.memberHasPermission member .execute then
    .error .unauthorized
  else
    match p.status with
    | .approved approvedTs =>
        if now - approvedTs < Int.ofNat m.timeLock then
          .error .timeLockNotReleased
        else
          -- Squads v4 intentionally allows already-Approved vault transactions to execute even when stale.
          .ok { p with status := .executed now }
    | _ => .error .invalidProposalStatus

/-! ### Controlled Multisig, Batch, and SpendingLimit Models -/

/-- Execute a controlled-multisig `ConfigAction` directly via `configAuthority`. -/
def controlledConfigAction
    (m : Multisig) (caller : Pubkey) (action : ConfigAction) : Except MultisigError Multisig :=
  if m.configAuthority == 0 || caller != m.configAuthority then
    .error .unauthorized
  else do
    let m' ← applyConfigAction m action
    if !m'.checkInvariant then
      .error .invalidInvariant
    else
      .ok m'

/-- Pure model of a `Batch` account. -/
structure Batch where
  size                     : Nat
  executedTransactionIndex : Nat
  deriving Repr, DecidableEq

def batchAddTransaction (b : Batch) (p : Proposal) : Except MultisigError Batch :=
  match p.status with
  | .draft _ => .ok { b with size := b.size + 1 }
  | _        => .error .invalidProposalStatus

def batchExecuteTransaction (b : Batch) : Except MultisigError (Batch × Bool) :=
  if b.executedTransactionIndex ≥ b.size then
    .error .invalidTransactionIndex
  else
    let nextExec := b.executedTransactionIndex + 1
    .ok ({ b with executedTransactionIndex := nextExec }, nextExec == b.size)

/-- Pure model of a `SpendingLimit` account. -/
structure SpendingLimit where
  amount          : Nat
  remainingAmount : Nat
  periodSeconds   : Nat
  lastReset       : Nat
  deriving Repr, DecidableEq

def spendingLimitUse
    (sl : SpendingLimit) (useAmount now : Nat) : Except MultisigError SpendingLimit :=
  let (rem', reset') :=
    if sl.periodSeconds > 0 && now > sl.lastReset && now - sl.lastReset > sl.periodSeconds then
      let periods := (now - sl.lastReset) / sl.periodSeconds
      (sl.amount, sl.lastReset + periods * sl.periodSeconds)
    else
      (sl.remainingAmount, sl.lastReset)
  if useAmount > rem' then
    .error .unauthorized
  else
    .ok { sl with remainingAmount := rem' - useAmount, lastReset := reset' }

end LeanMultisig.Model
