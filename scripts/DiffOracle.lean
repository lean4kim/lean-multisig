/-
  scripts/DiffOracle.lean
  Generates deterministic randomized operation traces, evaluates them through
  `LeanMultisig.Model.StateMachine`, and prints step-by-step expected outcomes
  and post-state snapshots for differential fuzzing against `build/lean_multisig.so`.
-/
import LeanMultisig.Model.Types
import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

private def nextRng (s : UInt64) : UInt64 :=
  s * 6364136223846793005 + 1442695040888963407

private def actorKey (i : Nat) : Pubkey := i + 1

private inductive TxKind where
  | cfg (actions : List ConfigAction)
  | vault

private def statusCode : ProposalStatus → Nat
  | .draft _     => 0
  | .active _    => 1
  | .rejected _  => 2
  | .approved _  => 3
  | .executing   => 4
  | .executed _  => 5
  | .cancelled _ => 6

private structure SimState where
  ms        : Multisig
  txs       : List (Nat × TxKind)
  proposals : List (Nat × Proposal)
  now       : Int
  rng       : UInt64

private def findTx? (txs : List (Nat × TxKind)) (idx : Nat) : Option TxKind :=
  match txs.find? (fun p => p.1 == idx) with
  | some p => some p.2
  | none   => none

private def findProp? (ps : List (Nat × Proposal)) (idx : Nat) : Option Proposal :=
  match ps.find? (fun p => p.1 == idx) with
  | some p => some p.2
  | none   => none

private def upsertProp (ps : List (Nat × Proposal)) (idx : Nat) (p : Proposal) : List (Nat × Proposal) :=
  (idx, p) :: ps.filter (fun q => q.1 != idx)

private def formatSnapshot (st : SimState) (txIdx : Nat) (ok : Bool) : String :=
  let okStr := if ok then "1" else "0"
  let (pSt, pApp, pRej, pCan) :=
    match findProp? st.proposals txIdx with
    | some p => (toString (statusCode p.status), toString p.approved.length, toString p.rejected.length, toString p.cancelled.length)
    | none   => ("255", "0", "0", "0")
  s!"{okStr} {st.ms.threshold} {st.ms.timeLock} {st.ms.transactionIndex} {st.ms.staleTransactionIndex} {st.ms.members.length} {pSt} {pApp} {pRej} {pCan}"

private def stepOnce (st : SimState) : IO SimState := do
  let r1 := nextRng st.rng
  let op := (r1 >>> 32).toNat % 11
  let r2 := nextRng r1
  let actorIdx := (r2 >>> 32).toNat % 5 -- 0..3 = members/candidates, 4 = outsider
  let actor := actorKey actorIdx
  let r3 := nextRng r2
  let maxTx := st.ms.transactionIndex
  let pickTx := if maxTx == 0 then 0 else ((r3 >>> 32).toNat % maxTx) + 1
  let r4 := nextRng r3
  let arg := (r4 >>> 32).toNat

  match op with
  | 0 =>
      -- create_cfg_threshold
      let newT := (arg % 4) + 1
      let canCreate := st.ms.isMember actor && st.ms.memberHasPermission actor .initiate
      let (st', ok) :=
        if canCreate then
          let newIdx := st.ms.transactionIndex + 1
          let ms' := { st.ms with transactionIndex := newIdx }
          ({ st with ms := ms', txs := (newIdx, .cfg [.changeThreshold newT]) :: st.txs, rng := r4 }, true)
        else ({ st with rng := r4 }, false)
      IO.println s!"CFG_THRESH {actorIdx} {newT} | {formatSnapshot st' st'.ms.transactionIndex ok}"
      return st'
  | 1 =>
      -- create_cfg_timelock
      let newTL := arg % 4
      let canCreate := st.ms.isMember actor && st.ms.memberHasPermission actor .initiate
      let (st', ok) :=
        if canCreate then
          let newIdx := st.ms.transactionIndex + 1
          let ms' := { st.ms with transactionIndex := newIdx }
          ({ st with ms := ms', txs := (newIdx, .cfg [.setTimeLock newTL]) :: st.txs, rng := r4 }, true)
        else ({ st with rng := r4 }, false)
      IO.println s!"CFG_TIMELOCK {actorIdx} {newTL} | {formatSnapshot st' st'.ms.transactionIndex ok}"
      return st'
  | 2 =>
      -- create_cfg_add_member (candidate 0..3, perms = 7)
      let cand := arg % 4
      let canCreate := st.ms.isMember actor && st.ms.memberHasPermission actor .initiate
      let (st', ok) :=
        if canCreate then
          let newIdx := st.ms.transactionIndex + 1
          let ms' := { st.ms with transactionIndex := newIdx }
          let act := ConfigAction.addMember { key := actorKey cand, permissions := { mask := 7 } }
          ({ st with ms := ms', txs := (newIdx, .cfg [act]) :: st.txs, rng := r4 }, true)
        else ({ st with rng := r4 }, false)
      IO.println s!"CFG_ADD {actorIdx} {cand} | {formatSnapshot st' st'.ms.transactionIndex ok}"
      return st'
  | 3 =>
      -- create_cfg_remove_member (target 0..3)
      let targ := arg % 4
      let canCreate := st.ms.isMember actor && st.ms.memberHasPermission actor .initiate
      let (st', ok) :=
        if canCreate then
          let newIdx := st.ms.transactionIndex + 1
          let ms' := { st.ms with transactionIndex := newIdx }
          ({ st with ms := ms', txs := (newIdx, .cfg [.removeMember (actorKey targ)]) :: st.txs, rng := r4 }, true)
        else ({ st with rng := r4 }, false)
      IO.println s!"CFG_REM {actorIdx} {targ} | {formatSnapshot st' st'.ms.transactionIndex ok}"
      return st'
  | 4 =>
      -- create_vault_tx
      let canCreate := st.ms.isMember actor && st.ms.memberHasPermission actor .initiate
      let (st', ok) :=
        if canCreate then
          let newIdx := st.ms.transactionIndex + 1
          let ms' := { st.ms with transactionIndex := newIdx }
          ({ st with ms := ms', txs := (newIdx, .vault) :: st.txs, rng := r4 }, true)
        else ({ st with rng := r4 }, false)
      IO.println s!"VAULT_CREATE {actorIdx} 0 | {formatSnapshot st' st'.ms.transactionIndex ok}"
      return st'
  | 5 =>
      -- proposal_create
      let draft := (arg % 3) == 0
      let txIdx := pickTx
      let alreadyExists := (findProp? st.proposals txIdx).isSome
      let (st', ok) :=
        if txIdx == 0 || alreadyExists then
          ({ st with rng := r4 }, false)
        else
          match proposalCreate st.ms (actorKey 99) actor txIdx draft st.now with
          | .ok p => ({ st with proposals := upsertProp st.proposals txIdx p, rng := r4 }, true)
          | .error _ => ({ st with rng := r4 }, false)
      IO.println s!"PROP_CREATE {actorIdx} {txIdx} {if draft then 1 else 0} | {formatSnapshot st' txIdx ok}"
      return st'
  | 6 =>
      -- proposal_activate
      let txIdx := pickTx
      let (st', ok) :=
        match findProp? st.proposals txIdx with
        | none => ({ st with rng := r4 }, false)
        | some p =>
            match proposalActivate st.ms p actor st.now with
            | .ok p' => ({ st with proposals := upsertProp st.proposals txIdx p', rng := r4 }, true)
            | .error _ => ({ st with rng := r4 }, false)
      IO.println s!"PROP_ACTIVATE {actorIdx} {txIdx} | {formatSnapshot st' txIdx ok}"
      return st'
  | 7 =>
      -- proposal_approve
      let txIdx := pickTx
      let (st', ok) :=
        match findProp? st.proposals txIdx with
        | none => ({ st with rng := r4 }, false)
        | some p =>
            match proposalApprove st.ms p actor st.now with
            | .ok p' => ({ st with proposals := upsertProp st.proposals txIdx p', rng := r4 }, true)
            | .error _ => ({ st with rng := r4 }, false)
      IO.println s!"PROP_APPROVE {actorIdx} {txIdx} | {formatSnapshot st' txIdx ok}"
      return st'
  | 8 =>
      -- proposal_reject
      let txIdx := pickTx
      let (st', ok) :=
        match findProp? st.proposals txIdx with
        | none => ({ st with rng := r4 }, false)
        | some p =>
            match proposalReject st.ms p actor st.now with
            | .ok p' => ({ st with proposals := upsertProp st.proposals txIdx p', rng := r4 }, true)
            | .error _ => ({ st with rng := r4 }, false)
      IO.println s!"PROP_REJECT {actorIdx} {txIdx} | {formatSnapshot st' txIdx ok}"
      return st'
  | 9 =>
      -- proposal_cancel
      let txIdx := pickTx
      let (st', ok) :=
        match findProp? st.proposals txIdx with
        | none => ({ st with rng := r4 }, false)
        | some p =>
            match proposalCancel st.ms p actor st.now with
            | .ok p' => ({ st with proposals := upsertProp st.proposals txIdx p', rng := r4 }, true)
            | .error _ => ({ st with rng := r4 }, false)
      IO.println s!"PROP_CANCEL {actorIdx} {txIdx} | {formatSnapshot st' txIdx ok}"
      return st'
  | _ =>
      -- execute_tx (or warp_time 1..3s first half the time)
      let dt := (arg % 3)
      let stW := { st with now := st.now + Int.ofNat dt, rng := r4 }
      let txIdx := pickTx
      let (st', ok) :=
        match findProp? stW.proposals txIdx, findTx? stW.txs txIdx with
        | some p, some (.cfg actions) =>
            match configTransactionExecute stW.ms p actor actions stW.now with
            | .ok (ms', p') =>
                ({ stW with ms := ms', proposals := upsertProp stW.proposals txIdx p' }, true)
            | .error _ => (stW, false)
        | some p, some .vault =>
            -- Squads v4 allows stale vault txs if already approved
            let pNoStale := { p with transactionIndex := stW.ms.staleTransactionIndex + 1 }
            match vaultTransactionExecute stW.ms pNoStale actor stW.now with
            | .ok p' =>
                let pRestored := { p' with transactionIndex := p.transactionIndex }
                ({ stW with proposals := upsertProp stW.proposals txIdx pRestored }, true)
            | .error _ => (stW, false)
        | _, _ => (stW, false)
      IO.println s!"EXEC_TX {dt} {actorIdx} {txIdx} | {formatSnapshot st' txIdx ok}"
      return st'

private def runSteps (n : Nat) (st : SimState) : IO Unit := do
  match n with
  | 0 => return ()
  | k + 1 =>
      let st' ← stepOnce st
      runSteps k st'

private structure CtrlState where
  ms         : Multisig
  batches    : List (Nat × Nat × Batch) -- (batchIdx, creatorIdx, Batch)
  proposals  : List (Nat × Proposal)
  slActive   : Bool
  sl         : SpendingLimit
  now        : Nat
  rng        : UInt64

private def formatCtrlSnapshot (st : CtrlState) (txIdx : Nat) (ok : Bool) : String :=
  let okStr := if ok then "1" else "0"
  let (pSt, pApp, pRej, pCan) :=
    match findProp? st.proposals txIdx with
    | some p => (toString (statusCode p.status), toString p.approved.length, toString p.rejected.length, toString p.cancelled.length)
    | none   => ("255", "0", "0", "0")
  s!"{okStr} {st.ms.threshold} {st.ms.timeLock} {st.ms.transactionIndex} {st.ms.staleTransactionIndex} {st.ms.members.length} {pSt} {pApp} {pRej} {pCan}"

private def stepCtrlOnce (st : CtrlState) : IO CtrlState := do
  let r1 := nextRng st.rng
  let op := (r1 >>> 32).toNat % 9
  let r2 := nextRng r1
  let actorIdx := (r2 >>> 32).toNat % 5
  let actor := actorKey actorIdx
  let r3 := nextRng r2
  let maxTx := st.ms.transactionIndex
  let pickTx := if maxTx == 0 then 0 else ((r3 >>> 32).toNat % maxTx) + 1
  let r4 := nextRng r3
  let arg := (r4 >>> 32).toNat

  match op with
  | 0 =>
      let newT := (arg % 4) + 1
      let (st', ok) :=
        match controlledConfigAction st.ms actor (.changeThreshold newT) with
        | .ok ms' => ({ st with ms := ms', rng := r4 }, true)
        | .error _ => ({ st with rng := r4 }, false)
      IO.println s!"CTRL_THRESH {actorIdx} {newT} | {formatCtrlSnapshot st' 0 ok}"
      return st'
  | 1 =>
      let newTL := arg % 3
      let (st', ok) :=
        match controlledConfigAction st.ms actor (.setTimeLock newTL) with
        | .ok ms' => ({ st with ms := ms', rng := r4 }, true)
        | .error _ => ({ st with rng := r4 }, false)
      IO.println s!"CTRL_TIMELOCK {actorIdx} {newTL} | {formatCtrlSnapshot st' 0 ok}"
      return st'
  | 2 =>
      let canCreate := st.ms.isMember actor && st.ms.memberHasPermission actor .initiate
      let (st', ok) :=
        if canCreate then
          let newIdx := st.ms.transactionIndex + 1
          let ms' := { st.ms with transactionIndex := newIdx }
          ({ st with ms := ms', batches := (newIdx, actorIdx, { size := 0, executedTransactionIndex := 0 }) :: st.batches, rng := r4 }, true)
        else ({ st with rng := r4 }, false)
      IO.println s!"BATCH_CREATE {actorIdx} 0 | {formatCtrlSnapshot st' st'.ms.transactionIndex ok}"
      return st'
  | 3 =>
      let draft := (arg % 2) == 0
      let txIdx := pickTx
      let already := (findProp? st.proposals txIdx).isSome
      let (st', ok) :=
        if txIdx == 0 || already then ({ st with rng := r4 }, false)
        else
          match proposalCreate st.ms (actorKey 99) actor txIdx draft (Int.ofNat st.now) with
          | .ok p => ({ st with proposals := upsertProp st.proposals txIdx p, rng := r4 }, true)
          | .error _ => ({ st with rng := r4 }, false)
      IO.println s!"PROP_CREATE {actorIdx} {txIdx} {if draft then 1 else 0} | {formatCtrlSnapshot st' txIdx ok}"
      return st'
  | 4 =>
      let txIdx := pickTx
      let (st', ok) :=
        match st.batches.find? (fun b => b.1 == txIdx), findProp? st.proposals txIdx with
        | some (_, creatorIdx, b), some p =>
            if actorIdx != creatorIdx || !(st.ms.isMember actor && st.ms.memberHasPermission actor .initiate) then
              ({ st with rng := r4 }, false)
            else
              match batchAddTransaction b p with
              | .ok b' =>
                  let batches' := (txIdx, creatorIdx, b') :: st.batches.filter (fun x => x.1 != txIdx)
                  ({ st with batches := batches', rng := r4 }, true)
              | .error _ => ({ st with rng := r4 }, false)
        | _, _ => ({ st with rng := r4 }, false)
      IO.println s!"BATCH_ADD {actorIdx} {txIdx} | {formatCtrlSnapshot st' txIdx ok}"
      return st'
  | 5 =>
      let txIdx := pickTx
      let (st', ok) :=
        match findProp? st.proposals txIdx with
        | none => ({ st with rng := r4 }, false)
        | some p =>
            match proposalActivate st.ms p actor (Int.ofNat st.now) with
            | .ok p' => ({ st with proposals := upsertProp st.proposals txIdx p', rng := r4 }, true)
            | .error _ => ({ st with rng := r4 }, false)
      IO.println s!"PROP_ACTIVATE {actorIdx} {txIdx} | {formatCtrlSnapshot st' txIdx ok}"
      return st'
  | 6 =>
      let txIdx := pickTx
      let (st', ok) :=
        match findProp? st.proposals txIdx with
        | none => ({ st with rng := r4 }, false)
        | some p =>
            match proposalApprove st.ms p actor (Int.ofNat st.now) with
            | .ok p' => ({ st with proposals := upsertProp st.proposals txIdx p', rng := r4 }, true)
            | .error _ => ({ st with rng := r4 }, false)
      IO.println s!"PROP_APPROVE {actorIdx} {txIdx} | {formatCtrlSnapshot st' txIdx ok}"
      return st'
  | 7 =>
      let dt := arg % 3
      let now' := st.now + dt
      let txIdx := pickTx
      let (st', ok) :=
        match st.batches.find? (fun b => b.1 == txIdx), findProp? st.proposals txIdx with
        | some (_, creatorIdx, b), some p =>
            if !(st.ms.isMember actor && st.ms.memberHasPermission actor .execute) then
              ({ st with now := now', rng := r4 }, false)
            else
              match p.status with
              | .approved appTs =>
                  if Int.ofNat now' - appTs < Int.ofNat st.ms.timeLock then
                    ({ st with now := now', rng := r4 }, false)
                  else
                    match batchExecuteTransaction b with
                    | .ok (b', done) =>
                        let p' := if done then { p with status := .executed (Int.ofNat now') } else p
                        let batches' := (txIdx, creatorIdx, b') :: st.batches.filter (fun x => x.1 != txIdx)
                        ({ st with now := now', batches := batches', proposals := upsertProp st.proposals txIdx p', rng := r4 }, true)
                    | .error _ => ({ st with now := now', rng := r4 }, false)
              | _ => ({ st with now := now', rng := r4 }, false)
        | _, _ => ({ st with now := now', rng := r4 }, false)
      IO.println s!"BATCH_EXEC {dt} {actorIdx} {txIdx} | {formatCtrlSnapshot st' txIdx ok}"
      return st'
  | _ =>
      if !st.slActive then
        let amt := ((arg % 3) + 1) * 1000000
        let ok := actorIdx == 0
        let st' :=
          if ok then { st with slActive := true, sl := { amount := amt, remainingAmount := amt, periodSeconds := 86400, lastReset := st.now }, rng := r4 }
          else { st with rng := r4 }
        IO.println s!"SL_ADD {actorIdx} {amt} | {formatCtrlSnapshot st' 0 ok}"
        return st'
      else
        let dt := if (arg % 4) == 0 then 86401 else 1
        let now' := st.now + dt
        let useAmt := ((arg % 3) + 1) * 500000
        let (st', ok) :=
          if actorIdx != 1 then ({ st with now := now', rng := r4 }, false)
          else
            match spendingLimitUse st.sl useAmt now' with
            | .ok sl' => ({ st with now := now', sl := sl', rng := r4 }, true)
            | .error _ => ({ st with now := now', rng := r4 }, false)
        IO.println s!"SL_USE {dt} {actorIdx} {useAmt} | {formatCtrlSnapshot st' 0 ok}"
        return st'

private def runCtrlSteps (n : Nat) (st : CtrlState) : IO Unit := do
  match n with
  | 0 => return ()
  | k + 1 =>
      let st' ← stepCtrlOnce st
      runCtrlSteps k st'

def main : IO Unit := do
  let initMembers : List Member := [
    { key := actorKey 0, permissions := { mask := 7 } },
    { key := actorKey 1, permissions := { mask := 2 } }, -- Vote only
    { key := actorKey 2, permissions := { mask := 7 } }
  ]
  for seed in [101, 202, 303, 404, 505] do
    match multisigCreate (actorKey 99) (actorKey 0) 2 0 none initMembers with
    | .error _ => throw <| IO.userError "init failed"
    | .ok ms =>
        IO.println s!"NEW_RUN {seed}"
        runSteps 40 {
          ms := ms,
          txs := [],
          proposals := [],
          now := 1000,
          rng := UInt64.ofNat seed
        }
  for seed in [606, 707] do
    match multisigCreate (actorKey 99) (actorKey 0) 2 0 none initMembers with
    | .error _ => throw <| IO.userError "init ctrl failed"
    | .ok ms =>
        IO.println s!"NEW_CTRL_RUN {seed}"
        runCtrlSteps 30 {
          ms := { ms with configAuthority := actorKey 0 },
          batches := [],
          proposals := [],
          slActive := false,
          sl := { amount := 0, remainingAmount := 0, periodSeconds := 86400, lastReset := 1000 },
          now := 1000,
          rng := UInt64.ofNat seed
        }
