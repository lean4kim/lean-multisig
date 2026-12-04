/-
  LeanMultisig.Model.Types
  Pure Lean 4 data types and invariants aligned 1:1 with `Squads-Protocol/v4`.
-/
namespace LeanMultisig.Model

/-- Canonical 32-byte Solana public key modeled as a natural number for total ordering. -/
abbrev Pubkey := Nat

/-- Maximum time lock in seconds (3 months), matching Squads v4 `MAX_TIME_LOCK`. -/
def MAX_TIME_LOCK : Nat := 3 * 30 * 24 * 60 * 60

/-- Maximum number of members (`u16::MAX`), matching Squads v4. -/
def MAX_MEMBERS : Nat := 65535

/-- Member permission flags matching Squads v4 `Permission` enum. -/
inductive Permission where
  | initiate  -- 1 << 0 = 1
  | vote      -- 1 << 1 = 2
  | execute   -- 1 << 2 = 4
  deriving DecidableEq, Repr

def Permission.toBit : Permission → Nat
  | .initiate => 1
  | .vote     => 2
  | .execute  => 4

/-- Bitmask for member permissions, matching Squads v4 `Permissions { mask: u8 }`. -/
structure Permissions where
  mask : Nat
  deriving DecidableEq, Repr

def Permissions.has (perms : Permissions) (p : Permission) : Bool :=
  (perms.mask &&& p.toBit) != 0

def Permissions.isValid (perms : Permissions) : Bool :=
  perms.mask < 8

/-- Multisig member, matching Squads v4 `Member`. -/
structure Member where
  key         : Pubkey
  permissions : Permissions
  deriving DecidableEq, Repr

/-- Strictly increasing list of keys (sorted and duplicate-free). -/
def isSortedUnique : List Pubkey → Bool
  | []           => true
  | [_]          => true
  | a :: b :: xs => decide (a < b) && isSortedUnique (b :: xs)

/-- Insert a member into a key-sorted list, maintaining sort order (if duplicate, keeps both so invariant catches it). -/
def insertMemberSorted (m : Member) : List Member → List Member
  | [] => [m]
  | x :: xs =>
      if m.key ≤ x.key then m :: x :: xs
      else x :: insertMemberSorted m xs

/-- Insert a pubkey into a sorted list without duplicates. -/
def insertKeySorted (k : Pubkey) : List Pubkey → List Pubkey
  | [] => [k]
  | x :: xs =>
      if k < x then k :: x :: xs
      else if k == x then x :: xs
      else x :: insertKeySorted k xs

/-- Remove a pubkey from a list. -/
def removeKey (k : Pubkey) : List Pubkey → List Pubkey
  | [] => []
  | x :: xs => if x == k then xs else x :: removeKey k xs

/-- Remove a member by pubkey from a list. -/
def removeMemberByKey (k : Pubkey) : List Member → List Member
  | [] => []
  | x :: xs => if x.key == k then xs else x :: removeMemberByKey k xs

/-- Multisig account state, matching Squads v4 `Multisig`. -/
structure Multisig where
  createKey             : Pubkey
  configAuthority       : Pubkey
  threshold             : Nat
  timeLock              : Nat
  transactionIndex      : Nat
  staleTransactionIndex : Nat
  rentCollector         : Option Pubkey
  members               : List Member
  deriving DecidableEq, Repr

namespace Multisig

def numVoters (m : Multisig) : Nat :=
  (m.members.filter (fun mem => mem.permissions.has .vote)).length

def numProposers (m : Multisig) : Nat :=
  (m.members.filter (fun mem => mem.permissions.has .initiate)).length

def numExecutors (m : Multisig) : Nat :=
  (m.members.filter (fun mem => mem.permissions.has .execute)).length

def findMember (m : Multisig) (k : Pubkey) : Option Member :=
  m.members.find? (fun mem => mem.key == k)

def isMember (m : Multisig) (k : Pubkey) : Bool :=
  (m.findMember k).isSome

def memberHasPermission (m : Multisig) (k : Pubkey) (p : Permission) : Bool :=
  match m.findMember k with
  | some mem => mem.permissions.has p
  | none     => false

/-- Rejection cutoff: `numVoters - threshold + 1`, matching Squads v4 `Multisig::cutoff`. -/
def cutoff (m : Multisig) : Nat :=
  m.numVoters - m.threshold + 1

/-- Propositional multisig invariant matching Squads v4 `Multisig::invariant()`. -/
structure Valid (m : Multisig) : Prop where
  membersBound       : m.members.length ≤ MAX_MEMBERS
  sortedUnique       : isSortedUnique (m.members.map Member.key) = true
  validPermissions   : ∀ mem ∈ m.members, mem.permissions.mask < 8
  hasProposers       : m.numProposers > 0
  hasExecutors       : m.numExecutors > 0
  hasVoters          : m.numVoters > 0
  thresholdPos       : m.threshold > 0
  thresholdLeVoters  : m.threshold ≤ m.numVoters
  staleLeTxIndex     : m.staleTransactionIndex ≤ m.transactionIndex
  timeLockLeMax      : m.timeLock ≤ MAX_TIME_LOCK

/-- Executable boolean invariant check mirroring `Multisig::invariant()`. -/
def checkInvariant (m : Multisig) : Bool :=
  decide (m.members.length ≤ MAX_MEMBERS) &&
  isSortedUnique (m.members.map Member.key) &&
  m.members.all (fun mem => mem.permissions.isValid) &&
  decide (m.numProposers > 0) &&
  decide (m.numExecutors > 0) &&
  decide (m.numVoters > 0) &&
  decide (m.threshold > 0) &&
  decide (m.threshold ≤ m.numVoters) &&
  decide (m.staleTransactionIndex ≤ m.transactionIndex) &&
  decide (m.timeLock ≤ MAX_TIME_LOCK)

end Multisig

/-- Proposal status enum matching Squads v4 `ProposalStatus`. -/
inductive ProposalStatus where
  | draft     (timestamp : Int)
  | active    (timestamp : Int)
  | rejected  (timestamp : Int)
  | approved  (timestamp : Int)
  | executing
  | executed  (timestamp : Int)
  | cancelled (timestamp : Int)
  deriving DecidableEq, Repr

def ProposalStatus.isTerminal : ProposalStatus → Bool
  | .rejected _  => true
  | .executed _  => true
  | .cancelled _ => true
  | _            => false

/-- Proposal account state matching Squads v4 `Proposal`. -/
structure Proposal where
  multisig         : Pubkey
  transactionIndex : Nat
  status           : ProposalStatus
  approved         : List Pubkey
  rejected         : List Pubkey
  cancelled        : List Pubkey
  deriving DecidableEq, Repr

/-- Config actions supported in Core Drop-In v1, matching Squads v4 `ConfigAction`. -/
inductive ConfigAction where
  | addMember        (newMember : Member)
  | removeMember     (oldMember : Pubkey)
  | changeThreshold  (newThreshold : Nat)
  | setTimeLock      (newTimeLock : Nat)
  | setRentCollector (newRentCollector : Option Pubkey)
  deriving DecidableEq, Repr

/-- Whether a config action affects voting consensus and must invalidate prior transactions. -/
def ConfigAction.invalidatesPrior : ConfigAction → Bool
  | .addMember _        => true
  | .removeMember _     => true
  | .changeThreshold _  => true
  | .setTimeLock _      => true
  | .setRentCollector _ => false

/-- Errors matching Squads v4 `MultisigError`. -/
inductive MultisigError where
  | duplicateMember
  | emptyMembers
  | tooManyMembers
  | invalidThreshold
  | unauthorized
  | notAMember
  | invalidTransactionIndex
  | alreadyApproved
  | alreadyRejected
  | alreadyCancelled
  | invalidProposalStatus
  | staleProposal
  | timeLockNotReleased
  | noVoters
  | noProposers
  | noExecutors
  | unknownPermission
  | timeLockExceedsMaxAllowed
  | invalidStaleTransactionIndex
  | invalidInvariant
  deriving DecidableEq, Repr

end LeanMultisig.Model
