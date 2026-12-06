import BvasReach.M5.Control
import BvasReach.M5.FormulaCode
import Mathlib.Computability.Partrec

namespace BvasReach.M5
open BranchingVAS

/-- M5.6: the raw tuple used by the supplied dependent-instance encoding. -/
abbrev Raw := ℕ × List (List ℤ) × List (List ℤ) × List (List ℤ) × List ℤ

def denseRow {d : ℕ} (x : Row d) : List ℤ :=
  (List.range d).map fun i => if h : i < d then x ⟨i,h⟩ else 0

def rawDim (s : Sequent) := controlDim (banks (logic s))

def rawLeaves (s : Sequent) := emitLeaves (banks (logic s)) denseRow
def rawUnary (s : Sequent) := emitUnary (banks (logic s)) denseRow
def rawBinary (s : Sequent) := emitBinary (banks (logic s)) denseRow
def rawTarget (s : Sequent) :=
  let P := banks (logic s)
  denseRow (packedRow P P.root false P.goal)

def rawReduce (s : Sequent) : Raw :=
  (rawDim s, rawLeaves s, rawUnary s, rawBinary s, rawTarget s)

def readRaw (r : Raw) : Instance :=
  let d := r.1
  ⟨d, Bvas.mk (r.2.1.map (vecOfList d)) (r.2.2.1.map (vecOfList d))
      (r.2.2.2.1.map (vecOfList d)), vecOfList d r.2.2.2.2⟩

theorem denseRow_length {d} (x : Row d) : (denseRow x).length = d := by
  simp [denseRow]

theorem denseRow_read {d} (x : Row d) : vecOfList d (denseRow x) = x := by sorry

theorem raw_lengths (s : Sequent) :
    ∀ l ∈ rawLeaves s ++ rawUnary s ++ rawBinary s ++ [rawTarget s], l.length = rawDim s := by
  sorry

theorem raw_leaves_eq (s : Sequent) :
    (rawLeaves s).map (vecOfList (rawDim s)) = (reduce s).2.1.1 := by sorry

theorem raw_unary_eq (s : Sequent) :
    (rawUnary s).map (vecOfList (rawDim s)) = (reduce s).2.1.unaryRules := by sorry

theorem raw_binary_eq (s : Sequent) :
    (rawBinary s).map (vecOfList (rawDim s)) = (reduce s).2.1.binaryRules := by sorry

theorem raw_target_eq (s : Sequent) :
    vecOfList (rawDim s) (rawTarget s) = (reduce s).2.2 := by sorry

theorem raw_correct (s : Sequent) : readRaw (rawReduce s) = reduce s := by sorry

/-- M5.6: course-of-values table on codes; the already filled entries are in increasing
code order. This helper returns codes, so it needs no instance for a dependent row. -/
def subCodeEntry (prev : List (List ℕ)) (n : ℕ) : List ℕ :=
  let k := (n-2)/6
  if n < 2 then [n] else
    match (n-2)%6 with
    | 0 | 1 => [n]
    | 2 | 3 => n :: (prev.getD (Nat.unpair k).1 [] ++ prev.getD (Nat.unpair k).2 [])
    | _ => n :: prev.getD k []

def subCodeTable : ℕ → List (List ℕ)
  | 0 => []
  | n+1 =>
    let prev := subCodeTable n
    prev ++ [subCodeEntry prev n]

theorem subCodeTable_spec (a : Formula) :
    (subCodeTable (a.code+1)).getD a.code [] = a.subs.map Formula.code := by sorry

theorem primrec_subCodeTable : Primrec subCodeTable := by sorry
theorem primrec_subs : Primrec Formula.subs := by sorry
theorem primrec_table : Primrec table := by sorry
theorem primrec_questTable : Primrec questTable := by sorry
theorem primrec_interfaces : Primrec interfaces := by sorry

theorem primrec_rawDim : Primrec rawDim := by sorry
theorem primrec_rawLeaves : Primrec rawLeaves := by sorry
theorem primrec_rawUnary : Primrec rawUnary := by sorry
theorem primrec_rawBinary : Primrec rawBinary := by sorry
theorem primrec_rawTarget : Primrec rawTarget := by sorry

theorem primrec_rawReduce : Primrec rawReduce :=
  primrec_rawDim.pair (primrec_rawLeaves.pair (primrec_rawUnary.pair
    (primrec_rawBinary.pair primrec_rawTarget)))

/-- M5.6: the *re-encoded* output on arbitrary (possibly ragged) raw tuples. -/
def normalizeRaw (r : Raw) : Raw :=
  let norm := fun l => List.ofFn (vecOfList r.1 l)
  (r.1, r.2.1.map norm, r.2.2.1.map norm, r.2.2.2.1.map norm, norm r.2.2.2.2)

theorem primrec_normalizeRaw : Primrec normalizeRaw := by sorry

theorem encode_readRaw (r : Raw) :
    Encodable.encode (readRaw r) = Encodable.encode (normalizeRaw r) := by sorry

theorem primrec_readRaw : Primrec readRaw := by sorry

theorem computable_reduce : Computable reduce := by
  have h : Primrec (fun s => readRaw (rawReduce s)) := primrec_readRaw.comp primrec_rawReduce
  exact (h.of_eq raw_correct).to_comp

end BvasReach.M5
