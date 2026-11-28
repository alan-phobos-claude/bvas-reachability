import BvasReach.Ops.Sum

/-!
# M3.2: what remains is a single decision procedure

`SemilinearOps` asks for a Minkowski sum, now provided by `sumCode` (`Ops/Sum.lean`), and for
`inclShift`. `InclShiftDecider` packages the one remaining obligation of M3, and
`reachability_decidable_of_decider` reduces the formal-conjectures target to it plus Theorem 3.3.

`inclShift d r a b` says that `∀ v ∈ ⟦a⟧, ∀ w ∈ ℕ^d, w = v + r → w ∈ ⟦b⟧`, for linear-set codes
`a`, `b` and an integer vector `r`: a ∀∃ Presburger sentence. Deciding it is the
Presburger-strength core.
-/

namespace BvasReach

open BranchingVAS SemilinearCode

/-- **The remaining M3 obligation:** a computable, correct decision procedure for `inclShift`. -/
structure InclShiftDecider where
  f : ℕ → List ℤ → Code → Code → Bool
  computable : Computable fun q : ℕ × List ℤ × Code × Code => f q.1 q.2.1 q.2.2.1 q.2.2.2
  spec : ∀ d r a b, f d r a b = true ↔
    ∀ v ∈ denote d a, ∀ w, toZ w = toZ v + vecOfList d r → w ∈ denote d b

/-- `SemilinearOps` from a decider, using the concrete `sumCode`. -/
def opsOfDecider (D : InclShiftDecider) : SemilinearOps where
  inclShift := D.f
  inclShift_computable := D.computable
  inclShift_spec := D.spec
  sum := sumCode
  sum_computable := computable_sumCode
  sum_spec := sumCode_spec

/-- **The formal-conjectures target from one decider (M3.2) and Theorem 3.3 (M4).** -/
theorem reachability_decidable_of_decider (D : InclShiftDecider) (h : Theorem33) :
    ComputablePred fun p : Σ d : ℕ, Bvas d × (Fin d → ℤ) => p.2.1.Reachable p.2.2 :=
  reachability_decidable_of_ops (opsOfDecider D) h

end BvasReach
