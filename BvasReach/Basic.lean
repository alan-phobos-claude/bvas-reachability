import FormalConjectures.Paper.BranchingVAS

/-!
# Decidability of BVAS reachability: project root

The target is `BranchingVAS.reachability_decidable` from formal-conjectures: reachability for
branching vector addition systems is a `ComputablePred`, by one algorithm uniform in the dimension.

We follow Bizière, Leroux and Sutre, *Solving the Reachability Problem for Branching Vector
Addition Systems via Semilinear Inductive Invariants* (arXiv:2607.09558, 2026). See `README.md`
for the milestone plan.
-/

namespace BvasReach

open BranchingVAS

/-- The reachability problem, as a predicate on encoded inputs. -/
abbrev Input := Σ d : ℕ, Bvas d × (Fin d → ℤ)

/-- The predicate whose computability is the goal. -/
def Reach (p : Input) : Prop := p.2.1.Reachable p.2.2

/-- **M1.** Reachability is recursively enumerable: enumerate derivation trees. -/
theorem reach_re : REPred Reach := by
  sorry

end BvasReach
