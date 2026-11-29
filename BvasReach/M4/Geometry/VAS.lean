import BvasReach.M4.Periodic
import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Tuple.Basic

/-!
# M4.6 boundary: ordinary VAS and VAS sections

The frozen interface between the two halves of M4.6 (docs/M4.6-plan.md §§2, 4):

* the **section reduction** (`Geometry/Section.lean`, FoSSaCS 2026 Theorem 12, arXiv:2609.15869
  Theorem 5.3) shows that initialized BVAS reachability is an `IsVASSection`;
* the **VAS geometry** (`Geometry/VASReach.lean`, Leroux 2012 Corollary 6.3) shows that VAS
  reachability meets every semilinear set in an almost-semilinear set;
* `Geometry/Transfer.lean` combines them, and `Geometry/Interface.lean` exports the result.

This file imports only Mathlib (through `Periodic`), so it and every file built on it alone can be
checked locally.

A VAS here has a finite list of initial configurations and no control states. A section fixes the
values of the extra coordinates (an exact slice, not a projection); control states and auxiliary
counters of the paper's VASS are encoded as extra coordinates whose final values are fixed.
-/

namespace BvasReach.M4

variable {d e : ℕ}

/-- An ordinary vector addition system: finitely many initial configurations and actions. -/
structure VAS (d : ℕ) where
  init : List (NVec d)
  actions : List (ZVec d)

namespace VAS

/-- One step of the action system `A`: add an action and stay in `ℕ^d`. -/
def Step (A : List (ZVec d)) (x y : NVec d) : Prop :=
  ∃ a ∈ A, natToInt y = natToInt x + a

/-- Reachability under the action system `A` (zero or more steps). -/
def CanReach (A : List (ZVec d)) : NVec d → NVec d → Prop :=
  Relation.ReflTransGen (Step A)

/-- Configurations reachable from some initial configuration. -/
def ReachSet (V : VAS d) : Set (NVec d) :=
  {y | ∃ x ∈ V.init, CanReach V.actions x y}

theorem init_subset_reachSet (V : VAS d) : {x | x ∈ V.init} ⊆ V.ReachSet :=
  fun x hx => ⟨x, hx, Relation.ReflTransGen.refl⟩

theorem canReach_trans {A : List (ZVec d)} {x y z : NVec d}
    (h₁ : CanReach A x y) (h₂ : CanReach A y z) : CanReach A x z :=
  Relation.ReflTransGen.trans h₁ h₂

end VAS

/-- `X ⊆ ℕ^d` is a VAS section: for some VAS of dimension `d + e` and a fixed `z ∈ ℕ^e`,
`x ∈ X` exactly when `(x, z)` is reachable. FoSSaCS 2026 §2.3 (`Sect_I^{Q'}`), with
control states and auxiliary counters encoded as the `e` extra coordinates. -/
def IsVASSection (X : Set (NVec d)) : Prop :=
  ∃ (e : ℕ) (V : VAS (d + e)) (z : NVec e),
    ∀ x : NVec d, x ∈ X ↔ Fin.append x z ∈ V.ReachSet

end BvasReach.M4
