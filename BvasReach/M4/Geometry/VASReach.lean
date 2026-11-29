import BvasReach.M4.Geometry.Transfer
import BvasReach.M4.Geometry.VAS.Masked

/-!
# M4.6, VAS half: masked VAS reachability geometry

Leroux, *Vector Addition Systems Reachability Problem (A Simpler Solution)*,
§§4–6 through Corollary 6.3. See `docs/M4.6-plan.md` §2 step 4 and §4.
-/

namespace BvasReach.M4

variable {d : ℕ}

/-- Leroux 2012 Corollary 6.3, plan §4. Take the finite union over the
initial list and over the linear components of the semilinear mask. -/
theorem vas_reach_inter_almostSemilinear (V : VAS d) (T : Set (NVec d))
    (hT : IsSemilinearSet T) :
    AlmostSemilinear (zImage (V.ReachSet ∩ T)) := by
  obtain ⟨k, b, P, hP, hmask⟩ := VAS.mask_components T hT
  rw [VAS.initialized_mask_union V T b P hmask]
  apply VAS.finite_union_almostSemilinear
  intro i
  apply VAS.finite_union_almostSemilinear
  intro j
  exact VAS.postComponent_almostSemilinear V.actions (V.init.get i)
    (b j) (P j) (hP j)

/-- Leroux 2012 Corollary 6.3, plan §2 steps 4–5. Discharge the frozen
geometry premise consumed by the section transfer. -/
theorem vasGeometry : VASGeometry :=
  fun _ V T hT => vas_reach_inter_almostSemilinear V T hT

end BvasReach.M4
