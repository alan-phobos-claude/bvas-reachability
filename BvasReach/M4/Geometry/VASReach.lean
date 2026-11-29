import BvasReach.M4.Geometry.Transfer

/-!
# M4.6, VAS half: masked VAS reachability geometry

Leroux, *Vector Addition Systems Reachability Problem (A Simpler Solution)*, Turing-100 2012,
§§4–6, ending at Corollary 6.3 (docs/M4.6-plan.md §2 step 4 and §4 "VAS geometry"). Its internal
development goes in `Geometry/VAS/*.lean`; this file assembles the exported statement.
-/

namespace BvasReach.M4

variable {d : ℕ}

/-- Leroux 2012 Corollary 6.3 with a finite initial set: VAS reachability meets every
semilinear set in an almost-semilinear set. The mask is part of the statement (risk 5.1). -/
theorem vas_reach_inter_almostSemilinear (V : VAS d) (T : Set (NVec d))
    (hT : IsSemilinearSet T) :
    AlmostSemilinear (zImage (V.ReachSet ∩ T)) := by
  sorry

theorem vasGeometry : VASGeometry :=
  fun _ V T hT => vas_reach_inter_almostSemilinear V T hT

end BvasReach.M4
