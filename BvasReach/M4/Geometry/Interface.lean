import BvasReach.M4.Geometry.Section
import BvasReach.M4.Geometry.VASReach

namespace BvasReach.M4

open BranchingVAS

variable {d : ℕ}

/-- Geometry of initialized reachability, with the mask applied upstairs. -/
def ReachIntersectionGeometry (b : Bvas d) : Prop :=
  ∀ S : Set (NVec d), IsSemilinearSet S →
    AlmostSemilinear (zImage (ReachSet b ∩ S))

/-- FoSSaCS Corollary 14, the external input to Lemma 4.6.
M4.6-plan §§1–2, M4-plan risk 5.1. Assembled from the section reduction
(`bvas_reach_isVASSection`), the masked VAS geometry (`vasGeometry`) and the
transfer `section_inter_almostSemilinear`; none of them uses BVAS transformer geometry. -/
theorem bvas_reach_inter_almostSemilinear (b : Bvas d) :
    ReachIntersectionGeometry b :=
  fun S hS => section_inter_almostSemilinear vasGeometry (bvas_reach_isVASSection b) S hS

end BvasReach.M4
