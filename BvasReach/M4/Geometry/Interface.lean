import BvasReach.M4.Asymptotic
import BvasReach.M4.Runs

namespace BvasReach.M4

open BranchingVAS

variable {d : ℕ}

/-- Geometry of initialized reachability, with the mask applied upstairs. -/
def ReachIntersectionGeometry (b : Bvas d) : Prop :=
  ∀ S : Set (NVec d), IsSemilinearSet S →
    AlmostSemilinear (zImage (ReachSet b ∩ S))

/-- FoSSaCS Corollary 14, the external input to Lemma 4.6.
M4.6-plan §§1–2, M4-plan risk 5.1. The section reduction and the
ordinary VAS theorem must discharge this for every mask independently
of BVAS transformer geometry. -/
theorem bvas_reach_inter_almostSemilinear (b : Bvas d) :
    ReachIntersectionGeometry b := by
  sorry

end BvasReach.M4
