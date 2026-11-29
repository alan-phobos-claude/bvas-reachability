import BvasReach.M4.Geometry.VAS
import BvasReach.M4.Amalgamation

/-!
# M4.6, structural half: BVAS reachability is a VAS section

Bizière–Leroux–Sutre, FoSSaCS 2026 Theorem 12 = arXiv:2609.15869 Theorem 5.3, for the project's
single-state binary syntax (docs/M4.6-plan.md §2 steps 1–3 and §4 "Structural reduction"):
a finite run basis (Lemma 3.2, `irunEmb_wqo`), size-preserving amalgamation (Lemma 3.4,
`irun_amalgamation_size`), bounded branching depth after a finite extension (Lemma 4.1), the
bounded-depth VASS simulation (Lemma 5.1) and its VAS encoding. Its internal development goes in
`Geometry/Section/*.lean`; this file assembles the exported statement.
-/

namespace BvasReach.M4

open BranchingVAS

variable {d : ℕ}

/-- FoSSaCS 2026 Theorem 12 (arXiv:2609.15869 Theorem 5.3): initialized BVAS reachability is a
VAS section. Must not use any BVAS transformer geometry (M4.6 plan §3). -/
theorem bvas_reach_isVASSection (b : Bvas d) : IsVASSection (ReachSet b) := by
  sorry

end BvasReach.M4
