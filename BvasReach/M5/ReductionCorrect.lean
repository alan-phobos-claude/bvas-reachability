import BvasReach.M5.CutFreeReduction
import BvasReach.M5.CutElim

namespace BvasReach.M5

/-- M5.5: cuts are eliminated before the finite table is used. -/
theorem provable_iff_hit (s : Sequent) : Provable s ↔ Hit (reduce s) :=
  (provable_iff_cutFree s).trans (cutFree_iff_hit s)

end BvasReach.M5
