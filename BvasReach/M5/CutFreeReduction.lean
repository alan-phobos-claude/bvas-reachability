import BvasReach.M5.LogicCorrect
import BvasReach.M5.BankCorrect
import BvasReach.M5.ControlCorrect

namespace BvasReach.M5

/-- M5.5: exact reachability at a ready state with all inactive banks empty. -/
theorem cutFree_iff_hit (s : Sequent) : CutFree s ↔ Hit (reduce s) :=
  (cf_iff_accept s).trans <|
    (Iff.intro (banks_forward (logic s)) (banks_backward (logic s))).trans
      (control_iff (banks (logic s)) (banks_no_checks (logic s)))

end BvasReach.M5
