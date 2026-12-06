import BvasReach.M5.Control

namespace BvasReach.M5
open BranchingVAS

/-- M5.5C: the forward invariant is at ready nodes, after the commit. -/
theorem control_lift (P : Program) (hz : P.sys.checks = []) {q x} (t : ZTree P.sys q x) :
    (eraseControl P).2.1.Reachable (packState P q false x) := by sorry

theorem control_forward (P : Program) (hz : P.sys.checks = []) :
    Accept P → Hit (eraseControl P) := by
  rintro ⟨t⟩
  exact control_lift P hz t

/-- M5.5C: use result nonnegativity in the data block also, including at a leaf. -/
theorem packed_nonneg (P : Program) (q : Fin P.n) (b : Bool) (x : Row P.d) :
    0 ≤ packState P q b x ↔ 0 ≤ x := by sorry

theorem packed_injective (P : Program) {p q b c x y}
    (h : packState P p b x = packState P q c y) : p = q ∧ b = c ∧ x = y := by sorry

theorem token_move (P : Program) {a b x p u q}
    (h : 0 ≤ packState P a b x + moveRow P p u q) :
    a = p ∧ b = false ∧ 0 ≤ x + u ∧
      packState P a b x + moveRow P p u q = packState P q true (x+u) := by sorry

theorem token_commit (P : Program) {a b x q}
    (h : 0 ≤ packState P a b x + commitRow P q) :
    a = q ∧ b = true ∧ packState P a b x + commitRow P q = packState P q false x := by sorry

theorem token_join (P : Program) {a b c e x y p r q}
    (h : 0 ≤ packState P a b x + packState P c e y + joinRow P p r q) :
    b = false ∧ e = false ∧ ((a = p ∧ c = r) ∨ (a = r ∧ c = p)) ∧
    packState P a b x + packState P c e y + joinRow P p r q = packState P q true (x+y) := by
  sorry

/-- M5.5C: even pending nodes already justify the IR configuration. -/
theorem control_decode (P : Program) (w : Row (eraseControl P).1)
    (h : (eraseControl P).2.1.Reachable w) :
    ∃ q b x, w = packState P q b x ∧ Nonempty (ZTree P.sys q x) := by sorry

theorem control_iff (P : Program) (hz : P.sys.checks = []) :
    Accept P ↔ Hit (eraseControl P) := by sorry

end BvasReach.M5
