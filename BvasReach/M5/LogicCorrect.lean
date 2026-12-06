import BvasReach.M5.LogicMachine

namespace BvasReach.M5

/-- M5.5A, multiset arithmetic for the classical adaptation of Proposition 4.1(2). -/
theorem expand_logicVec (s Γ : Sequent) (hi : Inside (table s) Γ) :
    (expand s (logicVec s Γ)).Perm Γ := by sorry

theorem logicVec_expand (s : Sequent) (x : Row (logic s).d) (hx : 0 ≤ x) :
    logicVec s (expand s x) = x := by sorry

theorem logicVec_append (s Γ Δ : Sequent) :
    logicVec s (Γ ++ Δ) = logicVec s Γ + logicVec s Δ := by sorry

abbrev LogicRun (s Γ : Sequent) :=
  Nonempty (ZTree (logic s).sys (logic s).root (logicVec s Γ))

theorem forward_repl (s l Γ : Sequent) (c : Formula)
    (he : LogicBlock.repl l c ∈ logicBlocks s) :
    LogicRun s (l ++ Γ) → LogicRun s (c :: Γ) := by sorry

theorem forward_tensor (s Γ Δ : Sequent) (a b : Formula)
    (he : LogicBlock.tensor a b ∈ logicBlocks s) :
    LogicRun s (a :: Γ) → LogicRun s (b :: Δ) → LogicRun s (.tens a b :: (Γ ++ Δ)) := by
  sorry

theorem forward_promo (s u : Sequent) (a : Formula)
    (he : LogicBlock.promo a u ∈ logicBlocks s) :
    LogicRun s (a :: u) → LogicRun s (.bang a :: u) := by sorry

theorem logic_forward (s Γ : Sequent) (h : Scoped s Γ) :
    Nonempty (ZTree (logic s).sys (logic s).root (logicVec s Γ)) := by sorry

/-- M5.5A: interpretation of *all* states at a signed residual row. -/
def slotSpec (s : Sequent) (x : Row (logic s).d) : LogicSlot → Prop
  | .run => Scoped s (expand s x)
  | .saved l _ => Scoped s (l ++ expand s x)
  | .lhs a _ => Scoped s (a :: expand s x)
  | .rhs _ b => Scoped s (b :: expand s x)
  | .both a b => Scoped s (.tens a b :: expand s x)
  | .pre a u => Scoped s ((a :: u) ++ expand s x)
  | .doneP a u => x = 0 ∧ Scoped s (.bang a :: u)

def logicInv (s : Sequent) (q : Fin (logic s).n) (x : Row (logic s).d) : Prop :=
  0 ≤ x ∧ slotSpec s x ((logicLayout s).get q)

/-- One node with already interpreted children; inversion does not recurse on reachability. -/
inductive LogicLayer (s : Sequent) : Fin (logic s).n → Row (logic s).d → Prop where
  | leaf {q x} : (q,x) ∈ (logic s).sys.leaves → 0 ≤ x → LogicLayer s q x
  | move {p u q x} : (p,u,q) ∈ (logic s).sys.moves → logicInv s p x →
      0 ≤ x + u → LogicLayer s q (x + u)
  | join {p r q x y} : (p,r,q) ∈ (logic s).sys.joins →
      logicInv s p x → logicInv s r y → LogicLayer s q (x + y)
  | check {p q} : (p,q) ∈ (logic s).sys.checks → logicInv s p 0 → LogicLayer s q 0

section Layers
variable {s : Sequent} {q : Fin (logic s).n} {x : Row (logic s).d}

theorem inv_run (t : LogicLayer s q x) (h : (logicLayout s).get q = .run) :
    Scoped s (expand s x) := by sorry

theorem inv_saved (t : LogicLayer s q x) {l c} (h : (logicLayout s).get q = .saved l c) :
    Scoped s (l ++ expand s x) := by sorry

theorem inv_lhs (t : LogicLayer s q x) {a b} (h : (logicLayout s).get q = .lhs a b) :
    Scoped s (a :: expand s x) := by sorry

theorem inv_rhs (t : LogicLayer s q x) {a b} (h : (logicLayout s).get q = .rhs a b) :
    Scoped s (b :: expand s x) := by sorry

theorem inv_both (t : LogicLayer s q x) {a b} (h : (logicLayout s).get q = .both a b) :
    Scoped s (.tens a b :: expand s x) := by sorry

theorem inv_pre (t : LogicLayer s q x) {a u} (h : (logicLayout s).get q = .pre a u) :
    Scoped s ((a :: u) ++ expand s x) := by sorry

theorem inv_doneP (t : LogicLayer s q x) {a u} (h : (logicLayout s).get q = .doneP a u) :
    x = 0 ∧ Scoped s (.bang a :: u) := by sorry

theorem logic_tree_inv (t : ZTree (logic s).sys q x) : logicInv s q x := by sorry

end Layers

theorem logic_backward (s Γ : Sequent) (h : Inside (table s) Γ) :
    Nonempty (ZTree (logic s).sys (logic s).root (logicVec s Γ)) → Scoped s Γ := by sorry

theorem cf_iff_accept (s : Sequent) : CutFree s ↔ Accept (logic s) :=
  (scoped_at_root s).trans ⟨logic_forward s s, logic_backward s s (inside_self_table s)⟩

end BvasReach.M5
