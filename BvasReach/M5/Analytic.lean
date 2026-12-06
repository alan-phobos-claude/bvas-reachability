import BvasReach.M5.Calculus

namespace BvasReach.M5

/-- M5.3: preorder, not including duals unless they occur. -/
def Formula.subs : Formula → Sequent
  | .atom p b => [.atom p b]
  | .one => [.one]
  | .bot => [.bot]
  | .parr a b => .parr a b :: (a.subs ++ b.subs)
  | .tens a b => .tens a b :: (a.subs ++ b.subs)
  | .quest a => .quest a :: a.subs
  | .bang a => .bang a :: a.subs

def table (s : Sequent) : Sequent := (s.flatMap Formula.subs).eraseDups

def Inside (S Γ : Sequent) : Prop := ∀ a ∈ Γ, a ∈ S

def Formula.isQuest : Formula → Bool
  | .quest _ => true
  | _ => false

def questTable (s : Sequent) : Sequent := (table s).filter Formula.isQuest

/-- M5.3: classical promotion-interface version of the subformula restriction
in Lazić–Schmitz §4.1. The checks are bounds on the entire conclusion. -/
inductive Scoped (s : Sequent) : Sequent → Prop where
  | initial (p : ℕ) : Inside (table s) [.atom p true, .atom p false] →
      Scoped s [.atom p true, .atom p false]
  | exch {Γ Δ : Sequent} : Inside (table s) Δ → Γ.Perm Δ → Scoped s Γ → Scoped s Δ
  | unitI : Inside (table s) [.one] → Scoped s [.one]
  | botI {Γ : Sequent} : Inside (table s) (.bot :: Γ) → Scoped s Γ → Scoped s (.bot :: Γ)
  | parrI {a b : Formula} {Γ : Sequent} : Inside (table s) (.parr a b :: Γ) →
      Scoped s (a :: b :: Γ) → Scoped s (.parr a b :: Γ)
  | tensI {a b : Formula} {Γ Δ : Sequent} : Inside (table s) (.tens a b :: (Γ ++ Δ)) →
      Scoped s (a :: Γ) → Scoped s (b :: Δ) → Scoped s (.tens a b :: (Γ ++ Δ))
  | derel {a : Formula} {Γ : Sequent} : Inside (table s) (.quest a :: Γ) →
      Scoped s (a :: Γ) → Scoped s (.quest a :: Γ)
  | weak {a : Formula} {Γ : Sequent} : Inside (table s) (.quest a :: Γ) →
      Scoped s Γ → Scoped s (.quest a :: Γ)
  | contr {a : Formula} {Γ : Sequent} : Inside (table s) (.quest a :: Γ) →
      Scoped s (.quest a :: .quest a :: Γ) → Scoped s (.quest a :: Γ)
  | prom {a : Formula} {U : Sequent} : Inside (table s) (.bang a :: U) →
      U.Sublist (questTable s) → Scoped s (a :: U) → Scoped s (.bang a :: U)

def sideInterface (s L : Sequent) : Sequent :=
  (questTable s).filter fun a => decide (a ∈ L)

theorem inside_self_table (s : Sequent) : Inside (table s) s := by sorry

theorem table_subs {s : Sequent} {a : Formula} (ha : a ∈ table s) :
    Inside (table s) a.subs := by sorry

theorem table_distinct (s : Sequent) : (table s).Nodup := by sorry

theorem interface_sublist (s L : Sequent) : (sideInterface s L).Sublist (questTable s) := by
  sorry

theorem interface_bodies {s U : Sequent} (hu : U.Sublist (questTable s)) :
    ∃ Δ : Sequent, U = Δ.map Formula.quest := by sorry

theorem side_contract (s Δ : Sequent) (a : Formula) :
    Scoped s (a :: Δ.map Formula.quest) →
    Scoped s (a :: sideInterface s (Δ.map Formula.quest)) := by sorry

theorem side_restore (s Δ : Sequent) (a : Formula)
    (hi : Inside (table s) (a :: Δ.map Formula.quest)) :
    Scoped s (a :: sideInterface s (Δ.map Formula.quest)) →
    Scoped s (a :: Δ.map Formula.quest) := by sorry

theorem cf_scoped (s Γ : Sequent) (h : Inside (table s) Γ) :
    CutFree Γ → Scoped s Γ := by sorry

theorem scoped_cf {s Γ : Sequent} : Scoped s Γ → CutFree Γ := by sorry

theorem scoped_at_root (s : Sequent) : CutFree s ↔ Scoped s s :=
  ⟨cf_scoped s s (inside_self_table s), scoped_cf⟩

end BvasReach.M5
