import BvasReach.M5.Syntax
import Mathlib.Data.List.Perm.Basic

namespace BvasReach.M5

/-- M5.1, Lazić–Schmitz §§2.1–2.2, with explicit list exchange and atomic initials. -/
inductive Provable : Sequent → Prop where
  | initial (p : ℕ) : Provable [.atom p true, .atom p false]
  | exch {Γ Δ : Sequent} : Γ.Perm Δ → Provable Γ → Provable Δ
  | unitI : Provable [.one]
  | botI {Γ : Sequent} : Provable Γ → Provable (.bot :: Γ)
  | parrI {a b : Formula} {Γ : Sequent} :
      Provable (a :: b :: Γ) → Provable (.parr a b :: Γ)
  | tensI {a b : Formula} {Γ Δ : Sequent} :
      Provable (a :: Γ) → Provable (b :: Δ) → Provable (.tens a b :: (Γ ++ Δ))
  | derel {a : Formula} {Γ : Sequent} :
      Provable (a :: Γ) → Provable (.quest a :: Γ)
  | weak {a : Formula} {Γ : Sequent} : Provable Γ → Provable (.quest a :: Γ)
  | contr {a : Formula} {Γ : Sequent} :
      Provable (.quest a :: .quest a :: Γ) → Provable (.quest a :: Γ)
  | prom {a : Formula} {Δ : Sequent} :
      Provable (a :: Δ.map Formula.quest) → Provable (.bang a :: Δ.map Formula.quest)
  | cut {a : Formula} {Γ Δ : Sequent} :
      Provable (a :: Γ) → Provable (a.dual :: Δ) → Provable (Γ ++ Δ)

/-- M5.1: exactly the cut-free subsystem. -/
inductive CutFree : Sequent → Prop where
  | initial (p : ℕ) : CutFree [.atom p true, .atom p false]
  | exch {Γ Δ : Sequent} : Γ.Perm Δ → CutFree Γ → CutFree Δ
  | unitI : CutFree [.one]
  | botI {Γ : Sequent} : CutFree Γ → CutFree (.bot :: Γ)
  | parrI {a b : Formula} {Γ : Sequent} :
      CutFree (a :: b :: Γ) → CutFree (.parr a b :: Γ)
  | tensI {a b : Formula} {Γ Δ : Sequent} :
      CutFree (a :: Γ) → CutFree (b :: Δ) → CutFree (.tens a b :: (Γ ++ Δ))
  | derel {a : Formula} {Γ : Sequent} :
      CutFree (a :: Γ) → CutFree (.quest a :: Γ)
  | weak {a : Formula} {Γ : Sequent} : CutFree Γ → CutFree (.quest a :: Γ)
  | contr {a : Formula} {Γ : Sequent} :
      CutFree (.quest a :: .quest a :: Γ) → CutFree (.quest a :: Γ)
  | prom {a : Formula} {Δ : Sequent} :
      CutFree (a :: Δ.map Formula.quest) → CutFree (.bang a :: Δ.map Formula.quest)

theorem cf_identity (a : Formula) : CutFree [a, a.dual] := by sorry

theorem cf_to_provable {Γ : Sequent} : CutFree Γ → Provable Γ := by sorry

theorem cf_weak_many {Γ : Sequent} (Δ : Sequent) :
    CutFree Γ → CutFree (Δ.map Formula.quest ++ Γ) := by sorry

theorem cf_contract_many {Γ : Sequent} (Δ : Sequent) :
    CutFree (Δ.map Formula.quest ++ Δ.map Formula.quest ++ Γ) →
    CutFree (Δ.map Formula.quest ++ Γ) := by sorry

end BvasReach.M5
