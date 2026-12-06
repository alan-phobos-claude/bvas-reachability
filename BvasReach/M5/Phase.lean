import BvasReach.M5.Calculus
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Set.Basic

namespace BvasReach.M5

/-- M5.2, Lafont, Linear Logic Pages, syntactical phase space. -/
abbrev Ctx := Multiset Formula

def pole (g : Ctx) : Prop := ∃ l : Sequent, (l : Ctx) = g ∧ CutFree l

def orth (X : Set Ctx) : Set Ctx := {g | ∀ h ∈ X, pole (g+h)}

def close (X : Set Ctx) : Set Ctx := orth (orth X)

def phaseProd (X Y : Set Ctx) : Set Ctx :=
  {g | ∃ x ∈ X, ∃ y ∈ Y, g = x+y}

def reusable : Set Ctx := {g | ∃ l : Sequent, (↑(l.map Formula.quest) : Ctx) = g}

def atomFact (p : ℕ) : Set Ctx := orth ({({Formula.atom p true} : Ctx)} : Set Ctx)

def val : Formula → Set Ctx
  | .atom p true => atomFact p
  | .atom p false => orth (atomFact p)
  | .one => close {0}
  | .bot => orth {0}
  | .tens a b => close (phaseProd (val a) (val b))
  | .parr a b => orth (phaseProd (orth (val a)) (orth (val b)))
  | .bang a => close (reusable ∩ val a)
  | .quest a => orth (reusable ∩ orth (val a))

def tests : Sequent → Set Ctx
  | [] => {0}
  | a :: l => phaseProd (orth (val a)) (tests l)

def Valid (Γ : Sequent) : Prop := ∀ g ∈ tests Γ, pole g

theorem orth_triple (X : Set Ctx) : orth (orth (orth X)) = orth X := by sorry

theorem orth_prod_close (X Y : Set Ctx) :
    orth (phaseProd (close X) Y) = orth (phaseProd X Y) := by sorry

theorem val_closed (a : Formula) : close (val a) = val a := by sorry

theorem val_dual (a : Formula) : val a.dual = orth (val a) := by sorry

theorem pole_weak_k {g k : Ctx} (hk : k ∈ reusable) : pole g → pole (g+k) := by sorry

theorem pole_contr_k {g k : Ctx} (hk : k ∈ reusable) :
    pole (g+k+k) → pole (g+k) := by sorry

def sideGens : Sequent → Set Ctx
  | [] => {0}
  | a :: l => phaseProd (reusable ∩ orth (val a)) (sideGens l)

theorem sideGens_reusable (l : Sequent) : sideGens l ⊆ reusable := by sorry

theorem quest_tests_generators (l : Sequent) :
    orth (tests (l.map Formula.quest)) = orth (sideGens l) := by sorry

end BvasReach.M5
