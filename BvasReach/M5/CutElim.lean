import BvasReach.M5.Phase

namespace BvasReach.M5

/-- M5.2, Lafont's syntactical model: structural rules on generators, then closure. -/
theorem valid_weak {a : Formula} {Γ : Sequent} :
    Valid Γ → Valid (.quest a :: Γ) := by sorry

theorem valid_contr {a : Formula} {Γ : Sequent} :
    Valid (.quest a :: .quest a :: Γ) → Valid (.quest a :: Γ) := by sorry

theorem valid_prom {a : Formula} {Δ : Sequent} :
    Valid (a :: Δ.map Formula.quest) → Valid (.bang a :: Δ.map Formula.quest) := by sorry

theorem valid_cut {a : Formula} {Γ Δ : Sequent} :
    Valid (a :: Γ) → Valid (a.dual :: Δ) → Valid (Γ ++ Δ) := by sorry

theorem phase_sound {Γ : Sequent} : Provable Γ → Valid Γ := by sorry

theorem reflect_bang (a : Formula) (ha : val a ⊆ orth ({({a} : Ctx)} : Set Ctx)) :
    val (.bang a) ⊆ orth ({({Formula.bang a} : Ctx)} : Set Ctx) := by sorry

theorem reflect_quest (a : Formula) (ha : val a ⊆ orth ({({a} : Ctx)} : Set Ctx)) :
    val (.quest a) ⊆ orth ({({Formula.quest a} : Ctx)} : Set Ctx) := by sorry

theorem phase_reflect (a : Formula) : val a ⊆ orth ({({a} : Ctx)} : Set Ctx) := by sorry

theorem self_test (Γ : Sequent) : (Γ : Ctx) ∈ tests Γ := by sorry

theorem valid_cutFree {Γ : Sequent} : Valid Γ → CutFree Γ := by sorry

theorem provable_iff_cutFree (Γ : Sequent) : Provable Γ ↔ CutFree Γ :=
  ⟨fun h => valid_cutFree (phase_sound h), cf_to_provable⟩

end BvasReach.M5
