import BvasReach.M4.Geometry.VAS
import BvasReach.M4.Asymptotic

/-!
# M4.6: masked-section transfer

If ordinary VAS reachability meets every semilinear set in an almost-semilinear set, then so does
every VAS section (docs/M4.6-plan.md §2 step 5). The mask is applied upstairs, before projection.
-/

namespace BvasReach.M4

variable {d : ℕ}

/-- Leroux 2012 Corollary 6.3, for finite initial sets: the statement proved in
`Geometry/VASReach.lean`. -/
def VASGeometry : Prop :=
  ∀ (n : ℕ) (V : VAS n) (T : Set (NVec n)), IsSemilinearSet T →
    AlmostSemilinear (zImage (V.ReachSet ∩ T))

/-- M4.6 plan §4 (transfer). Masked VAS geometry passes to every VAS section. -/
theorem section_inter_almostSemilinear (hV : VASGeometry) {X : Set (NVec d)}
    (hX : IsVASSection X) (S : Set (NVec d)) (hS : IsSemilinearSet S) :
    AlmostSemilinear (zImage (X ∩ S)) := by
  obtain ⟨e, V, z, hXV⟩ := hX
  let f : NVec d →+ NVec (d + e) :=
    { toFun := fun x => Fin.append x (0 : NVec e)
      map_zero' := by
        funext i
        refine Fin.addCases ?_ ?_ i <;> intro j <;>
          simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]
      map_add' := by
        intro u v
        funext i
        refine Fin.addCases ?_ ?_ i <;> intro j <;>
          simp only [Fin.append_left, Fin.append_right, Pi.add_apply,
            Pi.zero_apply, add_zero] }
  let k : NVec (d + e) := Fin.append (0 : NVec d) z
  have he (x : NVec d) : k + f x = Fin.append x z := by
    change Fin.append (0 : NVec d) z + Fin.append x (0 : NVec e) = _
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [Pi.add_apply, Fin.append_left, Fin.append_right,
        Pi.zero_apply, add_zero, zero_add]
  have hL : IsSemilinearSet ((fun x => Fin.append x z) '' S) := by
    have hs := IsSemilinearSet.vadd k (hS.image f)
    change IsSemilinearSet ((fun u => k + u) '' (f '' S)) at hs
    simpa only [Set.image_image, Function.comp_def, he] using hs
  let p : ZVec (d + e) →+ ZVec d :=
    { toFun := fun v i => v (Fin.castAdd e i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hs := (hV (d + e) V _ hL).image_addMonoidHom p
  have hproj : (fun v : NVec (d + e) => fun i => v (Fin.castAdd e i)) ''
      (V.ReachSet ∩ (fun x => Fin.append x z) '' S) = X ∩ S := by
    ext x
    constructor
    · rintro ⟨w, ⟨hw, ⟨y, hy, rfl⟩⟩, rfl⟩
      have ey : (fun i => Fin.append y z (Fin.castAdd e i)) = y :=
        funext fun i => Fin.append_left _ _ i
      show (fun i => Fin.append y z (Fin.castAdd e i)) ∈ X ∩ S
      rw [ey]
      exact ⟨(hXV y).2 hw, hy⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨Fin.append x z, ⟨(hXV x).1 hx, ⟨x, hxS, rfl⟩⟩,
        funext fun i => Fin.append_left _ _ i⟩
  rw [← hproj]
  simp only [zImage, Set.image_image, Function.comp_def] at hs ⊢
  exact hs

end BvasReach.M4
