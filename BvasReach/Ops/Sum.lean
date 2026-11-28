import BvasReach.Checker

/-!
# M3.2a: Minkowski sum of semilinear codes

`(a + ⟨P⟩) + (b + ⟨Q⟩) = (a + b) + ⟨P ∪ Q⟩`, so the sum of two codes (finite unions of linear
sets) is the list of pairwise sums of their linear sets. This provides the `sum`, `sum_computable`
and `sum_spec` fields of `SemilinearOps`.
-/

namespace BvasReach

open scoped Pointwise

namespace SemilinearCode

/-- The coordinatewise sum of two bases, as a list of length `d`. -/
def baseAdd (d : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range d).map fun i => a.getD i 0 + b.getD i 0

theorem vecOfListN_baseAdd (d : ℕ) (a b : List ℕ) :
    vecOfListN d (baseAdd d a b) = vecOfListN d a + vecOfListN d b := by
  funext i
  simp [vecOfListN, baseAdd, List.getD_eq_getElem?_getD, i.isLt]

/-- The sum of two linear sets: add the bases and concatenate the periods. -/
def linSum (d : ℕ) (l₁ l₂ : LinearCode) : LinearCode :=
  (baseAdd d l₁.1 l₂.1, l₁.2 ++ l₂.2)

theorem periods_append (d : ℕ) (p q : List (List ℕ)) :
    periods d (p ++ q) = periods d p ∪ periods d q := by
  simp only [periods, List.map_append, List.toFinset_append]

theorem mem_linearDenote' (d : ℕ) (l : LinearCode) (w : Fin d → ℕ) :
    w ∈ linearDenote d l ↔
      ∃ p ∈ AddSubmonoid.closure (periods d l.2 : Set (Fin d → ℕ)), vecOfListN d l.1 + p = w := by
  simp only [linearDenote, Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe]

theorem mem_linearDenote_linSum (d : ℕ) (l₁ l₂ : LinearCode) (w : Fin d → ℕ) :
    w ∈ linearDenote d (linSum d l₁ l₂) ↔
      ∃ u ∈ linearDenote d l₁, ∃ v ∈ linearDenote d l₂, u + v = w := by
  simp only [mem_linearDenote', linSum, vecOfListN_baseAdd, periods_append, Finset.coe_union,
    AddSubmonoid.closure_union, AddSubmonoid.mem_sup]
  constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, add_add_add_comm _ _ _ _⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨p + q, ⟨p, hp, q, hq, rfl⟩, add_add_add_comm _ _ _ _⟩

/-- The Minkowski sum of two codes. -/
def sumCode (d : ℕ) (c₁ c₂ : Code) : Code :=
  c₁.flatMap fun l₁ => c₂.map fun l₂ => linSum d l₁ l₂

theorem sumCode_spec (d : ℕ) (c₁ c₂ : Code) :
    denote d (sumCode d c₁ c₂) = {w | ∃ u ∈ denote d c₁, ∃ v ∈ denote d c₂, u + v = w} := by
  ext w
  constructor
  · rintro ⟨l, hl, hw⟩
    obtain ⟨l₁, hl₁, hl'⟩ := List.mem_flatMap.1 hl
    obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨u, hu, v, hv, huv⟩ := (mem_linearDenote_linSum d l₁ l₂ w).1 hw
    exact ⟨u, ⟨l₁, hl₁, hu⟩, v, ⟨l₂, hl₂, hv⟩, huv⟩
  · rintro ⟨u, ⟨l₁, hl₁, hu⟩, v, ⟨l₂, hl₂, hv⟩, huv⟩
    exact ⟨linSum d l₁ l₂, List.mem_flatMap.2 ⟨l₁, hl₁, List.mem_map.2 ⟨l₂, hl₂, rfl⟩⟩,
      (mem_linearDenote_linSum d l₁ l₂ w).2 ⟨u, hu, v, hv, huv⟩⟩

theorem primrec_baseAdd : Primrec fun q : ℕ × List ℕ × List ℕ => baseAdd q.1 q.2.1 q.2.2 := by
  have hg : Primrec₂ fun (q : ℕ × List ℕ × List ℕ) (i : ℕ) => q.2.1.getD i 0 + q.2.2.getD i 0 :=
    Primrec.nat_add.comp₂
      ((Primrec.list_getD 0).comp₂ ((Primrec.fst.comp Primrec.snd).comp₂ Primrec₂.left)
        Primrec₂.right)
      ((Primrec.list_getD 0).comp₂ ((Primrec.snd.comp Primrec.snd).comp₂ Primrec₂.left)
        Primrec₂.right)
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hg).of_eq fun _ => rfl

theorem primrec_linSum : Primrec fun q : ℕ × LinearCode × LinearCode => linSum q.1 q.2.1 q.2.2 :=
  (Primrec.pair
    (primrec_baseAdd.comp (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
    (Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).of_eq fun _ => rfl

theorem primrec_sumCode : Primrec fun q : ℕ × Code × Code => sumCode q.1 q.2.1 q.2.2 := by
  have hinner : Primrec₂ fun (x : (ℕ × Code × Code) × LinearCode) (l₂ : LinearCode) =>
      linSum x.1.1 x.2 l₂ :=
    (primrec_linSum.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  have hg : Primrec₂ fun (q : ℕ × Code × Code) (l₁ : LinearCode) =>
      q.2.2.map fun l₂ => linSum q.1 l₁ l₂ :=
    (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hinner).to₂
  exact (Primrec.list_flatMap (Primrec.fst.comp Primrec.snd) hg).of_eq fun _ => rfl

theorem computable_sumCode : Computable fun q : ℕ × Code × Code => sumCode q.1 q.2.1 q.2.2 :=
  primrec_sumCode.to_comp

end SemilinearCode

end BvasReach
