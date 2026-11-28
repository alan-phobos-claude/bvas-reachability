import BvasReach.M4.MinkowskiWeyl

namespace BvasReach.M4

open scoped Pointwise

variable {d : ℕ}

/-- Nonempty rational exposed faces, including the whole cone via normal zero. -/
def IsFace (C F : RatCone d) : Prop :=
  ∃ a : ZVec d, (∀ x ∈ C, 0 ≤ dotZQ a x) ∧
    ∀ x, x ∈ F ↔ x ∈ C ∧ dotZQ a x = 0

def facePeriods (Q : AddSubmonoid (ZVec d)) (F : RatCone d) :
    AddSubmonoid (ZVec d) :=
  Q ⊓ F.toAddSubmonoid.comap zToQ

def Extract (Q : AddSubmonoid (ZVec d)) (F : RatCone d)
    (X Y : Set (ZVec d)) : Set (ZVec d) :=
  {s | {s} + (facePeriods Q F : Set (ZVec d)) ⊆ Y \ X}

def MaximalNonemptyExtract (Q : AddSubmonoid (ZVec d))
    (X Y : Set (ZVec d)) (F : RatCone d) : Prop :=
  IsFace (coneOf Q) F ∧ (Extract Q F X Y).Nonempty ∧
    ∀ H, IsFace (coneOf Q) H → F ≤ H → (Extract Q H X Y).Nonempty → H = F

def Diagonal (Q : AddSubmonoid (ZVec d)) (R : ZVec d → ZVec d → Prop) : Prop :=
  ∀ x y, R x y → ∀ q ∈ Q, R (x + q) (y + q)

structure FaceEnumeration (C : RatCone d) where
  length : ℕ
  face : Fin length → RatCone d
  isFace : ∀ i, IsFace C (face i)
  complete : ∀ F, IsFace C F → ∃ i, face i = F
  injective : Function.Injective face
  order : ∀ i j, face j ≤ face i → i ≤ j

private theorem faceStrip_eval_add (a : ZVec d) (x y : QVec d) :
    dotZQ a (x + y) = dotZQ a x + dotZQ a y := by
  simp [dotZQ, dotQ, mul_add, Finset.sum_add_distrib]

private theorem faceStrip_eval_smul (a : ZVec d) (t : ℚ) (x : QVec d) :
    dotZQ a (t • x) = t * dotZQ a x :=
  MinkowskiWeylAux.dotQ_smul_right t (zToQ a) x

private theorem faceStrip_generators_on_face {C F : RatCone d}
    (B : Finset (QVec d)) (hB : coneSpan (B : Set (QVec d)) = C)
    (hF : IsFace C F) :
    ∃ T : Finset (QVec d), T ⊆ B ∧ coneSpan (T : Set (QVec d)) = F := by
  classical
  obtain ⟨a, ha, hface⟩ := hF
  let T := B.filter (fun x => x ∈ F)
  let D := coneSpan (T : Set (QVec d))
  have hBC : (B : Set (QVec d)) ⊆ C := by
    rw [← hB]
    exact subset_coneSpan _
  -- Inside C, addition can have value zero only when both summands do.
  let U : RatCone d :=
    { carrier := {x | x ∈ C ∧ (dotZQ a x = 0 → x ∈ D)}
      zero_mem' := ⟨C.zero_mem, fun _ => D.zero_mem⟩
      add_mem' := by
        rintro x y ⟨hxC, hx⟩ ⟨hyC, hy⟩
        refine ⟨C.add_mem hxC hyC, ?_⟩
        intro hz
        rw [faceStrip_eval_add] at hz
        have nx := ha x hxC
        have ny := ha y hyC
        exact D.add_mem (hx (by linarith)) (hy (by linarith))
      smul_mem := by
        rintro t x ht ⟨hxC, hx⟩
        refine ⟨C.smul_mem ht hxC, ?_⟩
        intro hz
        rw [faceStrip_eval_smul] at hz
        rcases mul_eq_zero.mp hz with ht0 | hx0
        · subst t
          simpa only [zero_smul] using D.zero_mem
        · exact D.smul_mem ht (hx hx0) }
  have hCU : C ≤ U := by
    rw [← hB]
    apply coneSpan_le.mpr
    intro x hx
    refine ⟨hBC hx, ?_⟩
    intro hz
    have hxT : x ∈ T :=
      Finset.mem_filter.mpr ⟨hx, (hface x).2 ⟨hBC hx, hz⟩⟩
    exact subset_coneSpan (T : Set (QVec d)) hxT
  refine ⟨T, Finset.filter_subset _ _, le_antisymm ?_ ?_⟩
  · apply coneSpan_le.mpr
    intro x hx
    change x ∈ B.filter (fun y => y ∈ F) at hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx
    obtain ⟨hxC, hx0⟩ := (hface x).1 hx
    have hxU : x ∈ U := hCU hxC
    exact hxU.2 hx0

/-- Theorem 6.1, M4.10. Faces are determined by subsets of a finite
half-space presentation. -/
theorem faces_finite {C : RatCone d} (hC : C.FG) :
    ({F | IsFace C F} : Set (RatCone d)).Finite := by
  classical
  obtain ⟨B, hB⟩ := hC
  apply (B.powerset.finite_toSet.image
    (fun T : Finset (QVec d) => coneSpan (T : Set (QVec d)))).subset
  intro F hF
  obtain ⟨T, hTB, hT⟩ := faceStrip_generators_on_face B hB hF
  exact ⟨T, Finset.mem_powerset.mpr hTB, hT⟩

/-- Theorem 6.1, M4.10, risk 5.13. Larger faces occur first. -/
theorem exists_faceEnumeration {C : RatCone d} (hC : C.FG) :
    Nonempty (FaceEnumeration C) := by
  classical
  let S : Set (RatCone d) := {F | IsFace C F}
  let T := LinearExtension (OrderDual ↥S)
  letI : Fintype T := by
    change Fintype ↥S
    exact (faces_finite hC).fintype
  let e : Fin (Fintype.card T) ≃o T :=
    Fintype.orderIsoFinOfCardEq T rfl
  let valFace : T → ↥S := fun t => t
  refine ⟨{
    length := Fintype.card T
    face := fun i => (valFace (e i)).val
    isFace := fun i => (valFace (e i)).property
    complete := ?_
    injective := ?_
    order := ?_ }⟩
  · intro F hF
    let x : ↥S := ⟨F, hF⟩
    obtain ⟨i, hi⟩ := e.surjective (show T from x)
    exact ⟨i, congrArg (fun t : T => (valFace t).val) hi⟩
  · intro i j hij
    apply e.injective
    change valFace (e i) = valFace (e j)
    exact Subtype.ext hij
  · intro i j hij
    have hdual :
        (show OrderDual ↥S from e i) ≤ (show OrderDual ↥S from e j) := hij
    apply e.le_iff_le.mp
    exact (toLinearExtension (α := OrderDual ↥S)).monotone hdual

/-- Theorem 6.1, M4.10. Every enumerated face can itself be used as a
finitely generated directed-run cone. -/
theorem face_fg {C F : RatCone d} (hC : C.FG) (hF : IsFace C F) : F.FG := by
  obtain ⟨B, hB⟩ := hC
  obtain ⟨T, _, hT⟩ := faceStrip_generators_on_face B hB hF
  exact ⟨T, hT⟩

/-- Theorem 6.1 and §7 rank decrease, M4.10, risk 5.14. -/
theorem proper_face_dim_lt {C F : RatCone d} (hF : IsFace C F) (hne : F ≠ C) :
    F.dim < C.dim := by
  obtain ⟨a, _, hface⟩ := hF
  let N : Submodule ℚ (QVec d) :=
    { carrier := {x | dotZQ a x = 0}
      zero_mem' := MinkowskiWeylAux.dotQ_zero_right (zToQ a)
      add_mem' := by
        intro x y hx hy
        change dotZQ a x = 0 at hx
        change dotZQ a y = 0 at hy
        change dotZQ a (x + y) = 0
        rw [faceStrip_eval_add, hx, hy, add_zero]
      smul_mem' := by
        intro t x hx
        change dotZQ a x = 0 at hx
        change dotZQ a (t • x) = 0
        rw [faceStrip_eval_smul, hx, mul_zero] }
  have hFC : (F : Set (QVec d)) ⊆ (C : Set (QVec d)) :=
    fun x hx => ((hface x).1 hx).1
  have hFN : F.span ≤ N := by
    apply Submodule.span_le.mpr
    intro x hx
    exact ((hface x).1 hx).2
  change Module.finrank ℚ F.span < Module.finrank ℚ C.span
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono hFC) ?_
  intro hCF
  apply hne
  apply RatCone.ext
  intro x
  refine ⟨fun hx => hFC hx, ?_⟩
  intro hx
  have hxspan : x ∈ C.span := Submodule.subset_span hx
  exact (hface x).2 ⟨hx, hFN (hCF hxspan)⟩

variable {Q : AddSubmonoid (ZVec d)} {X Y : Set (ZVec d)} {F : RatCone d}

/-- Lemma 6.5, M4.10. One integral period detects all normals active
on the entire face. -/
theorem face_active_period (E : Finset (ZVec d))
    (hE : ∀ x, x ∈ coneOf Q ↔ ∀ a ∈ E, 0 ≤ dotZQ a x)
    (hF : IsFace (coneOf Q) F) :
    ∃ q ∈ facePeriods Q F, ∀ a ∈ E,
      dot a q = 0 ↔ ∀ x ∈ F, dotZQ a x = 0 := by
  classical
  obtain ⟨u, _, hu⟩ := hF
  have single (a : ZVec d) :
      ∃ p ∈ facePeriods Q F,
        dot a p = 0 → ∀ x ∈ F, dotZQ a x = 0 := by
    by_cases hall : ∀ x ∈ F, dotZQ a x = 0
    · exact ⟨0, (facePeriods Q F).zero_mem, fun _ => hall⟩
    push_neg at hall
    obtain ⟨x, hx, hax⟩ := hall
    have hxC := ((hu x).1 hx).1
    obtain ⟨n, hn, p, hp, hnp⟩ := (mem_coneOf_iff Q x).1 hxC
    have hpF : zToQ p ∈ F := by
      rw [← hnp]
      exact F.smul_mem (by positivity : 0 ≤ (n : ℚ)) hx
    refine ⟨p, ⟨hp, hpF⟩, ?_⟩
    intro hp0
    exfalso
    have hn' : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    apply mul_ne_zero (ne_of_gt hn') hax
    calc
      (n : ℚ) * dotZQ a x = dotZQ a ((n : ℚ) • x) :=
        (faceStrip_eval_smul a n x).symm
      _ = dotZQ a (zToQ p) := congrArg (dotZQ a) hnp
      _ = 0 := by simp [MinkowskiWeylAux.dotZQ_zToQ, hp0]
  choose p hp hdetect using single
  let q : ZVec d := E.sum p
  have hq : q ∈ facePeriods Q F :=
    (facePeriods Q F).sum_mem (fun b _ => hp b)
  refine ⟨q, hq, ?_⟩
  intro a ha
  have nonneg (b : ZVec d) : 0 ≤ dot a (p b) := by
    have hbQ : p b ∈ Q := (hp b).1
    have hn := (hE _).1 (zToQ_mem_coneOf hbQ) a ha
    rw [MinkowskiWeylAux.dotZQ_zToQ] at hn
    exact_mod_cast hn
  constructor
  · intro hzero
    have heval : dot a q = E.sum (fun b => dot a (p b)) :=
      map_sum (dotHom a) p E
    have hle : dot a (p a) ≤ E.sum (fun b => dot a (p b)) :=
      Finset.single_le_sum (fun b _ => nonneg b) ha
    apply hdetect a
    linarith only [nonneg a, hle, heval, hzero]
  · intro hall
    have h := hall (zToQ q) (show zToQ q ∈ F from hq.2)
    rw [MinkowskiWeylAux.dotZQ_zToQ] at h
    exact_mod_cast h

/-- Corollary 6.7, M4.10, risk 5.11. The slice includes `s ∈ Q`,
which retains the lattice restriction in the inhomogeneous system. -/
theorem face_level_finitary (hQ : Q.FG) (hfull : Full Q)
    (E K : Finset (ZVec d)) (hK : K ⊆ E)
    (hE : ∀ x, x ∈ coneOf Q ↔ ∀ a ∈ E, 0 ≤ dotZQ a x)
    (hF : ∀ x, x ∈ F ↔ x ∈ coneOf Q ∧ ∀ a ∈ K, dotZQ a x = 0)
    (c : ZVec d → ℚ) :
    FinitaryCylindric (facePeriods Q F)
      {s | s ∈ Q ∧ (∀ a ∈ E, c a ≤ (dot a s : ℚ)) ∧
        ∀ a ∈ K, (dot a s : ℚ) = c a} := by
  classical
  let S : Set (ZVec d) :=
    {s | s ∈ Q ∧ (∀ a ∈ E, c a ≤ (dot a s : ℚ)) ∧
      ∀ a ∈ K, (dot a s : ℚ) = c a}
  change FinitaryCylindric (facePeriods Q F) S
  have hSQ : S ⊆ (Q : Set (ZVec d)) := fun _ hx => hx.1
  obtain ⟨B, hB, hcover⟩ :=
    wqoOn_finite_basis (periodic_wqo_of_fg Q hQ) hSQ
  refine ⟨B, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨b, hb, p, hp, hxp⟩ := hcover x hx
    have hbS : b ∈ S := hB hb
    have hpF : zToQ p ∈ F := by
      refine (hF _).2 ⟨zToQ_mem_coneOf hp, ?_⟩
      intro a ha
      have hxrow := hx.2.2 a ha
      have hbrow := hbS.2.2 a ha
      rw [hxp, dot_add, Int.cast_add] at hxrow
      rw [MinkowskiWeylAux.dotZQ_zToQ]
      linarith only [hxrow, hbrow]
    exact ⟨b, hb, p, ⟨hp, hpF⟩, hxp.symm⟩
  · rintro x ⟨b, hb, p, hp, rfl⟩
    have hbS : b ∈ S := hB hb
    have hpQ : p ∈ Q := hp.1
    have hpF : zToQ p ∈ F := hp.2
    refine ⟨Q.add_mem hbS.1 hpQ, ?_, ?_⟩
    · intro a ha
      have hn := (hE _).1 (zToQ_mem_coneOf hpQ) a ha
      rw [MinkowskiWeylAux.dotZQ_zToQ] at hn
      rw [dot_add, Int.cast_add]
      exact le_trans (hbS.2.1 a ha) (le_add_of_nonneg_right hn)
    · intro a ha
      have hz := ((hF _).1 hpF).2 a ha
      rw [MinkowskiWeylAux.dotZQ_zToQ] at hz
      rw [dot_add, Int.cast_add, hz, add_zero]
      exact hbS.2.2 a ha

/-- Theorem 6.1, M4.10. Face periods of a finitely generated monoid
are generated by the generators on the face. -/
theorem facePeriods_fg (hQ : Q.FG) (hF : IsFace (coneOf Q) F) :
    (facePeriods Q F).FG := by
  classical
  obtain ⟨B, hB⟩ := hQ
  obtain ⟨a, ha, hface⟩ := hF
  let T := B.filter (fun z => dot a z = 0)
  let P := AddSubmonoid.closure (T : Set (ZVec d))
  have hBQ : AddSubmonoid.closure (B : Set (ZVec d)) ≤ Q := le_of_eq hB
  have nonneg (z : ZVec d) (hz : z ∈ Q) : 0 ≤ dot a z := by
    have h := ha (zToQ z) (zToQ_mem_coneOf hz)
    rw [MinkowskiWeylAux.dotZQ_zToQ] at h
    exact_mod_cast h
  have onFace (z : ZVec d) (hz : z ∈ Q) :
      zToQ z ∈ F ↔ dot a z = 0 := by
    simpa [zToQ_mem_coneOf hz, MinkowskiWeylAux.dotZQ_zToQ] using
      hface (zToQ z)
  refine ⟨T, le_antisymm ?_ ?_⟩
  · apply AddSubmonoid.closure_le.mpr
    intro z hz
    change z ∈ B.filter (fun w => dot a w = 0) at hz
    obtain ⟨hzB, hz0⟩ := Finset.mem_filter.mp hz
    have hzQ : z ∈ Q :=
      hBQ (AddSubmonoid.subset_closure (show z ∈ (B : Set (ZVec d)) from hzB))
    exact ⟨hzQ, (onFace z hzQ).2 hz0⟩
  · intro x hx
    have hxQ : x ∈ Q := hx.1
    have hxB : x ∈ AddSubmonoid.closure (B : Set (ZVec d)) := by
      rw [hB]
      exact hxQ
    have step : dot a x = 0 → x ∈ P := by
      refine AddSubmonoid.closure_induction
        (motive := fun z _ => dot a z = 0 → z ∈ P) ?_ ?_ ?_ hxB
      · intro z hz hz0
        have hzT : z ∈ T := Finset.mem_filter.mpr ⟨hz, hz0⟩
        exact AddSubmonoid.subset_closure (show z ∈ (T : Set (ZVec d)) from hzT)
      · exact fun _ => P.zero_mem
      · intro u v hu hv ihu ihv huv
        rw [dot_add] at huv
        have nu := nonneg u (hBQ hu)
        have nv := nonneg v (hBQ hv)
        exact P.add_mem (ihu (by omega)) (ihv (by omega))
    exact step ((onFace x hxQ).1 hx.2)

private theorem extract_mem_iff_shifts {s : ZVec d} :
    s ∈ Extract Q F X Y ↔
      ∀ p ∈ facePeriods Q F, s + p ∈ Y \ X := by
  constructor
  · intro hs p hp
    exact hs ⟨s, rfl, p, hp, rfl⟩
  · intro hs z hz
    rcases hz with ⟨v, hv, p, hp, rfl⟩
    have hvs : v = s := hv
    subst v
    exact hs p hp

/-- Lemma 6.8, M4.10. Removing an extraction preserves all `Q` periods. -/
theorem extract_residual_cylindric (hX : Cylindric Q X) (hY : Cylindric Q Y)
    (hXY : X ⊆ Y) (hF : IsFace (coneOf Q) F) :
    Cylindric Q (Y \ Extract Q F X Y) := by
  rintro z ⟨s, hs, q, hq, rfl⟩
  refine ⟨hY ⟨s, hs.1, q, hq, rfl⟩, ?_⟩
  intro he
  apply hs.2
  apply extract_mem_iff_shifts.mpr
  intro p hp
  have hpQ : p ∈ Q := hp.1
  refine ⟨hY ⟨s, hs.1, p, hpQ, rfl⟩, ?_⟩
  intro hx
  apply (extract_mem_iff_shifts.mp he p hp).2
  rw [add_right_comm s q p]
  exact hX ⟨s + p, hx, q, hq, rfl⟩

private theorem extract_mem_diff {s : ZVec d} (hs : s ∈ Extract Q F X Y) :
    s ∈ Y \ X := by
  simpa only [add_zero] using
    (extract_mem_iff_shifts.mp hs 0 (facePeriods Q F).zero_mem)

private theorem extract_face_of_zero_rows (C : RatCone d) (K : Finset (ZVec d))
    (hn : ∀ x ∈ C, ∀ a ∈ K, 0 ≤ dotZQ a x) :
    ∃ H : RatCone d, IsFace C H ∧
      ∀ x, x ∈ H ↔ x ∈ C ∧ ∀ a ∈ K, dotZQ a x = 0 := by
  classical
  let H : RatCone d :=
    { carrier := {x | x ∈ C ∧ ∀ a ∈ K, dotZQ a x = 0}
      zero_mem' := ⟨C.zero_mem, fun a _ =>
        MinkowskiWeylAux.dotQ_zero_right (zToQ a)⟩
      add_mem' := by
        intro x y hx hy
        refine ⟨C.add_mem hx.1 hy.1, ?_⟩
        intro a ha
        have hadd : dotZQ a (x + y) = dotZQ a x + dotZQ a y := by
          simp only [dotZQ, dotQ, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hadd, hx.2 a ha, hy.2 a ha, add_zero]
      smul_mem := by
        intro c x hc hx
        refine ⟨C.smul_mem hc hx.1, ?_⟩
        intro a ha
        calc
          dotZQ a (c • x) = c * dotZQ a x :=
            MinkowskiWeylAux.dotQ_smul_right c (zToQ a) x
          _ = 0 := by rw [hx.2 a ha, mul_zero] }
  refine ⟨H, ?_, fun _ => Iff.rfl⟩
  let b : ZVec d := K.sum (fun a => a)
  have heval (x : QVec d) :
      dotZQ b x = K.sum (fun a => dotZQ a x) := by
    let ev : ZVec d →+ ℚ :=
      { toFun := fun a => dotZQ a x
        map_zero' := by
          change dotQ (zToQ 0) x = 0
          rw [map_zero, MinkowskiWeylAux.dotQ_zero_left]
        map_add' := by
          intro a v
          change dotQ (zToQ (a + v)) x = dotQ (zToQ a) x + dotQ (zToQ v) x
          rw [map_add, MinkowskiWeylAux.dotQ_add_left] }
    exact map_sum ev (fun a => a) K
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    rw [heval]
    exact Finset.sum_nonneg (hn x hx)
  · intro x
    change (x ∈ C ∧ ∀ a ∈ K, dotZQ a x = 0) ↔ x ∈ C ∧ dotZQ b x = 0
    rw [heval]
    -- CHECK: Finset.sum_eq_zero_iff_of_nonneg
    exact and_congr_right fun hx =>
      (Finset.sum_eq_zero_iff_of_nonneg (hn x hx)).symm

/-- Lemma 6.9, M4.10. On the lineality face all allowed shifts are
invertible in the full period monoid. -/
theorem minimal_face_extract (hQ : Q.FG) (hfull : Full Q)
    (hX : Cylindric Q X) (hY : Cylindric Q Y) (hXY : X ⊆ Y)
    (hF : IsFace (coneOf Q) F) (hm : ∀ H, IsFace (coneOf Q) H → F ≤ H) :
    Extract Q F X Y = Y \ X := by
  obtain ⟨E, hE⟩ :=
    (fgCone_iff_finite_halfspaces (coneOf Q)).mp (coneOf_fg hQ)
  obtain ⟨H, hface, hH⟩ :=
    extract_face_of_zero_rows (coneOf Q) E (fun x hx => (hE x).mp hx)
  apply Set.Subset.antisymm
  · intro s hs
    exact extract_mem_diff hs
  · intro s hs
    apply extract_mem_iff_shifts.mpr
    intro p hp
    have hpQ : p ∈ Q := hp.1
    have hpH : zToQ p ∈ H := hm H hface (show zToQ p ∈ F from hp.2)
    have hnegQ : -p ∈ Q := by
      apply (full_iff_lin_le Q).mp hfull
      apply (mem_lin Q (-p)).mpr
      refine ⟨(groupHull Q).neg_mem (mem_groupHull_of_mem hpQ), (hE _).mpr ?_⟩
      intro a ha
      have hz := ((hH _).mp hpH).2 a ha
      rw [MinkowskiWeylAux.dotZQ_zToQ] at hz
      have hz' : dot a p = 0 := by exact_mod_cast hz
      have hneg : dot a (-p) = -dot a p := map_neg (dotHom a) p
      simp only [MinkowskiWeylAux.dotZQ_zToQ, hneg, hz', neg_zero,
        Int.cast_zero, le_refl]
    refine ⟨hY ⟨s, hs.1, p, hpQ, rfl⟩, ?_⟩
    intro hx
    apply hs.2
    have hback : (s + p) + (-p) ∈ X := hX ⟨s + p, hx, -p, hnegQ, rfl⟩
    simpa only [add_assoc, add_neg_cancel, add_zero] using hback

/-- Lemma 6.10, M4.10, risk 5.12. Constant rows constrain differences
of the sequence. Its individual points may be outside the lattice. -/
theorem face_difference_of_constant_rows (K : Finset (ZVec d))
    (hF : ∀ x, x ∈ F ↔ x ∈ coneOf Q ∧ ∀ a ∈ K, dotZQ a x = 0)
    (s : ℕ → ZVec d) (hs : ∀ m n, m ≤ n → PLe Q (s m) (s n))
    (hk : ∀ a ∈ K, ∀ n, dot a (s n) = dot a (s 0)) :
    ∀ m n, m ≤ n → s n - s m ∈ facePeriods Q F := by
  intro m n hmn
  obtain ⟨p, hp, heq⟩ := hs m n hmn
  have hdiff : s n - s m = p := by
    rw [heq]
    abel
  have hQdiff : s n - s m ∈ Q := by rwa [hdiff]
  refine ⟨hQdiff, (hF _).mpr ⟨zToQ_mem_coneOf hQdiff, ?_⟩⟩
  intro a ha
  simp only [MinkowskiWeylAux.dotZQ_zToQ, dot_sub, hk a ha n, hk a ha m,
    sub_self, Int.cast_zero]

private theorem extract_period_row_nonneg {E : Finset (ZVec d)}
    (hE : ∀ x, x ∈ coneOf Q ↔ ∀ a ∈ E, 0 ≤ dotZQ a x)
    {a p : ZVec d} (ha : a ∈ E) (hp : p ∈ Q) : 0 ≤ dot a p := by
  have h := (hE _).mp (zToQ_mem_coneOf hp) a ha
  rw [MinkowskiWeylAux.dotZQ_zToQ] at h
  exact_mod_cast h

private theorem extract_of_gap_comparison
    (hfull : Full Q) (hY : Cylindric Q Y)
    (E B : Finset (ZVec d))
    (hE : ∀ x, x ∈ coneOf Q ↔ ∀ a ∈ E, 0 ≤ dotZQ a x)
    (hB : X = (B : Set (ZVec d)) + (Q : Set (ZVec d)))
    {H : RatCone d} {s t u : ZVec d}
    (hs : s ∈ Y) (ht : t ∉ X) (hu : u ∈ Q) (htu : t = s + u)
    (hgaps : ∀ a ∈ E, ∀ b ∈ B,
      (dot a b - dot a s).toNat ≤ (dot a b - dot a t).toNat)
    (hzero : ∀ p ∈ facePeriods Q H, ∀ a ∈ E, dot a u = 0 → dot a p = 0) :
    s ∈ Extract Q H X Y := by
  apply extract_mem_iff_shifts.mpr
  intro p hp
  have hpQ : p ∈ Q := hp.1
  refine ⟨hY ⟨s, hs, p, hpQ, rfl⟩, ?_⟩
  intro hxp
  rw [hB] at hxp
  obtain ⟨b, hb, w, hw, hbw⟩ := hxp
  have hdom (a : ZVec d) (ha : a ∈ E) : dot a b ≤ dot a t := by
    by_contra! hlt
    have hgap := hgaps a ha b hb
    have hnon := extract_period_row_nonneg hE ha hu
    have hrow : dot a t = dot a s + dot a u := by rw [htu, dot_add]
    have hzu : dot a u = 0 := by omega
    have hzp := hzero p hp a ha hzu
    have hwrow := extract_period_row_nonneg hE ha hw
    have he := congrArg (dot a) hbw
    simp only [dot_add] at he
    omega
  have htb : t - b ∈ Q := by
    apply (full_iff_lin_le Q).mp hfull
    apply (mem_lin Q _).mpr
    constructor
    · have hid : t - b = u + w - p := by
        calc
          t - b = u + ((s + p) - b) - p := by rw [htu]; abel
          _ = u + w - p := by
            have hbw' : b + w = s + p := hbw
            rw [← hbw']; abel
      rw [hid]
      exact (groupHull Q).sub_mem
        ((groupHull Q).add_mem (mem_groupHull_of_mem hu) (mem_groupHull_of_mem hw))
        (mem_groupHull_of_mem hpQ)
    · apply (hE _).mpr
      intro a ha
      rw [MinkowskiWeylAux.dotZQ_zToQ, dot_sub]
      exact_mod_cast (sub_nonneg.mpr (hdom a ha))
  apply ht
  rw [hB]
  exact ⟨b, hb, t - b, htb, by abel⟩

/-- Lemma 6.10, M4.10, risk 5.12. Maximality identifies the face
obtained from constant active rows on an increasing subsequence. -/
theorem maximal_extract_finitary (hQ : Q.FG) (hfull : Full Q)
    (hX : FinitaryCylindric Q X) (hY : FinitaryCylindric Q Y)
    (hXY : X ⊆ Y) (hm : MaximalNonemptyExtract Q X Y F) :
    FinitaryCylindric (facePeriods Q F) (Extract Q F X Y) := by
  classical
  obtain ⟨hF, _, hmax⟩ := hm
  obtain ⟨B, hB⟩ := hX
  obtain ⟨E, hE⟩ :=
    (fgCone_iff_finite_halfspaces (coneOf Q)).mp (coneOf_fg hQ)
  obtain ⟨q, hq, hactive⟩ := face_active_period E hE hF
  have hqQ : q ∈ Q := hq.1
  have hcyl : Cylindric (facePeriods Q F) (Extract Q F X Y) := by
    rintro z ⟨v, hv, p, hp, rfl⟩
    apply extract_mem_iff_shifts.mpr
    intro w hw
    simpa only [add_assoc] using
      (extract_mem_iff_shifts.mp hv (p + w) ((facePeriods Q F).add_mem hp hw))
  apply (finitaryCylindric_iff_wqo _ (facePeriods_fg hQ hF) _ hcyl).mpr
  intro s
  let t (n : ℕ) : ZVec d := (s n).1 + n • q
  have ht (n : ℕ) : t n ∈ Y \ X :=
    extract_mem_iff_shifts.mp (s n).2 (n • q) ((facePeriods Q F).nsmul_mem hq n)
  let gaps (n : ℕ) (ab : ↥E × ↥B) : ℕ :=
    (dot ab.1.1 ab.2.1 - dot ab.1.1 (t n)).toNat
  -- CHECK: WellQuasiOrdered.exists_monotone_subseq
  obtain ⟨g, hg⟩ :=
    (PolyhedronAux.nat_family_wqo (↥E × ↥B)).exists_monotone_subseq gaps
  let y (n : ℕ) : Y := ⟨(s (g n)).1, (extract_mem_diff (s (g n)).2).1⟩
  obtain ⟨m, n, hmn, r, hr, hrEq⟩ := (hY.wqo hQ) y
  let i : ℕ := g m
  let j : ℕ := g n
  have hij : i < j := g.strictMono hmn
  change (s j).1 = (s i).1 + r at hrEq
  have hgap : gaps i ≤ gaps j := hg m n hmn.le

  -- The increment of t contains both r and at least one copy of q.
  let e : ZVec d := (j - (i + 1)) • q
  let u : ZVec d := r + e + q
  have heQ : e ∈ Q := Q.nsmul_mem hqQ _
  have huQ : u ∈ Q := Q.add_mem (Q.add_mem hr heQ) hqQ
  have hsplit : j • q = (i • q + e) + q := by
    calc
      j • q = ((i + (j - (i + 1))) + 1) • q :=
        congrArg (fun k : ℕ => k • q) (by omega)
      _ = (i • q + e) + q := by simp only [e, add_nsmul, one_nsmul]
  have htu : t j = t i + u := by
    change (s j).1 + j • q = ((s i).1 + i • q) + (r + e + q)
    rw [hrEq, hsplit]
    abel
  have hparts (a : ZVec d) (ha : a ∈ E) (hz : dot a u = 0) :
      dot a r = 0 ∧ dot a q = 0 := by
    have hrn := extract_period_row_nonneg hE ha hr
    have hen := extract_period_row_nonneg hE ha heQ
    have hqn := extract_period_row_nonneg hE ha hqQ
    simp only [u, dot_add] at hz
    omega

  let K := E.filter (fun a => dot a u = 0)
  have hK (a : ZVec d) : a ∈ K ↔ a ∈ E ∧ dot a u = 0 :=
    Finset.mem_filter
  obtain ⟨H, hface, hH⟩ := extract_face_of_zero_rows (coneOf Q) K
    (fun x hx a ha => (hE x).mp hx a ((hK a).mp ha).1)
  have hFH : F ≤ H := by
    obtain ⟨v, _, hv⟩ := hF
    intro x hx
    refine (hH x).mpr ⟨((hv x).mp hx).1, ?_⟩
    intro a ha
    obtain ⟨haE, hz⟩ := (hK a).mp ha
    exact (hactive a haE).mp (hparts a haE hz).2 x hx
  have hrH : zToQ r ∈ H := by
    refine (hH _).mpr ⟨zToQ_mem_coneOf hr, ?_⟩
    intro a ha
    obtain ⟨haE, hz⟩ := (hK a).mp ha
    simp only [MinkowskiWeylAux.dotZQ_zToQ, (hparts a haE hz).1, Int.cast_zero]
  have hex : t i ∈ Extract Q H X Y := by
    apply extract_of_gap_comparison hfull hY.cylindric E B hE hB
      (ht i).1 (ht j).2 huQ htu
    · intro a ha b hb
      exact hgap (⟨a, ha⟩, ⟨b, hb⟩)
    · intro p hp a ha hz
      have hpH : zToQ p ∈ H := hp.2
      have hpz := ((hH _).mp hpH).2 a ((hK a).mpr ⟨ha, hz⟩)
      rw [MinkowskiWeylAux.dotZQ_zToQ] at hpz
      exact_mod_cast hpz
  have hHF : H = F := hmax H hface hFH ⟨t i, hex⟩
  refine ⟨i, j, hij, r, ?_, hrEq⟩
  exact ⟨hr, hHF ▸ hrH⟩

def stripResidual (Q : AddSubmonoid (ZVec d)) (fs : FaceEnumeration (coneOf Q))
    (X Y : Set (ZVec d)) : ℕ → Set (ZVec d)
  | 0 => Y
  | n + 1 =>
      let U := stripResidual Q fs X Y n
      if h : n < fs.length then U \ Extract Q (fs.face ⟨n, h⟩) X U else U

def strips (Q : AddSubmonoid (ZVec d)) (fs : FaceEnumeration (coneOf Q))
    (X Y : Set (ZVec d)) (i : Fin fs.length) : Set (ZVec d) :=
  Extract Q (fs.face i) X (stripResidual Q fs X Y i.val)

structure FaceStrippingSpec (Q : AddSubmonoid (ZVec d)) (X Y : Set (ZVec d))
    (fs : FaceEnumeration (coneOf Q)) (S : Fin fs.length → Set (ZVec d)) : Prop where
  recursive_eq : S = strips Q fs X Y
  covers : (⋃ i, S i) = Y \ X
  disjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  finitary : ∀ i, FinitaryCylindric (facePeriods Q (fs.face i)) (S i)
  residual : ∀ n, n ≤ fs.length →
    FinitaryCylindric Q (stripResidual Q fs X Y n) ∧ X ⊆ stripResidual Q fs X Y n
  full_empty : Y ⊆ X - (Q : Set (ZVec d)) →
    ∀ i, fs.face i = coneOf Q → S i = ∅

private theorem stripRec_mem_extract {x : ZVec d} :
    x ∈ Extract Q F X Y ↔
      ∀ q ∈ facePeriods Q F, x + q ∈ Y \ X := by
  constructor
  · intro hx q hq
    exact hx ⟨x, rfl, q, hq, rfl⟩
  · intro h z hz
    rcases hz with ⟨t, ht, q, hq, rfl⟩
    have htx : t = x := ht
    subst t
    exact h q hq

private theorem stripRec_extract_subset :
    Extract Q F X Y ⊆ Y \ X := by
  intro x hx
  simpa only [add_zero] using
    (stripRec_mem_extract.mp hx 0 (facePeriods Q F).zero_mem)

private theorem stripRec_step (fs : FaceEnumeration (coneOf Q))
    (X Y : Set (ZVec d)) (i : Fin fs.length) :
    stripResidual Q fs X Y (i.val + 1) =
      stripResidual Q fs X Y i.val \ strips Q fs X Y i := by
  simp only [stripResidual, dif_pos i.isLt, strips]

private theorem stripRec_residual_subset (fs : FaceEnumeration (coneOf Q))
    (X Y : Set (ZVec d)) {m n : ℕ} (hmn : m ≤ n) :
    stripResidual Q fs X Y n ⊆ stripResidual Q fs X Y m := by
  induction hmn with
  | refl => exact fun _ hx => hx
  | @step n _ ih =>
    intro x hx
    by_cases hn : n < fs.length
    · rw [stripRec_step fs X Y ⟨n, hn⟩] at hx
      exact ih hx.1
    · apply ih
      simpa only [stripResidual, dif_neg hn] using hx

/-- Lemma 6.11, M4.10, risk 5.13. A processed face has empty
extraction later, including at the terminal residual. -/
theorem strip_processed_empty (fs : FaceEnumeration (coneOf Q))
    (i : Fin fs.length) (n : ℕ) (hi : i.val < n) :
    Extract Q (fs.face i) X (stripResidual Q fs X Y n) = ∅ := by
  refine le_antisymm ?_ (Set.empty_subset _)
  intro x hx
  have hnext := stripRec_residual_subset fs X Y
    (m := i.val + 1) (n := n) (by omega) (stripRec_extract_subset hx).1
  rw [stripRec_step fs X Y i] at hnext
  exfalso
  apply hnext.2
  change x ∈ Extract Q (fs.face i) X (stripResidual Q fs X Y i.val)
  apply stripRec_mem_extract.mpr
  intro q hq
  have ht := stripRec_mem_extract.mp hx q hq
  exact ⟨stripRec_residual_subset fs X Y (Nat.le_of_lt hi) ht.1, ht.2⟩

private theorem stripRec_later_mem_diff (fs : FaceEnumeration (coneOf Q))
    (X Y : Set (ZVec d)) {i j : Fin fs.length} (hij : i < j)
    {x : ZVec d} (hx : x ∈ strips Q fs X Y j) :
    x ∈ stripResidual Q fs X Y i.val \ strips Q fs X Y i := by
  change x ∈ Extract Q (fs.face j) X (stripResidual Q fs X Y j.val) at hx
  have hle : i.val + 1 ≤ j.val := hij
  have ht := stripRec_residual_subset fs X Y hle (stripRec_extract_subset hx).1
  rw [stripRec_step fs X Y i] at ht
  exact ht

private theorem stripRec_face_inf {C A B : RatCone d}
    (hA : IsFace C A) (hB : IsFace C B) : IsFace C (A ⊓ B) := by
  obtain ⟨a, ha, hA'⟩ := hA
  obtain ⟨b, hb, hB'⟩ := hB
  have hadd (x : QVec d) :
      dotZQ (a + b) x = dotZQ a x + dotZQ b x := by
    simp only [dotZQ, dotQ, zToQ_apply, Pi.add_apply, Int.cast_add,
      add_mul, Finset.sum_add_distrib]
  refine ⟨a + b, ?_, ?_⟩
  · intro x hx
    rw [hadd]
    exact add_nonneg (ha x hx) (hb x hx)
  · intro x
    rw [RatCone.mem_inf, hA' x, hB' x, hadd]
    constructor
    · rintro ⟨⟨hx, hax⟩, ⟨_, hbx⟩⟩
      exact ⟨hx, by simp only [hax, hbx, add_zero]⟩
    · rintro ⟨hx, he⟩
      have hax := ha x hx
      have hbx := hb x hx
      exact ⟨⟨hx, by linarith⟩, ⟨hx, by linarith⟩⟩

private theorem stripRec_least_face {C : RatCone d} (fs : FaceEnumeration C) :
    ∃ i : Fin fs.length, ∀ H, IsFace C H → fs.face i ≤ H := by
  have hself : IsFace C C := by
    have hz (x : QVec d) : dotZQ (0 : ZVec d) x = 0 := by
      simp [dotZQ, dotQ, zToQ_apply]
    exact ⟨0, fun x _ => le_of_eq (hz x).symm,
      fun x => ⟨fun hx => ⟨hx, hz x⟩, fun hx => hx.1⟩⟩
  obtain ⟨j, _⟩ := fs.complete C hself
  have hj := j.isLt
  let i : Fin fs.length := ⟨fs.length - 1, by omega⟩
  refine ⟨i, ?_⟩
  intro H hH
  obtain ⟨k, hk⟩ := fs.complete _ (stripRec_face_inf (fs.isFace i) hH)
  have hki : fs.face k ≤ fs.face i := by
    rw [hk]
    exact inf_le_left
  have hik := fs.order i k hki
  have he : i = k := by
    apply Fin.ext
    change fs.length - 1 ≤ k.val at hik
    change fs.length - 1 = k.val
    have hklt := k.isLt
    omega
  calc
    fs.face i = fs.face k := congrArg fs.face he
    _ = fs.face i ⊓ H := hk
    _ ≤ H := inf_le_right

/-- Theorem 6.1, M4.10, risk 5.13. The terminal residual is exhausted
by the minimal face, including when the cone is a vector space. -/
theorem face_stripping (hQ : Q.FG) (hfull : Full Q)
    (hX : FinitaryCylindric Q X) (hY : FinitaryCylindric Q Y)
    (hXY : X ⊆ Y) (fs : FaceEnumeration (coneOf Q)) :
    FaceStrippingSpec Q X Y fs (strips Q fs X Y) := by
  classical
  have hres : ∀ n, n ≤ fs.length →
      FinitaryCylindric Q (stripResidual Q fs X Y n) ∧
        X ⊆ stripResidual Q fs X Y n := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨hY, hXY⟩
    | succ n ih =>
      intro hlen
      have hn : n < fs.length := by omega
      obtain ⟨hU, hXU⟩ := ih (Nat.le_of_lt hn)
      simp only [stripResidual, dif_pos hn]
      constructor
      · exact finitaryCylindric_of_subset hQ
          (extract_residual_cylindric hX.cylindric hU.cylindric hXU
            (fs.isFace ⟨n, hn⟩))
          hU (fun _ hz => hz.1)
      · intro x hx
        exact ⟨hXU hx, fun hs => (stripRec_extract_subset hs).2 hx⟩
  have hpart (i : Fin fs.length) : strips Q fs X Y i ⊆ Y \ X := by
    intro x hx
    change x ∈ Extract Q (fs.face i) X (stripResidual Q fs X Y i.val) at hx
    have ht := stripRec_extract_subset hx
    exact ⟨stripRec_residual_subset fs X Y (Nat.zero_le i.val) ht.1, ht.2⟩
  refine ⟨rfl, ?_, ?_, ?_, hres, ?_⟩
  · apply le_antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hpart i hi
    · intro x hx
      by_contra hout
      have hkeep : ∀ n, n ≤ fs.length → x ∈ stripResidual Q fs X Y n := by
        intro n
        induction n with
        | zero =>
          intro _
          exact hx.1
        | succ n ih =>
          intro hlen
          have hn : n < fs.length := by omega
          rw [stripRec_step fs X Y ⟨n, hn⟩]
          exact ⟨ih (Nat.le_of_lt hn),
            fun hs => hout (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hs⟩)⟩
      obtain ⟨i, hi⟩ := stripRec_least_face fs
      obtain ⟨hT, hXT⟩ := hres fs.length le_rfl
      have he := minimal_face_extract hQ hfull hX.cylindric hT.cylindric
        hXT (fs.isFace i) hi
      have hex : x ∈ Extract Q (fs.face i) X
          (stripResidual Q fs X Y fs.length) := by
        rw [he]
        exact ⟨hkeep fs.length le_rfl, hx.2⟩
      rw [strip_processed_empty (X := X) (Y := Y) fs i fs.length i.isLt] at hex
      exact hex
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (stripRec_later_mem_diff fs X Y hlt hj).2 hi
    · exact (stripRec_later_mem_diff fs X Y hgt hi).2 hj
  · intro i
    by_cases hne : (strips Q fs X Y i).Nonempty
    · obtain ⟨hU, hXU⟩ := hres i.val (Nat.le_of_lt i.isLt)
      refine maximal_extract_finitary (F := fs.face i) hQ hfull hX hU hXU
        ⟨fs.isFace i, hne, ?_⟩
      intro H hH hle hnon
      obtain ⟨j, hj⟩ := fs.complete H hH
      subst H
      have hji := fs.order j i hle
      by_cases he : j = i
      · exact congrArg fs.face he
      · have hlt : j < i := lt_of_le_of_ne hji he
        obtain ⟨x, hx⟩ := hnon
        rw [strip_processed_empty (X := X) (Y := Y) fs j i.val hlt] at hx
        exact False.elim hx
    · have he : strips Q fs X Y i = ∅ := by
        refine le_antisymm ?_ (Set.empty_subset _)
        exact fun x hx => False.elim (hne ⟨x, hx⟩)
      refine ⟨(∅ : Finset (ZVec d)), ?_⟩
      simp [he]
  · intro hbound i hi
    refine le_antisymm ?_ (Set.empty_subset _)
    intro x hx
    obtain ⟨t, ht, q, hq, rfl⟩ := hbound (hpart i hx).1
    have hqF : q ∈ facePeriods Q (fs.face i) := by
      rw [hi]
      exact ⟨hq, zToQ_mem_coneOf hq⟩
    change t - q ∈ Extract Q (fs.face i) X (stripResidual Q fs X Y i.val) at hx
    have havoid := (stripRec_mem_extract.mp hx q hqF).2
    exact False.elim (havoid (by simpa only [sub_add_cancel] using ht))

/-- Lemma 6.3, M4.10, risk 5.13. A point in a later strip was in the
earlier residual but failed its extraction. Residual cylindricity forces
a witnessing translate into `X`. -/
theorem strip_translate_into_X {fs : FaceEnumeration (coneOf Q)}
    {S : Fin fs.length → Set (ZVec d)} (h : FaceStrippingSpec Q X Y fs S)
    {i j : Fin fs.length} (hij : i < j) {x : ZVec d} (hx : x ∈ S j) :
    ∃ q ∈ facePeriods Q (fs.face i), x + q ∈ X := by
  classical
  rw [h.recursive_eq] at hx
  obtain ⟨hu, hfail⟩ := stripRec_later_mem_diff fs X Y hij hx
  have hc := (h.residual i.val (Nat.le_of_lt i.isLt)).1.cylindric
  by_contra hn
  apply hfail
  change x ∈ Extract Q (fs.face i) X (stripResidual Q fs X Y i.val)
  apply stripRec_mem_extract.mpr
  intro q hq
  have hqQ : q ∈ Q := hq.1
  exact ⟨hc ⟨x, hu, q, hqQ, rfl⟩, fun ht => hn ⟨q, hq, ht⟩⟩

/-- Lemma 6.3, M4.10, risk 5.13. Apply the same translation to the
earlier target, which stays in its strip. -/
theorem face_stripping_no_backward_edges {fs : FaceEnumeration (coneOf Q)}
    {S : Fin fs.length → Set (ZVec d)} (h : FaceStrippingSpec Q X Y fs S)
    {R : ZVec d → ZVec d → Prop} (hR : Diagonal Q R)
    (hsafe : ∀ x ∈ X, ∀ y ∈ Y \ X, ¬ R x y) :
    ∀ i j, i < j → ∀ x ∈ S j, ∀ y ∈ S i, ¬ R x y := by
  intro i j hij x hx y hy hr
  obtain ⟨q, hq, hxq⟩ := strip_translate_into_X h hij hx
  have hyq : y + q ∈ S i :=
    (h.finitary i).cylindric ⟨y, hy, q, hq, rfl⟩
  have hmem : y + q ∈ ⋃ k, S k := Set.mem_iUnion.mpr ⟨i, hyq⟩
  rw [h.covers] at hmem
  exact hsafe _ hxq _ hmem (hR x y hr q hq.1)

end BvasReach.M4
