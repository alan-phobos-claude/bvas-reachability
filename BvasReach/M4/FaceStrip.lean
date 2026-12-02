import BvasReach.M4.MinkowskiWeyl

namespace BvasReach.M4

open scoped BigOperators Pointwise
open MinkowskiWeylAux

variable {d : ℕ}

def IsFace (C F : RatCone d) : Prop :=
  ∃ a : ZVec d, (∀ x ∈ C, 0 ≤ dotZQ a x) ∧
    ∀ x, x ∈ F ↔ x ∈ C ∧ dotZQ a x = 0

def facePeriods (Q : AddSubmonoid (ZVec d)) (F : RatCone d) :
    AddSubmonoid (ZVec d) :=
  Q ⊓ F.toAddSubmonoid.comap zToQ

structure FaceEnumeration (C : RatCone d) where
  length : ℕ
  face : Fin length → RatCone d
  isFace : ∀ i, IsFace C (face i)
  complete : ∀ F, IsFace C F → ∃ i, face i = F
  injective : Function.Injective face
  order : ∀ i j, face j ≤ face i → i ≤ j

private noncomputable def faceRow (a : ZVec d) : QVec d →ₗ[ℚ] ℚ where
  toFun := dotZQ a
  map_add' x y := by simp [dotZQ, dotQ, mul_add, Finset.sum_add_distrib]
  map_smul' t x := dotQ_smul_right t (zToQ a) x

private theorem face_le {C F : RatCone d} (h : IsFace C F) : F ≤ C := by
  obtain ⟨_, _, hf⟩ := h
  exact fun x hx => ((hf x).mp hx).1

private theorem face_summands {C F : RatCone d} (h : IsFace C F)
    {x y : QVec d} (hx : x ∈ C) (hy : y ∈ C) (hs : x + y ∈ F) :
    x ∈ F ∧ y ∈ F := by
  obtain ⟨a, hn, hf⟩ := h
  have he := ((hf _).mp hs).2
  change faceRow a (x + y) = 0 at he
  rw [map_add] at he
  change dotZQ a x + dotZQ a y = 0 at he
  have nx := hn x hx
  have ny := hn y hy
  exact ⟨(hf x).2 ⟨hx, by linarith⟩, (hf y).2 ⟨hy, by linarith⟩⟩

private theorem unscale {C : RatCone d} {t : ℚ} {x : QVec d}
    (ht : 0 < t) (hx : t • x ∈ C) : x ∈ C := by
  have h := C.smul_mem (inv_nonneg.mpr ht.le) hx
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h
  exact h

private theorem face_generators {C F : RatCone d} (B : Finset (QVec d))
    (hB : coneSpan (B : Set _) = C) (hf : IsFace C F) :
    ∃ T : Finset (QVec d), T ⊆ B ∧ coneSpan (T : Set _) = F := by
  classical
  let T := B.filter (· ∈ F)
  let D := coneSpan (↑T : Set (QVec d))
  have gen : ∀ ⦃x⦄, x ∈ (↑B : Set (QVec d)) → x ∈ C := fun x hx => by
    rw [← hB]; exact subset_coneSpan _ hx
  let U : RatCone d :=
    { carrier := {x | x ∈ C ∧ (x ∈ F → x ∈ D)}
      zero_mem' := ⟨C.zero_mem, fun _ => D.zero_mem⟩
      add_mem' := by
        rintro x y ⟨hx, ix⟩ ⟨hy, iy⟩
        refine ⟨C.add_mem hx hy, fun h => ?_⟩
        obtain ⟨fx, fy⟩ := face_summands hf hx hy h
        exact D.add_mem (ix fx) (iy fy)
      smul_mem := by
        rintro t x ht ⟨hx, ih⟩
        refine ⟨C.smul_mem ht hx, fun h => ?_⟩
        rcases ht.eq_or_lt with he | hp
        · rw [← he, zero_smul]; exact D.zero_mem
        · exact D.smul_mem ht (ih (unscale hp h)) }
  have hCU : C ≤ U := by
    rw [← hB]
    exact coneSpan_le.mpr fun x hx => ⟨gen hx, fun fx =>
      subset_coneSpan (↑T : Set (QVec d)) (Finset.mem_filter.mpr ⟨hx, fx⟩ : x ∈ T)⟩
  exact ⟨T, Finset.filter_subset _ _, le_antisymm
    (coneSpan_le.mpr fun _ hx => (Finset.mem_filter.mp hx).2)
    (fun _ hx => (hCU (face_le hf hx)).2 hx)⟩

theorem exists_faceEnumeration {C : RatCone d} (hC : C.FG) :
    Nonempty (FaceEnumeration C) := by
  classical
  let S : Set (RatCone d) := {F | IsFace C F}
  obtain ⟨B, hB⟩ := hC
  have finite : S.Finite := by
    apply (B.powerset.finite_toSet.image (fun T : Finset (QVec d) => coneSpan (↑T : Set (QVec d)))).subset
    intro F hf
    obtain ⟨T, ht, he⟩ := face_generators B hB hf
    exact ⟨T, Finset.mem_powerset.mpr ht, he⟩
  let L := LinearExtension (OrderDual ↥S)
  letI : Fintype L := finite.fintype
  let e := Fintype.orderIsoFinOfCardEq L (rfl : Fintype.card L = _)
  let val : L → ↥S := fun t => t
  refine ⟨⟨_, fun i => (val (e i)).val, fun i => (val (e i)).property, ?_, ?_, ?_⟩⟩
  · intro F hf
    obtain ⟨i, hi⟩ := e.surjective (show L from (⟨F, hf⟩ : S))
    exact ⟨i, congrArg (fun t => (val t).val) hi⟩
  · intro i j h
    exact e.injective (show val (e i) = val (e j) from Subtype.ext h)
  · intro i j h
    apply e.le_iff_le.mp
    exact (toLinearExtension (α := OrderDual ↥S)).monotone
      (show (show OrderDual ↥S from e i) ≤ (show OrderDual ↥S from e j) from h)

theorem face_fg {C F : RatCone d} (hC : C.FG) (hF : IsFace C F) : F.FG := by
  obtain ⟨B, hB⟩ := hC
  obtain ⟨T, _, ht⟩ := face_generators B hB hF
  exact ⟨T, ht⟩

theorem proper_face_dim_lt {C F : RatCone d} (hF : IsFace C F) (hne : F ≠ C) :
    F.dim < C.dim := by
  have sub := face_le hF
  obtain ⟨a, _, hf⟩ := hF
  have hk : F.span ≤ (faceRow a).ker :=
    Submodule.span_le.mpr fun x hx => ((hf x).mp hx).2
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono sub) fun h => hne (le_antisymm sub ?_)
  exact fun x hx => (hf x).mpr ⟨hx, hk (h (Submodule.subset_span hx))⟩

variable {Q : AddSubmonoid (ZVec d)} {X Y : Set (ZVec d)} {F : RatCone d}

theorem facePeriods_fg (hQ : Q.FG) (hF : IsFace (coneOf Q) F) :
    (facePeriods Q F).FG := by
  classical
  obtain ⟨B, hB⟩ := hQ
  let P := facePeriods Q F
  let T := B.filter (· ∈ P)
  let D := AddSubmonoid.closure (↑T : Set (ZVec d))
  have sub : AddSubmonoid.closure (B : Set _) ≤ Q := le_of_eq hB
  refine ⟨T, le_antisymm (AddSubmonoid.closure_le.mpr fun _ hz =>
    (Finset.mem_filter.mp hz).2) ?_⟩
  intro x hx
  have hgen : x ∈ AddSubmonoid.closure (B : Set _) := by rw [hB]; exact hx.1
  refine AddSubmonoid.closure_induction (motive := fun z _ => z ∈ P → z ∈ D)
    ?_ (fun _ => D.zero_mem) ?_ hgen hx
  · intro z hz hp
    exact AddSubmonoid.subset_closure (show z ∈ (↑T : Set (ZVec d)) from
      Finset.mem_filter.mpr ⟨hz, hp⟩)
  · intro u v hu hv iu iv hs
    have h : zToQ u + zToQ v ∈ F := by rw [← map_add]; exact hs.2
    obtain ⟨fu, fv⟩ := face_summands hF (zToQ_mem_coneOf (sub hu))
      (zToQ_mem_coneOf (sub hv)) h
    exact D.add_mem (iu ⟨sub hu, fu⟩) (iv ⟨sub hv, fv⟩)

def Extract (Q : AddSubmonoid (ZVec d)) (F : RatCone d)
    (X Y : Set (ZVec d)) : Set (ZVec d) :=
  {s | {s} + (facePeriods Q F : Set (ZVec d)) ⊆ Y \ X}

private def Avoids (Q : AddSubmonoid (ZVec d)) (F : RatCone d)
    (X : Set (ZVec d)) (x : ZVec d) := ∀ p ∈ facePeriods Q F, x + p ∉ X

private theorem outside {x : ZVec d} (h : Avoids Q F X x) : x ∉ X := by
  simpa only [add_zero] using h 0 (facePeriods Q F).zero_mem

private theorem extract_test (hY : Cylindric Q Y) {x : ZVec d} :
    x ∈ Extract Q F X Y ↔ x ∈ Y ∧ Avoids Q F X x := by
  constructor
  · intro h
    have shifts (p) (hp : p ∈ facePeriods Q F) : x + p ∈ Y \ X :=
      h ⟨x, rfl, p, hp, rfl⟩
    exact ⟨by simpa using (shifts 0 (facePeriods Q F).zero_mem).1,
      fun p hp => (shifts p hp).2⟩
  · rintro ⟨hx, ha⟩ z ⟨v, hv, p, hp, rfl⟩
    have he : v = x := hv
    subst v
    exact ⟨hY ⟨x, hx, p, hp.1, rfl⟩, ha p hp⟩

private theorem zero_rows (C : RatCone d) (K : Finset (ZVec d))
    (hn : ∀ x ∈ C, ∀ a ∈ K, 0 ≤ dotZQ a x) :
    ∃ H, IsFace C H ∧ ∀ x, x ∈ H ↔ x ∈ C ∧ ∀ a ∈ K, dotZQ a x = 0 := by
  classical
  let b : ZVec d := ∑ a : K, a.val
  have ev (x) : dotZQ b x = ∑ a : K, dotZQ a.val x := by
    simp only [b, dotZQ, map_sum, dotQ_sum_left]
  let N := (faceRow b).ker
  let H : RatCone d :=
    { carrier := {x | x ∈ C ∧ x ∈ N}
      zero_mem' := ⟨C.zero_mem, N.zero_mem⟩
      add_mem' := fun hx hy => ⟨C.add_mem hx.1 hy.1, N.add_mem hx.2 hy.2⟩
      smul_mem := fun {t x} ht hx => ⟨C.smul_mem ht hx.1, N.smul_mem t hx.2⟩ }
  refine ⟨H, ⟨b, ?_, fun _ => Iff.rfl⟩, fun x => ?_⟩
  · intro x hx
    rw [ev]
    exact Finset.sum_nonneg fun a _ => hn x hx a a.property
  · change (x ∈ C ∧ dotZQ b x = 0) ↔ _
    apply and_congr_right
    intro hx
    -- CHECK: Finset.sum_eq_zero_iff_of_nonneg
    rw [ev, Finset.sum_eq_zero_iff_of_nonneg (fun (a : K) _ => hn x hx a a.property)]
    simp [Subtype.forall]

/-- At each point outside X the deficient rows expose an avoiding face.
Any period not in that face strictly decreases a single natural potential. -/
private theorem face_potential (hQ : Q.FG) (hfull : Full Q) (hX : FinitaryCylindric Q X) :
    ∃ cost : ZVec d → ℕ, ∀ x ∉ X, ∃ H, IsFace (coneOf Q) H ∧ Avoids Q H X x ∧
      ∀ p ∈ Q, cost x ≤ cost (x + p) → zToQ p ∈ H := by
  classical
  obtain ⟨B, hB⟩ := hX
  obtain ⟨E, hE⟩ := (fgCone_iff_finite_halfspaces _).mp (coneOf_fg hQ)
  let bound (a : ZVec d) := B.sup fun b => (dot a b).toNat
  let gap (x a : ZVec d) := ((bound a : ℤ) - dot a x).toNat
  have nn a (ha : a ∈ E) p (hp : p ∈ Q) : 0 ≤ dot a p := by
    have h := (hE _).mp (zToQ_mem_coneOf hp) a ha
    rw [dotZQ_zToQ] at h
    exact_mod_cast h
  refine ⟨fun x => E.sum (gap x), fun x hx => ?_⟩
  let K := E.filter (fun a => dot a x < (bound a : ℤ))
  obtain ⟨H, hf, rows⟩ := zero_rows (coneOf Q) K
    (fun y hy a ha => (hE y).mp hy a (Finset.mem_filter.mp ha).1)
  refine ⟨H, hf, ?_, ?_⟩
  · intro p hp hxp
    rw [hB] at hxp
    obtain ⟨b, hb, w, hw, he⟩ := hxp
    have eqn : b + w = x + p := he
    apply hx
    rw [hB]
    refine ⟨b, hb, x - b, (full_iff_lin_le Q).mp hfull ((mem_lin Q _).mpr ⟨?_, ?_⟩),
      by abel⟩
    · have hid : x - b = w - p := calc
        x - b = (x + p) - p - b := by abel
        _ = w - p := by rw [← eqn]; abel
      rw [hid]
      exact (groupHull Q).sub_mem (mem_groupHull_of_mem hw)
        (mem_groupHull_of_mem (show p ∈ Q from hp.1))
    · apply (hE _).mpr
      intro a ha
      rw [dotZQ_zToQ, dot_sub]
      suffices dot a b ≤ dot a x by exact_mod_cast sub_nonneg.mpr this
      by_cases small : dot a x < (bound a : ℤ)
      · have hz := ((rows _).mp hp.2).2 a (Finset.mem_filter.mpr ⟨ha, small⟩)
        rw [dotZQ_zToQ, Int.cast_eq_zero] at hz
        have h := congrArg (dot a) eqn
        simp only [dot_add] at h
        have := nn a ha w hw
        omega
      · have h : (dot a b).toNat ≤ bound a := Finset.le_sup (f := fun z => (dot a z).toNat) hb
        omega
  · intro p hp hcost
    refine (rows _).mpr ⟨zToQ_mem_coneOf hp, fun a ha => ?_⟩
    obtain ⟨ha, small⟩ := Finset.mem_filter.mp ha
    rw [dotZQ_zToQ, Int.cast_eq_zero]
    by_contra hne
    apply (not_lt_of_ge hcost)
    -- CHECK: Finset.sum_lt_sum
    apply Finset.sum_lt_sum
    · intro v hv
      have := nn v hv p hp
      simp only [gap, dot_add]
      omega
    · refine ⟨a, ha, ?_⟩
      have := nn a ha p hp
      simp only [gap, dot_add]
      omega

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

private theorem strip_step (fs : FaceEnumeration (coneOf Q)) (X Y : Set (ZVec d))
    (i : Fin fs.length) : stripResidual Q fs X Y (i.val + 1) =
      stripResidual Q fs X Y i.val \ strips Q fs X Y i := by
  simp only [stripResidual, dif_pos i.isLt, strips]

/-- The strip index is the first successful avoidance test. -/
private theorem strip_test (fs : FaceEnumeration (coneOf Q))
    (hc : ∀ i : Fin fs.length, Cylindric Q (stripResidual Q fs X Y i.val))
    (i : Fin fs.length) {x : ZVec d} :
    x ∈ strips Q fs X Y i ↔
      (x ∈ Y ∧ ∀ j : Fin fs.length, j < i → ¬ Avoids Q (fs.face j) X x) ∧
        Avoids Q (fs.face i) X x := by
  let R := stripResidual Q fs X Y
  have hist (n) (hn : n ≤ fs.length) : x ∈ R n ↔
      x ∈ Y ∧ ∀ j : Fin fs.length, j.val < n → ¬ Avoids Q (fs.face j) X x := by
    induction n with
    | zero => simp [R, stripResidual]
    | succ n ih =>
      let j : Fin fs.length := ⟨n, hn⟩
      have step : R (n+1) = R n \ strips Q fs X Y j := strip_step fs X Y j
      rw [step]
      change (x ∈ R n ∧ x ∉ Extract Q (fs.face j) X (R n)) ↔ _
      rw [extract_test (hc j)]
      have prev := ih (Nat.le_of_lt j.isLt)
      constructor
      · rintro ⟨hr, h⟩
        refine ⟨(prev.mp hr).1, fun k hk => ?_⟩
        by_cases lt : k.val < n
        · exact (prev.mp hr).2 k lt
        · have eqn : k = j := Fin.ext (show k.val = n by omega)
          exact eqn ▸ (fun ha => h ⟨hr, ha⟩ : ¬ Avoids Q (fs.face j) X x)
      · rintro ⟨hy, h⟩
        exact ⟨prev.mpr ⟨hy, fun k hk => h k (by omega)⟩,
          fun ha => h j (Nat.lt_succ_self n) ha.2⟩
  exact (extract_test (hc i)).trans (and_congr (hist i.val i.isLt.le) Iff.rfl)

theorem face_stripping (hQ : Q.FG) (hfull : Full Q)
    (hX : FinitaryCylindric Q X) (hY : FinitaryCylindric Q Y)
    (hXY : X ⊆ Y) (fs : FaceEnumeration (coneOf Q)) :
    FaceStrippingSpec Q X Y fs (strips Q fs X Y) := by
  classical
  let R := stripResidual Q fs X Y
  let S := strips Q fs X Y
  have res (n) (hn : n ≤ fs.length) : FinitaryCylindric Q (R n) ∧ X ⊆ R n := by
    induction n with
    | zero => exact ⟨hY, hXY⟩
    | succ n ih =>
      let i : Fin fs.length := ⟨n, hn⟩
      obtain ⟨hu, hxu⟩ := ih i.isLt.le
      have test {x} : x ∈ S i ↔ x ∈ R n ∧ Avoids Q (fs.face i) X x :=
        extract_test hu.cylindric
      rw [show R (n+1) = R n \ S i from strip_step fs X Y i]
      refine ⟨finitaryCylindric_of_subset hQ ?_ hu (fun _ hz => hz.1),
        fun x hx => ⟨hxu hx, fun hs => outside (test.mp hs).2 hx⟩⟩
      rintro _ ⟨x, ⟨hr, hs⟩, q, hq, rfl⟩
      refine ⟨hu.cylindric ⟨x, hr, q, hq, rfl⟩, fun he => hs (test.mpr ⟨hr, ?_⟩)⟩
      intro p hp hxp
      apply (test.mp he).2 p hp
      rw [add_right_comm x q p]
      exact hX.cylindric ⟨_, hxp, q, hq, rfl⟩
  have hc (i : Fin fs.length) := (res _ i.isLt.le).1.cylindric
  have test (i : Fin fs.length) {x : ZVec d} := strip_test fs hc i (x := x)
  obtain ⟨cost, block⟩ := face_potential hQ hfull hX
  refine ⟨rfl, Set.Subset.antisymm ?_ ?_, ?_, ?_, res, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨((test i).mp hi).1.1, outside ((test i).mp hi).2⟩
  · intro x hx
    obtain ⟨H, hf, ha, _⟩ := block x hx.2
    obtain ⟨k, rfl⟩ := fs.complete H hf
    let good := Finset.univ.filter (fun i : Fin fs.length => Avoids Q (fs.face i) X x)
    have ne : good.Nonempty := ⟨k, by simpa [good] using ha⟩
    let i := good.min' ne
    have hi : i ∈ good := good.min'_mem ne
    refine Set.mem_iUnion.mpr ⟨i, (test i).mpr ⟨⟨hx.1, ?_⟩, (Finset.mem_filter.mp hi).2⟩⟩
    intro j hj h
    exact (not_le_of_gt hj) (good.min'_le j (by simp [good, h]))
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro x hi hj
    have u := (test i).mp hi
    have v := (test j).mp hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact v.1.2 i h u.2
    · exact u.1.2 j h v.2
  · intro i
    let P := facePeriods Q (fs.face i)
    have cyl : Cylindric P (S i) := by
      rintro _ ⟨x, hx, p, hp, rfl⟩
      obtain ⟨hr, ha⟩ := (extract_test (hc i)).mp hx
      apply (extract_test (hc i)).mpr
      exact ⟨hc i ⟨x, hr, p, hp.1, rfl⟩, fun w hw => by
        simpa only [add_assoc] using ha (p+w) (P.add_mem hp hw)⟩
    apply (finitaryCylindric_iff_wqo _ (facePeriods_fg hQ (fs.isFace i)) _ cyl).mpr
    intro s
    let z (n : ℕ) := (s n).val
    have ex (n) : ∃ k : ℕ, ∃ p ∈ P, cost (z n + p) = k := ⟨_, 0, P.zero_mem, rfl⟩
    choose p hp he using fun n => Nat.find_spec (ex n)
    let t n := z n + p n
    have best n w (hw : w ∈ P) : cost (t n) ≤ cost (z n + w) :=
      (he n).trans_le (Nat.find_min' (ex n) ⟨w, hw, rfl⟩)
    have ht n : t n ∈ S i := cyl ⟨_, (s n).property, _, hp n, rfl⟩
    -- CHECK: WellQuasiOrdered.exists_monotone_subseq
    obtain ⟨g, hg⟩ := (wellQuasiOrdered_le (α := ℕ)).exists_monotone_subseq (fun n => cost (t n))
    let y (n : ℕ) : Y := ⟨z (g n), ((test i).mp (s (g n)).property).1.1⟩
    obtain ⟨m, n, hmn, r, hr, eqn⟩ := (hY.wqo hQ) y
    let l := g m
    let k := g n
    change z k = z l + r at eqn
    have mem := (test i).mp (ht l)
    obtain ⟨H, hf, safe, dir⟩ := block _ (outside mem.2)
    obtain ⟨j, rfl⟩ := fs.complete H hf
    have sub : fs.face i ≤ fs.face j := by
      intro x hx
      obtain ⟨a, ha, w, hw, ew⟩ := (mem_coneOf_iff Q x).mp (face_le (fs.isFace i) hx)
      have pos : 0 < (a : ℚ) := by exact_mod_cast ha
      have hwF : zToQ w ∈ fs.face i := ew ▸ (fs.face i).smul_mem pos.le hx
      apply unscale pos
      rw [ew]
      apply dir w hw
      simpa only [t, add_assoc] using best l _ (P.add_mem (hp l) ⟨hw, hwF⟩)
    rcases (fs.order j i sub).lt_or_eq with earlier | rfl
    · exact False.elim (mem.1.2 j earlier safe)
    · refine ⟨l, k, g.strictMono hmn, r, ⟨hr, dir r hr ?_⟩, eqn⟩
      calc
        cost (t l) ≤ cost (t k) := hg m n hmn.le
        _ ≤ cost (z k + p l) := best k _ (hp l)
        _ = cost (t l + r) := by rw [eqn, add_right_comm (z l) r]
  · intro bound i hi
    apply le_antisymm _ (Set.empty_subset _)
    intro x hx
    obtain ⟨⟨hy, _⟩, ha⟩ := (test i).mp hx
    obtain ⟨b, hb, q, hq, rfl⟩ := bound hy
    have hp : q ∈ facePeriods Q (fs.face i) := by rw [hi]; exact ⟨hq, zToQ_mem_coneOf hq⟩
    exact False.elim (ha q hp (by simpa only [sub_add_cancel] using hb))

theorem strip_translate_into_X {fs : FaceEnumeration (coneOf Q)}
    {S : Fin fs.length → Set (ZVec d)} (h : FaceStrippingSpec Q X Y fs S)
    {i j : Fin fs.length} (hij : i < j) {x : ZVec d} (hx : x ∈ S j) :
    ∃ q ∈ facePeriods Q (fs.face i), x + q ∈ X := by
  rw [h.recursive_eq] at hx
  have ht := (strip_test fs (fun k => (h.residual _ k.isLt.le).1.cylindric) j).mp hx
  by_contra hn
  exact ht.1.2 i hij (fun q hq hmem => hn ⟨q, hq, hmem⟩)

end BvasReach.M4
