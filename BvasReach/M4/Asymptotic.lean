import BvasReach.M4.MinkowskiWeyl
import Mathlib.Data.Fin.Tuple.Basic

namespace BvasReach.M4

open scoped BigOperators Pointwise

variable {d e : ℕ}

def zImage (S : Set (NVec d)) : Set (ZVec d) :=
  natToInt '' S

/-- Homogeneous formulas over the ordered rational vector space. Negation
allows open half-spaces. The zero normal represents the constant true. -/
inductive ConeFormula (d : ℕ) where
  | half (a : QVec d)
  | neg (p : ConeFormula d)
  | conj (p q : ConeFormula d)

def ConeFormula.Holds : ConeFormula d → QVec d → Prop
  | .half a, x => 0 ≤ dotQ a x
  | .neg p, x => ¬ p.Holds x
  | .conj p q, x => p.Holds x ∧ q.Holds x

def HasConeFormula (S : Set (QVec d)) : Prop :=
  ∃ p : ConeFormula d, ∀ x, x ∈ S ↔ p.Holds x

def RatDefinableCone (C : RatCone d) : Prop :=
  HasConeFormula (C : Set (QVec d))

def AsymptoticallyDefinable (P : AddSubmonoid (ZVec d)) : Prop :=
  RatDefinableCone (coneOf P)

def AlmostSemilinear (S : Set (ZVec d)) : Prop :=
  ∃ (k : ℕ) (a : Fin k → ZVec d)
    (P : Fin k → AddSubmonoid (ZVec d)),
    (∀ i, AsymptoticallyDefinable (P i)) ∧
    S = ⋃ i, ({a i} + (P i : Set (ZVec d)))

private theorem m45_transport {S T : Set (QVec d)}
    (hS : HasConeFormula S) (h : ∀ x, x ∈ T ↔ x ∈ S) :
    HasConeFormula T := by
  obtain ⟨p, hp⟩ := hS
  exact ⟨p, fun x => (h x).trans (hp x)⟩

private theorem m45_all {ι : Type*} (s : Finset ι)
    (F : ι → QVec d → Prop)
    (hF : ∀ i, HasConeFormula {x : QVec d | F i x}) :
    HasConeFormula {x : QVec d | ∀ i ∈ s, F i x} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨.half 0, fun x => ?_⟩
      simp [ConeFormula.Holds, MinkowskiWeylAux.dotQ_zero_left]
  | @insert i s hi ih =>
      obtain ⟨p, hp⟩ := hF i
      obtain ⟨q, hq⟩ := ih
      refine ⟨.conj p q, fun x => ?_⟩
      change (∀ j ∈ insert i s, F j x) ↔ p.Holds x ∧ q.Holds x
      rw [Finset.forall_mem_insert]
      exact and_congr (hp x) (hq x)

private theorem m45_ex {ι : Type*} (s : Finset ι)
    (F : ι → QVec d → Prop)
    (hF : ∀ i, HasConeFormula {x : QVec d | F i x}) :
    HasConeFormula {x : QVec d | ∃ i ∈ s, F i x} := by
  classical
  have hn (i : ι) : HasConeFormula {x : QVec d | ¬ F i x} := by
    obtain ⟨p, hp⟩ := hF i
    exact ⟨.neg p, fun x => not_congr (hp x)⟩
  obtain ⟨p, hp⟩ := m45_all s (fun i x => ¬ F i x) hn
  refine ⟨.neg p, fun x => ?_⟩
  change (∃ i ∈ s, F i x) ↔ ¬ p.Holds x
  have hx : (∀ i ∈ s, ¬ F i x) ↔ p.Holds x := hp x
  rw [← hx]
  constructor
  · rintro ⟨i, hi, hix⟩ h
    exact h i hi hix
  · intro h
    by_contra hn'
    exact h (fun i hi hix => hn' ⟨i, hi, hix⟩)

private theorem m45_dot_split (a : QVec (d + e))
    (x : QVec d) (y : QVec e) :
    dotQ a (Fin.append x y) =
      dotQ (fun i => a (Fin.castAdd e i)) x +
      dotQ (fun j => a (Fin.natAdd d j)) y := by
  unfold dotQ
  rw [Fin.sum_univ_add (fun i => a i * Fin.append x y i)] <;>
    simp only [Fin.append_left, Fin.append_right]

-- A common positive slack is available throughout a rational interval [0,u].
private def m45_near (F : ℚ → Prop) : Prop :=
  ∃ u : ℚ, 0 < u ∧ ∀ t : ℚ, 0 ≤ t → t ≤ u → F t

private theorem m45_near_all {ι : Type*} (s : Finset ι)
    (F : ι → ℚ → Prop) :
    m45_near (fun t => ∀ i ∈ s, F i t) ↔
      ∀ i ∈ s, m45_near (F i) := by
  classical
  constructor
  · rintro ⟨u, hu, h⟩ i hi
    exact ⟨u, hu, fun t ht htu => h t ht htu i hi⟩
  · induction s using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨1, by decide, by simp⟩
    | @insert i s hi ih =>
        intro h
        obtain ⟨u, hu, h₁⟩ := h i (Finset.mem_insert_self i s)
        obtain ⟨v, hv, h₂⟩ := ih (fun j hj =>
          h j (Finset.mem_insert_of_mem hj))
        refine ⟨min u v, lt_min hu hv, ?_⟩
        intro t ht htu j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h₁ t ht (htu.trans (min_le_left _ _))
        · exact h₂ t ht (htu.trans (min_le_right _ _)) j hj

private theorem m45_near_row (a b : ℚ) :
    m45_near (fun t => 0 ≤ a * t + b) ↔
      if a < 0 then 0 < b else 0 ≤ b := by
  by_cases ha : a < 0
  · rw [if_pos ha]
    constructor
    · rintro ⟨u, hu, h⟩
      have h₁ := h u hu.le le_rfl
      have h₂ := mul_neg_of_neg_of_pos ha hu
      linarith
    · intro hb
      refine ⟨b / (-a), div_pos hb (neg_pos.mpr ha), ?_⟩
      intro t ht htu
      have h := (le_div_iff₀ (neg_pos.mpr ha)).mp htu
      linarith
  · rw [if_neg ha]
    constructor
    · rintro ⟨u, hu, h⟩
      simpa using h 0 le_rfl hu.le
    · intro hb
      exact ⟨1, by decide, fun t ht _ =>
        add_nonneg (mul_nonneg (le_of_not_gt ha) ht) hb⟩

private theorem m45_sign_test (a : QVec d) (s : Prop) [Decidable s] :
    HasConeFormula {x : QVec d |
      if s then 0 < dotQ a x else 0 ≤ dotQ a x} := by
  by_cases hs : s
  · refine ⟨.neg (.half (-a)), fun x => ?_⟩
    simp [hs, ConeFormula.Holds, MinkowskiWeylAux.dotQ_neg_left]
  · refine ⟨.half a, fun x => ?_⟩
    simp [hs, ConeFormula.Holds]

private theorem m45_project_mixed {ι : Type*} [Fintype ι]
    (v : ι → QVec (d + e)) (weak : ι → Bool) :
    HasConeFormula {y : QVec e | ∃ x : QVec d, ∀ i,
      if weak i = true then 0 ≤ dotQ (v i) (Fin.append x y)
      else 0 < dotQ (v i) (Fin.append x y)} := by
  classical
  let c : ι → ℚ := fun i => if weak i = true then 0 else -1
  let A : ι → QVec d := fun i => -(fun j => v i (Fin.castAdd e j))
  let B : ι → QVec (e + 1) := fun i =>
    Fin.cons (c i) (fun j => v i (Fin.natAdd d j))
  obtain ⟨E, hE⟩ := MinkowskiWeylAux.project_halfspaces d A B
  have row (x : QVec d) (y : QVec e) (t : ℚ) (i : ι) :
      dotQ (A i) x ≤ dotQ (B i) (Fin.cons t y) ↔
        0 ≤ c i * t + dotQ (v i) (Fin.append x y) := by
    have hA : A i = -(fun j => v i (Fin.castAdd e j)) := rfl
    have hB0 : B i 0 = c i := rfl
    have hBt : MinkowskiWeylAux.tail (B i) = fun j => v i (Fin.natAdd d j) := rfl
    rw [m45_dot_split, MinkowskiWeylAux.dotQ_cons, hB0, hBt, hA,
      MinkowskiWeylAux.dotQ_neg_left]
    constructor <;> intro h <;> linarith
  have elim (y : QVec e) (t : ℚ) :
      (∃ x : QVec d, ∀ i, 0 ≤ c i * t + dotQ (v i) (Fin.append x y)) ↔
        ∀ b ∈ E, 0 ≤ b 0 * t + dotQ (MinkowskiWeylAux.tail b) y := by
    calc
      _ ↔ ∃ x : QVec d, ∀ i, dotQ (A i) x ≤ dotQ (B i) (Fin.cons t y) := by
        constructor
        · rintro ⟨x, hx⟩
          exact ⟨x, fun i => (row x y t i).mpr (hx i)⟩
        · rintro ⟨x, hx⟩
          exact ⟨x, fun i => (row x y t i).mp (hx i)⟩
      _ ↔ ∀ b ∈ E, 0 ≤ dotQ b (Fin.cons t y) := hE _
      _ ↔ _ := by simp only [MinkowskiWeylAux.dotQ_cons]
  let F : QVec (e + 1) → QVec e → Prop := fun b y =>
    if b 0 < 0 then 0 < dotQ (MinkowskiWeylAux.tail b) y
    else 0 ≤ dotQ (MinkowskiWeylAux.tail b) y
  have cert := m45_all E F (fun b =>
    m45_sign_test (MinkowskiWeylAux.tail b) (b 0 < 0))
  apply m45_transport cert
  intro y
  change (∃ x : QVec d, ∀ i,
    if weak i = true then 0 ≤ dotQ (v i) (Fin.append x y)
    else 0 < dotQ (v i) (Fin.append x y)) ↔ ∀ b ∈ E, F b y
  let G : QVec (e + 1) → ℚ → Prop := fun b t =>
    0 ≤ b 0 * t + dotQ (MinkowskiWeylAux.tail b) y
  have hG : m45_near (fun t => ∀ b ∈ E, G b t) ↔ ∀ b ∈ E, F b y := by
    rw [m45_near_all]
    constructor
    · intro h b hb
      exact (m45_near_row _ _).mp (h b hb)
    · intro h b hb
      exact (m45_near_row _ _).mpr (h b hb)
  refine Iff.trans ?_ hG
  constructor
  · rintro ⟨x, hx⟩
    let H : ι → ℚ → Prop := fun i t =>
      0 ≤ c i * t + dotQ (v i) (Fin.append x y)
    have hH : ∀ i ∈ (Finset.univ : Finset ι), m45_near (H i) := by
      intro i _
      apply (m45_near_row _ _).mpr
      cases hi : weak i <;> simpa [c, hi] using hx i
    obtain ⟨u, hu, h⟩ := (m45_near_all Finset.univ H).mpr hH
    exact ⟨u, hu, fun t ht htu => (elim y t).mp
      ⟨x, fun i => h t ht htu i (Finset.mem_univ i)⟩⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨x, hx⟩ := (elim y u).mpr (h u hu.le le_rfl)
    refine ⟨x, fun i => ?_⟩
    have hi := hx i
    by_cases hw : weak i = true
    · simpa [c, hw] using hi
    · simp [c, hw] at hi ⊢ <;> linarith

private theorem m45_atoms (p : ConeFormula d) :
    ∃ A : Finset (QVec d), ∀ x z : QVec d,
      (∀ a ∈ A, (0 ≤ dotQ a x ↔ 0 ≤ dotQ a z)) →
      (p.Holds x ↔ p.Holds z) := by
  classical
  induction p with
  | half a =>
      exact ⟨{a}, fun x z h => h a (by simp)⟩
  | neg p ih =>
      obtain ⟨A, hA⟩ := ih
      exact ⟨A, fun x z h => not_congr (hA x z h)⟩
  | conj p q ihp ihq =>
      obtain ⟨A, hA⟩ := ihp
      obtain ⟨B, hB⟩ := ihq
      refine ⟨A ∪ B, fun x z h => ?_⟩
      exact and_congr
        (hA x z (fun a ha => h a (Finset.mem_union.mpr (Or.inl ha))))
        (hB x z (fun b hb => h b (Finset.mem_union.mpr (Or.inr hb))))

/-- Lemma 4.3, M4.5, risks 5.6–5.7. Rational elimination must also
handle strict inequalities and inconsistent conjunctions. -/
theorem hasConeFormula_project {S : Set (QVec (d + e))}
    (h : HasConeFormula S) :
    HasConeFormula {y : QVec e | ∃ x : QVec d, Fin.append x y ∈ S} := by
  classical
  obtain ⟨p, hp⟩ := h
  obtain ⟨A, hA⟩ := m45_atoms p
  let cell (b : ↥A → Bool) (w : QVec (d + e)) : Prop :=
    ∀ i : ↥A, b i = true ↔ 0 ≤ dotQ i.val w
  let good : Finset (↥A → Bool) :=
    Finset.univ.filter (fun b => ∃ w ∈ S, cell b w)
  have piece (b : ↥A → Bool) :
      HasConeFormula {y : QVec e | ∃ x : QVec d, cell b (Fin.append x y)} := by
    let v : ↥A → QVec (d + e) := fun i => if b i = true then i.val else -i.val
    apply m45_transport (m45_project_mixed v b)
    intro y
    apply exists_congr
    intro x
    change (∀ i : ↥A, b i = true ↔ 0 ≤ dotQ i.val (Fin.append x y)) ↔ _
    apply forall_congr'
    intro i
    cases hi : b i <;>
      simp [v, hi, MinkowskiWeylAux.dotQ_neg_left]
  apply m45_transport (m45_ex good
    (fun b y => ∃ x : QVec d, cell b (Fin.append x y)) piece)
  intro y
  constructor
  · rintro ⟨x, hx⟩
    let b : ↥A → Bool := fun i => decide (0 ≤ dotQ i.val (Fin.append x y))
    have hb : cell b (Fin.append x y) := by
      intro i
      simp [b]
    exact ⟨b, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.append x y, hx, hb⟩, x, hb⟩
  · rintro ⟨b, hb, x, hx⟩
    obtain ⟨z, hz, hcz⟩ := (Finset.mem_filter.mp hb).2
    refine ⟨x, (hp _).mpr (?_ : p.Holds (Fin.append x y))⟩
    apply (hA z (Fin.append x y) ?_).mp ((hp z).mp hz)
    intro a ha
    exact (hcz ⟨a, ha⟩).symm.trans (hx ⟨a, ha⟩)

private def m45_axis (K : Type*) [Zero K] [One K] (i : Fin d) : Fin d → K :=
  fun j => if i = j then 1 else 0

private theorem m45_fraction {P : AddSubmonoid (ZVec d)} {x : QVec d}
    (hx : x ∈ coneOf P) :
    ∃ n : ℕ, 0 < n ∧ ∃ p ∈ P, x = (n : ℚ)⁻¹ • zToQ p := by
  obtain ⟨n, hn, p, hp, he⟩ := (mem_coneOf_iff P x).mp hx
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨n, hn, p, hp, ?_⟩
  rw [← he, smul_smul, inv_mul_cancel₀ hn', one_smul]

/-- Lemma 4.3, M4.5. Extension of an integer homomorphism to rational
coordinates and the exact image formula missing from M4.4. -/
theorem coneOf_map_image (f : ZVec d →+ ZVec e) :
    ∃ L : QVec d →ₗ[ℚ] QVec e,
      (∀ z, L (zToQ z) = zToQ (f z)) ∧
      ∀ P : AddSubmonoid (ZVec d),
        (coneOf (P.map f) : Set (QVec e)) = L '' (coneOf P : Set (QVec d)) := by
  classical
  let col : Fin d → QVec e := fun i => zToQ (f (m45_axis ℤ i))
  let L : QVec d →ₗ[ℚ] QVec e :=
    { toFun := fun x => ∑ i, x i • col i
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro t x
        change (∑ i, (t * x i) • col i) = t • ∑ i, x i • col i
        simp only [Finset.smul_sum, smul_smul] }
  have extendsZ (z : ZVec d) : L (zToQ z) = zToQ (f z) := by
    have expand : (∑ i, z i • m45_axis ℤ i) = z := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, m45_axis, Int.zsmul_eq_mul, mul_ite]
    calc
      L (zToQ z) = ∑ i, (z i : ℚ) • col i := rfl
      _ = zToQ (f (∑ i, z i • m45_axis ℤ i)) := by
        -- CHECK: map_zsmul and Int.cast_smul_eq_zsmul in the pinned snapshot.
        simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul ℚ, col]
      _ = zToQ (f z) := by rw [expand]
  refine ⟨L, extendsZ, fun P => ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨n, hn, z, hz, hyz⟩ := m45_fraction (P := P.map f) hy
    obtain ⟨p, hp, rfl⟩ := hz
    refine ⟨(n : ℚ)⁻¹ • zToQ p,
      (coneOf P).smul_mem (by positivity) (zToQ_mem_coneOf hp), ?_⟩
    rw [map_smul, extendsZ, ← hyz]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, hn, p, hp, hxp⟩ := m45_fraction hx
    have hfp : f p ∈ P.map f := ⟨p, hp, rfl⟩
    rw [hxp, map_smul, extendsZ]
    exact (coneOf (P.map f)).smul_mem (by positivity) (zToQ_mem_coneOf hfp)

/-- Lemma 4.3, M4.5. Intersection uses the finished `coneOf_inf`. -/
theorem asymptoticallyDefinable_inf {P Q : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) (hQ : AsymptoticallyDefinable Q) :
    AsymptoticallyDefinable (P ⊓ Q) := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  refine ⟨.conj p q, fun x => ?_⟩
  change x ∈ coneOf (P ⊓ Q) ↔ p.Holds x ∧ q.Holds x
  rw [coneOf_inf, RatCone.mem_inf]
  exact and_congr (hp x) (hq x)

private theorem m45_dot_pair (a x : QVec d) (b y : QVec e) :
    dotQ (Fin.append a b) (Fin.append x y) = dotQ a x + dotQ b y := by
  rw [m45_dot_split] <;> simp only [Fin.append_left, Fin.append_right]

private theorem m45_pull_pair {k : ℕ} (F : QVec d → QVec e → QVec k)
    (rows : ∀ a : QVec k, ∃ b : QVec (d + e), ∀ x : QVec d, ∀ y : QVec e,
      dotQ b (Fin.append x y) = dotQ a (F x y))
    (p : ConeFormula k) :
    ∃ q : ConeFormula (d + e), ∀ x : QVec d, ∀ y : QVec e,
      p.Holds (F x y) ↔ q.Holds (Fin.append x y) := by
  induction p with
  | half a =>
      obtain ⟨b, hb⟩ := rows a
      exact ⟨.half b, fun x y => by simp only [ConeFormula.Holds, hb]⟩
  | neg p ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨.neg q, fun x y => not_congr (hq x y)⟩
  | conj p₁ p₂ ih₁ ih₂ =>
      obtain ⟨q₁, h₁⟩ := ih₁
      obtain ⟨q₂, h₂⟩ := ih₂
      exact ⟨.conj q₁ q₂, fun x y => and_congr (h₁ x y) (h₂ x y)⟩

private theorem m45_left (e : ℕ) (p : ConeFormula d) :
    ∃ q : ConeFormula (d + e), ∀ x : QVec d, ∀ y : QVec e,
      p.Holds x ↔ q.Holds (Fin.append x y) := by
  apply m45_pull_pair (fun (x : QVec d) (_ : QVec e) => x) _ p
  intro a
  refine ⟨Fin.append a (0 : QVec e), fun x y => ?_⟩
  rw [m45_dot_pair, MinkowskiWeylAux.dotQ_zero_left, add_zero]

private theorem m45_project_using {U : Set (QVec e)} (p : ConeFormula (d + e))
    (h : ∀ y, y ∈ U ↔ ∃ x : QVec d, p.Holds (Fin.append x y)) :
    HasConeFormula U := by
  have hp : HasConeFormula {w : QVec (d + e) | p.Holds w} :=
    ⟨p, fun _ => Iff.rfl⟩
  exact m45_transport (hasConeFormula_project hp) h

private theorem m45_sup_mem (P Q : AddSubmonoid (ZVec d)) (y : QVec d) :
    y ∈ coneOf (P ⊔ Q) ↔ ∃ x ∈ coneOf P, y - x ∈ coneOf Q := by
  constructor
  · intro hy
    obtain ⟨n, hn, z, hz, he⟩ := m45_fraction hy
    obtain ⟨p, hp, q, hq, rfl⟩ := AddSubmonoid.mem_sup.mp hz
    have ht : 0 ≤ (n : ℚ)⁻¹ := by positivity
    refine ⟨(n : ℚ)⁻¹ • zToQ p, (coneOf P).smul_mem ht (zToQ_mem_coneOf hp), ?_⟩
    have hsub :
        y - (n : ℚ)⁻¹ • zToQ p = (n : ℚ)⁻¹ • zToQ q := by
      rw [he, map_add, smul_add]
      abel
    rw [hsub]
    exact (coneOf Q).smul_mem ht (zToQ_mem_coneOf hq)
  · rintro ⟨x, hx, hdiff⟩
    have h₁ := coneOf_mono (show P ≤ P ⊔ Q from le_sup_left) hx
    have h₂ := coneOf_mono (show Q ≤ P ⊔ Q from le_sup_right) hdiff
    have he : x + (y - x) = y := by abel
    simpa only [he] using (coneOf (P ⊔ Q)).add_mem h₁ h₂

/-- Lemma 4.3, M4.5. Supremum of two period monoids is their sum. -/
theorem asymptoticallyDefinable_sup {P Q : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) (hQ : AsymptoticallyDefinable Q) :
    AsymptoticallyDefinable (P ⊔ Q) := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  obtain ⟨p', hp'⟩ := m45_left d p
  have rows (a : QVec d) :
      ∃ b : QVec (d + d), ∀ x y : QVec d,
        dotQ b (Fin.append x y) = dotQ a (y - x) := by
    refine ⟨Fin.append (-a) a, fun x y => ?_⟩
    rw [m45_dot_pair, MinkowskiWeylAux.dotQ_neg_left]
    simp only [dotQ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  obtain ⟨q', hq'⟩ := m45_pull_pair (fun x y : QVec d => y - x) rows q
  change HasConeFormula (coneOf (P ⊔ Q) : Set (QVec d))
  apply m45_project_using (.conj p' q')
  intro y
  refine (m45_sup_mem P Q y).trans ?_
  apply exists_congr
  intro x
  exact and_congr ((hp x).trans (hp' x y)) ((hq (y - x)).trans (hq' x y))

private theorem m45_coordinate_row (L : QVec d →ₗ[ℚ] QVec e)
    (x : QVec d) (j : Fin e) :
    dotQ (fun i => L (m45_axis ℚ i) j) x = L x j := by
  classical
  have expand : (∑ i, x i • m45_axis ℚ i) = x := by
    funext k
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, m45_axis, mul_ite]
  calc
    dotQ (fun i => L (m45_axis ℚ i) j) x =
        L (∑ i, x i • m45_axis ℚ i) j := by
      simp only [dotQ, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    _ = L x j := by rw [expand]

private theorem m45_graph (L : QVec d →ₗ[ℚ] QVec e) :
    ∃ g : ConeFormula (d + e), ∀ x : QVec d, ∀ y : QVec e,
      L x = y ↔ g.Holds (Fin.append x y) := by
  classical
  let row (j : Fin e) : QVec (d + e) :=
    Fin.append (fun i => L (m45_axis ℚ i) j) (-(Pi.single j 1 : QVec e))
  have eval (j : Fin e) (x : QVec d) (y : QVec e) :
      dotQ (row j) (Fin.append x y) = L x j - y j := by
    simp only [row, m45_dot_pair, m45_coordinate_row,
      MinkowskiWeylAux.dotQ_neg_left, MinkowskiWeylAux.dotQ_single,
      one_mul, sub_eq_add_neg]
  have hz (j : Fin e) :
      HasConeFormula {w : QVec (d + e) | dotQ (row j) w = 0} := by
    refine ⟨.conj (.half (row j)) (.half (-(row j))), fun w => ?_⟩
    change dotQ (row j) w = 0 ↔ 0 ≤ dotQ (row j) w ∧ 0 ≤ dotQ (-(row j)) w
    rw [MinkowskiWeylAux.dotQ_neg_left]
    constructor
    · intro h
      simp [h]
    · rintro ⟨h₁, h₂⟩
      linarith
  obtain ⟨g, hg⟩ := m45_all Finset.univ (fun j w => dotQ (row j) w = 0) hz
  refine ⟨g, fun x y => Iff.trans ?_ (hg (Fin.append x y))⟩
  change L x = y ↔ ∀ j ∈ (Finset.univ : Finset (Fin e)),
    dotQ (row j) (Fin.append x y) = 0
  constructor
  · rintro rfl j _
    rw [eval, sub_self]
  · intro h
    funext j
    exact sub_eq_zero.mp ((eval j x y).symm.trans (h j (Finset.mem_univ j)))

/-- Lemma 4.3, M4.5. Includes projections and coordinate permutations. -/
theorem asymptoticallyDefinable_map {P : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) (f : ZVec d →+ ZVec e) :
    AsymptoticallyDefinable (P.map f) := by
  obtain ⟨L, _, hmap⟩ := coneOf_map_image f
  obtain ⟨p, hp⟩ := hP
  obtain ⟨p', hp'⟩ := m45_left e p
  obtain ⟨g, hg⟩ := m45_graph L
  change HasConeFormula (coneOf (P.map f) : Set (QVec e))
  rw [hmap P]
  apply m45_project_using (.conj p' g)
  intro y
  change (∃ x : QVec d, x ∈ coneOf P ∧ L x = y) ↔ _
  apply exists_congr
  intro x
  exact and_congr ((hp x).trans (hp' x y)) (hg x y)

private theorem m45_tuple_ext {α : Type*} {u v : Fin (d + e) → α}
    (hl : ∀ i, u (Fin.castAdd e i) = v (Fin.castAdd e i))
    (hr : ∀ j, u (Fin.natAdd d j) = v (Fin.natAdd d j)) :
    u = v :=
  funext (Fin.addCases (motive := fun i => u i = v i) hl hr)

private theorem m45_rel_mem
    (P : AddSubmonoid (ZVec d)) (R : AddSubmonoid (ZVec (d + e)))
    (T : AddSubmonoid (ZVec e))
    (hT : ∀ y, y ∈ T ↔ ∃ x ∈ P, Fin.append x y ∈ R)
    (y : QVec e) :
    y ∈ coneOf T ↔ ∃ x ∈ coneOf P, Fin.append x y ∈ coneOf R := by
  constructor
  · intro hy
    obtain ⟨n, hn, b, hb, rfl⟩ := m45_fraction hy
    obtain ⟨a, ha, hab⟩ := (hT b).mp hb
    have ht : 0 ≤ (n : ℚ)⁻¹ := by positivity
    refine ⟨(n : ℚ)⁻¹ • zToQ a, (coneOf P).smul_mem ht (zToQ_mem_coneOf ha), ?_⟩
    have he : Fin.append ((n : ℚ)⁻¹ • zToQ a) ((n : ℚ)⁻¹ • zToQ b) =
        (n : ℚ)⁻¹ • zToQ (Fin.append a b) := by
      apply m45_tuple_ext <;> intro i <;>
        simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, zToQ_apply]
    rw [he]
    exact (coneOf R).smul_mem ht (zToQ_mem_coneOf hab)
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨n, hn, p, hp, hpx⟩ := (mem_coneOf_iff P x).mp hx
    obtain ⟨m, hm, w, hw, hwxy⟩ :=
      (mem_coneOf_iff R (Fin.append x y)).mp hxy
    let a : ZVec d := fun i => w (Fin.castAdd e i)
    let b : ZVec e := fun j => w (Fin.natAdd d j)
    have ha : (m : ℚ) • x = zToQ a := by
      funext i
      simpa only [a, Pi.smul_apply, zToQ_apply, Fin.append_left] using
        congrFun hwxy (Fin.castAdd e i)
    have hb : (m : ℚ) • y = zToQ b := by
      funext j
      simpa only [b, Pi.smul_apply, zToQ_apply, Fin.append_right] using
        congrFun hwxy (Fin.natAdd d j)
    have same : m • p = n • a := by
      apply zToQ_injective
      simp only [zToQ_nsmul, ← hpx, ← ha, smul_smul, mul_comm]
    have hpair : Fin.append (n • a) (n • b) = n • w := by
      apply m45_tuple_ext <;> intro i <;>
        simp only [a, b, Fin.append_left, Fin.append_right, Pi.smul_apply]
    have hna : n • a ∈ P := same ▸ P.nsmul_mem hp m
    have hnr : Fin.append (n • a) (n • b) ∈ R := hpair.symm ▸ R.nsmul_mem hw n
    have hnb : n • b ∈ T := (hT _).mpr ⟨n • a, hna, hnr⟩
    refine (mem_coneOf_iff T y).mpr ⟨n * m, Nat.mul_pos hn hm, n • b, hnb, ?_⟩
    rw [Nat.cast_mul, ← smul_smul, hb, zToQ_nsmul]

/-- Lemma 4.3, M4.5. Common-denominator elimination for the image of
a period monoid under a flattened periodic relation. -/
theorem asymptoticallyDefinable_relImage
    (P : AddSubmonoid (ZVec d)) (R : AddSubmonoid (ZVec (d + e)))
    (T : AddSubmonoid (ZVec e))
    (hP : AsymptoticallyDefinable P) (hR : AsymptoticallyDefinable R)
    (hT : ∀ y, y ∈ T ↔ ∃ x ∈ P, Fin.append x y ∈ R) :
    AsymptoticallyDefinable T := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨r, hr⟩ := hR
  obtain ⟨p', hp'⟩ := m45_left e p
  change HasConeFormula (coneOf T : Set (QVec e))
  apply m45_project_using (.conj p' r)
  intro y
  refine (m45_rel_mem P R T hT y).trans ?_
  apply exists_congr
  intro x
  exact and_congr ((hp x).trans (hp' x y)) (hr (Fin.append x y))

/-- Lemma 3.12 via Lemma 4.3, M4.5. Restriction before closure also
retains the geometry on boundary faces. -/
theorem asymptoticallyDefinable_restrict {P : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) {C : RatCone d} (hC : C.FG) :
    AsymptoticallyDefinable (P ⊓ C.toAddSubmonoid.comap zToQ) := by
  let M : AddSubmonoid (ZVec d) := P ⊓ C.toAddSubmonoid.comap zToQ
  have hMC : coneOf M ≤ C :=
    MinkowskiWeylAux.coneOf_le_of_mem M C (fun z hz => hz.2)
  have hMP : M ≤ P := inf_le_left
  have hmem (x : QVec d) : x ∈ coneOf M ↔ x ∈ coneOf P ∧ x ∈ C := by
    constructor
    · intro hx
      exact ⟨coneOf_mono hMP hx, hMC hx⟩
    · rintro ⟨hx, hCx⟩
      obtain ⟨n, hn, p, hp, he⟩ := (mem_coneOf_iff P x).mp hx
      have hCp : zToQ p ∈ C := he ▸ C.smul_mem (by positivity : 0 ≤ (n : ℚ)) hCx
      exact (mem_coneOf_iff M x).mpr ⟨n, hn, p, ⟨hp, hCp⟩, he⟩
  obtain ⟨E, hE⟩ := MinkowskiWeylAux.fg_finite_rational_halfspaces hC
  have halfCert (a : QVec d) :
      HasConeFormula {x : QVec d | 0 ≤ dotQ a x} :=
    ⟨.half a, fun _ => Iff.rfl⟩
  obtain ⟨q, hq⟩ := m45_all E (fun a x => 0 ≤ dotQ a x) halfCert
  obtain ⟨p, hp⟩ := hP
  refine ⟨.conj p q, fun x => ?_⟩
  exact (hmem x).trans (and_congr (hp x) ((hE x).trans (hq x)))

private theorem m45_dot_add_right (b x y : QVec d) :
    dotQ b (x + y) = dotQ b x + dotQ b y := by
  simp only [dotQ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem m45_formula_rows (p : ConeFormula d) :
    ∃ A : Finset (QVec d), ∀ x y : QVec d,
      (∀ b ∈ A, (0 ≤ dotQ b x ↔ 0 ≤ dotQ b y)) →
      (p.Holds x ↔ p.Holds y) := by
  classical
  induction p with
  | half a =>
      exact ⟨{a}, fun x y h => h a (Finset.mem_singleton_self a)⟩
  | neg p ih =>
      obtain ⟨A, hA⟩ := ih
      exact ⟨A, fun x y h => not_congr (hA x y h)⟩
  | conj p q ihp ihq =>
      obtain ⟨A, hA⟩ := ihp
      obtain ⟨B, hB⟩ := ihq
      refine ⟨A ∪ B, ?_⟩
      intro x y h
      exact and_congr
        (hA x y (fun b hb => h b (Finset.mem_union.mpr (Or.inl hb))))
        (hB x y (fun b hb => h b (Finset.mem_union.mpr (Or.inr hb))))

private theorem m45_weak_rows_generators (E : Finset (QVec d)) :
    ∃ G : Finset (QVec d), ∀ x : QVec d,
      x ∈ coneSpan (G : Set (QVec d)) ↔ ∀ b ∈ E, 0 ≤ dotQ b x := by
  let K : RatCone d :=
    { carrier := {x | ∀ b ∈ E, 0 ≤ dotQ b x}
      zero_mem' := by
        intro b _
        simp [MinkowskiWeylAux.dotQ_zero_right]
      add_mem' := by
        intro x y hx hy b hb
        rw [m45_dot_add_right]
        exact add_nonneg (hx b hb) (hy b hb)
      smul_mem := by
        intro t x ht hx b hb
        rw [MinkowskiWeylAux.dotQ_smul_right]
        exact mul_nonneg ht (hx b hb) }
  obtain ⟨F, hF⟩ := MinkowskiWeylAux.clear_halfspace_denominators E
  have hK : K.FG := (fgCone_iff_finite_halfspaces K).2 ⟨F, hF⟩
  obtain ⟨G, hG⟩ := hK
  refine ⟨G, fun x => ?_⟩
  rw [hG]
  exact Iff.rfl

private theorem m45_perturbation_mem_closure (C : RatCone d) (x y : QVec d)
    (h : ∀ t : ℚ, 0 < t → x + t • y ∈ C) :
    x ∈ C.topologicalClosure := by
  let T : Set ℚ :=
    (fun t : ℚ => x + t • y) ⁻¹' closure (C : Set (QVec d))
  have hf : Continuous (fun t : ℚ => x + t • y) := by
    -- CHECK: Continuous.smul with the product topology on QVec d.
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hT : IsClosed T := isClosed_closure.preimage hf
  have hsub : Set.Ioi (0 : ℚ) ⊆ T := by
    intro t ht
    exact subset_closure (h t ht)
  have h0 : (0 : ℚ) ∈ closure (Set.Ioi (0 : ℚ)) := by
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr (le_refl (0 : ℚ))
  have hx := closure_minimal hsub hT h0
  change x + (0 : ℚ) • y ∈ closure (C : Set (QVec d)) at hx
  exact (RatCone.mem_topologicalClosure C x).2 (by simpa using hx)

/-- Lemma 4.4, M4.5, risk 5.6. Closure is taken inside `QVec d`. -/
theorem definableCone_closure_fg {C : RatCone d} (hC : RatDefinableCone C) :
    C.topologicalClosure.FG := by
  classical
  obtain ⟨p, hp⟩ := hC
  obtain ⟨A, hA⟩ := m45_formula_rows p
  let I := ↥A
  let row (s : I → Bool) (i : I) : QVec d :=
    if s i = true then i.1 else -i.1
  have presentations (s : I → Bool) :
      ∃ G : Finset (QVec d), ∀ x : QVec d,
        x ∈ coneSpan (G : Set (QVec d)) ↔
          ∀ i : I, 0 ≤ dotQ (row s i) x := by
    obtain ⟨G, hG⟩ :=
      m45_weak_rows_generators (Finset.univ.image (row s))
    refine ⟨G, fun x => (hG x).trans ?_⟩
    constructor
    · intro h i
      exact h (row s i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · intro h b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact h i
  choose G hG using presentations
  let B : Finset (QVec d) :=
    (Finset.univ.biUnion G).filter (fun g => g ∈ C.topologicalClosure)
  have cover : (C : Set (QVec d)) ⊆ coneSpan (B : Set (QVec d)) := by
    intro y hy
    let s : I → Bool := fun i => decide (0 ≤ dotQ i.1 y)
    have hyG : y ∈ coneSpan (G s : Set (QVec d)) := by
      apply (hG s y).2
      intro i
      by_cases hi : 0 ≤ dotQ i.1 y
      · simpa [row, s, hi] using hi
      · simpa [row, s, hi, MinkowskiWeylAux.dotQ_neg_left] using
          (le_of_lt (lt_of_not_ge hi))
    have into : coneSpan (G s : Set (QVec d)) ≤ C.topologicalClosure := by
      intro x hx
      apply m45_perturbation_mem_closure C x y
      intro t ht
      apply (hp _).2
      refine (hA y (x + t • y) ?_).mp ((hp y).1 hy)
      intro b hb
      have hxi := (hG s x).1 hx (⟨b, hb⟩ : I)
      rw [m45_dot_add_right, MinkowskiWeylAux.dotQ_smul_right]
      by_cases hby : 0 ≤ dotQ b y
      · have hbx : 0 ≤ dotQ b x := by
          simpa [row, s, hby] using hxi
        exact iff_of_true hby (add_nonneg hbx (mul_nonneg ht.le hby))
      · have hbx : dotQ b x ≤ 0 := by
          simpa [row, s, hby, MinkowskiWeylAux.dotQ_neg_left] using hxi
        have hneg : t * dotQ b y < 0 :=
          mul_neg_of_pos_of_neg ht (lt_of_not_ge hby)
        exact iff_of_false hby
          (not_le.mpr (add_neg_of_nonpos_of_neg hbx hneg))
    have hsub : (G s : Set (QVec d)) ⊆ (B : Set (QVec d)) := by
      intro g hg
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hg⟩,
        into (subset_coneSpan (G s : Set (QVec d)) hg)⟩
    exact coneSpan_mono hsub hyG
  refine ⟨B, le_antisymm (coneSpan_le.2 ?_) ?_⟩
  · intro g hg
    exact (Finset.mem_filter.mp hg).2
  · have hfg : (coneSpan (B : Set (QVec d))).FG := ⟨B, rfl⟩
    exact closure_minimal cover (fg_cone_closed hfg)

/-- Lemma 4.4, M4.5. Intersect the closed cone with the actual group hull. -/
theorem closedLin_fg {P : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) : (closedLin P).FG := by
  have heq :
      closedLin P =
        latticeConeIntersection (groupHull P) (coneOf P).topologicalClosure := by
    apply SetLike.ext
    intro z
    rfl
  rw [heq]
  exact group_inter_fgCone_fg (groupHull P) (definableCone_closure_fg hP)

private theorem m45_mem_union {k : ℕ}
    (a : Fin k → ZVec d) (D : Fin k → AddSubmonoid (ZVec d))
    (x : ZVec d) :
    x ∈ (⋃ i, ({a i} + (D i : Set (ZVec d)))) ↔
      ∃ i : Fin k, ∃ q ∈ D i, a i + q = x := by
  rw [Set.mem_iUnion]
  apply exists_congr
  intro i
  constructor
  · rintro ⟨b, hb, q, hq, he⟩
    have hb' : b = a i := hb
    exact ⟨q, hq, by simpa only [hb'] using he⟩
  · rintro ⟨q, hq, he⟩
    exact ⟨a i, rfl, q, hq, he⟩

private theorem m45_exists_piece {k : ℕ} (P : AddSubmonoid (ZVec d))
    (a : Fin k → ZVec d) (D : Fin k → AddSubmonoid (ZVec d))
    (h : (P : Set (ZVec d)) = ⋃ i, ({a i} + (D i : Set (ZVec d))))
    (x : QVec d) (hx : x ∈ coneOf P) :
    ∃ (i : Fin k) (t : ℚ) (v : QVec d),
      0 < t ∧ v ∈ coneOf (D i) ∧ x = t • zToQ (a i) + v := by
  obtain ⟨n, hn, p, hp, he⟩ := (mem_coneOf_iff P x).1 hx
  have hpU : p ∈ (⋃ i, ({a i} + (D i : Set (ZVec d)))) := by
    rw [← h]
    exact hp
  obtain ⟨i, q, hq, hsum⟩ := (m45_mem_union a D p).1 hpU
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
  refine ⟨i, (n : ℚ)⁻¹, (n : ℚ)⁻¹ • zToQ q, inv_pos.mpr hnq,
    (coneOf (D i)).smul_mem (inv_pos.mpr hnq).le (zToQ_mem_coneOf hq), ?_⟩
  calc
    x = (n : ℚ)⁻¹ • zToQ p := by
      rw [← he, smul_smul, inv_mul_cancel₀ hnq.ne', one_smul]
    _ = (n : ℚ)⁻¹ • zToQ (a i) + (n : ℚ)⁻¹ • zToQ q := by
      rw [← hsum, map_add, smul_add]

/-- Lemma 4.5, M4.5, risk 5.2. A positive rational multiple of a
fixed base plus a direction of its component describes a cone piece. -/
theorem coneOf_periodic_union {k : ℕ} (P : AddSubmonoid (ZVec d))
    (a : Fin k → ZVec d) (D : Fin k → AddSubmonoid (ZVec d))
    (h : (P : Set (ZVec d)) = ⋃ i, ({a i} + (D i : Set (ZVec d)))) :
    ∀ x, x ∈ coneOf P ↔ x = 0 ∨
      ∃ (i : Fin k) (t : ℚ) (v : QVec d),
        0 < t ∧ v ∈ coneOf (D i) ∧ x = t • zToQ (a i) + v := by
  intro x
  constructor
  · intro hx
    exact Or.inr (m45_exists_piece P a D h x hx)
  · rintro (rfl | ⟨i, t, v, ht, hv, rfl⟩)
    · exact (coneOf P).zero_mem
    · have piece (q : ZVec d) (hq : q ∈ D i) : a i + q ∈ P := by
        change a i + q ∈ (P : Set (ZVec d))
        rw [h]
        exact (m45_mem_union a D _).2 ⟨i, q, hq, rfl⟩
      have ha : a i ∈ P := by simpa using piece 0 (D i).zero_mem
      let w : QVec d := t⁻¹ • v
      have hw : w ∈ coneOf (D i) :=
        (coneOf (D i)).smul_mem (inv_pos.mpr ht).le hv
      obtain ⟨n, hn, q, hq, he⟩ := (mem_coneOf_iff (D i) w).1 hw
      have hsum : n • a i + q ∈ P := by
        cases n with
        | zero => omega
        | succ m =>
            rw [succ_nsmul, add_assoc]
            exact P.add_mem (P.nsmul_mem ha m) (piece q hq)
      have hbase : zToQ (a i) + w ∈ coneOf P := by
        apply (mem_coneOf_iff P _).2
        refine ⟨n, hn, n • a i + q, hsum, ?_⟩
        rw [smul_add, he, map_add, zToQ_nsmul]
      have hfin := (coneOf P).smul_mem ht.le hbase
      simp only [smul_add, w, smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hfin
      exact hfin

private theorem m45_dot_append_one (c : ℚ) (a : QVec d)
    (u : QVec 1) (x : QVec d) :
    dotQ (Fin.append (fun _ : Fin 1 => c) a) (Fin.append u x) =
      c * u 0 + dotQ a x := by
  unfold dotQ
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_one]

private theorem m45_shift_formula (b : QVec d) (p : ConeFormula d) :
    ∃ q : ConeFormula (1 + d), ∀ (u : QVec 1) (x : QVec d),
      q.Holds (Fin.append u x) ↔ p.Holds (x - u 0 • b) := by
  induction p with
  | half a =>
      refine ⟨.half (Fin.append (fun _ : Fin 1 => -dotQ a b) a), ?_⟩
      intro u x
      change
        (0 ≤ dotQ (Fin.append (fun _ : Fin 1 => -dotQ a b) a)
          (Fin.append u x)) ↔ 0 ≤ dotQ a (x - u 0 • b)
      have hsub : dotQ a (x - u 0 • b) =
          dotQ a x - dotQ a (u 0 • b) := by
        simp only [dotQ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [m45_dot_append_one, hsub, MinkowskiWeylAux.dotQ_smul_right]
      rw [show -dotQ a b * u 0 + dotQ a x =
        dotQ a x - u 0 * dotQ a b by ring]
  | neg p ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨.neg q, fun u x => not_congr (hq u x)⟩
  | conj p q ihp ihq =>
      obtain ⟨r, hr⟩ := ihp
      obtain ⟨s, hs⟩ := ihq
      exact ⟨.conj r s, fun u x => and_congr (hr u x) (hs u x)⟩

private theorem m45_piece_formula (b : QVec d) {V : Set (QVec d)}
    (hV : HasConeFormula V) :
    HasConeFormula {x : QVec d | ∃ t : ℚ, 0 < t ∧ x - t • b ∈ V} := by
  obtain ⟨p, hp⟩ := hV
  obtain ⟨q, hq⟩ := m45_shift_formula b p
  let n : QVec (1 + d) :=
    Fin.append (fun _ : Fin 1 => (-1 : ℚ)) (0 : QVec d)
  let r : ConeFormula (1 + d) := .conj (.neg (.half n)) q
  let S : Set (QVec (1 + d)) := {z | r.Holds z}
  have hS : HasConeFormula S := ⟨r, fun _ => Iff.rfl⟩
  have happ (u : QVec 1) (x : QVec d) :
      Fin.append u x ∈ S ↔ 0 < u 0 ∧ x - u 0 • b ∈ V := by
    change
      ((¬ 0 ≤ dotQ (Fin.append (fun _ : Fin 1 => (-1 : ℚ)) (0 : QVec d))
        (Fin.append u x)) ∧ q.Holds (Fin.append u x)) ↔ _
    rw [m45_dot_append_one, MinkowskiWeylAux.dotQ_zero_left, hq u x,
      ← hp (x - u 0 • b)]
    simp
  obtain ⟨f, hf⟩ := hasConeFormula_project (d := 1) (e := d) hS
  refine ⟨f, fun x => Iff.trans ?_ (hf x)⟩
  change (∃ t : ℚ, 0 < t ∧ x - t • b ∈ V) ↔
    ∃ u : QVec 1, Fin.append u x ∈ S
  constructor
  · rintro ⟨t, ht, hv⟩
    exact ⟨fun _ => t, (happ (fun _ => t) x).2 ⟨ht, hv⟩⟩
  · rintro ⟨u, hu⟩
    exact ⟨u 0, (happ u x).1 hu⟩

private theorem m45_finite_union_formula {ι : Type*}
    (S : ι → Set (QVec d)) (hS : ∀ i, HasConeFormula (S i))
    (s : Finset ι) :
    HasConeFormula {x : QVec d | ∃ i ∈ s, x ∈ S i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨.neg (.half 0), ?_⟩
      intro x
      change (∃ i ∈ (∅ : Finset ι), x ∈ S i) ↔ ¬ 0 ≤ dotQ 0 x
      simp [MinkowskiWeylAux.dotQ_zero_left]
  | @insert i s hi ih =>
      obtain ⟨p, hp⟩ := hS i
      obtain ⟨q, hq⟩ := ih
      refine ⟨.neg (.conj (.neg p) (.neg q)), ?_⟩
      intro x
      have hqx : (∃ j ∈ s, x ∈ S j) ↔ q.Holds x := hq x
      change (∃ j ∈ insert i s, x ∈ S j) ↔
        ¬ (¬ p.Holds x ∧ ¬ q.Holds x)
      rw [Finset.exists_mem_insert, hp x, hqx]
      tauto

/-- Lemma 4.5, M4.5, risk 5.2. Apply elimination to the cone pieces. -/
theorem almostSemilinear_periodic_asymptoticallyDefinable
    (P : AddSubmonoid (ZVec d)) (h : AlmostSemilinear (P : Set (ZVec d))) :
    AsymptoticallyDefinable P := by
  obtain ⟨k, a, D, hD, hP⟩ := h
  let S (i : Fin k) : Set (QVec d) :=
    {x | ∃ t : ℚ, 0 < t ∧ x - t • zToQ (a i) ∈ coneOf (D i)}
  have hS (i : Fin k) : HasConeFormula (S i) :=
    m45_piece_formula (zToQ (a i)) (V := (coneOf (D i) : Set (QVec d))) (hD i)
  obtain ⟨p, hp⟩ := m45_finite_union_formula S hS Finset.univ
  refine ⟨p, fun x => Iff.trans ?_ (hp x)⟩
  change x ∈ coneOf P ↔ ∃ i ∈ (Finset.univ : Finset (Fin k)), x ∈ S i
  constructor
  · intro hx
    obtain ⟨i, t, v, ht, hv, he⟩ := m45_exists_piece P a D hP x hx
    refine ⟨i, Finset.mem_univ i, t, ht, ?_⟩
    have he' : x - t • zToQ (a i) = v := by
      rw [he]
      abel
    rwa [he']
  · rintro ⟨i, _, t, ht, hv⟩
    apply (coneOf_periodic_union P a D hP x).2
    exact Or.inr ⟨i, t, x - t • zToQ (a i), ht, hv, by abel⟩

/-- Lemma 4.6 transfer, M4.5. Images act separately on bases and periods. -/
theorem AlmostSemilinear.image_addMonoidHom {S : Set (ZVec d)}
    (h : AlmostSemilinear S) (f : ZVec d →+ ZVec e) :
    AlmostSemilinear (f '' S) := by
  obtain ⟨k, a, D, hD, hS⟩ := h
  refine ⟨k, fun i => f (a i), fun i => (D i).map f,
    fun i => asymptoticallyDefinable_map (hD i) f, ?_⟩
  rw [hS]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, q, hq, rfl⟩ := (m45_mem_union a D x).1 hx
    apply (m45_mem_union (fun j => f (a j)) (fun j => (D j).map f) _).2
    exact ⟨i, f q, ⟨q, hq, rfl⟩, (map_add f (a i) q).symm⟩
  · intro hy
    obtain ⟨i, r, hr, he⟩ :=
      (m45_mem_union (fun j => f (a j)) (fun j => (D j).map f) y).1 hy
    change ∃ q ∈ D i, f q = r at hr
    obtain ⟨q, hq, rfl⟩ := hr
    exact ⟨a i + q, (m45_mem_union a D _).2 ⟨i, q, hq, rfl⟩,
      (map_add f (a i) q).trans he⟩

/-- Lemma 4.10 transfer, M4.5. Bases may be translated by signed vectors. -/
theorem AlmostSemilinear.translate {S : Set (ZVec d)}
    (h : AlmostSemilinear S) (a : ZVec d) :
    AlmostSemilinear ((fun x => a + x) '' S) := by
  obtain ⟨k, b, D, hD, hS⟩ := h
  refine ⟨k, fun i => a + b i, D, hD, ?_⟩
  rw [hS]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, q, hq, rfl⟩ := (m45_mem_union b D x).1 hx
    apply (m45_mem_union (fun j => a + b j) D _).2
    exact ⟨i, q, hq, add_assoc a (b i) q⟩
  · intro hy
    obtain ⟨i, q, hq, he⟩ := (m45_mem_union (fun j => a + b j) D y).1 hy
    exact ⟨b i + q, (m45_mem_union b D _).2 ⟨i, q, hq, rfl⟩,
      (add_assoc a (b i) q).symm.trans he⟩

def Center (P : AddSubmonoid (ZVec d)) : Set (ZVec d) :=
  {v | ∀ g ∈ groupHull P, ∃ r : ℕ, ∀ n : ℕ, g + (r + n) • v ∈ P}

def PositiveSpanningCombinations (P : AddSubmonoid (ZVec d)) : Set (ZVec d) :=
  {v | v ∈ groupHull P ∧
    ∃ (k : ℕ) (p : Fin k → ZVec d) (a : Fin k → ℚ),
      (∀ i, p i ∈ P) ∧ (∀ i, 0 < a i) ∧
      Submodule.span ℚ (Set.range (fun i => zToQ (p i))) = (coneOf P).span ∧
      zToQ v = ∑ i, a i • zToQ (p i)}

private theorem center_unscale {x y : QVec d} {n : ℕ}
    (hn : 0 < n) (h : (n : ℚ) • x = y) :
    x = (n : ℚ)⁻¹ • y := by
  have hn' : (n : ℚ) ≠ 0 := by positivity
  rw [← h, smul_smul, inv_mul_cancel₀ hn', one_smul]

private theorem center_spanning_family (P : AddSubmonoid (ZVec d)) :
    ∃ (k : ℕ) (p : Fin k → ZVec d),
      (∀ i, p i ∈ P) ∧
      Submodule.span ℚ (Set.range (fun i => zToQ (p i))) =
        (coneOf P).span := by
  classical
  let S : Set (QVec d) := coneOf P
  have hfg : (Submodule.span ℚ S).FG := IsNoetherian.noetherian _
  -- CHECK: Submodule.fg_span_iff_fg_span_finset_subset
  obtain ⟨s, hs, he⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := ℚ) S).mp hfg
  obtain ⟨k, b, hb⟩ := MinkowskiWeylAux.finset_range s
  have hmem (i : Fin k) : b i ∈ coneOf P := by
    apply hs
    rw [← hb]
    exact ⟨i, rfl⟩
  choose n hn p hp hscale using
    fun i => (mem_coneOf_iff P (b i)).mp (hmem i)
  have hspan : (coneOf P).span = Submodule.span ℚ (Set.range b) := by
    change Submodule.span ℚ S = _
    rw [hb]
    exact he
  refine ⟨k, p, hp, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (zToQ_mem_coneOf (hp i))
  · rw [hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [center_unscale (hn i) (hscale i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem center_group_difference {P : AddSubmonoid (ZVec d)}
    {g : ZVec d} (hg : g ∈ groupHull P) :
    ∃ u ∈ P, ∃ t ∈ P, g = u - t := by
  let G : AddSubgroup (ZVec d) :=
    { carrier := {x | ∃ u ∈ P, ∃ t ∈ P, x = u - t}
      zero_mem' := ⟨0, P.zero_mem, 0, P.zero_mem, by simp⟩
      add_mem' := by
        rintro x y ⟨u, hu, t, ht, rfl⟩ ⟨v, hv, s, hs, rfl⟩
        exact ⟨u + v, P.add_mem hu hv, t + s, P.add_mem ht hs, by abel⟩
      neg_mem' := by
        rintro x ⟨u, hu, t, ht, rfl⟩
        exact ⟨t, ht, u, hu, by abel⟩ }
  have hle : groupHull P ≤ G := by
    apply (AddSubgroup.closure_le G).mpr
    intro x hx
    exact ⟨x, hx, 0, P.zero_mem, by simp⟩
  exact hle hg

private theorem center_positive_cons {P : AddSubmonoid (ZVec d)}
    {k : ℕ} {p : Fin k → ZVec d} {a : Fin k → ℚ}
    {t v : ZVec d} {b : ℚ}
    (hv : v ∈ groupHull P) (ht : t ∈ P) (hb : 0 < b)
    (hp : ∀ i, p i ∈ P) (ha : ∀ i, 0 < a i)
    (hs : Submodule.span ℚ (Set.range (fun i => zToQ (p i))) =
      (coneOf P).span)
    (he : zToQ v = b • zToQ t + ∑ i, a i • zToQ (p i)) :
    v ∈ PositiveSpanningCombinations P := by
  classical
  let f : Fin (k + 1) → ZVec d := Fin.cons t p
  let c : Fin (k + 1) → ℚ := Fin.cons b a
  have hf : ∀ i, f i ∈ P := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [f] using ht
    · simpa [f] using hp j
  refine ⟨hv, k + 1, f, c, hf, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [c] using hb
    · simpa [c] using ha j
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (zToQ_mem_coneOf (hf i))
    · rw [← hs]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, by simp [f]⟩
  · rw [Fin.sum_univ_succ]
    simpa only [c, f, Fin.cons_zero, Fin.cons_succ] using he

private theorem center_cone_multiple {P : AddSubmonoid (ZVec d)}
    {x : ZVec d} (hx : zToQ x ∈ coneOf P) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ P := by
  obtain ⟨n, hn, p, hp, he⟩ := (mem_coneOf_iff P _).mp hx
  have h : n • x = p := zToQ_injective ((zToQ_nsmul n x).trans he)
  exact ⟨n, hn, h.symm ▸ hp⟩

private theorem center_absorb_period {P : AddSubmonoid (ZVec d)}
    {k : ℕ} {p : Fin k → ZVec d} {a : Fin k → ℚ} {w : ZVec d}
    (hp : ∀ i, p i ∈ P) (ha : ∀ i, 0 < a i)
    (hs : Submodule.span ℚ (Set.range (fun i => zToQ (p i))) =
      (coneOf P).span)
    (hw : zToQ w = ∑ i, a i • zToQ (p i))
    {t : ZVec d} (ht : t ∈ P) :
    ∃ r : ℕ, r • w - t ∈ P := by
  classical
  have hspan : zToQ t ∈ Submodule.span ℚ
      (Set.range (fun i => zToQ (p i))) := by
    rw [hs]
    exact Submodule.subset_span (zToQ_mem_coneOf ht)
  -- CHECK: Submodule.mem_span_range_iff_exists_fun
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hspan
  have hbound (i : Fin k) : ∃ m : ℕ, b i / a i < (m : ℚ) :=
    exists_nat_gt _
  choose m hm using hbound
  let M := ∑ i, m i
  have hcoeff (i : Fin k) : 0 ≤ (M : ℚ) * a i - b i := by
    have hi : m i ≤ M :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    have hi' : (m i : ℚ) ≤ (M : ℚ) := by exact_mod_cast hi
    exact sub_nonneg.mpr ((div_le_iff₀ (ha i)).mp ((hm i).le.trans hi'))
  have hcone : zToQ (M • w - t) ∈ coneOf P := by
    rw [map_sub, zToQ_nsmul, hw, ← hb, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    apply MinkowskiWeylAux.cone_sum_mem
    intro i
    rw [smul_smul, ← sub_smul]
    exact (coneOf P).smul_mem (hcoeff i) (zToQ_mem_coneOf (hp i))
  obtain ⟨n, hn, hmem⟩ := center_cone_multiple hcone
  cases n with
  | zero => omega
  | succ j =>
    refine ⟨(j + 1) * M, ?_⟩
    have h := P.add_mem hmem (P.nsmul_mem ht j)
    have he : (j + 1) • (M • w - t) + j • t =
        ((j + 1) * M) • w - t := by
      rw [mul_smul, nsmul_sub]
      simp only [add_nsmul, one_nsmul]
      abel
    exact he ▸ h

private theorem center_of_multiple {P : AddSubmonoid (ZVec d)}
    {v : ZVec d} {N : ℕ} (hN : 0 < N) (hv : v ∈ groupHull P)
    (hw : N • v ∈ Center P) : v ∈ Center P := by
  classical
  intro g hg
  have hres (i : Fin N) :
      ∃ r : ℕ, ∀ t : ℕ, (g + i.val • v) + (r + t) • (N • v) ∈ P :=
    hw _ ((groupHull P).add_mem hg ((groupHull P).nsmul_mem hv i.val))
  choose r hr using hres
  let R := ∑ i, r i
  refine ⟨R * N, ?_⟩
  intro n
  let i : Fin N := ⟨n % N, Nat.mod_lt n hN⟩
  have hi : r i ≤ R :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (r j)) (Finset.mem_univ i)
  have h := hr i (R - r i + n / N)
  have he : r i + (R - r i + n / N) = R + n / N := by omega
  have hcount : i.val + (R + n / N) * N = R * N + n := by
    change n % N + (R + n / N) * N = R * N + n
    rw [Nat.add_mul]
    have hdiv := Nat.mod_add_div n N
    rw [Nat.mul_comm N (n / N)] at hdiv
    omega
  rw [he, ← mul_smul, add_assoc, ← add_nsmul, hcount] at h
  exact h

/-- Lemma 4.8, M4.5. Empty spanning families are allowed in rank zero. -/
theorem center_eq_positive_spanning (P : AddSubmonoid (ZVec d)) :
    Center P = PositiveSpanningCombinations P := by
  classical
  apply Set.ext
  intro v
  constructor
  · intro hv
    obtain ⟨l, hl⟩ := hv 0 (groupHull P).zero_mem
    have hl₀ : l • v ∈ P := by simpa using hl 0
    have hl₁ : l • v + v ∈ P := by
      have h1 := hl 1
      rwa [zero_add, add_nsmul, one_nsmul] at h1
    have hvg : v ∈ groupHull P := by
      simpa using (groupHull P).sub_mem
        (mem_groupHull_of_mem hl₁) (mem_groupHull_of_mem hl₀)
    obtain ⟨k, p, hp, hs⟩ := center_spanning_family P
    let s := ∑ i, p i
    have hsP : s ∈ P := P.sum_mem (fun i _ => hp i)
    obtain ⟨r, hr⟩ := hv (-s) ((groupHull P).neg_mem (mem_groupHull_of_mem hsP))
    let t := (r + 1) • v - s
    have ht : t ∈ P := by
      simpa only [t, sub_eq_add_neg, add_comm] using hr 1
    let b := (((r + 1 : ℕ) : ℚ))⁻¹
    have hb : 0 < b := by dsimp [b]; positivity
    have he : ((r + 1 : ℕ) : ℚ) • zToQ v =
        zToQ t + ∑ i, zToQ (p i) := by
      change _ = zToQ ((r + 1) • v - s) + _
      rw [map_sub, zToQ_nsmul]
      simp [s, map_sum]
    apply center_positive_cons (p := p) (a := fun _ => b)
      hvg ht hb hp (fun _ => hb) hs
    have h := center_unscale (Nat.succ_pos r) he
    simpa only [b, smul_add, Finset.smul_sum] using h
  · rintro ⟨hvg, k, p, a, hp, ha, hs, he⟩
    have hcone : zToQ v ∈ coneOf P := by
      rw [he]
      exact MinkowskiWeylAux.cone_sum_mem _ _
        (fun i => (coneOf P).smul_mem (ha i).le (zToQ_mem_coneOf (hp i)))
    obtain ⟨N, hN, hw⟩ := center_cone_multiple hcone
    apply center_of_multiple hN hvg
    have hN' : 0 < (N : ℚ) := by exact_mod_cast hN
    have hrep : zToQ (N • v) = ∑ i, ((N : ℚ) * a i) • zToQ (p i) := by
      rw [zToQ_nsmul, he, Finset.smul_sum]
      simp only [smul_smul]
    intro g hg
    obtain ⟨u, hu, t, ht, hdiff⟩ := center_group_difference hg
    obtain ⟨r, hr⟩ := center_absorb_period hp
      (fun i => mul_pos hN' (ha i)) hs hrep ht
    refine ⟨r, ?_⟩
    intro n
    have h := P.add_mem (P.add_mem hu hr) (P.nsmul_mem hw n)
    have heq : u + (r • (N • v) - t) + n • (N • v) =
        g + (r + n) • (N • v) := by
      rw [hdiff, add_nsmul]
      abel
    exact heq ▸ h

/-- Lemma 4.9, M4.5, risk 5.6. A positive spanning presentation absorbs
small perturbations in its span, even with redundant columns. -/
theorem positive_coefficients_open_in_span {k : ℕ} (p : Fin k → QVec d)
    (a : Fin k → ℚ) (ha : ∀ i, 0 < a i) :
    ∃ U : Set (QVec d), IsOpen U ∧ (∑ i, a i • p i) ∈ U ∧
      ∀ x ∈ U, x ∈ Submodule.span ℚ (Set.range p) →
        ∃ c : Fin k → ℚ, (∀ i, 0 < c i) ∧ x = ∑ i, c i • p i := by
  classical
  let L : QVec k →ₗ[ℚ] QVec d := Fintype.linearCombination ℚ p
  have hspan : L.range = Submodule.span ℚ (Set.range p) :=
    Fintype.range_linearCombination ℚ p
  have htop : L.rangeRestrict.range = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨c, hc⟩ := y.property
    exact ⟨c, Subtype.ext hc⟩
  -- CHECK: LinearMap.exists_rightInverse_of_surjective, LinearMap.exists_extend
  obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective htop
  obtain ⟨T, hT⟩ := s.exists_extend
  have hsection (y : QVec d) (hy : y ∈ L.range) : L (T y) = y := by
    let z : L.range := ⟨y, hy⟩
    have h₁ : T y = s z := LinearMap.congr_fun hT z
    have h₂ : L.rangeRestrict (s z) = z := LinearMap.congr_fun hs z
    rw [h₁]
    exact congrArg Subtype.val h₂
  -- CHECK: IsModuleTopology.continuous_of_linearMap
  have hcont : Continuous T := IsModuleTopology.continuous_of_linearMap T
  let U : Set (QVec d) :=
    ⋂ i : Fin k, {x | 0 < a i + T (x - L a) i}
  refine ⟨U, ?_, ?_, ?_⟩
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    exact continuous_const.add
      ((continuous_apply i).comp (hcont.comp (continuous_id.sub continuous_const)))
  · change L a ∈ U
    apply Set.mem_iInter.mpr
    intro i
    change 0 < a i + T (L a - L a) i
    simpa using ha i
  · intro x hx hxs
    have hxr : x ∈ L.range := hspan.symm ▸ hxs
    have hd : x - L a ∈ L.range := L.range.sub_mem hxr ⟨a, rfl⟩
    refine ⟨a + T (x - L a), ?_, ?_⟩
    · intro i
      exact Set.mem_iInter.mp hx i
    · change x = L (a + T (x - L a))
      rw [map_add, hsection _ hd]
      abel

private theorem center_group_mem_span {P : AddSubmonoid (ZVec d)}
    {g : ZVec d} (hg : g ∈ groupHull P) : zToQ g ∈ (coneOf P).span := by
  obtain ⟨u, hu, t, ht, rfl⟩ := center_group_difference hg
  rw [map_sub]
  exact (coneOf P).span.sub_mem
    (Submodule.subset_span (zToQ_mem_coneOf hu))
    (Submodule.subset_span (zToQ_mem_coneOf ht))

/-- Lemma 4.9, M4.5. The center is stable under closed linearization. -/
theorem center_add_closedLin (P : AddSubmonoid (ZVec d)) :
    Center P + (closedLin P : Set (ZVec d)) = Center P := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, q, hq, rfl⟩
    rw [center_eq_positive_spanning P] at hv ⊢
    obtain ⟨hvg, k, p, a, hp, ha, hs, he⟩ := hv
    obtain ⟨hqg, hqc⟩ := (mem_closedLin P q).mp hq
    obtain ⟨U, hU, hu, hcoeff⟩ :=
      positive_coefficients_open_in_span (fun i => zToQ (p i)) a ha
    have hvU : zToQ v ∈ U := he.symm ▸ hu
    let f : QVec d → QVec d := fun y => zToQ v + zToQ q - y
    have hf : Continuous f := continuous_const.sub continuous_id
    have hqU : zToQ q ∈ f ⁻¹' U := by
      change zToQ v + zToQ q - zToQ q ∈ U
      simpa using hvU
    obtain ⟨y, hyU, hyC⟩ :=
      mem_closure_iff.mp hqc (f ⁻¹' U) (hU.preimage hf) hqU
    have hfy : f y ∈ Submodule.span ℚ (Set.range (fun i => zToQ (p i))) := by
      rw [hs]
      exact (coneOf P).span.sub_mem
        ((coneOf P).span.add_mem (center_group_mem_span hvg)
          (center_group_mem_span hqg))
        (Submodule.subset_span hyC)
    obtain ⟨c, hc, hsum⟩ := hcoeff (f y) hyU hfy
    obtain ⟨n, hn, t, ht, hscale⟩ := (mem_coneOf_iff P y).mp hyC
    apply center_positive_cons (p := p) (a := c) (t := t) (b := (n : ℚ)⁻¹)
      ((groupHull P).add_mem hvg hqg) ht (by positivity) hp hc hs
    calc
      zToQ (v + q) = y + f y := by
        rw [map_add]
        dsimp [f]
        abel
      _ = (n : ℚ)⁻¹ • zToQ t + ∑ i, c i • zToQ (p i) :=
        congrArg₂ (· + ·) (center_unscale hn hscale) hsum
  · intro v hv
    exact ⟨v, hv, 0, (closedLin P).zero_mem, add_zero v⟩

/-- Lemma 4.7, M4.5. One shift works for every lattice offset and
every direction in the translated closed linearization. -/
theorem exists_center_translate (P : AddSubmonoid (ZVec d)) :
    ∃ p ∈ P, ∀ g ∈ groupHull P,
      ∀ x ∈ ({p} + (closedLin P : Set (ZVec d))),
        ∃ r : ℕ, ∀ n : ℕ, g + (r + n) • x ∈ P := by
  classical
  obtain ⟨k, b, hb, hs⟩ := center_spanning_family P
  let p := ∑ i, b i
  have hp : p ∈ P := P.sum_mem (fun i _ => hb i)
  have hc : p ∈ Center P := by
    rw [center_eq_positive_spanning P]
    refine ⟨mem_groupHull_of_mem hp, k, b, fun _ => 1, hb,
      fun _ => zero_lt_one, hs, ?_⟩
    simp [p, map_sum]
  refine ⟨p, hp, ?_⟩
  intro g hg x hx
  obtain ⟨u, hu, q, hq, he⟩ := hx
  have hup : u = p := hu
  subst u
  have hxc : x ∈ Center P := by
    rw [← center_add_closedLin P]
    exact ⟨p, hc, q, hq, he⟩
  exact hxc g hg

private theorem center_translated_ray_limit {Q : AddSubmonoid (ZVec d)}
    {a p : ZVec d} (h : ∀ n : ℕ, a + n • p ∈ Q) :
    zToQ p ∈ closure (coneOf Q : Set (QVec d)) := by
  let c : ℕ → ℚ := fun n => (((n + 1 : ℕ) : ℚ))⁻¹
  have hc : Filter.Tendsto c Filter.atTop (nhds 0) := by
    -- CHECK: tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [c, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℚ))
  have ha : Filter.Tendsto (fun _ : ℕ => zToQ a) Filter.atTop
      (nhds (zToQ a)) := tendsto_const_nhds
  have hp : Filter.Tendsto (fun _ : ℕ => zToQ p) Filter.atTop
      (nhds (zToQ p)) := tendsto_const_nhds
  have hlim : Filter.Tendsto (fun n => c n • zToQ a + zToQ p)
      Filter.atTop (nhds (zToQ p)) := by
    simpa only [zero_smul, zero_add] using (hc.smul ha).add hp
  apply isClosed_closure.mem_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro n
  apply subset_closure
  have hn : (((n + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have hc₀ : 0 ≤ c n := by dsimp [c]; positivity
  have hm : c n • zToQ (a + (n + 1) • p) ∈ coneOf Q :=
    (coneOf Q).smul_mem hc₀ (zToQ_mem_coneOf (h (n + 1)))
  simp only [map_add, zToQ_nsmul, smul_add, smul_smul, c,
    inv_mul_cancel₀ hn, one_smul] at hm
  exact hm

/-- Lemma 3.13, M4.5. A translated inclusion induces an unshifted
inclusion only after passing to closed linearizations. -/
theorem closedLin_le_of_translate {P Q : AddSubmonoid (ZVec d)}
    {a : ZVec d} (h : {a} + (P : Set (ZVec d)) ⊆ Q) :
    closedLin P ≤ closedLin Q := by
  have hshift (p : ZVec d) (hp : p ∈ P) : a + p ∈ Q :=
    h ⟨a, rfl, p, hp, rfl⟩
  have ha : a ∈ Q := by simpa using hshift 0 P.zero_mem
  have hgroup : groupHull P ≤ groupHull Q := by
    apply (AddSubgroup.closure_le (groupHull Q)).mpr
    intro p hp
    have hm := (groupHull Q).sub_mem
      (mem_groupHull_of_mem (hshift p hp)) (mem_groupHull_of_mem ha)
    simpa using hm
  have hcone : coneOf P ≤ (coneOf Q).topologicalClosure := by
    apply MinkowskiWeylAux.coneOf_le_of_mem
    intro p hp
    apply ((coneOf Q).mem_topologicalClosure _).mpr
    exact center_translated_ray_limit
      (a := a) (fun n => hshift (n • p) (P.nsmul_mem hp n))
  have hsub : (coneOf P : Set (QVec d)) ⊆ closure (coneOf Q : Set (QVec d)) :=
    fun _ hx => ((coneOf Q).mem_topologicalClosure _).mp (hcone hx)
  intro x hx
  obtain ⟨hxg, hxc⟩ := (mem_closedLin P x).mp hx
  exact (mem_closedLin Q x).mpr
    ⟨hgroup hxg, closure_minimal hsub isClosed_closure hxc⟩

end BvasReach.M4
