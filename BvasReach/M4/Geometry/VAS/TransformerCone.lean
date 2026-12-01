import BvasReach.M4.Geometry.VAS.Circulation
import BvasReach.M4.Asymptotic

/-! # Rational certificates for capacity and run transformers -/

noncomputable section

namespace BvasReach.M4.VAS

variable {d : ℕ} {A : List (ZVec d)}

/-- Edge variables come first, as required by `hasConeFormula_project`. -/
def liftedRegion {k : ℕ} (D : ProductionDescription d)
    (idx : EdgeIndex D.graph ≃ Fin k) : Set (QVec (k + (d + d))) :=
  {w | FlowWitness D
    (fun i => w (Fin.natAdd k (Fin.castAdd d i)))
    (fun j => w (Fin.natAdd k (Fin.natAdd d j)))
    (fun e => w (Fin.castAdd (d + d) (idx e)))}

private def m46t1Pred {n : ℕ} (P : QVec n → Prop) : Prop :=
  ∃ p : ConeFormula n, ∀ w, P w ↔ p.Holds w

private def m46t1Row {n : ℕ} (f : QVec n → ℚ) : Prop :=
  ∃ a : QVec n, ∀ w, dotQ a w = f w

open scoped BigOperators

private theorem m46t1_dot {n : ℕ} (a w : QVec n) :
    dotQ a w = ∑ j, a j * w j := by
  first
  | rfl
  | change (∑ j, w j * a j) = ∑ j, a j * w j
    simp only [mul_comm]

private theorem m46t1_and {n : ℕ} {P Q : QVec n → Prop}
    (hP : m46t1Pred P) (hQ : m46t1Pred Q) :
    m46t1Pred (fun w => P w ∧ Q w) := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  exact ⟨.conj p q, fun w => and_congr (hp w) (hq w)⟩

private theorem m46t1_not {n : ℕ} {P : QVec n → Prop}
    (hP : m46t1Pred P) : m46t1Pred (fun w => ¬ P w) := by
  obtain ⟨p, hp⟩ := hP
  exact ⟨.neg p, fun w => not_congr (hp w)⟩

private theorem m46t1_ball {ι : Type*} {n : ℕ} (s : Finset ι)
    (P : ι → QVec n → Prop) (hP : ∀ i, m46t1Pred (P i)) :
    m46t1Pred (fun w => ∀ i ∈ s, P i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨.half (fun _ => 0), ?_⟩
      intro w
      simp [ConeFormula.Holds, m46t1_dot]
  | insert i t hi ih =>
      simpa only [Finset.forall_mem_insert] using (m46t1_and (hP i) ih)

private theorem m46t1_all {ι : Type*} [Fintype ι] {n : ℕ}
    (P : ι → QVec n → Prop) (hP : ∀ i, m46t1Pred (P i)) :
    m46t1Pred (fun w => ∀ i, P i w) := by
  classical
  simpa using (m46t1_ball (Finset.univ : Finset ι) P hP)

private theorem m46t1_weight {n : ℕ} (i : Fin n) (c : ℚ) :
    m46t1Row (fun w : QVec n => w i * c) := by
  refine ⟨fun j => if j = i then c else 0, ?_⟩
  intro w
  simpa only [m46t1_dot, ite_mul, zero_mul, Fintype.sum_ite_eq'] using
    (mul_comm c (w i))

private theorem m46t1_coord {n : ℕ} (i : Fin n) :
    m46t1Row (fun w : QVec n => w i) := by
  simpa only [mul_one] using (m46t1_weight i 1)

private theorem m46t1_sub {n : ℕ} {f g : QVec n → ℚ}
    (hf : m46t1Row f) (hg : m46t1Row g) :
    m46t1Row (fun w => f w - g w) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun j => a j - b j, ?_⟩
  intro w
  show dotQ (fun j => a j - b j) w = f w - g w
  rw [← ha w, ← hb w]
  simp only [m46t1_dot, sub_mul, Finset.sum_sub_distrib]

private theorem m46t1_sum {ι : Type*} [Fintype ι] {n : ℕ}
    (f : ι → QVec n → ℚ) (hf : ∀ i, m46t1Row (f i)) :
    m46t1Row (fun w => ∑ i, f i w) := by
  classical
  have hex : ∀ i, ∃ a : QVec n, ∀ w, dotQ a w = f i w := hf
  choose a ha using hex
  refine ⟨fun j => ∑ i, a i j, ?_⟩
  intro w
  calc
    dotQ (fun j => ∑ i, a i j) w = ∑ j, ∑ i, a i j * w j := by
      simp only [m46t1_dot, Finset.sum_mul]
    _ = ∑ i, ∑ j, a i j * w j := Finset.sum_comm
    _ = ∑ i, f i w := by
      apply Finset.sum_congr rfl
      intro i _
      exact (m46t1_dot (a i) w).symm.trans (ha i w)

private theorem m46t1_eq {n : ℕ} {f g : QVec n → ℚ}
    (hf : m46t1Row f) (hg : m46t1Row g) :
    m46t1Pred (fun w => f w = g w) := by
  obtain ⟨a, ha⟩ := m46t1_sub hf hg
  obtain ⟨b, hb⟩ := m46t1_sub hg hf
  refine ⟨.conj (.half a) (.half b), ?_⟩
  intro w
  change f w = g w ↔ 0 ≤ dotQ a w ∧ 0 ≤ dotQ b w
  rw [ha w, hb w]
  constructor
  · intro h
    simp [h]
  · intro h
    exact le_antisymm (sub_nonneg.mp h.2) (sub_nonneg.mp h.1)

private theorem m46t1_nonneg {n : ℕ} (i : Fin n) :
    m46t1Pred (fun w : QVec n => 0 ≤ w i) := by
  obtain ⟨a, ha⟩ := m46t1_coord i
  refine ⟨.half a, ?_⟩
  intro w
  change 0 ≤ w i ↔ 0 ≤ dotQ a w
  rw [ha w]

private theorem m46t1_pos {n : ℕ} (i : Fin n) :
    m46t1Pred (fun w : QVec n => 0 < w i) := by
  obtain ⟨a, ha⟩ := m46t1_weight i (-1)
  refine ⟨.neg (.half a), ?_⟩
  intro w
  change 0 < w i ↔ ¬ 0 ≤ dotQ a w
  rw [ha w]
  simp [not_le]

private theorem m46t1_support {n : ℕ} (I : Finset (Fin d))
    (p : Fin d → Fin n) :
    m46t1Pred (fun w : QVec n => HasSupport I (fun i => w (p i))) := by
  refine m46t1_all (fun (i : Fin d) (w : QVec n) =>
    0 ≤ w (p i) ∧ (0 < w (p i) ↔ i ∈ I)) ?_
  intro i
  refine m46t1_and (m46t1_nonneg (p i)) ?_
  by_cases hi : i ∈ I
  · simpa only [hi, iff_true] using (m46t1_pos (p i))
  · simpa only [hi, iff_false] using (m46t1_not (m46t1_pos (p i)))

private theorem m46t1_balance {n : ℕ} (G : ProductionGraph d)
    (p : EdgeIndex G → Fin n) :
    m46t1Pred (fun w : QVec n => Balanced G (fun e => w (p e))) := by
  classical
  unfold Balanced
  refine m46t1_ball G.vertices _ ?_
  intro s
  refine m46t1_eq ?_ ?_
  · refine m46t1_sum (ι := EdgeIndex G) _ ?_
    intro e
    by_cases h : e.val.src = s
    · simpa only [if_pos h] using (m46t1_coord (p e))
    · simpa only [if_neg h, mul_zero] using (m46t1_weight (p e) 0)
  · refine m46t1_sum (ι := EdgeIndex G) _ ?_
    intro e
    by_cases h : e.val.dst = s
    · simpa only [if_pos h] using (m46t1_coord (p e))
    · simpa only [if_neg h, mul_zero] using (m46t1_weight (p e) 0)

private theorem m46t1_effect {n : ℕ} (G : ProductionGraph d)
    (p : EdgeIndex G → Fin n) (i : Fin d) :
    m46t1Row (fun w : QVec n => flowEffect G (fun e => w (p e)) i) := by
  exact m46t1_sum
    (fun (e : EdgeIndex G) (w : QVec n) => w (p e) * (e.val.act i : ℚ))
    (fun e => m46t1_weight (p e) (e.val.act i : ℚ))

/-- Leroux 2012 §5.3 and Corollary 5.16, plan §4. Support tests,
positivity, balance and displacement are finite homogeneous row tests. -/
theorem liftedRegion_formula {k : ℕ} (D : ProductionDescription d)
    (idx : EdgeIndex D.graph ≃ Fin k) : HasConeFormula (liftedRegion D idx) := by
  classical
  let u : Fin d → Fin (k + (d + d)) := fun i => Fin.natAdd k (Fin.castAdd d i)
  let v : Fin d → Fin (k + (d + d)) := fun i => Fin.natAdd k (Fin.natAdd d i)
  let p : EdgeIndex D.graph → Fin (k + (d + d)) :=
    fun e => Fin.castAdd (d + d) (idx e)
  change m46t1Pred (fun w : QVec (k + (d + d)) =>
    FlowWitness D (fun i => w (u i)) (fun i => w (v i)) (fun e => w (p e)))
  unfold FlowWitness
  refine m46t1_and (m46t1_support D.inputSupport u) ?_
  refine m46t1_and (m46t1_support D.outputSupport v) ?_
  refine m46t1_and (m46t1_all
    (fun (e : EdgeIndex D.graph) (w : QVec (k + (d + d))) => 0 < w (p e))
    (fun e => m46t1_pos (p e))) ?_
  refine m46t1_and (m46t1_balance D.graph p) ?_
  refine m46t1_all (ι := Fin d) _ ?_
  intro i
  exact m46t1_eq (m46t1_sub (m46t1_coord (v i)) (m46t1_coord (u i)))
    (m46t1_effect D.graph p i)

/-- Leroux 2012 Corollary 5.16, plan §4. Enumerate the edge set and
identify a region with the projection that forgets its flow variables. -/
theorem region_projection (D : ProductionDescription d) :
    ∃ (k : ℕ) (idx : EdgeIndex D.graph ≃ Fin k),
      region D = {z : QVec (d + d) |
        ∃ t : QVec k, Fin.append t z ∈ liftedRegion D idx} := by
  classical
  let k := Fintype.card (EdgeIndex D.graph)
  let idx : EdgeIndex D.graph ≃ Fin k := Fintype.equivFin _
  refine ⟨k, idx, Set.ext ?_⟩
  intro z
  constructor
  · rintro ⟨u, v, f, rfl, hf⟩
    refine ⟨fun j => f (idx.symm j), ?_⟩
    simpa only [liftedRegion, Set.mem_setOf_eq, Fin.append_left,
      Fin.append_right, Equiv.symm_apply_apply] using hf
  · rintro ⟨t, ht⟩
    refine ⟨fun i => z (Fin.castAdd d i), fun j => z (Fin.natAdd d j),
      fun e => t (idx e), ?_, ?_⟩
    · -- CHECK: Fin.append_castAdd_natAdd in the pinned tuple library.
      exact (Fin.append_castAdd_natAdd (f := z)).symm
    · simpa only [liftedRegion, Set.mem_setOf_eq, Fin.append_left,
        Fin.append_right] using ht

/-- Leroux 2012 Corollary 5.16, plan §4. Eliminate the edge variables. -/
theorem region_formula (D : ProductionDescription d) : HasConeFormula (region D) := by
  obtain ⟨k, idx, h⟩ := region_projection D
  rw [h]
  exact hasConeFormula_project (liftedRegion_formula D idx)

/-- Leroux 2012 Corollary 5.16, plan §4. Each piece is stable under
strictly positive scaling, including pieces with empty supports. -/
theorem region_smul_pos (D : ProductionDescription d) {z : QVec (d + d)}
    (hz : z ∈ region D) {t : ℚ} (ht : 0 < t) : t • z ∈ region D := by
  classical
  rcases hz with ⟨u, v, f, rfl, hw⟩
  rcases hw with ⟨hu, hv, hf, hb, he⟩
  have scaleSupport {I : Finset (Fin d)} {w : QVec d} (h : HasSupport I w) :
      HasSupport I (fun i => t * w i) := by
    intro i
    exact ⟨mul_nonneg ht.le (h i).1,
      (mul_pos_iff_of_pos_left ht).trans (h i).2⟩
  refine ⟨fun i => t * u i, fun i => t * v i, fun e => t * f e, ?_,
    scaleSupport hu, scaleSupport hv, fun e => mul_pos ht (hf e), ?_, ?_⟩
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Pi.smul_apply, smul_eq_mul, Fin.append_left, Fin.append_right]
  · intro s hs
    simpa only [Finset.mul_sum, mul_ite, mul_zero] using
      congrArg (fun q : ℚ => t * q) (hb s hs)
  · intro i
    change t * v i - t * u i = flowEffect D.graph (fun e => t * f e) i
    rw [← mul_sub, he i]
    simp only [flowEffect, Finset.mul_sum, mul_assoc]

/-- Leroux 2012 Corollary 5.16, plan §4. `mem_coneOf_iff` converts each
cone point to a scaled triple, and `region_realized` supplies the reverse
inclusion. The zero triple at `c` also participates in this equality. -/
theorem transformerCone_eq_regions (A : List (ZVec d)) (c : NVec d) :
    (coneOf (Transformer A c) : Set (QVec (d + d))) =
      {z | ∃ D ∈ descriptions A c, z ∈ region D} := by
  apply Set.ext
  intro z
  change z ∈ coneOf (Transformer A c) ↔
    ∃ D ∈ descriptions A c, z ∈ region D
  constructor
  · intro hz
    obtain ⟨n, hn, p, hp, hscale⟩ := (mem_coneOf_iff (Transformer A c) z).mp hz
    change ∃ x y : NVec d, p = natToInt (Fin.append x y) ∧
      CanReach A (c + x) (c + y) at hp
    rcases hp with ⟨x, y, rfl, hxy⟩
    let g : ProductionTriple A := ⟨x, c, y, hxy⟩
    refine ⟨productionDescription g, ⟨g, rfl, rfl⟩, ?_⟩
    have hscaled : (n : ℚ) • z =
        Fin.append (fun i => (x i : ℚ)) (fun i => (y i : ℚ)) := by
      rw [hscale]
      funext i
      change (((Fin.append x y i : ℕ) : ℤ) : ℚ) = _
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right, Int.cast_natCast]
    have hm : (n : ℚ) • z ∈ region (productionDescription g) := by
      rw [hscaled]
      exact triple_mem_region g
    have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
    have h := region_smul_pos (productionDescription g) hm (inv_pos.mpr hnq)
    simpa only [smul_smul, inv_mul_cancel₀ hnq.ne', one_smul] using h
  · rintro ⟨D, hD, hz⟩
    rcases hD with ⟨g, hc, rfl⟩
    obtain ⟨n, x, y, hn, he, hr⟩ := region_realized g hz
    refine (mem_coneOf_iff (Transformer A c) z).mpr
      ⟨n, hn, natToInt (Fin.append x y), ?_, ?_⟩
    · exact ⟨x, y, rfl, by simpa only [hc] using hr⟩
    · funext i
      change (n : ℚ) * z i = (((Fin.append x y i : ℕ) : ℤ) : ℚ)
      simpa only [Int.cast_natCast] using he i

/-- Leroux 2012 Corollary 5.16, plan §4. Finite disjunction, with the
empty disjunction represented by a false homogeneous formula. -/
theorem finite_regions_formula {ι : Type*} {n : ℕ} (F : Set ι)
    (hF : F.Finite) (U : ι → Set (QVec n))
    (hU : ∀ i ∈ F, HasConeFormula (U i)) :
    HasConeFormula {z | ∃ i ∈ F, z ∈ U i} := by
  classical
  letI : Fintype ↥F := hF.fintype
  have hall := m46t1_all (fun (i : ↥F) (w : QVec n) => w ∉ U i.val)
    (fun i => m46t1_not (P := fun w : QVec n => w ∈ U i.val)
      (hU i.val i.property))
  obtain ⟨q, hq⟩ := m46t1_not hall
  refine ⟨q, ?_⟩
  intro w
  refine Iff.trans ?_ (hq w)
  change (∃ i ∈ F, w ∈ U i) ↔ ¬ ∀ i : ↥F, w ∉ U i.val
  constructor
  · rintro ⟨i, hi, hw⟩ hn
    exact hn ⟨i, hi⟩ hw
  · intro hn
    apply Classical.byContradiction
    intro he
    exact hn (fun i hw => he ⟨i.val, i.property, hw⟩)

/-- Leroux 2012 Corollary 5.16, plan §4. Finite rational-cone certificate
at a fixed capacity. -/
theorem transformerCone_has_certificate (A : List (ZVec d)) (c : NVec d) :
    RatDefinableCone (coneOf (Transformer A c)) := by
  change HasConeFormula (coneOf (Transformer A c) : Set (QVec (d + d)))
  rw [transformerCone_eq_regions]
  exact finite_regions_formula _ (productionDescriptions_finite A c) region
    (fun D _ => region_formula D)

/-- Leroux 2012 Corollary 5.16, plan §4. Public capacity transformer interface. -/
theorem transformer_asymptoticallyDefinable (A : List (ZVec d)) (c : NVec d) :
    AsymptoticallyDefinable (Transformer A c) :=
  transformerCone_has_certificate A c

private theorem m46tc3_split {α : Type*} (w : Fin (d + d) → α) :
    ∃ a b : Fin d → α, w = Fin.append a b :=
  ⟨fun i => w (Fin.castAdd d i), fun i => w (Fin.natAdd d i),
    Fin.append_castAdd_natAdd.symm⟩

private theorem m46tc3_scale_pair (s : ℚ) (x y : QVec d) (a b : ZVec d) :
    (s • Fin.append x y = zToQ (Fin.append a b)) ↔
      s • x = zToQ a ∧ s • y = zToQ b := by
  constructor
  · intro h
    constructor
    · funext i
      simpa only [Pi.smul_apply, zToQ_apply, Fin.append_left] using
        congrFun h (Fin.castAdd d i)
    · funext i
      simpa only [Pi.smul_apply, zToQ_apply, Fin.append_right] using
        congrFun h (Fin.natAdd d i)
  · rintro ⟨hx, hy⟩
    funext i
    refine Fin.addCases (motive := fun j =>
      (s • Fin.append x y) j = zToQ (Fin.append a b) j) ?_ ?_ i
    · intro j
      simpa only [Pi.smul_apply, zToQ_apply, Fin.append_left] using congrFun hx j
    · intro j
      simpa only [Pi.smul_apply, zToQ_apply, Fin.append_right] using congrFun hy j

private theorem m46tc3_enlarge {k n : ℕ} {u : QVec k} {a : ZVec k}
    (m : ℕ) (h : (n : ℚ) • u = zToQ a) :
    ((n * m : ℕ) : ℚ) • u = zToQ (m • a) := by
  rw [zToQ_nsmul, ← h, smul_smul, Nat.cast_mul, mul_comm (n : ℚ) (m : ℚ)]

/-- Leroux 2012 Lemma 5.1, plan §4. A common denominator for both relations
and their shared middle vector commutes rationalization with composition. -/
theorem coneOf_relComp (R S : AddSubmonoid (ZVec (d + d))) (z : QVec (d + d)) :
    z ∈ coneOf (relComp R S) ↔ ∃ x y t : QVec d, z = Fin.append x t ∧
      Fin.append x y ∈ coneOf R ∧ Fin.append y t ∈ coneOf S := by
  constructor
  · intro hz
    obtain ⟨x, t, hxt⟩ := m46tc3_split z
    obtain ⟨n, hn, p, hp, he⟩ := (mem_coneOf_iff _ _).mp hz
    change ∃ a b c : ZVec d, p = Fin.append a c ∧
      Fin.append a b ∈ R ∧ Fin.append b c ∈ S at hp
    obtain ⟨a, b, c, hac, hab, hbc⟩ := hp
    rw [hxt, hac] at he
    obtain ⟨hx, ht⟩ := (m46tc3_scale_pair _ _ _ _ _).mp he
    let y : QVec d := (n : ℚ)⁻¹ • zToQ b
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    have hy : (n : ℚ) • y = zToQ b := by
      simp [y, smul_smul, hn0]
    refine ⟨x, y, t, hxt, (mem_coneOf_iff _ _).mpr ?_, (mem_coneOf_iff _ _).mpr ?_⟩
    · exact ⟨n, hn, Fin.append a b, hab, (m46tc3_scale_pair _ _ _ _ _).mpr ⟨hx, hy⟩⟩
    · exact ⟨n, hn, Fin.append b c, hbc, (m46tc3_scale_pair _ _ _ _ _).mpr ⟨hy, ht⟩⟩
  · rintro ⟨x, y, t, rfl, hR, hS⟩
    obtain ⟨n, hn, p, hp, ep⟩ := (mem_coneOf_iff _ _).mp hR
    obtain ⟨m, hm, q, hq, eqn⟩ := (mem_coneOf_iff _ _).mp hS
    obtain ⟨a, b, hab⟩ := m46tc3_split (m • p)
    obtain ⟨b', c, hbc⟩ := m46tc3_split (n • q)
    have er := m46tc3_enlarge m ep
    have es := m46tc3_enlarge n eqn
    rw [hab] at er
    rw [Nat.mul_comm m n, hbc] at es
    obtain ⟨hx, hy⟩ := (m46tc3_scale_pair _ _ _ _ _).mp er
    obtain ⟨hy', ht⟩ := (m46tc3_scale_pair _ _ _ _ _).mp es
    have hmid : b = b' := zToQ_injective (hy.symm.trans hy')
    have hcomp : Fin.append a c ∈ relComp R S := by
      refine ⟨a, b, c, rfl, ?_, ?_⟩
      · rw [← hab]
        exact R.nsmul_mem hp m
      · rw [hmid, ← hbc]
        exact S.nsmul_mem hq n
    exact (mem_coneOf_iff _ _).mpr ⟨n * m, Nat.mul_pos hn hm, Fin.append a c,
      hcomp, (m46tc3_scale_pair _ _ _ _ _).mpr ⟨hx, ht⟩⟩

private theorem m46tc3_dot_pair {j k : ℕ} (a x : QVec j) (b y : QVec k) :
    dotQ (Fin.append a b) (Fin.append x y) = dotQ a x + dotQ b y := by
  have h := Fin.sum_univ_add (fun i : Fin (j + k) =>
    Fin.append a b i * Fin.append x y i)
  simp only [Fin.append_left, Fin.append_right] at h
  exact h

private theorem m46tc3_zero_dot (x : QVec d) : dotQ 0 x = 0 := by
  simp [dotQ]

-- The triple is stored as y, x, t so projection forgets exactly y.
private theorem m46tc3_lift_formula (p : ConeFormula (d + d)) :
    ∃ l r : ConeFormula (d + (d + d)), ∀ x y t : QVec d,
      (p.Holds (Fin.append x y) ↔ l.Holds (Fin.append y (Fin.append x t))) ∧
      (p.Holds (Fin.append y t) ↔ r.Holds (Fin.append y (Fin.append x t))) := by
  induction p with
  | half v =>
    obtain ⟨a, b, rfl⟩ := m46tc3_split v
    refine ⟨.half (Fin.append b (Fin.append a (0 : QVec d))),
      .half (Fin.append a (Fin.append (0 : QVec d) b)), ?_⟩
    intro x y t
    constructor <;>
      simp only [ConeFormula.Holds, m46tc3_dot_pair, m46tc3_zero_dot,
        add_zero, zero_add, add_comm]
  | neg p ih =>
    obtain ⟨l, r, h⟩ := ih
    refine ⟨.neg l, .neg r, ?_⟩
    intro x y t
    obtain ⟨hl, hr⟩ := h x y t
    exact ⟨not_congr hl, not_congr hr⟩
  | conj p q ihp ihq =>
    obtain ⟨lp, rp, hp⟩ := ihp
    obtain ⟨lq, rq, hq⟩ := ihq
    refine ⟨.conj lp lq, .conj rp rq, ?_⟩
    intro x y t
    obtain ⟨hpl, hpr⟩ := hp x y t
    obtain ⟨hql, hqr⟩ := hq x y t
    exact ⟨and_congr hpl hql, and_congr hpr hqr⟩

/-- Leroux 2012 Lemma 5.1, plan §4. Existentially project the middle
vector from the conjunction of the two relation formulas. -/
theorem relComp_asymptoticallyDefinable {R S : AddSubmonoid (ZVec (d + d))}
    (hR : AsymptoticallyDefinable R) (hS : AsymptoticallyDefinable S) :
    AsymptoticallyDefinable (relComp R S) := by
  change HasConeFormula (coneOf R : Set (QVec (d + d))) at hR
  change HasConeFormula (coneOf S : Set (QVec (d + d))) at hS
  change HasConeFormula (coneOf (relComp R S) : Set (QVec (d + d)))
  obtain ⟨p, hp⟩ := hR
  obtain ⟨q, hq⟩ := hS
  obtain ⟨pl, pr, hliftP⟩ := m46tc3_lift_formula p
  obtain ⟨ql, qr, hliftQ⟩ := m46tc3_lift_formula q
  let U : Set (QVec (d + (d + d))) := {w | (ConeFormula.conj pl qr).Holds w}
  have hU : HasConeFormula U := ⟨.conj pl qr, fun _ => Iff.rfl⟩
  have heval (x y t : QVec d) :
      Fin.append y (Fin.append x t) ∈ U ↔
        Fin.append x y ∈ coneOf R ∧ Fin.append y t ∈ coneOf S := by
    exact and_congr
      ((hliftP x y t).1.symm.trans (hp _).symm)
      ((hliftQ x y t).2.symm.trans (hq _).symm)
  obtain ⟨cert, hcert⟩ := hasConeFormula_project (d := d) (e := d + d) hU
  refine ⟨cert, ?_⟩
  intro z
  refine (coneOf_relComp R S z).trans (Iff.trans ?_ (hcert z))
  constructor
  · rintro ⟨x, y, t, rfl, hxy, hyt⟩
    exact ⟨y, (heval x y t).mpr ⟨hxy, hyt⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, t, hz⟩ := m46tc3_split z
    rw [hz] at hy
    exact ⟨x, y, t, hz, (heval x y t).mp hy⟩

/-- Leroux 2012 Lemma 5.1 and Corollary 5.16, plan §4. Fold composition
over the configurations visited by a single run. -/
theorem runPeriod_asymptoticallyDefinable (r : Run A) :
    AsymptoticallyDefinable r.period := by
  have hfold (l : List (Mark d)) : ∀ R : AddSubmonoid (ZVec (d + d)),
      AsymptoticallyDefinable R →
      AsymptoticallyDefinable (l.foldl (fun T p => relComp T (Transformer A p.2)) R) := by
    induction l with
    | nil =>
      intro R hR
      exact hR
    | cons p l ih =>
      intro R hR
      exact ih (relComp R (Transformer A p.2))
        (relComp_asymptoticallyDefinable hR (transformer_asymptoticallyDefinable A p.2))
  exact hfold r.marks (Transformer A r.src) (transformer_asymptoticallyDefinable A r.src)

end BvasReach.M4.VAS
