import BvasReach.M4.Polyhedra
import Mathlib

/-!
# Rational Farkas, Minkowski–Weyl, and Gordan

Fourier–Motzkin elimination is carried out over `ℚ`. Each eliminated row
retains its nonnegative combination of the original rows.

The Weyl implication uses Fourier–Motzkin projection. The Minkowski
implication uses separation twice, together with the finite generation
of integer recession monoids established in `Polyhedra`.
-/

noncomputable section

namespace BvasReach.M4

open scoped BigOperators Pointwise

universe u

variable {d : ℕ}

/-- Rational dot product. -/
def dotQ (a x : QVec d) : ℚ :=
  ∑ i, a i * x i

/-- Evaluation of an integer normal on a rational vector. -/
def dotZQ (a : ZVec d) (x : QVec d) : ℚ :=
  dotQ (zToQ a) x


namespace MinkowskiWeylAux

noncomputable local instance propDecidable₁ (p : Prop) : Decidable p := Classical.propDecidable p

@[simp]
theorem dotQ_zero_left (x : QVec d) :
    dotQ (0 : QVec d) x = 0 := by
  simp [dotQ]

@[simp]
theorem dotQ_zero_right (x : QVec d) :
    dotQ x (0 : QVec d) = 0 := by
  simp [dotQ]

theorem dotQ_comm (x y : QVec d) :
    dotQ x y = dotQ y x := by
  unfold dotQ
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

theorem dotQ_add_left (a b x : QVec d) :
    dotQ (a + b) x = dotQ a x + dotQ b x := by
  simp [dotQ, add_mul, Finset.sum_add_distrib]

theorem dotQ_smul_left (t : ℚ) (a x : QVec d) :
    dotQ (t • a) x = t * (dotQ a x) := by
  simp [dotQ, Finset.mul_sum, mul_assoc]

theorem dotQ_smul_right (t : ℚ) (a x : QVec d) :
    dotQ a (t • x) = t * (dotQ a x) := by
  rw [dotQ_comm, dotQ_smul_left, dotQ_comm x a]

theorem dotQ_neg_left (a x : QVec d) :
    dotQ (-a) x = -(dotQ a x) := by
  simp [dotQ, Finset.sum_neg_distrib]

theorem dotQ_sum_left {I : Type*} [Fintype I]
    (a : I → QVec d) (x : QVec d) :
    dotQ (∑ i, a i) x = ∑ i, dotQ (a i) x := by
  classical
  simp only [dotQ, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem dotQ_single (j : Fin d) (t : ℚ) (x : QVec d) :
    dotQ (Pi.single j t) x = t * x j := by
  classical
  simp [dotQ, Pi.single_apply]

theorem dotZQ_zToQ (a z : ZVec d) :
    dotZQ a (zToQ z) = (dot a z : ℚ) := by
  simp [dotZQ, dotQ, dot, zToQ_apply]

def tail (x : QVec (d + 1)) : QVec d :=
  fun i => x i.succ

theorem cons_head_tail (x : QVec (d + 1)) :
    Fin.cons (x 0) (tail x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem dotQ_cons (a : QVec (d + 1)) (t : ℚ) (x : QVec d) :
    dotQ a (Fin.cons t x) = a 0 * t + dotQ (tail a) x := by
  -- CHECK: `Fin.sum_univ_succ`.
  simp [dotQ, Fin.sum_univ_succ, tail]

/-- A finite family of lower and upper bounds has a common point exactly
when every lower bound is below every upper bound. The formulation below
also retains rows whose coefficient is zero. -/
theorem one_variable {R : Type u} [Fintype R]
    (a b : R → ℚ) :
    (∃ t : ℚ, ∀ r, a r * t ≤ b r) ↔
      (∀ r, a r = 0 → 0 ≤ b r) ∧
      (∀ n p, a n < 0 → 0 < a p →
        0 ≤ a p * b n - a n * b p) := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    constructor
    · intro r hr
      simpa [hr] using ht r
    · intro n p hn hp
      have h₁ :=
        mul_le_mul_of_nonneg_left (ht n) (le_of_lt hp)
      have h₂ :=
        mul_le_mul_of_nonneg_left (ht p) (le_of_lt (neg_pos.mpr hn))
      nlinarith
  · rintro ⟨hzero, hpair⟩
    let L : Finset ℚ :=
      (Finset.univ.filter (fun r => a r < 0)).image
        (fun r => b r / a r)
    let U : Finset ℚ :=
      (Finset.univ.filter (fun r => 0 < a r)).image
        (fun r => b r / a r)
    have lower_mem (r : R) (hr : a r < 0) :
        b r / a r ∈ L := by
      exact Finset.mem_image.mpr
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩, rfl⟩
    have upper_mem (r : R) (hr : 0 < a r) :
        b r / a r ∈ U := by
      exact Finset.mem_image.mpr
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩, rfl⟩
    have hLU :
        ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
      intro l hl u hu
      rcases Finset.mem_image.mp hl with ⟨n, hn, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      have hn' : a n < 0 := (Finset.mem_filter.mp hn).2
      have hp' : 0 < a p := (Finset.mem_filter.mp hp).2
      have hn'' : 0 < -a n := by linarith
      rw [show b n / a n = (-b n) / (-a n) from (neg_div_neg_eq _ _).symm,
        div_le_div_iff₀ hn'' hp']
      nlinarith [hpair n p hn' hp']
    by_cases hL : L.Nonempty
    · refine ⟨L.max' hL, ?_⟩
      intro r
      rcases lt_trichotomy (a r) 0 with hr | hr | hr
      · have hbound : b r / a r ≤ L.max' hL := by
          -- CHECK: arguments of `Finset.le_max'`.
          exact Finset.le_max' L _ (lower_mem r hr)
        have := (div_le_iff_of_neg hr).1 hbound
        simpa [mul_comm] using this
      · simpa [hr] using hzero r hr
      · have hbound : L.max' hL ≤ b r / a r := by
          -- CHECK: `Finset.max'_mem`.
          exact hLU _ (Finset.max'_mem L hL) _ (upper_mem r hr)
        have := (le_div_iff₀ hr).1 hbound
        simpa [mul_comm] using this
    · let U₀ : Finset ℚ := insert 0 U
      have hU₀ : U₀.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
      refine ⟨U₀.min' hU₀, ?_⟩
      intro r
      rcases lt_trichotomy (a r) 0 with hr | hr | hr
      · exact (hL ⟨_, lower_mem r hr⟩).elim
      · simpa [hr] using hzero r hr
      · have hbound : U₀.min' hU₀ ≤ b r / a r := by
          -- CHECK: arguments of `Finset.min'_le`.
          exact Finset.min'_le U₀ _
            (Finset.mem_insert_of_mem (upper_mem r hr))
        have := (le_div_iff₀ hr).1 hbound
        simpa [mul_comm] using this

/-- Rows retained by one Fourier–Motzkin step. -/
abbrev FMIndex {R : Type u} (a : R → ℚ) :=
  {r : R // a r = 0} ⊕
    ({r : R // a r < 0} × {r : R // 0 < a r})

/-- Nonnegative coefficients expressing an eliminated row in terms of
the original rows. -/
def fmWeight {R : Type u} (a : R → ℚ) :
    FMIndex a → R → ℚ := by
  classical
  exact fun s r =>
    match s with
    | .inl z => if r = z.1 then 1 else 0
    | .inr np =>
        (if r = np.1.1 then a np.2.1 else 0) +
        (if r = np.2.1 then -a np.1.1 else 0)

def mix {R : Type u} [Fintype R]
    (a f : R → ℚ) (s : FMIndex a) : ℚ :=
  ∑ r, fmWeight a s r * f r

theorem fmWeight_nonneg {R : Type u}
    (a : R → ℚ) (s : FMIndex a) (r : R) :
    0 ≤ fmWeight a s r := by
  classical
  cases s with
  | inl z =>
      simp only [fmWeight]
      split_ifs <;> norm_num
  | inr np =>
      have hn := np.1.property
      have hp := np.2.property
      simp only [fmWeight]
      split_ifs <;> linarith

@[simp]
theorem mix_inl {R : Type u} [Fintype R]
    (a f : R → ℚ) (z : {r : R // a r = 0}) :
    mix a f (.inl z) = f z.1 := by
  classical
  simp [mix, fmWeight, ite_mul]

@[simp]
theorem mix_pair {R : Type u} [Fintype R]
    (a f : R → ℚ)
    (np : {r : R // a r < 0} × {r : R // 0 < a r}) :
    mix a f (.inr np) =
      a np.2.1 * f np.1.1 - a np.1.1 * f np.2.1 := by
  classical
  simp [mix, fmWeight, add_mul, ite_mul,
    Finset.sum_add_distrib, sub_eq_add_neg]

@[simp]
theorem mix_head {R : Type u} [Fintype R]
    (a : R → ℚ) (s : FMIndex a) :
    mix a a s = 0 := by
  cases s with
  | inl z =>
      simpa using z.property
  | inr np =>
      rw [mix_pair]
      ring

def mixVec {R : Type u} [Fintype R]
    (a : R → ℚ) (B : R → QVec d) :
    FMIndex a → QVec d :=
  fun s j => mix a (fun r => B r j) s

theorem mixVec_dot {R : Type u} [Fintype R]
    (a : R → ℚ) (B : R → QVec d)
    (s : FMIndex a) (x : QVec d) :
    dotQ (mixVec a B s) x = mix a (fun r => dotQ (B r) x) s := by
  classical
  simp only [mixVec, mix, dotQ, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

def fmA {R : Type u} [Fintype R]
    (A : R → QVec (d + 1)) :
    FMIndex (fun r => A r 0) → QVec d :=
  mixVec (fun r => A r 0) (fun r => tail (A r))

theorem fmA_dot {R : Type u} [Fintype R]
    (A : R → QVec (d + 1))
    (s : FMIndex (fun r => A r 0)) (x : QVec d) :
    dotQ (fmA A s) x =
      mix (fun r => A r 0) (fun r => dotQ (tail (A r)) x) s :=
  mixVec_dot _ _ _ _

/-- Combining eliminated rows composes their certificates. -/
theorem mix_sum {R : Type u} [Fintype R]
    (a f : R → ℚ) (y : FMIndex a → ℚ) :
    (∑ r, (∑ s, y s * fmWeight a s r) * f r) =
      ∑ s, y s * mix a f s := by
  classical
  simp only [mix, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem fm_eliminate_at {R : Type u} [Fintype R]
    (A : R → QVec (d + 1)) (c : R → ℚ) (x : QVec d) :
    (∃ t : ℚ, ∀ r, dotQ (A r) (Fin.cons t x) ≤ c r) ↔
      ∀ s, dotQ (fmA A s) x ≤ mix (fun r => A r 0) c s := by
  classical
  let a : R → ℚ := fun r => A r 0
  let b : R → ℚ := fun r => c r - dotQ (tail (A r)) x
  have hrewrite :
      (∃ t : ℚ, ∀ r, dotQ (A r) (Fin.cons t x) ≤ c r) ↔
        ∃ t : ℚ, ∀ r, a r * t ≤ b r := by
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      intro r
      have h := ht r
      rw [dotQ_cons] at h
      dsimp [a, b]
      linarith
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      intro r
      rw [dotQ_cons]
      have h := ht r
      dsimp [a, b] at h
      linarith
  rw [hrewrite, one_variable]
  constructor
  · rintro ⟨hz, hp⟩ s
    cases s with
    | inl z =>
        have h := hz z.1 z.property
        simp only [fmA_dot, mix_inl]
        dsimp [b] at h
        linarith
    | inr np =>
        have h := hp np.1.1 np.2.1 np.1.property np.2.property
        simp only [fmA_dot, mix_pair]
        dsimp [a, b] at h
        nlinarith
  · intro h
    constructor
    · intro r hr
      have hh := h (.inl ⟨r, hr⟩)
      simp only [fmA_dot, mix_inl] at hh
      dsimp [b]
      linarith
    · intro n p hn hp
      have hh := h (.inr (⟨n, hn⟩, ⟨p, hp⟩))
      simp only [fmA_dot, mix_pair] at hh
      dsimp [a, b]
      nlinarith

theorem fm_eliminate {R : Type u} [Fintype R]
    (A : R → QVec (d + 1)) (c : R → ℚ) :
    (∃ x : QVec (d + 1), ∀ r, dotQ (A r) x ≤ c r) ↔
      ∃ x : QVec d,
        ∀ s, dotQ (fmA A s) x ≤ mix (fun r => A r 0) c s := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨tail x, (fm_eliminate_at A c (tail x)).1 ?_⟩
    refine ⟨x 0, ?_⟩
    simpa only [cons_head_tail] using hx
  · rintro ⟨x, hx⟩
    rcases (fm_eliminate_at A c x).2 hx with ⟨t, ht⟩
    exact ⟨Fin.cons t x, ht⟩

end MinkowskiWeylAux

open MinkowskiWeylAux

/-- Rational Farkas alternative, proved by Fourier–Motzkin elimination
and induction on the number of variables. -/
theorem rational_farkas (d : ℕ) :
    ∀ {R : Type u} [Fintype R]
      (A : R → QVec d) (c : R → ℚ),
      (∃ x : QVec d, ∀ r, dotQ (A r) x ≤ c r) ∨
      (∃ y : R → ℚ,
        (∀ r, 0 ≤ y r) ∧
        (∑ r, y r • A r) = 0 ∧
        (∑ r, y r * c r) < 0) := by
  classical
  induction d with
  | zero =>
      intro R inst A c
      by_cases hc : ∀ r, 0 ≤ c r
      · left
        refine ⟨0, ?_⟩
        intro r
        simpa [dotQ] using hc r
      · push_neg at hc
        rcases hc with ⟨r, hr⟩
        right
        refine ⟨fun i => if i = r then 1 else 0, ?_, ?_, ?_⟩
        · intro i
          dsimp only
          split_ifs <;> norm_num
        · ext j
          exact Fin.elim0 j
        · simpa [ite_mul] using hr
  | succ n ih =>
      intro R inst A c
      let a : R → ℚ := fun r => A r 0
      rcases ih (fmA A) (mix a c) with hfeasible | hcertificate
      · left
        exact (fm_eliminate A c).2 hfeasible
      · rcases hcertificate with ⟨y, hy, hyA, hyc⟩
        let Y : R → ℚ := fun r => ∑ s, y s * fmWeight a s r
        right
        refine ⟨Y, ?_, ?_, ?_⟩
        · intro r
          exact Finset.sum_nonneg
            (fun s _ => mul_nonneg (hy s) (fmWeight_nonneg a s r))
        · ext j
          refine Fin.cases ?_ (fun i => ?_) j
          · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            change (∑ r, (∑ s, y s * fmWeight a s r) * a r) = 0
            rw [mix_sum]
            simp only [Fintype.sum_sum_type]
            have h1 : ∀ x : {r : R // a r = 0}, y (Sum.inl x) * a ↑x = 0 := by
              intro x
              rw [x.2, mul_zero]
            have h2 : ∀ x : {r : R // a r < 0} × {r : R // 0 < a r},
                y (Sum.inr x) * (A (↑x.2) 0 * a ↑x.1 - A (↑x.1) 0 * a ↑x.2) = 0 := by
              intro x
              change y (Sum.inr x) * (a ↑x.2 * a ↑x.1 - a ↑x.1 * a ↑x.2) = 0
              ring
            simp [h1, h2]
          · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            change
              (∑ r, (∑ s, y s * fmWeight a s r) * A r i.succ) = 0
            rw [mix_sum]
            have hi := congrFun hyA i
            simpa only [Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, Pi.zero_apply, fmA, mixVec, tail] using hi
        · change (∑ r, (∑ s, y s * fmWeight a s r) * c r) < 0
          rw [mix_sum]
          exact hyc

namespace MinkowskiWeylAux

noncomputable local instance propDecidable₂ (p : Prop) : Decidable p := Classical.propDecidable p

/-- Fourier–Motzkin projection of a homogeneous rational system. The
variables `x` are retained and the variables `z` are eliminated. -/
theorem project_halfspaces (n : ℕ) :
    ∀ {d : ℕ} {R : Type u} [Fintype R]
      (A : R → QVec n) (B : R → QVec d),
      ∃ E : Finset (QVec d),
        ∀ x : QVec d,
          (∃ z : QVec n, ∀ r, dotQ (A r) z ≤ dotQ (B r) x) ↔
            ∀ e ∈ E, 0 ≤ dotQ e x := by
  classical
  induction n with
  | zero =>
      intro d R inst A B
      refine ⟨Finset.univ.image B, ?_⟩
      intro x
      constructor
      · rintro ⟨z, hz⟩ e he
        rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
        simpa [dotQ] using hz r
      · intro hx
        refine ⟨0, ?_⟩
        intro r
        have hr := hx (B r)
          (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
        simpa [dotQ] using hr
  | succ n ih =>
      intro d R inst A B
      rcases ih (fmA A) (mixVec (fun r => A r 0) B) with ⟨E, hE⟩
      refine ⟨E, ?_⟩
      intro x
      rw [fm_eliminate]
      simpa only [mixVec_dot] using hE x

theorem cone_sum_mem {I : Type*} [Fintype I]
    (C : RatCone d) (f : I → QVec d)
    (hf : ∀ i, f i ∈ C) :
    (∑ i, f i) ∈ C := by
  classical
  exact C.toAddSubmonoid.sum_mem (fun i _ => hf i)

/-- Explicit nonnegative combinations describe the cone on a finite
family. -/
theorem mem_coneSpan_range_iff {I : Type*} [Fintype I]
    (g : I → QVec d) (x : QVec d) :
    x ∈ coneSpan (Set.range g) ↔
      ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • g i = x := by
  classical
  let D : RatCone d :=
    { carrier := {x | ∃ w : I → ℚ,
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i • g i = x}
      zero_mem' := by
        refine ⟨fun _ => 0, ?_, ?_⟩
        · intro i
          exact le_rfl
        · simp
      add_mem' := by
        rintro x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        refine ⟨fun i => u i + v i, ?_, ?_⟩
        · intro i
          exact add_nonneg (hu i) (hv i)
        · simp only [add_smul, Finset.sum_add_distrib]
      smul_mem := by
        intro a x ha
        rintro ⟨w, hw, rfl⟩
        refine ⟨fun i => a * w i, ?_, ?_⟩
        · intro i
          exact mul_nonneg ha (hw i)
        · simp only [mul_smul, Finset.smul_sum] }
  have hle : coneSpan (Set.range g) ≤ D := by
    apply coneSpan_le.2
    rintro _ ⟨j, rfl⟩
    refine ⟨fun i => if i = j then 1 else 0, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs <;> norm_num
    · simp [ite_smul]
  constructor
  · intro hx
    exact hle hx
  · rintro ⟨w, hw, rfl⟩
    apply cone_sum_mem
    intro i
    exact (coneSpan (Set.range g)).smul_mem (hw i)
      (subset_coneSpan _ ⟨i, rfl⟩)

def halfspaceCone (x : QVec d) : RatCone d where
  carrier := {a | 0 ≤ dotQ a x}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change 0 ≤ dotQ (a + b) x
    rw [dotQ_add_left]
    exact add_nonneg ha hb
  smul_mem := by
    intro t a ht ha
    change 0 ≤ dotQ (t • a) x
    rw [dotQ_smul_left]
    exact mul_nonneg ht ha

theorem nonneg_on_coneSpan {S : Set (QVec d)}
    (x : QVec d) (hS : ∀ a ∈ S, 0 ≤ dotQ a x)
    {a : QVec d} (ha : a ∈ coneSpan S) :
    0 ≤ dotQ a x := by
  have hle : coneSpan S ≤ halfspaceCone x :=
    coneSpan_le.2 hS
  exact hle ha

/-- Enumerating a finite set without requiring it to be nonempty. -/
theorem finset_range {α : Type*} (s : Finset α) :
    ∃ k : ℕ, ∃ g : Fin k → α, Set.range g = (s : Set α) := by
  classical
  let e := Fintype.equivFin ↥s
  refine ⟨Fintype.card ↥s, fun i => (e.symm i).1, ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (e.symm i).2
  · intro hx
    refine ⟨e ⟨x, hx⟩, ?_⟩
    simp

theorem cone_fg_presentation {C : RatCone d} (hC : C.FG) :
    ∃ k : ℕ, ∃ g : Fin k → QVec d,
      coneSpan (Set.range g) = C := by
  classical
  -- CHECK: the omitted definition of `RatCone.FG` is a finite-set
  -- presentation by `coneSpan`; either equality orientation is accepted.
  rcases hC with ⟨s, hs⟩
  have hs' : coneSpan (s : Set (QVec d)) = C := by
    first
    | exact hs
    | exact hs.symm
  rcases finset_range s with ⟨k, g, hg⟩
  exact ⟨k, g, by rw [hg, hs']⟩

theorem coneSpan_range_fg {I : Type*} [Fintype I]
    (g : I → QVec d) :
    (coneSpan (Set.range g)).FG := by
  classical
  have he :
      ((Finset.univ.image g : Finset (QVec d)) : Set (QVec d)) =
        Set.range g := by
    ext x
    simp
  -- CHECK: the omitted finite-set definition of `RatCone.FG`.
  refine ⟨Finset.univ.image g, ?_⟩
  first
  | exact congrArg coneSpan he
  | exact (congrArg coneSpan he).symm

end MinkowskiWeylAux

/-- Homogeneous rational separation for a finitely generated cone. -/
theorem rational_cone_farkas {I : Type*} [Fintype I]
    (g : I → QVec d) (x : QVec d) :
    x ∈ coneSpan (Set.range g) ∨
      ∃ e : QVec d, (∀ i, 0 ≤ dotQ e (g i)) ∧ dotQ e x < 0 := by
  classical
  let A : Option I → QVec d
    | none => x
    | some i => -g i
  let c : Option I → ℚ
    | none => -1
    | some _ => 0
  rcases rational_farkas d A c with hfeasible | hcertificate
  · rcases hfeasible with ⟨e, he⟩
    right
    refine ⟨e, ?_, ?_⟩
    · intro i
      have hi := he (some i)
      change dotQ (-g i) e ≤ 0 at hi
      rw [dotQ_neg_left, dotQ_comm (g i) e] at hi
      linarith
    · have hi := he none
      change dotQ x e ≤ -1 at hi
      rw [dotQ_comm x e] at hi
      linarith
  · rcases hcertificate with ⟨y, hy, hyA, hyc⟩
    have hn : 0 < y none := by
      -- CHECK: `Fintype.sum_option`.
      have h : -(y none) < 0 := by
        simpa [c, Fintype.sum_option] using hyc
      linarith
    have heq :
        y none • x = ∑ i, y (some i) • g i := by
      apply sub_eq_zero.mp
      -- CHECK: `Fintype.sum_option`.
      simpa [A, Fintype.sum_option, smul_neg,
        Finset.sum_neg_distrib, sub_eq_add_neg] using hyA
    have hx :
        (y none)⁻¹ • (∑ i, y (some i) • g i) = x := by
      rw [← heq, smul_smul, inv_mul_cancel₀ (ne_of_gt hn), one_smul]
    left
    rw [← hx]
    apply (coneSpan (Set.range g)).smul_mem
      (inv_nonneg.mpr (le_of_lt hn))
    apply cone_sum_mem
    intro i
    exact (coneSpan (Set.range g)).smul_mem (hy (some i))
      (subset_coneSpan _ ⟨i, rfl⟩)

namespace MinkowskiWeylAux

/-- Weyl's implication, obtained by projecting the nonnegative
coefficient variables in a finite generating presentation. -/
theorem fg_finite_rational_halfspaces {C : RatCone d}
    (hC : C.FG) :
    ∃ E : Finset (QVec d),
      ∀ x, x ∈ C ↔ ∀ e ∈ E, 0 ≤ dotQ e x := by
  classical
  rcases cone_fg_presentation hC with ⟨k, g, hg⟩
  let R := Fin d ⊕ (Fin d ⊕ Fin k)
  let A : R → QVec k
    | .inl j => fun i => g i j
    | .inr (.inl j) => -(fun i => g i j)
    | .inr (.inr i) => Pi.single i (-1)
  let B : R → QVec d
    | .inl j => Pi.single j 1
    | .inr (.inl j) => Pi.single j (-1)
    | .inr (.inr _) => 0
  have hsystem (x : QVec d) :
      (∃ w : QVec k, ∀ r, dotQ (A r) w ≤ dotQ (B r) x) ↔
        x ∈ C := by
    rw [← hg, mem_coneSpan_range_iff]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_, ?_⟩
      · intro i
        have hi := hw (.inr (.inr i))
        change dotQ (Pi.single i (-1)) w ≤ dotQ (0 : QVec d) x at hi
        rw [dotQ_single, dotQ_zero_left] at hi
        linarith
      · ext j
        have h₁ := hw (.inl j)
        have h₂ := hw (.inr (.inl j))
        change
          dotQ (fun i => g i j) w ≤ dotQ (Pi.single j 1) x at h₁
        change
          dotQ (-(fun i => g i j)) w ≤
            dotQ (Pi.single j (-1)) x at h₂
        rw [dotQ_single] at h₁
        rw [dotQ_neg_left, dotQ_single] at h₂
        have he : dotQ (fun i => g i j) w = x j := by
          linarith
        simpa [dotQ, Finset.sum_apply, mul_comm] using he
    · rintro ⟨w, hw, heq⟩
      refine ⟨w, ?_⟩
      intro r
      cases r with
      | inl j =>
          change
            dotQ (fun i => g i j) w ≤ dotQ (Pi.single j 1) x
          rw [dotQ_single]
          have hj := congrFun heq j
          have he : dotQ (fun i => g i j) w = x j := by
            simpa [dotQ, Finset.sum_apply, mul_comm] using hj
          rw [he]
          simp
      | inr r =>
          cases r with
          | inl j =>
              change
                dotQ (-(fun i => g i j)) w ≤
                  dotQ (Pi.single j (-1)) x
              rw [dotQ_neg_left, dotQ_single]
              have hj := congrFun heq j
              have he : dotQ (fun i => g i j) w = x j := by
                simpa [dotQ, Finset.sum_apply, mul_comm] using hj
              rw [he]
              simp
          | inr i =>
              change
                dotQ (Pi.single i (-1)) w ≤ dotQ (0 : QVec d) x
              rw [dotQ_single, dotQ_zero_left]
              linarith [hw i]
  rcases project_halfspaces k A B with ⟨E, hE⟩
  exact ⟨E, fun x => (hsystem x).symm.trans (hE x)⟩

/-- Every rational vector has a positive integral multiple which is
an integer vector. -/
theorem integer_multiple (x : QVec d) :
    ∃ N : ℕ, 0 < N ∧
      ∃ z : ZVec d, zToQ z = (N : ℚ) • x := by
  classical
  let N : ℕ := ∏ i, (x i).den
  have hN : 0 < N := by
    -- CHECK: `Rat.den_pos`.
    exact Finset.prod_pos (fun i _ => Rat.den_pos (x i))
  have hd (i : Fin d) : (x i).den ∣ N := by
    -- CHECK: arguments of `Finset.dvd_prod_of_mem`.
    exact Finset.dvd_prod_of_mem
      (fun j : Fin d => (x j).den) (Finset.mem_univ i)
  let z : ZVec d :=
    fun i => ((N / (x i).den : ℕ) : ℤ) * (x i).num
  refine ⟨N, hN, z, ?_⟩
  ext i
  have hcast :
      ((N / (x i).den : ℕ) : ℚ) * ((x i).den : ℚ) = (N : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (hd i)
  have hden : ((x i).den : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Rat.den_pos (x i)))
  have hrat :
      ((x i).den : ℚ) * x i = ((x i).num : ℚ) := by
    calc
      ((x i).den : ℚ) * x i =
          ((x i).den : ℚ) *
            (((x i).num : ℚ) / ((x i).den : ℚ)) := by
              -- CHECK: `Rat.num_div_den`.
              rw [Rat.num_div_den]
      _ = ((x i).num : ℚ) := by
        field_simp
  change
    (z i : ℚ) = (N : ℚ) * x i
  simp only [z, Int.cast_mul, Int.cast_natCast]
  rw [← hrat]
  calc
    ((N / (x i).den : ℕ) : ℚ) * (((x i).den : ℚ) * x i) =
        (((N / (x i).den : ℕ) : ℚ) * ((x i).den : ℚ)) * x i := by
          ring
    _ = (N : ℚ) * x i := by rw [hcast]

theorem integer_normal (a : QVec d) :
    ∃ z : ZVec d, ∀ x : QVec d,
      0 ≤ dotQ a x ↔ 0 ≤ dotZQ z x := by
  rcases integer_multiple a with ⟨N, hN, z, hz⟩
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
  refine ⟨z, ?_⟩
  intro x
  rw [dotZQ, hz, dotQ_smul_left]
  constructor
  · exact fun h => mul_nonneg (le_of_lt hNQ) h
  · intro h
    nlinarith

theorem clear_halfspace_denominators
    (E : Finset (QVec d)) :
    ∃ F : Finset (ZVec d), ∀ x : QVec d,
      (∀ a ∈ E, 0 ≤ dotQ a x) ↔
        ∀ z ∈ F, 0 ≤ dotZQ z x := by
  classical
  choose f hf using (fun a : QVec d => integer_normal a)
  refine ⟨E.image f, ?_⟩
  intro x
  constructor
  · intro hx z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    exact (hf a x).1 (hx a ha)
  · intro hx a ha
    exact (hf a x).2
      (hx (f a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩))

/-- A cone contains `coneOf P` as soon as it contains the images of all
elements of `P`. -/
theorem coneOf_le_of_mem
    (P : AddSubmonoid (ZVec d)) (C : RatCone d)
    (h : ∀ p ∈ P, zToQ p ∈ C) :
    coneOf P ≤ C := by
  intro x hx
  rcases (mem_coneOf_iff P x).1 hx with ⟨N, hN, p, hp, heq⟩
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
  have hm := C.smul_mem (inv_nonneg.mpr (le_of_lt hNQ)) (h p hp)
  rw [← heq, smul_smul, inv_mul_cancel₀ (ne_of_gt hNQ), one_smul] at hm
  exact hm

end MinkowskiWeylAux

/-- Finite generation of an integer monoid gives finite generation of
its rational cone. -/
theorem coneOf_fg {P : AddSubmonoid (ZVec d)} (hP : P.FG) :
    (coneOf P).FG := by
  classical
  rcases hP with ⟨s, hs⟩
  have hs' : AddSubmonoid.closure (s : Set (ZVec d)) = P := by
    first
    | exact hs
    | exact hs.symm
  let t : Finset (QVec d) := s.image zToQ
  let C : RatCone d := coneSpan (t : Set (QVec d))
  have hPC : P ≤ C.toAddSubmonoid.comap zToQ := by
    rw [← hs']
    apply AddSubmonoid.closure_le.2
    intro z hz
    change zToQ z ∈ C
    apply subset_coneSpan
    exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  have h₁ : coneOf P ≤ C :=
    coneOf_le_of_mem P C (fun p hp => hPC hp)
  have h₂ : C ≤ coneOf P := by
    apply coneSpan_le.2
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    apply zToQ_mem_coneOf
    rw [← hs']
    exact AddSubmonoid.subset_closure hz
  have heq : C = coneOf P := le_antisymm h₂ h₁
  -- CHECK: the omitted finite-set definition of `RatCone.FG`.
  refine ⟨t, ?_⟩
  first
  | exact heq
  | exact heq.symm

namespace MinkowskiWeylAux

/-- Minkowski's implication.

Let `H` be generated by the integer points of the halfspace cone.
Its finite generation is supplied by M4.4a. Separation first identifies
the polar of `H` with the cone on the given normals; a second separation
then identifies `H` with the original halfspace cone.
-/
theorem finite_integer_halfspaces_fg
    (C : RatCone d) (E : Finset (ZVec d))
    (hE : ∀ x, x ∈ C ↔ ∀ e ∈ E, 0 ≤ dotZQ e x) :
    C.FG := by
  classical
  rcases finset_range E with ⟨k, a, ha⟩
  have hdesc (x : QVec d) :
      x ∈ C ↔ ∀ i : Fin k, 0 ≤ dotZQ (a i) x := by
    rw [hE x]
    constructor
    · intro hx i
      exact hx (a i) (by rw [← Finset.mem_coe, ← ha]; exact ⟨i, rfl⟩)
    · intro hx e he
      have her : e ∈ Set.range a := by rw [ha]; exact he
      rcases her with ⟨i, rfl⟩
      exact hx i
  let P := integerRecessionCone a
  let H := coneOf P
  let g : Fin k → QVec d := fun i => zToQ (a i)
  let D := coneSpan (Set.range g)
  have hH : H.FG := coneOf_fg (integerRecessionCone_fg a)
  have hHC : H ≤ C := by
    apply coneOf_le_of_mem
    intro p hp
    apply (hdesc (zToQ p)).2
    intro i
    rw [dotZQ_zToQ]
    have hi := (mem_integerRecessionCone a p).1 hp i
    exact_mod_cast hi
  have hpolar (e : QVec d)
      (he : ∀ p ∈ P, 0 ≤ dotQ e (zToQ p)) :
      e ∈ D := by
    rcases rational_cone_farkas g e with hed | hsep
    · exact hed
    · rcases hsep with ⟨v, hv, hve⟩
      rcases integer_multiple v with ⟨N, hN, z, hz⟩
      have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
      have hzP : z ∈ P := by
        apply (mem_integerRecessionCone a z).2
        intro i
        have hi : (0 : ℚ) ≤ (dot (a i) z : ℚ) := by
          rw [← dotZQ_zToQ]
          change 0 ≤ dotQ (g i) (zToQ z)
          rw [hz, dotQ_smul_right]
          apply mul_nonneg (le_of_lt hNQ)
          rw [dotQ_comm]
          exact hv i
        exact_mod_cast hi
      have hh := he z hzP
      rw [hz, dotQ_smul_right, dotQ_comm e v] at hh
      have hnegative : (N : ℚ) * (dotQ v e) < 0 :=
        mul_neg_of_pos_of_neg hNQ hve
      exact (not_lt_of_ge hh hnegative).elim
  rcases cone_fg_presentation hH with ⟨m, b, hb⟩
  have hCH : C ≤ H := by
    intro x hx
    rcases rational_cone_farkas b x with hxb | hsep
    · rwa [hb] at hxb
    · rcases hsep with ⟨e, he, hex⟩
      have heH (v : QVec d) (hv : v ∈ H) :
          0 ≤ dotQ e v := by
        rw [← hb] at hv
        have hh : 0 ≤ dotQ v e :=
          nonneg_on_coneSpan e
            (by
              rintro _ ⟨i, rfl⟩
              rw [dotQ_comm]
              exact he i)
            hv
        rwa [dotQ_comm] at hh
      have heD : e ∈ D := by
        apply hpolar
        intro p hp
        exact heH (zToQ p) (zToQ_mem_coneOf hp)
      have hnonnegative : 0 ≤ dotQ e x := by
        apply nonneg_on_coneSpan x ?_ heD
        rintro _ ⟨i, rfl⟩
        exact (hdesc x).1 hx i
      exact (not_lt_of_ge hnonnegative hex).elim
  have hCH_eq : C = H := le_antisymm hCH hHC
  rw [hCH_eq]
  exact hH

end MinkowskiWeylAux

/-- Rational Minkowski–Weyl with integer normals. -/
theorem fgCone_iff_finite_halfspaces (C : RatCone d) :
    C.FG ↔
      ∃ E : Finset (ZVec d),
        ∀ x, x ∈ C ↔ ∀ e ∈ E, 0 ≤ dotZQ e x := by
  constructor
  · intro hC
    rcases fg_finite_rational_halfspaces hC with ⟨E, hE⟩
    rcases clear_halfspace_denominators E with ⟨F, hF⟩
    exact ⟨F, fun x => (hE x).trans (hF x)⟩
  · rintro ⟨E, hE⟩
    exact finite_integer_halfspaces_fg C E hE

/-- Finitely generated rational cones are closed in the rational
vector space itself. -/
theorem fg_cone_closed {C : RatCone d} (hC : C.FG) :
    IsClosed (C : Set (QVec d)) := by
  rcases (fgCone_iff_finite_halfspaces C).1 hC with ⟨E, hE⟩
  have hset :
      (C : Set (QVec d)) =
        ⋂ e ∈ E, {x : QVec d | 0 ≤ dotZQ e x} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]
    exact hE x
  rw [hset]
  apply isClosed_iInter
  intro e
  apply isClosed_iInter
  intro he
  apply isClosed_le continuous_const
  unfold dotZQ dotQ
  fun_prop

/-- Integer vectors lying in a subgroup and a rational cone. -/
def latticeConeIntersection
    (G : AddSubgroup (ZVec d)) (C : RatCone d) :
    AddSubmonoid (ZVec d) where
  carrier := {z | z ∈ G ∧ zToQ z ∈ C}
  zero_mem' := by
    exact ⟨G.zero_mem, by simpa using C.zero_mem⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨G.add_mem hx.1 hy.1, ?_⟩
    simpa only [map_add] using C.add_mem hx.2 hy.2

@[simp]
theorem mem_latticeConeIntersection
    (G : AddSubgroup (ZVec d)) (C : RatCone d) (z : ZVec d) :
    z ∈ latticeConeIntersection G C ↔ z ∈ G ∧ zToQ z ∈ C :=
  Iff.rfl

namespace MinkowskiWeylAux

/-- Every subgroup of `ℤ^d` admits a finite integer generating family. -/
theorem subgroup_generators (G : AddSubgroup (ZVec d)) :
    ∃ m : ℕ, ∃ g : Fin m → ZVec d, generatorGroup g = G := by
  classical
  let L : Submodule ℤ (ZVec d) :=
    { carrier := G
      zero_mem' := G.zero_mem
      add_mem' := fun hx hy => G.add_mem hx hy
      smul_mem' := by
        intro n z hz
        exact G.zsmul_mem hz n }
  -- CHECK: `Submodule.fg_of_noetherian` and the inferred Noetherian
  -- instance for the finite product `Fin d → ℤ`.
  have hL : L.FG := IsNoetherian.noetherian L
  rcases hL with ⟨s, hs⟩
  have hs' : Submodule.span ℤ (s : Set (ZVec d)) = L := by
    first
    | exact hs
    | exact hs.symm
  have hclosure : AddSubgroup.closure (s : Set (ZVec d)) = G := by
    apply le_antisymm
    · apply (AddSubgroup.closure_le _).2
      intro z hz
      change z ∈ L
      rw [← hs']
      exact Submodule.subset_span hz
    · let K := AddSubgroup.closure (s : Set (ZVec d))
      let M : Submodule ℤ (ZVec d) :=
        { carrier := K
          zero_mem' := K.zero_mem
          add_mem' := fun hx hy => K.add_mem hx hy
          smul_mem' := by
            intro n z hz
            exact K.zsmul_mem hz n }
      have hspan : Submodule.span ℤ (s : Set (ZVec d)) ≤ M := by
        apply Submodule.span_le.2
        intro z hz
        exact AddSubgroup.subset_closure hz
      intro z hz
      apply hspan
      rw [hs']
      exact hz
  rcases finset_range s with ⟨m, g, hg⟩
  refine ⟨m, g, ?_⟩
  rw [generatorGroup_eq_closure, hg, hclosure]

theorem latticeConeIntersection_eq_recession
    (G : AddSubgroup (ZVec d)) (C : RatCone d)
    {k : ℕ} (a : Fin k → ZVec d)
    (ha : ∀ x, x ∈ C ↔ ∀ i, 0 ≤ dotZQ (a i) x) :
    latticeConeIntersection G C = latticeRecessionCone G a := by
  ext z
  rw [mem_latticeConeIntersection, mem_latticeRecessionCone,
    mem_integerRecessionCone, ha]
  constructor
  · rintro ⟨hzG, hz⟩
    refine ⟨hzG, ?_⟩
    intro i
    have hi := hz i
    rw [dotZQ_zToQ] at hi
    exact_mod_cast hi
  · rintro ⟨hzG, hz⟩
    refine ⟨hzG, ?_⟩
    intro i
    rw [dotZQ_zToQ]
    exact_mod_cast hz i

theorem integer_halfspace_presentation
    (C : RatCone d) (hC : C.FG) :
    ∃ k : ℕ, ∃ a : Fin k → ZVec d,
      ∀ x, x ∈ C ↔ ∀ i, 0 ≤ dotZQ (a i) x := by
  classical
  rcases (fgCone_iff_finite_halfspaces C).1 hC with ⟨E, hE⟩
  rcases finset_range E with ⟨k, a, ha⟩
  refine ⟨k, a, ?_⟩
  intro x
  rw [hE x]
  constructor
  · intro hx i
    apply hx
    rw [← Finset.mem_coe, ← ha]
    exact ⟨i, rfl⟩
  · intro hx e he
    have he' : e ∈ Set.range a := by rw [ha]; exact he
    rcases he' with ⟨i, rfl⟩
    exact hx i

end MinkowskiWeylAux

/-- The homogeneous specialization of the lattice-relative polyhedron
decomposition. -/
theorem latticeConeIntersection_finitary
    (G : AddSubgroup (ZVec d)) {C : RatCone d} (hC : C.FG) :
    ∃ B : Finset (ZVec d),
      (latticeConeIntersection G C : Set (ZVec d)) =
        (B : Set (ZVec d)) +
          (latticeConeIntersection G C : Set (ZVec d)) := by
  classical
  rcases integer_halfspace_presentation C hC with ⟨k, a, ha⟩
  rcases subgroup_generators G with ⟨m, g, hg⟩
  have heq :=
    latticeConeIntersection_eq_recession G C a ha
  have hpoly :
      (G : Set (ZVec d)) ∩ integerPolyhedron a (fun _ => 0) =
        (latticeConeIntersection G C : Set (ZVec d)) := by
    rw [heq]
    ext z
    simp only [Set.mem_inter_iff, SetLike.mem_coe,
      mem_integerPolyhedron, mem_latticeRecessionCone,
      mem_integerRecessionCone]
  rcases lattice_integer_polyhedron_finitary
      G g hg a (fun _ => 0) with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rw [hpoly, ← heq] at hB
  exact hB

/-- Gordan's lemma relative to an arbitrary subgroup of `ℤ^d`.

For a homogeneous system the lattice recession monoid is the entire
intersection, so M4.4a's finite-generation theorem applies directly.
-/
theorem group_inter_fgCone_fg
    (G : AddSubgroup (ZVec d)) {C : RatCone d} (hC : C.FG) :
    (latticeConeIntersection G C).FG := by
  classical
  rcases integer_halfspace_presentation C hC with ⟨k, a, ha⟩
  rcases subgroup_generators G with ⟨m, g, hg⟩
  rw [latticeConeIntersection_eq_recession G C a ha]
  exact latticeRecessionCone_fg G g hg a

/-- Closed linearization is idempotent, without a finite-generation
hypothesis. -/
theorem closedLin_idempotent (P : AddSubmonoid (ZVec d)) :
    closedLin (closedLin P) = closedLin P := by
  have hgroup : groupHull (closedLin P) ≤ groupHull P := by
    -- CHECK: the omitted definition of `groupHull` is subgroup closure.
    change
      AddSubgroup.closure (closedLin P : Set (ZVec d)) ≤ groupHull P
    apply (AddSubgroup.closure_le _).2
    intro z hz
    exact ((mem_closedLin P z).1 hz).1
  have hcone :
      coneOf (closedLin P) ≤ (coneOf P).topologicalClosure := by
    apply coneOf_le_of_mem
    intro p hp
    apply ((coneOf P).mem_topologicalClosure (zToQ p)).2
    exact ((mem_closedLin P p).1 hp).2
  have hclosures :
      closure (coneOf (closedLin P) : Set (QVec d)) ⊆
        closure (coneOf P : Set (QVec d)) := by
    have hsub :
        (coneOf (closedLin P) : Set (QVec d)) ⊆
          closure (coneOf P : Set (QVec d)) := by
      intro x hx
      exact ((coneOf P).mem_topologicalClosure x).1 (hcone hx)
    have hh := closure_mono hsub
    simpa only [closure_closure] using hh
  apply le_antisymm
  · intro z hz
    rcases (mem_closedLin (closedLin P) z).1 hz with ⟨hzG, hzC⟩
    exact (mem_closedLin P z).2 ⟨hgroup hzG, hclosures hzC⟩
  · exact closedLin_extensive (closedLin P)

/-- On finitely generated monoids, closed linearization agrees with
linearization. -/
theorem closedLin_eq_lin_of_fg
    {P : AddSubmonoid (ZVec d)} (hP : P.FG) :
    closedLin P = lin P := by
  have hclosed := fg_cone_closed (coneOf_fg hP)
  ext z
  rw [mem_closedLin, mem_lin, hclosed.closure_eq]
  simp only [SetLike.mem_coe]

theorem fg_full_iff_closedLin_eq
    {P : AddSubmonoid (ZVec d)} (hP : P.FG) :
    Full P ↔ closedLin P = P := by
  rw [full_iff_lin_eq, closedLin_eq_lin_of_fg hP]

end BvasReach.M4

end
