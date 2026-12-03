import BvasReach.Spinoff.MO30359Stmt

open OMA.S_mo_30359

namespace MO30359

variable {G : Type*} [AddCommGroup G]

lemma shiftSum [Fintype G] {K : Type*} [AddCommMonoid K] (f : G → K) (a : G) :
    (∑ y, f (a + y)) = ∑ y, f y :=
  Equiv.sum_comp (Equiv.addLeft a) f

lemma sumDefect [Fintype G] {K : Type*} [CommRing K] (w : G → K) (x : G) :
    (∑ y, defect w x y) = (Fintype.card G : K) * w x := by
  simp only [defect, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [shiftSum w x] <;> ring

-- The row sums give the injective form of H, without a normalization hypothesis.
lemma rigid [Fintype G] {K : Type*} [Field K] [CharZero K] {u v : G → K}
    (h : ∀ x y, defect u x y = defect v x y) : u = v := by
  have hn : (Fintype.card G : K) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  funext x
  apply mul_left_cancel₀ hn
  calc
    _ = ∑ y, defect u x y := (sumDefect u x).symm
    _ = ∑ y, defect v x y := Finset.sum_congr rfl fun y _ => h x y
    _ = _ := sumDefect v x

lemma dZero {K : Type*} [AddCommGroup K] (x y : G) :
    defect (0 : G → K) x y = 0 := by simp [defect]

lemma dAdd {K : Type*} [AddCommGroup K] (u v : G → K) (x y : G) :
    defect (u + v) x y = defect u x y + defect v x y := by
  simp only [defect, Pi.add_apply]
  abel

lemma dSub {K : Type*} [AddCommGroup K] (u v : G → K) (x y : G) :
    defect (u - v) x y = defect u x y - defect v x y := by
  simp only [defect, Pi.sub_apply]
  abel

lemma valuesCocycle {w : G → ℚ} {b : Table G} (h0 : w 0 = 0)
    (h : ∀ x y, defect w x y = b x y) : cocycle b := by
  constructor
  · intro x
    have hh : (b 0 x : ℚ) = 0 := by
      rw [← h 0 x]
      simp [defect, h0]
    exact_mod_cast hh
  · intro x y z
    have hh : (b x y : ℚ) + b (x + y) z = (b y z : ℚ) + b x (y + z) := by
      rw [← h x y, ← h (x + y) z, ← h y z, ← h x (y + z)]
      simp only [defect, add_assoc] <;> ring
    exact_mod_cast hh

lemma recoverSpec [Fintype G] {b : Table G} (hb : cocycle b) :
    recover b 0 = 0 ∧ ∀ x y, defect (recover b) x y = b x y := by
  constructor
  · simp [recover, hb.1]
  · intro x y
    have hs :
        (∑ z : G, ((b x y : ℚ) + b (x + y) z)) =
        ∑ z : G, ((b y z : ℚ) + b x (y + z)) := by
      apply Finset.sum_congr rfl
      intro z _
      exact_mod_cast hb.2 x y z
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hs
    rw [shiftSum (fun z => (b x z : ℚ)) y] at hs
    have hn : (Fintype.card G : ℚ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
    unfold defect recover
    rw [← add_div, ← sub_div, div_eq_iff hn]
    linarith only [hs]

lemma part1a [Fintype G] (b : Table G) :
    cocycle b ↔ ∃! w : G → ℚ, w 0 = 0 ∧ ∀ x y, defect w x y = b x y := by
  constructor
  · intro hb
    have hr := recoverSpec hb
    refine ⟨recover b, hr, ?_⟩
    intro w hw
    exact rigid fun x y => (hw.2 x y).trans (hr.2 x y).symm
  · rintro ⟨w, hw, _⟩
    exact valuesCocycle hw.1 hw.2

lemma recoverWeight [Fintype G] {b : Table G} (hb : cocycle b) :
    weight (recover b) :=
  ⟨(recoverSpec hb).1, fun x y => ⟨b x y, (recoverSpec hb).2 x y⟩⟩

set_option maxHeartbeats 800000 in
lemma part1b [Fintype G] (b : Table G) (hb : cocycle b) :
    atom (recover b) ↔ b ≠ 0 ∧
      ∀ e : (x y : G) → Fin (b x y + 1), cocycle (fun x y => (e x y).val) →
        (∀ x y, (e x y).val = 0) ∨ ∀ x y, (e x y).val = b x y := by
  classical
  have hr := recoverSpec hb
  have hzero : recover b = 0 ↔ b = 0 := by
    constructor
    · intro h
      funext x y
      change b x y = 0
      have hh := hr.2 x y
      rw [h, dZero] at hh
      exact_mod_cast hh.symm
    · intro h
      rw [h]
      funext x
      simp [recover]
  constructor
  · intro ha
    refine ⟨fun h => ha.2.1 (hzero.mpr h), ?_⟩
    intro e he
    let c : Table G := fun x y => (e x y).val
    have hc : cocycle c := he
    have hl (x y : G) : c x y ≤ b x y := Nat.le_of_lt_succ (e x y).isLt
    have hs := recoverSpec hc
    have hv : weight (recover b - recover c) := by
      constructor
      · change recover b 0 - recover c 0 = 0
        rw [hr.1, hs.1, sub_self]
      · intro x y
        refine ⟨b x y - c x y, ?_⟩
        rw [dSub, hr.2, hs.2, Nat.cast_sub (hl x y)]
    rcases ha.2.2 (recover c) (recover b - recover c) (recoverWeight hc) hv
        (by abel) with h | h
    · left
      intro x y
      change c x y = 0
      have hh := hs.2 x y
      rw [h, dZero] at hh
      exact_mod_cast hh.symm
    · right
      intro x y
      change c x y = b x y
      have hd : recover b = recover c := sub_eq_zero.mp h
      have hh : (c x y : ℚ) = b x y := by
        rw [← hs.2 x y, ← hr.2 x y, hd]
      exact_mod_cast hh
  · rintro ⟨hn, htest⟩
    refine ⟨recoverWeight hb, fun h => hn (hzero.mp h), ?_⟩
    intro u v hu hv huv
    choose c hc using hu.2
    choose d hd using hv.2
    have hsum (x y : G) : c x y + d x y = b x y := by
      have hh : (c x y : ℚ) + (d x y : ℚ) = b x y := by
        rw [← hc x y, ← hd x y, ← dAdd u v x y, huv, hr.2]
      exact_mod_cast hh
    let e (x y : G) : Fin (b x y + 1) := ⟨c x y, by have := hsum x y; omega⟩
    have he : cocycle (fun x y => (e x y).val) :=
      valuesCocycle (b := c) hu.1 hc
    rcases htest e he with hz | hall
    · left
      apply rigid
      intro x y
      have hx : c x y = 0 := hz x y
      rw [dZero, hc x y, hx, Nat.cast_zero]
    · right
      apply rigid
      intro x y
      have hx : c x y = b x y := hall x y
      have hy : d x y = 0 := by have := hsum x y; omega
      rw [dZero, hd x y, hy, Nat.cast_zero]

lemma defectBound [Fintype G] {w z : G → ℝ} (hw : cone w)
    (hz : ∀ x y, defect w x y = 0 → defect z x y = 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ x y, |defect z x y| ≤ k * defect w x y := by
  classical
  let f (a : G × G) : ℝ := |defect z a.1 a.2| / defect w a.1 a.2
  have hf (a : G × G) : 0 ≤ f a := div_nonneg (abs_nonneg _) (hw.2 _ _)
  have hs : 0 ≤ ∑ a, f a := Finset.sum_nonneg fun a _ => hf a
  let k : ℝ := (∑ a, f a) + 1
  refine ⟨k, by dsimp only [k]; linarith only [hs], ?_⟩
  intro x y
  by_cases he : defect w x y = 0
  · simp [he, hz x y he]
  · have hp : 0 < defect w x y := lt_of_le_of_ne (hw.2 x y) (Ne.symm he)
    have hsingle : f (x, y) ≤ ∑ a, f a :=
      Finset.single_le_sum (f := f) (fun a _ => hf a) (Finset.mem_univ _)
    have hl : f (x, y) ≤ k := by dsimp only [k]; linarith only [hsingle]
    change |defect z x y| / defect w x y ≤ k at hl
    exact (div_le_iff₀ hp).mp hl

set_option maxHeartbeats 800000 in
lemma part2 [Fintype G] (w : G → ℝ) (hw : cone w) (hn : w ≠ 0) :
    extreme w ↔ ∀ z : G → ℝ, z 0 = 0 →
      (∀ x y, defect w x y = 0 → defect z x y = 0) → ∃ t : ℝ, z = t • w := by
  classical
  constructor
  · intro he z hz hker
    obtain ⟨k, hk, hb⟩ := defectBound hw hker
    have hk2 : 0 < 2 * k := by linarith
    let u (x : G) := (k * w x + z x) / (2 * k)
    let v (x : G) := (k * w x - z x) / (2 * k)
    have hu : cone u := by
      constructor
      · simp [u, hw.1, hz]
      · intro x y
        calc
          0 ≤ (k * defect w x y + defect z x y) / (2 * k) :=
            div_nonneg (by linarith only [(abs_le.mp (hb x y)).1]) hk2.le
          _ = defect u x y := by dsimp [u, defect]; ring
    have hv : cone v := by
      constructor
      · simp [v, hw.1, hz]
      · intro x y
        calc
          0 ≤ (k * defect w x y - defect z x y) / (2 * k) :=
            div_nonneg (by linarith only [(abs_le.mp (hb x y)).2]) hk2.le
          _ = defect v x y := by dsimp [v, defect]; ring
    have huv : u + v = w := by
      funext x
      change (k * w x + z x) / (2 * k) + (k * w x - z x) / (2 * k) = w x
      rw [← add_div, div_eq_iff hk2.ne'] <;> ring
    obtain ⟨t, _, ht⟩ := he.2.2 u v hu hv huv
    refine ⟨2 * k * t - k, ?_⟩
    funext x
    have hh := congrFun ht x
    change (k * w x + z x) / (2 * k) = t * w x at hh
    change z x = (2 * k * t - k) * w x
    linarith only [(div_eq_iff hk2.ne').mp hh]
  · intro h
    refine ⟨hw, hn, ?_⟩
    intro u v hu hv huv
    have hker (x y : G) (hxy : defect w x y = 0) : defect u x y = 0 := by
      rw [← huv, dAdd] at hxy
      linarith only [hxy, hu.2 x y, hv.2 x y]
    obtain ⟨t, ht⟩ := h u hu.1 hker
    refine ⟨t, ?_, ht⟩
    have hpos : ∃ x y, 0 < defect w x y := by
      by_contra! hnone
      apply hn
      apply rigid
      intro x y
      rw [dZero]
      exact le_antisymm (hnone x y) (hw.2 x y)
    obtain ⟨x, y, hxy⟩ := hpos
    have hscale : defect (t • w) x y = t * defect w x y := by
      change t * w x + t * w y - t * w (x + y) = t * (w x + w y - w (x + y))
      ring
    have hnn := hu.2 x y
    rw [ht, hscale] at hnn
    by_contra! hneg
    exact (not_lt_of_ge hnn) (mul_neg_of_neg_of_pos hneg hxy)

lemma vec4_two {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
lemma vec4_three {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

lemma cf2 : cyclicFour 2 = ![0, 1/2, 1, 1/2] := rfl
lemma cf3 : cyclicFour 3 = ![0, 3/4, 1/2, 1/4] := rfl

def FourData (w : Fin 4 → ℚ) (p q t u : ℕ) : Prop :=
  w 0 = 0 ∧
  w 1 + w 1 - w 2 = p ∧
  w 1 + w 2 - w 3 = q ∧
  w 2 + w 3 - w 1 = t ∧
  w 3 + w 3 - w 2 = u

lemma dataOfWeight {w : Fin 4 → ℚ} (h : weight w) :
    ∃ p q t u, FourData w p q t u := by
  obtain ⟨p, hp⟩ := h.2 1 1
  obtain ⟨q, hq⟩ := h.2 1 2
  obtain ⟨t, ht⟩ := h.2 2 3
  obtain ⟨u, hu⟩ := h.2 3 3
  exact ⟨p, q, t, u, h.1, hp, hq, ht, hu⟩

set_option maxHeartbeats 1000000 in
lemma weightOfData {w : Fin 4 → ℚ} {p q t u : ℕ} (h : FourData w p q t u) :
    weight w := by
  rcases h with ⟨h0, hp, hq, ht, hu⟩
  have hz (j : Fin 4) : ∃ n : ℕ, defect w 0 j = n := ⟨0, by simp [defect, h0]⟩
  have hflip (i j : Fin 4) (hij : ∃ n : ℕ, defect w i j = n) :
      ∃ n : ℕ, defect w j i = n := by
    have he : defect w j i = defect w i j := by
      unfold defect
      rw [add_comm (w j) (w i), add_comm j i]
    rwa [he]
  have h11 : ∃ n : ℕ, defect w 1 1 = n := ⟨p, hp⟩
  have h12 : ∃ n : ℕ, defect w 1 2 = n := ⟨q, hq⟩
  have h23 : ∃ n : ℕ, defect w 2 3 = n := ⟨t, ht⟩
  have h33 : ∃ n : ℕ, defect w 3 3 = n := ⟨u, hu⟩
  have h13 : ∃ n : ℕ, defect w 1 3 = n := by
    refine ⟨p + t, ?_⟩
    change w 1 + w 3 - w 0 = ((p + t : ℕ) : ℚ)
    rw [Nat.cast_add]
    linarith only [h0, hp, ht]
  have h22 : ∃ n : ℕ, defect w 2 2 = n := by
    refine ⟨q + t, ?_⟩
    change w 2 + w 2 - w 0 = ((q + t : ℕ) : ℚ)
    rw [Nat.cast_add]
    linarith only [h0, hq, ht]
  refine ⟨h0, ?_⟩
  intro x y
  fin_cases x <;> fin_cases y <;> first
    | exact hz _
    | exact hflip 0 _ (hz _)
    | exact h11
    | exact h12
    | exact hflip 1 2 h12
    | exact h13
    | exact hflip 1 3 h13
    | exact h22
    | exact h23
    | exact hflip 2 3 h23
    | exact h33

lemma dataBalance {w : Fin 4 → ℚ} {p q t u : ℕ} (h : FourData w p q t u) :
    p + t = q + u := by
  rcases h with ⟨_, hp, hq, ht, hu⟩
  have hh : (p : ℚ) + t = (q : ℚ) + u := by linarith only [hp, hq, ht, hu]
  exact_mod_cast hh

lemma dataDegree {w : Fin 4 → ℚ} {p q t u : ℕ} (h : FourData w p q t u) :
    w 1 + w 3 = ((p + t : ℕ) : ℚ) := by
  rcases h with ⟨_, hp, _, ht, _⟩
  rw [Nat.cast_add]
  linarith only [hp, ht]

lemma dataPos {w : Fin 4 → ℚ} {p q t u : ℕ} (h : FourData w p q t u) (hn : w ≠ 0) :
    0 < p + t := by
  have hb := dataBalance h
  by_contra hneg
  have ep : p = 0 := by omega
  have eqn : q = 0 := by omega
  have et : t = 0 := by omega
  have eu : u = 0 := by omega
  rcases h with ⟨h0, hp, hq, ht, hu⟩
  simp only [ep, eqn, et, eu, Nat.cast_zero] at hp hq ht hu
  have h1 : w 1 = 0 := by linarith only [hp, hq, ht, hu]
  have h2 : w 2 = 0 := by linarith only [hp, hq, ht, hu]
  have h3 : w 3 = 0 := by linarith only [hp, hq, ht, hu]
  apply hn
  funext x
  fin_cases x <;> first | exact h0 | exact h1 | exact h2 | exact h3

lemma degreeLower {w : Fin 4 → ℚ} (hw : weight w) (hn : w ≠ 0) : 1 ≤ w 1 + w 3 := by
  obtain ⟨p, q, t, u, h⟩ := dataOfWeight hw
  have hp : 1 ≤ p + t := dataPos h hn
  rw [dataDegree h]
  exact_mod_cast hp

lemma dataSub {w v : Fin 4 → ℚ} {p q t u a b c d : ℕ}
    (h : FourData w p q t u) (g : FourData v a b c d)
    (ha : a ≤ p) (hb : b ≤ q) (hc : c ≤ t) (hd : d ≤ u) :
    FourData (w - v) (p - a) (q - b) (t - c) (u - d) := by
  rcases h with ⟨h0, hp, hq, ht, hu⟩
  rcases g with ⟨g0, ga, gb, gc, gd⟩
  refine ⟨by simp [Pi.sub_apply, h0, g0], ?_, ?_, ?_, ?_⟩ <;>
    simp only [Pi.sub_apply, Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_sub hc,
      Nat.cast_sub hd] <;>
    linarith only [hp, hq, ht, hu, ga, gb, gc, gd]

set_option maxHeartbeats 800000 in
lemma rowCert (i : Fin 4) :
    ∃ p q t u, FourData (cyclicFour i) p q t u ∧ p + t = 1 := by
  fin_cases i
  · exact ⟨0, 0, 1, 1, by norm_num [FourData, cyclicFour, vec4_two, vec4_three], rfl⟩
  · exact ⟨1, 0, 0, 1, by norm_num [FourData, cyclicFour, vec4_two, vec4_three], rfl⟩
  · exact ⟨0, 1, 1, 0, by norm_num [FourData, cyclicFour, vec4_two, vec4_three], rfl⟩
  · exact ⟨1, 1, 0, 0, by norm_num [FourData, cyclicFour, vec4_two, vec4_three], rfl⟩

lemma rowGood (i : Fin 4) : weight (cyclicFour i) ∧ cyclicFour i 1 + cyclicFour i 3 = 1 := by
  obtain ⟨p, q, t, u, h, hpt⟩ := rowCert i
  refine ⟨weightOfData h, ?_⟩
  rw [dataDegree h, hpt, Nat.cast_one]

lemma rowNonzero (i : Fin 4) : cyclicFour i ≠ 0 := by
  intro h
  have hg := (rowGood i).2
  rw [h] at hg
  norm_num at hg

set_option maxHeartbeats 800000 in
lemma pickRow (p q t u : ℕ) (h : p + t = q + u) (hn : 0 < p + t) :
    ∃ (i : Fin 4) (a b c d : ℕ), FourData (cyclicFour i) a b c d ∧
      a ≤ p ∧ b ≤ q ∧ c ≤ t ∧ d ≤ u := by
  by_cases ep : p = 0
  · by_cases eqn : q = 0
    · refine ⟨0, 0, 0, 1, 1, by norm_num [FourData, cyclicFour, vec4_two, vec4_three], ?_, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨2, 0, 1, 1, 0, by rw [cf2]; norm_num [FourData, vec4_two, vec4_three], ?_, ?_, ?_, ?_⟩ <;> omega
  · by_cases eqn : q = 0
    · refine ⟨1, 1, 0, 0, 1, by norm_num [FourData, cyclicFour, vec4_two, vec4_three], ?_, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨3, 1, 1, 0, 0, by rw [cf3]; norm_num [FourData, vec4_two, vec4_three], ?_, ?_, ?_, ?_⟩ <;> omega

lemma part3 (w : Fin 4 → ℚ) : atom w ↔ ∃ i, w = cyclicFour i := by
  constructor
  · intro ha
    obtain ⟨p, q, t, u, h⟩ := dataOfWeight ha.1
    obtain ⟨i, a, b, c, d, g, hab, hbb, hcb, hdb⟩ :=
      pickRow p q t u (dataBalance h) (dataPos h ha.2.1)
    have hv := weightOfData (dataSub h g hab hbb hcb hdb)
    rcases ha.2.2 (cyclicFour i) (w - cyclicFour i) (rowGood i).1 hv
        (by abel) with hi | hz
    · exact (rowNonzero i hi).elim
    · exact ⟨i, sub_eq_zero.mp hz⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(rowGood i).1, rowNonzero i, ?_⟩
    intro u v hu hv huv
    by_cases h : u = 0
    · exact Or.inl h
    · right
      by_contra hn
      have h1 := congrFun huv (1 : Fin 4)
      have h3 := congrFun huv (3 : Fin 4)
      change u 1 + v 1 = cyclicFour i 1 at h1
      change u 3 + v 3 = cyclicFour i 3 at h3
      linarith only [degreeLower hu h, degreeLower hv hn, (rowGood i).2, h1, h3]

end MO30359

theorem OMA.solution : type_of% @OMA.S_mo_30359.main := by
  refine ⟨?_, ?_, MO30359.part3⟩
  · intro G _ _ b
    exact ⟨MO30359.part1a b, MO30359.part1b b⟩
  · intro G _ _ w hw hn
    exact MO30359.part2 w hw hn
