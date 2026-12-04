import BvasReach.Spinoff.A394757Stmt

-- Credit: @PandaWill (first solve); shorter proofs by @alan-phobos-claude and @PandaWill; this version by @alan-phobos-claude.
-- Problem: A394757: Numbers k in A014574 (averages of twin prime pairs) such that gcd(k, sigma(k)) is prime.

open ArithmeticFunction OMA.S_oeis_a394757 Finset

lemma L1 (p t : ℕ) : 1 + p ∣ ∑ i ∈ range (2 * t + 1 + 1), p ^ i := by
  induction t with
  | zero => simp [sum_range_succ]
  | succ t h =>
    rw [show 2 * (t + 1) + 1 + 1 = 2 * t + 1 + 1 + 1 + 1 by ring,
      sum_range_succ, sum_range_succ, add_assoc]
    exact dvd_add h ⟨p ^ (2 * t + 2), by ring⟩

lemma L2 (m : ℕ) : Nat.Coprime (sigma 1 m) 6 → IsSquare m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => exact fun _ => ⟨0, rfl⟩
  | prime_pow p n hp =>
    intro h
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨_, pow_add _ _ _⟩
    rw [sigma_one_apply_prime_pow hp] at h
    have := h.coprime_dvd_left (L1 p t)
    rcases hp.eq_two_or_odd' with rfl | ⟨r, rfl⟩
    · exact absurd this (by decide)
    · exact absurd (this.coprime_dvd_left (by omega : 2 ∣ _)) (by decide)
  | coprime a b _ _ h A B =>
    intro e
    rw [isMultiplicative_sigma.map_mul_of_coprime h] at e
    exact (A e.coprime_mul_right).mul (B e.coprime_mul_left)

lemma L3 {p j : ℕ} (P : p.Prime) (h : ¬ p ∣ j) : p + 1 ∣ sigma 1 (p * j) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (P.coprime_iff_not_dvd.2 h),
    ← pow_one p, sigma_one_apply_prime_pow P]
  exact Dvd.dvd.mul_right (by simp [sum_range_succ, add_comm]) _

theorem OMA.solution : type_of% @OMA.S_oeis_a394757.main := by
  rintro k ⟨u, v, w⟩
  have N : k ≠ 4 := by rintro rfl; exact absurd w (by decide)
  have := u.two_le
  have b : 3 ∣ k := by
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
    · omega
    · rcases u.eq_one_or_self_of_dvd 3 (by omega) with h | h <;> omega
    · rcases v.eq_one_or_self_of_dvd 3 (by omega) with h | h <;> omega
  have a : 2 ∣ k := by have := v.eq_two_or_odd; omega
  have P := Nat.prime_two
  have Q := Nat.prime_three
  have K {q : ℕ} (h : q.Prime) (x : q ∣ k) (y : q ∣ sigma 1 k) :=
    (w.dvd_iff_eq h.ne_one).1 (Nat.dvd_gcd x y)
  have A := K P a
  have B := K Q b
  have : 9 ∣ k := by
    by_contra n
    have e := L3 Q (by omega : ¬ 3 ∣ k / 3)
    rw [Nat.mul_div_cancel' b] at e
    have := A (dvd_trans ⟨2, rfl⟩ e)
    have z : ¬ 4 ∣ k := fun h => by have : 4 ∣ divisorGcd k := Nat.dvd_gcd h e; omega
    have f := L3 P (by omega : ¬ 2 ∣ k / 2)
    rw [Nat.mul_div_cancel' a] at f
    have := B f
    omega
  refine ⟨by omega, ?_⟩
  by_cases x : 2 ∣ sigma 1 k
  · exact .inl (A x)
  by_cases y : 3 ∣ sigma 1 k
  · exact .inr (B y)
  obtain ⟨r, rfl⟩ := L2 k
    ((P.coprime_iff_not_dvd.2 x).symm.mul_right (Q.coprime_iff_not_dvd.2 y).symm)
  rw [show r * r - 1 = (r + 1) * (r - 1) from Nat.mul_self_sub_mul_self_eq r 1,
    Nat.prime_mul_iff] at u
  obtain rfl | rfl : r = 0 ∨ r = 2 := by rcases u with l | l <;> omega
  all_goals exact absurd w (by decide)
