import BvasReach.Spinoff.A394757Stmt

-- Credit: @PandaWill (first solve); shorter proofs by @alan-phobos-claude and @PandaWill; this version by @alan-phobos-claude.
-- Problem: A394757: Numbers k in A014574 (averages of twin prime pairs) such that gcd(k, sigma(k)) is prime.

open ArithmeticFunction OMA.S_oeis_a394757 Finset Nat

lemma G (p t : ℕ) : 1 + p ∣ ∑ i ∈ range (2 * t + 1 + 1), p ^ i := by
  induction t with
  | zero => simp [sum_range_succ]
  | succ t h =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, add_assoc]
    exact dvd_add h ⟨p ^ (2 * t + 2), by ring⟩

lemma S (m : ℕ) : IsSquare m ∨ 2 ∣ sigma 1 m ∨ 3 ∣ sigma 1 m := by
  induction m using recOnPrimeCoprime with
  | zero => exact .inl ⟨0, rfl⟩
  | prime_pow p n P =>
    rcases even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact .inl ⟨_, pow_add _ _ _⟩
    right
    rw [sigma_one_apply_prime_pow P]
    have h := G p t
    rcases P.eq_two_or_odd with rfl | e
    · exact .inr h
    · exact .inl (dvd_trans (by omega) h)
  | coprime a b _ _ h A B =>
    rw [isMultiplicative_sigma.map_mul_of_coprime h, prime_two.dvd_mul, prime_three.dvd_mul]
    have := @IsSquare.mul ℕ _ a b
    grind

lemma D {p k : ℕ} (P : p.Prime) : p ∣ k → p * p ∣ k ∨ sigma 1 p ∣ sigma 1 k := by
  rintro ⟨j, rfl⟩
  by_cases e : p ∣ j
  · exact .inl (Nat.mul_dvd_mul_left p e)
  right
  rw [isMultiplicative_sigma.map_mul_of_coprime (P.coprime_iff_not_dvd.2 e)]
  exact ⟨_, rfl⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a394757.main := by
  rintro k ⟨u, v, w⟩
  rcases S k with ⟨r, rfl⟩ | h
  · change (r * r - 1 * 1).Prime at u
    rw [Nat.mul_self_sub_mul_self_eq, Nat.prime_mul_iff] at u
    obtain rfl | rfl : r = 0 ∨ r = 2 := by omega
    all_goals exact absurd w (by decide)
  have : k ≠ 4 := by rintro rfl; exact absurd w (by decide)
  have := u.two_le
  have b : 3 ∣ k := by
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
    · omega
    · rcases u.eq_one_or_self_of_dvd 3 (by omega) with h | h <;> omega
    · rcases v.eq_one_or_self_of_dvd 3 (by omega) with h | h <;> omega
  have a : 2 ∣ k := by have := v.eq_two_or_odd; omega
  have : 4 ∣ k ∨ 3 ∣ sigma 1 k := D prime_two a
  have : 9 ∣ k ∨ 4 ∣ sigma 1 k := D prime_three b
  have H d (x : d ∣ k) (y : d ∣ sigma 1 k) := w.eq_one_or_self_of_dvd d (Nat.dvd_gcd x y)
  have := H 2 a
  have := H 3 b
  have := H 4
  constructor <;> omega
