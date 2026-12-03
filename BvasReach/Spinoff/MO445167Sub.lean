import BvasReach.Spinoff.MO445167Stmt

open OMA.S_mo_445167

namespace MO445167

open scoped BigOperators

def Primitive {I : Type*} (T : I → ℤ) : Prop :=
  ∀ n : ℕ, (∀ i, (n : ℤ) ∣ T i) → n = 1

lemma gcd_one_iff {I : Type*} [Fintype I] (T : I → ℤ) :
    (Finset.univ.gcd (fun i => (T i).natAbs) = 1) ↔ Primitive T := by
  constructor
  · intro h n hd
    have hh : n ∣ Finset.univ.gcd (fun i => (T i).natAbs) :=
      Finset.dvd_gcd fun i _ => Int.natCast_dvd.mp (hd i)
    rw [h] at hh
    exact Nat.dvd_one.mp hh
  · intro h
    apply h
    intro i
    exact Int.natCast_dvd.mpr
      (Finset.gcd_dvd (f := fun k => (T k).natAbs) (Finset.mem_univ i))

noncomputable def entries {d m : ℕ} (A : Generators d m) (s : Fin d → Fin m) : ℤ :=
  Matrix.det (Matrix.of fun i => A i (s i))

noncomputable def tensorValue {d m : ℕ} (T : (Fin d → Fin m) → ℤ)
    (x : Fin d → Fin m → ℤ) : ℤ :=
  ∑ s : Fin d → Fin m, (∏ i, x i (s i)) * T s

lemma test_iff_primitive {d m : ℕ} (A : Generators d m) :
    basisTest A = true ↔ Primitive (entries A) := by
  change ((Finset.univ.gcd (fun s => (entries A s).natAbs) == 1) = true) ↔ _
  exact beq_iff_eq.trans (gcd_one_iff (entries A))

lemma expansion {d m : ℕ} (A : Generators d m) (x : Fin d → Fin m → ℤ) :
    Matrix.det (Matrix.of fun i => ∑ j, x i j • A i j) =
      tensorValue (entries A) x := by
  let F := (Matrix.detRowAlternating (n := Fin d) (R := ℤ)).toMultilinearMap
  change F (fun i => ∑ j, x i j • A i j) =
    ∑ s : Fin d → Fin m, (∏ i, x i (s i)) * F (fun i => A i (s i))
  -- CHECK: MultilinearMap.map_sum and MultilinearMap.map_smul_univ
  rw [F.map_sum (α := fun _ => Fin m) (fun i j => x i j • A i j)]
  apply Finset.sum_congr rfl
  intro s _
  simpa only [RingHom.id_apply, smul_eq_mul] using
    F.map_smul_univ (fun i => x i (s i)) (fun i => A i (s i))

lemma test_of_admits {d m : ℕ} (A : Generators d m) :
    AdmitsBasis A → basisTest A = true := by
  rintro ⟨x, hx⟩
  apply (test_iff_primitive A).2
  intro n hn
  rw [expansion A x] at hx
  have hd : (n : ℤ) ∣ tensorValue (entries A) x := by
    unfold tensorValue
    apply Finset.dvd_sum
    intro s _
    exact dvd_mul_of_dvd_right (hn s) _
  have hh := Int.natCast_dvd.mp hd
  rw [hx] at hh
  exact Nat.dvd_one.mp hh

lemma divides_of_minimal_shift {a b : ℤ} (ha : 0 < a)
    (h : ∀ c : ℤ, 0 < b + c * a → a ≤ b + c * a) : a ∣ b := by
  apply Int.dvd_of_emod_eq_zero
  by_contra hn
  have hnon := Int.emod_nonneg b ha.ne'
  have hp : 0 < b % a := by omega
  have he : b + (-(b / a)) * a = b % a := by
    rw [Int.emod_def]
    ring
  have hl := h (-(b / a)) (by simpa only [he] using hp)
  rw [he] at hl
  exact (not_le_of_gt (Int.emod_lt_of_pos b ha)) hl

section Pairing

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def pairVal (M : Matrix I J ℤ) (u : I → ℤ) (v : J → ℤ) : ℤ :=
  dotProduct u (M.mulVec v)

lemma pairVal_left (M : Matrix I J ℤ) (u w : I → ℤ) (v : J → ℤ) (c : ℤ) :
    pairVal M (u + c • w) v = pairVal M u v + c * pairVal M w v := by
  simp only [pairVal, add_dotProduct, smul_dotProduct, smul_eq_mul]

lemma pairVal_right (M : Matrix I J ℤ) (u : I → ℤ) (v t : J → ℤ) (c : ℤ) :
    pairVal M u (v + c • t) = pairVal M u v + c * pairVal M u t := by
  simp only [pairVal, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

lemma least_positive_pair (M : Matrix I J ℤ) (hne : ∃ k j, M k j ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ (∃ u v, pairVal M u v = (n : ℤ)) ∧
      ∀ z : ℤ, 0 < z → (∃ u v, pairVal M u v = z) → (n : ℤ) ≤ z := by
  classical
  let P (n : ℕ) : Prop := 0 < n ∧ ∃ u v, pairVal M u v = (n : ℤ)
  have ex : ∃ n, P n := by
    obtain ⟨k, j, hkj⟩ := hne
    refine ⟨(M k j).natAbs, Int.natAbs_pos.mpr hkj,
      Pi.single k (M k j).sign, Pi.single j 1, ?_⟩
    simp only [pairVal, single_dotProduct, Matrix.mulVec_single_one]
    exact Int.sign_mul_self_eq_natAbs (M k j)
  let n := Nat.find ex
  obtain ⟨hn, huv⟩ : P n := Nat.find_spec ex
  refine ⟨n, hn, huv, ?_⟩
  rintro z hz ⟨w, t, hwt⟩
  have hc : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
  have hzP : P z.toNat := ⟨by omega, w, t, hwt.trans hc.symm⟩
  have hh : n ≤ z.toNat := Nat.find_min' ex hzP
  omega

set_option maxHeartbeats 800000 in
lemma unit_pair (M : Matrix I J ℤ)
    (hM : ∀ n : ℕ, (∀ k j, (n : ℤ) ∣ M k j) → n = 1) :
    ∃ u v, pairVal M u v = 1 := by
  classical
  have hnz : ∃ k j, M k j ≠ 0 := by
    by_contra hnone
    have hz (k : I) (j : J) : M k j = 0 := by
      by_contra hk
      exact hnone ⟨k, j, hk⟩
    have hbad := hM 0 (fun k j => by simp [hz k j])
    omega
  obtain ⟨n, hn, ⟨u, v, huv⟩, hmin⟩ := least_positive_pair M hnz
  have hpos : 0 < (n : ℤ) := by exact_mod_cast hn
  have hleft (w : I → ℤ) : (n : ℤ) ∣ pairVal M w v := by
    apply divides_of_minimal_shift hpos
    intro c hc
    exact hmin _ hc ⟨w + c • u, v, by rw [pairVal_left, huv]⟩
  have hright (w : I → ℤ) (hw : pairVal M w v = (n : ℤ)) (t : J → ℤ) :
      (n : ℤ) ∣ pairVal M w t := by
    apply divides_of_minimal_shift hpos
    intro c hc
    exact hmin _ hc ⟨w, t + c • v, by rw [pairVal_right, hw]⟩
  have hall (w : I → ℤ) (t : J → ℤ) : (n : ℤ) ∣ pairVal M w t := by
    obtain ⟨q, hq⟩ := hleft w
    have hadj : pairVal M (w + (1 - q) • u) v = (n : ℤ) := by
      rw [pairVal_left, hq, huv]
      ring
    obtain ⟨a, ha⟩ := hright (w + (1 - q) • u) hadj t
    obtain ⟨b, hb⟩ := hright u huv t
    rw [pairVal_left, hb] at ha
    refine ⟨a - (1 - q) * b, ?_⟩
    linear_combination ha
  have hn1 : n = 1 := by
    apply hM
    intro k j
    have hkj := hall (Pi.single k 1) (Pi.single j 1)
    simp only [pairVal, single_one_dotProduct, Matrix.mulVec_single_one] at hkj
    exact hkj
  exact ⟨u, v, by simpa only [hn1, Nat.cast_one] using huv⟩

lemma primitive_vector (M : Matrix I J ℤ)
    (hM : ∀ n : ℕ, (∀ k j, (n : ℤ) ∣ M k j) → n = 1) :
    ∃ v : J → ℤ, Primitive (fun k => ∑ j, M k j * v j) := by
  obtain ⟨u, v, huv⟩ := unit_pair M hM
  refine ⟨v, ?_⟩
  intro n hn
  have hd : (n : ℤ) ∣ pairVal M u v := by
    change (n : ℤ) ∣ ∑ k, u k * (∑ j, M k j * v j)
    apply Finset.dvd_sum
    intro k _
    exact dvd_mul_of_dvd_right (hn k) _
  rw [huv] at hd
  simpa only [Int.natAbs_one, Nat.dvd_one] using Int.natCast_dvd.mp hd

end Pairing

lemma sum_cons_indices {d m : ℕ} (f : (Fin (d + 1) → Fin m) → ℤ) :
    (∑ s, f s) = ∑ t : Fin d → Fin m, ∑ j : Fin m, f (Fin.cons j t) := by
  let e := Fin.consEquiv (fun _ : Fin (d + 1) => Fin m)
  calc
    (∑ s, f s) = ∑ p : Fin m × (Fin d → Fin m), f (e p) := (e.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type_right (fun p => f (e p))

lemma tensor_cons {d m : ℕ} (T : (Fin (d + 1) → Fin m) → ℤ)
    (v : Fin m → ℤ) (x : Fin d → Fin m → ℤ) :
    tensorValue T (Fin.cons v x) =
      tensorValue (fun t : Fin d → Fin m => ∑ j : Fin m, T (Fin.cons j t) * v j) x := by
  unfold tensorValue
  rw [sum_cons_indices (d := d) (m := m)]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

lemma tensor_primitive {m : ℕ} (d : ℕ) :
    ∀ T : (Fin d → Fin m) → ℤ, Primitive T →
      ∃ x : Fin d → Fin m → ℤ, (tensorValue T x).natAbs = 1 := by
  classical
  induction d with
  | zero =>
    intro T h
    let s₀ : Fin 0 → Fin m := Fin.elim0
    have he (s : Fin 0 → Fin m) : s = s₀ := by
      funext i
      exact Fin.elim0 i
    have hs : (Finset.univ : Finset (Fin 0 → Fin m)) = {s₀} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun s _ => he s⟩
    have habs : (T s₀).natAbs = 1 := by
      apply h
      intro s
      rw [he s]
      exact Int.natCast_dvd.mpr (dvd_refl _)
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    simpa only [tensorValue, hs, Finset.sum_singleton, Fin.prod_univ_zero, one_mul] using habs
  | succ d ih =>
    intro T h
    let M : Matrix (Fin d → Fin m) (Fin m) ℤ :=
      Matrix.of fun t j => T (Fin.cons j t)
    have hM : ∀ n : ℕ, (∀ t j, (n : ℤ) ∣ M t j) → n = 1 := by
      intro n hd
      apply h n
      intro s
      have ht := hd (Fin.tail s) (s 0)
      change (n : ℤ) ∣ T (Fin.cons (s 0) (Fin.tail s)) at ht
      simpa only [Fin.cons_self_tail] using ht
    obtain ⟨v, hv⟩ := primitive_vector M hM
    obtain ⟨x, hx⟩ := ih (fun t => ∑ j, M t j * v j) hv
    refine ⟨Fin.cons v x, ?_⟩
    rw [tensor_cons]
    exact hx

theorem result (d m : ℕ) (A : Generators d m) :
    basisTest A = true ↔ AdmitsBasis A := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := tensor_primitive d (entries A) ((test_iff_primitive A).1 h)
    exact ⟨x, (congrArg Int.natAbs (expansion A x)).trans hx⟩
  · exact test_of_admits A

end MO445167

theorem OMA.solution : type_of% @OMA.S_mo_445167.main := MO445167.result
