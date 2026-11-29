import BvasReach.M4.Geometry.Interface
import BvasReach.M4.Amalgamation

namespace BvasReach.M4

open BranchingVAS
open scoped Pointwise

variable {d : ℕ}

def ContextRel (b : Bvas d) : Set (NVec (d + d)) :=
  {v | ∃ x y : NVec d, v = Fin.append x y ∧ ContextReach b x y}

def markerPair {α : Type*} (a t : α) : Fin 2 → α :=
  fun j => if j = 0 then a else t

def doubleVec {α : Type*} (a t : α) (x y : Fin d → α) :
    Fin (2 + (d + d)) → α :=
  Fin.append (markerPair a t) (Fin.append x y)

def double (b : Bvas d) : Bvas (2 + (d + d)) :=
  let lift := fun r : ZVec d => doubleVec 0 0 0 r
  let generators := fun a t : ℤ => List.ofFn fun i : Fin d =>
    let u : ZVec d := fun j => if j = i then 1 else 0
    doubleVec a t u u
  { axioms := [doubleVec 1 0 (0 : ZVec d) 0, doubleVec 0 1 (0 : ZVec d) 0]
        ++ b.axioms.map lift
    unaryRules := b.unaryRules.map lift ++ generators (-1) 1 ++ generators 1 (-1)
    binaryRules := b.binaryRules.map lift }

def markerLift (R : Set (NVec (d + d))) : Set (NVec (2 + (d + d))) :=
  (fun v => Fin.append (markerPair (1 : ℕ) 0) v) '' R

def projectXY {α : Type*} (v : Fin (2 + (d + d)) → α) : Fin (d + d) → α :=
  fun i => v (Fin.natAdd 2 i)

private theorem double_components {α : Type*} {a t a' t' : α}
    {x y x' y' : Fin d → α}
    (h : doubleVec a t x y = doubleVec a' t' x' y') :
    a = a' ∧ t = t' ∧ x = x' ∧ y = y' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e := congrFun h (Fin.castAdd (d + d) (0 : Fin 2))
    simpa only [doubleVec, Fin.append_left, markerPair, if_pos rfl, ↓reduceIte] using e
  · have e := congrFun h (Fin.castAdd (d + d) (1 : Fin 2))
    have hn : (1 : Fin 2) ≠ 0 := by decide
    simpa only [doubleVec, Fin.append_left, markerPair, if_neg hn] using e
  · funext i
    have e := congrFun h (Fin.natAdd 2 (Fin.castAdd d i))
    simpa only [doubleVec, Fin.append_right, Fin.append_left] using e
  · funext i
    have e := congrFun h (Fin.natAdd 2 (Fin.natAdd d i))
    simpa only [doubleVec, Fin.append_right] using e

private theorem double_decompose (v : NVec (2 + (d + d))) :
    ∃ (a t : ℕ) (x y : NVec d), v = doubleVec a t x y := by
  let m : Fin 2 → ℕ := fun j => v (Fin.castAdd (d + d) j)
  let u : NVec (d + d) := projectXY v
  let x : NVec d := fun i => u (Fin.castAdd d i)
  let y : NVec d := fun i => u (Fin.natAdd d i)
  have hm : markerPair (m 0) (m 1) = m := by
    funext j
    fin_cases j <;> simp [markerPair]
  have hu : Fin.append x y = u := Fin.append_castAdd_natAdd
  have hv : Fin.append m u = v := Fin.append_castAdd_natAdd
  refine ⟨m 0, m 1, x, y, ?_⟩
  unfold doubleVec
  rw [hm, hu]
  exact hv.symm

private theorem double_cast_apply {n : ℕ} (v : NVec n) (i : Fin n) :
    toZ v i = (v i : ℤ) := rfl

private theorem double_cast_zero : toZ (0 : NVec d) = 0 := rfl

private theorem double_cast (a t : ℕ) (x y : NVec d) :
    toZ (doubleVec a t x y) = doubleVec (a : ℤ) (t : ℤ) (toZ x) (toZ y) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [double_cast_apply, doubleVec, Fin.append_left, markerPair]
    by_cases h : j = 0 <;> simp [h]
  · intro j
    refine Fin.addCases ?_ ?_ j <;> intro k <;>
      simp only [double_cast_apply, doubleVec, Fin.append_right, Fin.append_left]

private theorem double_add {α : Type*} [Add α] (a t a' t' : α)
    (x y x' y' : Fin d → α) :
    doubleVec a t x y + doubleVec a' t' x' y' =
      doubleVec (a + a') (t + t') (x + x') (y + y') := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [Pi.add_apply, doubleVec, Fin.append_left, markerPair]
    by_cases h : j = 0 <;> simp [h]
  · intro j
    refine Fin.addCases ?_ ?_ j <;> intro k <;>
      simp only [Pi.add_apply, doubleVec, Fin.append_right, Fin.append_left]

private def doubleUnit {α : Type*} [Zero α] [One α] (i : Fin d) : Fin d → α :=
  fun j => if j = i then 1 else 0

private theorem double_cast_unit (i : Fin d) :
    toZ (doubleUnit i : NVec d) = (doubleUnit i : ZVec d) := by
  funext j
  by_cases h : j = i <;> simp [double_cast_apply, doubleUnit, h]

private theorem double_axiom_iff (b : Bvas d) (z : ZVec (2 + (d + d))) :
    z ∈ (double b).axioms ↔
      z = doubleVec 1 0 (0 : ZVec d) 0 ∨
      z = doubleVec 0 1 (0 : ZVec d) 0 ∨
      ∃ r ∈ b.axioms, doubleVec 0 0 0 r = z := by
  simp only [double, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, or_assoc]

private theorem double_unary_iff (b : Bvas d) (z : ZVec (2 + (d + d))) :
    z ∈ (double b).unaryRules ↔
      (∃ r ∈ b.unaryRules, doubleVec 0 0 0 r = z) ∨
      (∃ i : Fin d, doubleVec (-1) 1 (doubleUnit i) (doubleUnit i) = z) ∨
      ∃ i : Fin d, doubleVec 1 (-1) (doubleUnit i) (doubleUnit i) = z := by
  simp only [double, doubleUnit, List.mem_append, List.mem_map,
    List.mem_ofFn, or_assoc]
  exact Iff.rfl

private theorem double_binary_iff (b : Bvas d) (z : ZVec (2 + (d + d))) :
    z ∈ (double b).binaryRules ↔
      ∃ r ∈ b.binaryRules, doubleVec 0 0 0 r = z := by
  simp only [double, List.mem_map]

private theorem double_run_unary {b : Bvas d} {v w : NVec d} {r : ZVec d}
    (hr : r ∈ b.unaryRules) (hv : v ∈ ReachSet b)
    (e : toZ w = toZ v + r) : w ∈ ReachSet b := by
  obtain ⟨p, hp⟩ := hv
  exact ⟨.unary r hr p e, hp⟩

private theorem double_run_binary {b : Bvas d} {u v w : NVec d} {r : ZVec d}
    (hr : r ∈ b.binaryRules) (hu : u ∈ ReachSet b) (hv : v ∈ ReachSet b)
    (e : toZ w = toZ u + toZ v + r) : w ∈ ReachSet b := by
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  exact ⟨.binary r hr p q e, (leavesIn_append _ _ _).mpr ⟨hp, hq⟩⟩

private theorem double_lift_unary {b : Bvas d} {a t : ℕ}
    {x v w : NVec d} {r : ZVec d} (hr : r ∈ b.unaryRules)
    (hv : doubleVec a t x v ∈ ReachSet (double b))
    (e : toZ w = toZ v + r) :
    doubleVec a t x w ∈ ReachSet (double b) := by
  apply double_run_unary (r := doubleVec 0 0 0 r)
    ((double_unary_iff b _).mpr (Or.inl ⟨r, hr, rfl⟩)) hv
  simp only [double_cast, double_add, add_zero, e]

private theorem double_lift_binary {b : Bvas d} {a t a' t' : ℕ}
    {x x' u v w : NVec d} {r : ZVec d} (hr : r ∈ b.binaryRules)
    (hu : doubleVec a t x u ∈ ReachSet (double b))
    (hv : doubleVec a' t' x' v ∈ ReachSet (double b))
    (e : toZ w = toZ u + toZ v + r) :
    doubleVec (a + a') (t + t') (x + x') w ∈ ReachSet (double b) := by
  apply double_run_binary (r := doubleVec 0 0 0 r)
    ((double_binary_iff b _).mpr ⟨r, hr, rfl⟩) hu hv
  simp only [double_cast, double_add, Nat.cast_add, toZ_add, add_zero, e]

private theorem double_lift_plain {b : Bvas d} {w : NVec d}
    (p : Derivation b w) :
    LeavesIn (Initial b) p.src →
      doubleVec 0 0 (0 : NVec d) w ∈ ReachSet (double b) := by
  induction p with
  | leaf c =>
      intro hp
      have hc := (leavesIn_singleton (Initial b) c).mp hp
      apply initial_subset_reachSet
      change toZ (doubleVec 0 0 (0 : NVec d) c) ∈ (double b).axioms
      apply (double_axiom_iff b _).mpr
      exact Or.inr (Or.inr ⟨toZ c, hc, by
        simp only [double_cast, Nat.cast_zero, double_cast_zero]⟩)
  | unary r hr p e ih =>
      intro hp
      exact double_lift_unary hr (ih hp) e
  | binary r hr p q e ihp ihq =>
      intro h
      obtain ⟨hp, hq⟩ := (leavesIn_append _ p.src q.src).mp h
      simpa only [zero_add] using double_lift_binary hr (ihp hp) (ihq hq) e

private def DoubleDecoded (b : Bvas d) (a t : ℕ) (x y : NVec d) : Prop :=
  (a + t = 0 → x = 0 ∧ y ∈ ReachSet b) ∧
  (a + t = 1 → ContextReach b x y)

private theorem double_decode_marker {b : Bvas d} {a t : ℕ}
    {x y : NVec d} {s u : ℤ} (hm : s + u = 1)
    (e : doubleVec (a : ℤ) (t : ℤ) (toZ x) (toZ y) =
      doubleVec s u 0 0) : DoubleDecoded b a t x y := by
  obtain ⟨ha, ht, hx, hy⟩ := double_components e
  have he : x = y := toZ_injective (hx.trans hy.symm)
  constructor
  · intro h
    omega
  · intro _
    rw [he]
    exact contextReach_refl y

private theorem double_decode_generator {b : Bvas d} {a t c k : ℕ}
    {x y v w : NVec d} {s u : ℤ} (i : Fin d)
    (hs : (s = -1 ∧ u = 1) ∨ (s = 1 ∧ u = -1))
    (hd : DoubleDecoded b c k v w)
    (e : doubleVec (a : ℤ) (t : ℤ) (toZ x) (toZ y) =
      doubleVec ((c : ℤ) + s) ((k : ℤ) + u)
        (toZ v + doubleUnit i) (toZ w + doubleUnit i)) :
    DoubleDecoded b a t x y := by
  obtain ⟨ha, ht, hx, hy⟩ := double_components e
  have ex : x = v + doubleUnit i := toZ_injective (by
    rw [toZ_add, double_cast_unit]
    exact hx)
  have ey : y = w + doubleUnit i := toZ_injective (by
    rw [toZ_add, double_cast_unit]
    exact hy)
  constructor
  · intro h
    rcases hs with ⟨hs, hu⟩ | ⟨hs, hu⟩ <;> omega
  · intro h
    have h1 : c + k = 1 := by
      rcases hs with ⟨hs, hu⟩ | ⟨hs, hu⟩ <;> omega
    obtain ⟨C, hC⟩ := contextReach_iff_context.mp (hd.2 h1)
    rw [ex, ey]
    exact contextReach_iff_context.mpr
      ⟨C.raise (doubleUnit i), (C.sideIn_raise _ _).mpr hC⟩

private theorem double_decode {b : Bvas d} {w : NVec (2 + (d + d))}
    (p : Derivation (double b) w) :
    LeavesIn (Initial (double b)) p.src →
      ∀ (a t : ℕ) (x y : NVec d),
        w = doubleVec a t x y → DoubleDecoded b a t x y := by
  induction p with
  | leaf w =>
      intro hp a t x y ew
      have hi := (leavesIn_singleton (Initial (double b)) w).mp hp
      change toZ w ∈ (double b).axioms at hi
      rw [ew, double_cast] at hi
      rcases (double_axiom_iff b _).mp hi with h | h | ⟨r, hr, h⟩
      · exact double_decode_marker (by decide : (1 : ℤ) + 0 = 1) h
      · exact double_decode_marker (by decide : (0 : ℤ) + 1 = 1) h
      · obtain ⟨ha, ht, hx, hy⟩ := double_components h.symm
        have ex : x = 0 := toZ_injective (hx.trans double_cast_zero.symm)
        have hi' : y ∈ Initial b := by
          change toZ y ∈ b.axioms
          rwa [hy]
        exact ⟨fun _ => ⟨ex, initial_subset_reachSet hi'⟩, fun h1 => by omega⟩
  | @unary v w r hr p e ih =>
      intro hp a t x y ew
      obtain ⟨c, k, v₁, v₂, ev⟩ := double_decompose v
      have hd := ih hp c k v₁ v₂ ev
      simp only [ew, ev, double_cast] at e
      rcases (double_unary_iff b r).mp hr with
        ⟨s, hs, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [double_add, add_zero] at e
        obtain ⟨ha, ht, hx, hy⟩ := double_components e
        have ex : x = v₁ := toZ_injective hx
        subst x
        constructor
        · intro h0
          obtain ⟨hz, hv⟩ := hd.1 (by omega)
          exact ⟨hz, double_run_unary hs hv hy⟩
        · intro h1
          obtain ⟨C, hC⟩ := contextReach_iff_context.mp (hd.2 (by omega))
          exact contextReach_iff_context.mpr ⟨.unary s hs C hy, hC⟩
      · rw [double_add] at e
        exact double_decode_generator i (Or.inl ⟨rfl, rfl⟩) hd e
      · rw [double_add] at e
        exact double_decode_generator i (Or.inr ⟨rfl, rfl⟩) hd e
  | @binary u v w r hr p q e ihp ihq =>
      intro hpq a t x y ew
      obtain ⟨hp, hq⟩ := (leavesIn_append _ p.src q.src).mp hpq
      obtain ⟨a₁, t₁, x₁, y₁, eu⟩ := double_decompose u
      obtain ⟨a₂, t₂, x₂, y₂, ev⟩ := double_decompose v
      have h₁ := ihp hp a₁ t₁ x₁ y₁ eu
      have h₂ := ihq hq a₂ t₂ x₂ y₂ ev
      obtain ⟨s, hs, rfl⟩ := (double_binary_iff b r).mp hr
      simp only [ew, eu, ev, double_cast, double_add, add_zero] at e
      obtain ⟨ha, ht, hx, hy⟩ := double_components e
      have ex : x = x₁ + x₂ := toZ_injective (hx.trans (toZ_add _ _).symm)
      subst x
      constructor
      · intro h0
        obtain ⟨ez₁, hv₁⟩ := h₁.1 (by omega)
        obtain ⟨ez₂, hv₂⟩ := h₂.1 (by omega)
        exact ⟨by simp [ez₁, ez₂], double_run_binary hs hv₁ hv₂ hy⟩
      · intro h1
        by_cases hm : a₁ + t₁ = 1
        · obtain ⟨C, hC⟩ := contextReach_iff_context.mp (h₁.2 hm)
          obtain ⟨ez₂, σ, hσ⟩ := h₂.1 (by omega)
          rw [ez₂, add_zero]
          exact contextReach_iff_context.mpr ⟨.left s hs C σ hy, hC, hσ⟩
        · obtain ⟨ez₁, σ, hσ⟩ := h₁.1 (by omega)
          obtain ⟨C, hC⟩ := contextReach_iff_context.mp (h₂.2 (by omega))
          rw [ez₁, zero_add]
          exact contextReach_iff_context.mpr ⟨.right s hs σ C hy, hσ, hC⟩

/-- Lemma 4.6, M4.6.1/M4.7, risk 5.8. A mass-zero run has only
ordinary initial leaves and cannot execute a counter generator. -/
theorem double_reach_zero (b : Bvas d) (x y : NVec d) :
    doubleVec 0 0 x y ∈ ReachSet (double b) ↔ x = 0 ∧ y ∈ ReachSet b := by
  constructor
  · rintro ⟨p, hp⟩
    exact (double_decode p hp 0 0 x y rfl).1 rfl
  · rintro ⟨rfl, p, hp⟩
    exact double_lift_plain p hp

private theorem double_unit_induction {P : NVec d → Prop} (h0 : P 0)
    (step : ∀ (v : NVec d) (i : Fin d), P v → P (v + doubleUnit i))
    (x : NVec d) : P x := by
  classical
  have fill (s : Finset (Fin d)) :
      P (fun j => if j ∈ s then x j else 0) := by
    induction s using Finset.induction_on with
    | empty =>
        have e0 : (fun j => if j ∈ (∅ : Finset (Fin d)) then x j else 0) = (0 : NVec d) := by
          funext j
          simp
        rw [e0]
        exact h0
    | @insert i s hi ih =>
        let v : NVec d := fun j => if j ∈ s then x j else 0
        have fill_i (n : ℕ) : P (fun j => if j = i then n else v j) := by
          induction n with
          | zero =>
              have e : (fun j => if j = i then 0 else v j) = v := by
                funext j
                by_cases hj : j = i <;> simp [v, hj, hi]
              rw [e]
              exact ih
          | succ n ihn =>
              have e : (fun j => if j = i then n.succ else v j) =
                  ((fun j => if j = i then n else v j) : NVec d) +
                    doubleUnit i := by
                funext j
                by_cases hj : j = i <;> simp [Pi.add_apply, doubleUnit, hj]
              rw [e]
              exact step _ i ihn
        have e : (fun j => if j ∈ insert i s then x j else 0) =
            (fun j => if j = i then x i else v j) := by
          funext j
          by_cases hj : j = i <;> simp [v, hj]
        rw [e]
        exact fill_i (x i)
  simpa using fill Finset.univ

private theorem double_diagonal (b : Bvas d) (x : NVec d) :
    doubleVec 1 0 x x ∈ ReachSet (double b) ∧
    doubleVec 0 1 x x ∈ ReachSet (double b) := by
  refine double_unit_induction (P := fun v =>
    doubleVec 1 0 v v ∈ ReachSet (double b) ∧
    doubleVec 0 1 v v ∈ ReachSet (double b)) ?_ ?_ x
  · constructor
    · apply initial_subset_reachSet
      change toZ (doubleVec 1 0 (0 : NVec d) 0) ∈ (double b).axioms
      apply (double_axiom_iff b _).mpr
      exact Or.inl (by simp only [double_cast, double_cast_zero,
        Nat.cast_zero, Nat.cast_one])
    · apply initial_subset_reachSet
      change toZ (doubleVec 0 1 (0 : NVec d) 0) ∈ (double b).axioms
      apply (double_axiom_iff b _).mpr
      exact Or.inr (Or.inl (by simp only [double_cast, double_cast_zero,
        Nat.cast_zero, Nat.cast_one]))
  · intro v i hv
    constructor
    · apply double_run_unary
        (r := doubleVec 1 (-1) (doubleUnit i : ZVec d) (doubleUnit i))
        ((double_unary_iff b _).mpr (Or.inr (Or.inr ⟨i, rfl⟩))) hv.2
      simp [double_cast, double_add, toZ_add, double_cast_unit]
    · apply double_run_unary
        (r := doubleVec (-1) 1 (doubleUnit i : ZVec d) (doubleUnit i))
        ((double_unary_iff b _).mpr (Or.inr (Or.inl ⟨i, rfl⟩))) hv.1
      simp [double_cast, double_add, toZ_add, double_cast_unit]

private theorem double_lift_context {b : Bvas d} {x y : NVec d} {a t : ℕ}
    (hx : doubleVec a t x x ∈ ReachSet (double b)) (C : Context b x y) :
    C.SideIn (Initial b) → doubleVec a t x y ∈ ReachSet (double b) := by
  induction C with
  | hole =>
      exact fun _ => hx
  | unary r hr C e ih =>
      intro hC
      exact double_lift_unary hr (ih hC) e
  | left r hr C q e ih =>
      intro h
      simpa only [add_zero] using
        double_lift_binary hr (ih h.1) (double_lift_plain q h.2) e
  | right r hr p C e ih =>
      intro h
      simpa only [zero_add] using
        double_lift_binary hr (double_lift_plain p h.1) (ih h.2) e

/-- Lemma 4.6, M4.6.1/M4.7, risk 5.8. In the converse, collect the
generator increments on the unique marked branch at its source. -/
theorem double_reach_one (b : Bvas d) (a t : ℕ) (hm : a + t = 1)
    (x y : NVec d) :
    doubleVec a t x y ∈ ReachSet (double b) ↔ ContextReach b x y := by
  constructor
  · rintro ⟨p, hp⟩
    exact (double_decode p hp a t x y rfl).2 hm
  · intro h
    obtain ⟨C, hC⟩ := contextReach_iff_context.mp h
    apply double_lift_context (C := C) _ hC
    obtain ⟨hl, hr⟩ := double_diagonal b x
    by_cases ha : a = 0
    · have ht : t = 1 := by omega
      simpa only [ha, ht] using hr
    · have ha' : a = 1 := by omega
      have ht : t = 0 := by omega
      simpa only [ha', ht] using hl

/-- Lemma 4.6, M4.7, risk 5.8. Fix the marker and retain the supplied mask. -/
theorem markerLift_semilinear {R : Set (NVec (d + d))}
    (hR : IsSemilinearSet R) : IsSemilinearSet (markerLift R) := by
  let f : NVec (d + d) →+ NVec (2 + (d + d)) :=
    { toFun := fun v => Fin.append (0 : NVec 2) v
      map_zero' := by
        funext i
        refine Fin.addCases ?_ ?_ i <;> intro j <;>
          simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]
      map_add' := by
        intro u v
        funext i
        refine Fin.addCases ?_ ?_ i <;> intro j <;>
          simp only [Fin.append_left, Fin.append_right, Pi.add_apply,
            Pi.zero_apply, zero_add] }
  let k := Fin.append (markerPair (1 : ℕ) 0) (0 : NVec (d + d))
  have he (v : NVec (d + d)) :
      k + f v = Fin.append (markerPair (1 : ℕ) 0) v := by
    change Fin.append (markerPair (1 : ℕ) 0) (0 : NVec (d + d)) +
      Fin.append (0 : NVec 2) v = _
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [Pi.add_apply, Fin.append_left, Fin.append_right,
        Pi.zero_apply, add_zero, zero_add]
  -- CHECK: IsSemilinearSet.vadd and IsSemilinearSet.image at the pinned revision.
  have hs := IsSemilinearSet.vadd k (hR.image f)
  change IsSemilinearSet ((fun u => k + u) '' (f '' R)) at hs
  simpa only [Set.image_image, Function.comp_def, he, markerLift] using hs

/-- Lemma 4.6, M4.7, risk 5.8. Semantic projection before any use of geometry. -/
theorem double_mask_projection (b : Bvas d) (R : Set (NVec (d + d))) :
    projectXY '' (ReachSet (double b) ∩ markerLift R) = ContextRel b ∩ R := by
  ext v
  constructor
  · rintro ⟨w, ⟨hw, hmask⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hmask
    have ep : projectXY (Fin.append (markerPair (1 : ℕ) 0) u) = u := by
      funext i
      exact Fin.append_right _ _ i
    rw [ep]
    let x : NVec d := fun i => u (Fin.castAdd d i)
    let y : NVec d := fun i => u (Fin.natAdd d i)
    have eu : Fin.append x y = u := Fin.append_castAdd_natAdd
    refine ⟨⟨x, y, eu.symm, (double_reach_one b 1 0 rfl x y).mp ?_⟩, hu⟩
    change Fin.append (markerPair (1 : ℕ) 0) (Fin.append x y) ∈ ReachSet (double b)
    rwa [eu]
  · rintro ⟨⟨x, y, rfl, hxy⟩, hv⟩
    refine ⟨doubleVec 1 0 x y, ⟨(double_reach_one b 1 0 rfl x y).mpr hxy,
      ⟨Fin.append x y, hv, rfl⟩⟩, ?_⟩
    funext i
    exact Fin.append_right _ _ i

/-- Lemma 4.6, M4.7, risk 5.8. The only geometry premise concerns the
doubled system. Its mask in the proof is `markerLift R`. -/
theorem contextRel_inter_of_double_geometry (b : Bvas d)
    (h : ReachIntersectionGeometry (double b))
    (R : Set (NVec (d + d))) (hR : IsSemilinearSet R) :
    AlmostSemilinear (zImage (ContextRel b ∩ R)) := by
  let f : ZVec (2 + (d + d)) →+ ZVec (d + d) :=
    { toFun := projectXY
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hs := (h (markerLift R) (markerLift_semilinear hR)).image_addMonoidHom f
  rw [← double_mask_projection b R]
  simp only [zImage, Set.image_image, Function.comp_def] at hs ⊢
  exact hs

/-- Lemma 4.6, M4.7. Discharge the doubled-system premise using M4.6. -/
theorem contextRel_inter_almostSemilinear (b : Bvas d)
    (R : Set (NVec (d + d))) (hR : IsSemilinearSet R) :
    AlmostSemilinear (zImage (ContextRel b ∩ R)) := by
  exact contextRel_inter_of_double_geometry b
    (bvas_reach_inter_almostSemilinear (double b)) R hR

def transformerPairs (b : Bvas d) (c : NVec d) : Set (ZVec (d + d)) :=
  {v | ∃ x y : NVec d, v = Fin.append (natToInt x) (natToInt y) ∧
    ContextReach b (c + x) (c + y)}

private theorem transformer_context_raise {b : Bvas d} {x y : NVec d}
    (h : ContextReach b x y) (a : NVec d) :
    ContextReach b (x + a) (y + a) := by
  obtain ⟨C, hC⟩ := contextReach_iff_context.mp h
  exact contextReach_iff_context.mpr
    ⟨C.raise a, (C.sideIn_raise a (Initial b)).mpr hC⟩

/-- Lemma 4.10, M4.7. Composition of two translated one-hole contexts. -/
theorem transformerPairs_add (b : Bvas d) (c : NVec d)
    {u v : ZVec (d + d)} (hu : u ∈ transformerPairs b c)
    (hv : v ∈ transformerPairs b c) : u + v ∈ transformerPairs b c := by
  obtain ⟨x, y, rfl, hxy⟩ := hu
  obtain ⟨x', y', rfl, hxy'⟩ := hv
  refine ⟨x + x', y + y', ?_, ?_⟩
  · funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [natToInt_add, Pi.add_apply, Fin.append_left, Fin.append_right]
  · apply contextReach_trans (y := (c + y) + x')
    · simpa only [add_assoc] using transformer_context_raise hxy x'
    · simpa only [add_assoc, add_comm, add_left_comm] using
        transformer_context_raise hxy' y

/-- Lemma 4.10, M4.7. The identity context gives the zero pair. -/
theorem transformerPairs_zero (b : Bvas d) (c : NVec d) :
    0 ∈ transformerPairs b c := by
  refine ⟨0, 0, ?_, contextReach_refl (c + 0)⟩
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    simp only [natToInt_zero, Fin.append_left, Fin.append_right, Pi.zero_apply]

def Transformer (b : Bvas d) (c : NVec d) : AddSubmonoid (ZVec (d + d)) where
  carrier := transformerPairs b c
  zero_mem' := transformerPairs_zero b c
  add_mem' := transformerPairs_add b c

private theorem transformer_le_add (x a : NVec d) : x ≤ x + a := by
  intro i
  change x i ≤ x i + a i
  omega

private theorem transformer_exists_increment {x y : NVec d} (h : x ≤ y) :
    ∃ a : NVec d, y = x + a := by
  refine ⟨fun i => y i - x i, ?_⟩
  funext i
  have hi : x i ≤ y i := h i
  change y i = x i + (y i - x i)
  omega

private theorem transformer_shift_pair (c x y : NVec d) :
    natToInt (Fin.append (c + x) (c + y)) - natToInt (Fin.append c c) =
      Fin.append (natToInt x) (natToInt y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Pi.sub_apply, natToInt_apply, Fin.append_left, Pi.add_apply]
    push_cast <;> ring
  · simp only [Pi.sub_apply, natToInt_apply, Fin.append_right, Pi.add_apply]
    push_cast <;> ring

/-- Lemma 4.10, M4.7. Translate the restricted relation in integers. -/
theorem transformer_mask (b : Bvas d) (c : NVec d) :
    (Transformer b c : Set (ZVec (d + d))) =
      (fun z => z - natToInt (Fin.append c c)) ''
        zImage (ContextRel b ∩ {v | Fin.append c c ≤ v}) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨x, y, rfl, hxy⟩
    refine ⟨natToInt (Fin.append (c + x) (c + y)),
      ⟨Fin.append (c + x) (c + y),
        ⟨⟨c + x, c + y, rfl, hxy⟩, ?_⟩, rfl⟩,
      transformer_shift_pair c x y⟩
    change Fin.append c c ≤ Fin.append (c + x) (c + y)
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [Fin.append_left] using
        (show c j ≤ (c + x) j from transformer_le_add c x j)
    · intro j
      simpa only [Fin.append_right] using
        (show c j ≤ (c + y) j from transformer_le_add c y j)
  · rintro ⟨_, ⟨w, ⟨hw, hle⟩, rfl⟩, rfl⟩
    obtain ⟨X, Y, rfl, hXY⟩ := hw
    change Fin.append c c ≤ Fin.append X Y at hle
    have hx : c ≤ X := by
      intro i
      simpa only [Fin.append_left] using hle (Fin.castAdd d i)
    have hy : c ≤ Y := by
      intro i
      simpa only [Fin.append_right] using hle (Fin.natAdd d i)
    obtain ⟨x, rfl⟩ := transformer_exists_increment hx
    obtain ⟨y, rfl⟩ := transformer_exists_increment hy
    exact ⟨x, y, transformer_shift_pair c x y, hXY⟩

private theorem transformer_upper_mask (k : NVec d) :
    IsSemilinearSet {v : NVec d | k ≤ v} := by
  have heq : {v : NVec d | k ≤ v} = {k} + (Set.univ : Set (NVec d)) := by
    apply Set.ext
    intro v
    constructor
    · intro h
      obtain ⟨a, ha⟩ := transformer_exists_increment (x := k) (y := v) h
      exact ⟨k, rfl, a, Set.mem_univ _, ha.symm⟩
    · rintro ⟨u, hu, a, _, e⟩
      have eu : u = k := hu
      change k ≤ v
      rw [← e, eu]
      exact transformer_le_add k a
  rw [heq]
  exact (IsSemilinearSet.singleton k).add IsSemilinearSet.univ

/-- Lemma 4.10, M4.7, risks 5.2 and 5.8. -/
theorem transformer_asymptoticallyDefinable (b : Bvas d) (c : NVec d) :
    AsymptoticallyDefinable (Transformer b c) := by
  let k := Fin.append c c
  apply almostSemilinear_periodic_asymptoticallyDefinable
  rw [transformer_mask]
  change AlmostSemilinear ((fun z : ZVec (d + d) => z - natToInt k) ''
    zImage (ContextRel b ∩ {v | k ≤ v}))
  have e : (fun z : ZVec (d + d) => z - natToInt k) =
      (fun z => -natToInt k + z) := by
    funext z
    exact sub_eq_neg_add z (natToInt k)
  rw [e]
  exact (contextRel_inter_almostSemilinear b _ (transformer_upper_mask k)).translate
    (-natToInt k)

variable {b : Bvas d}

def embeddingDeltas (r : Run b) : Set (ZVec d) :=
  {z | ∃ s : IRun b, RunEmb r s.val ∧ z = toZ s.tgt - toZ r.tgt}

/-- Lemma 3.10 applied in Lemma 4.11, M4.7. Amalgamation realizes
the sum as a single embedding increment. -/
theorem embeddingDeltas_add (r : IRun b) {x y : ZVec d}
    (hx : x ∈ embeddingDeltas r.val) (hy : y ∈ embeddingDeltas r.val) :
    x + y ∈ embeddingDeltas r.val := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨s, hps, _, hsum, _⟩ :=
    irun_amalgamation (ρ := r) (α := p) (β := q) hp hq
  refine ⟨s, runEmb_trans hp hps, ?_⟩
  change toZ r.tgt + toZ s.tgt = toZ p.tgt + toZ q.tgt at hsum
  change (toZ p.tgt - toZ r.tgt) + (toZ q.tgt - toZ r.tgt) =
    toZ s.tgt - toZ r.tgt
  funext i
  have hi := congrFun hsum i
  simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
  omega

def runPeriods (r : IRun b) : AddSubmonoid (ZVec d) where
  carrier := embeddingDeltas r.val
  zero_mem' := ⟨r, irunEmb_refl r, (sub_self _).symm⟩
  add_mem' := embeddingDeltas_add r

def transformerImage (b : Bvas d) (c : NVec d) (S : Set (ZVec d)) :
    Set (ZVec d) :=
  {y | ∃ x ∈ S, Fin.append x y ∈ Transformer b c}

private theorem transformer_delta_of_eq_add {x y a : NVec d}
    (h : y = x + a) : toZ y - toZ x = natToInt a := by
  rw [h, toZ_add]
  change toZ x + toZ a - toZ x = toZ a
  abel

private theorem embeddingDeltas_root_image (ρ : Run b) (S : Set (ZVec d))
    (hS : ∀ a, a ∈ S ↔ ∃ s : IRun b, RootMatch RunEmb ρ s.val ∧
      a = toZ s.tgt - toZ ρ.tgt) :
    embeddingDeltas ρ = transformerImage b ρ.tgt S := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨s, he, rfl⟩
    obtain ⟨_, k, hsub, hm⟩ := (runEmb_iff ρ s.val).mp he
    obtain ⟨C, hC⟩ := hsub
    have hplug : LeavesIn (Initial b) (C.plug k.2).src := by
      rw [hC]
      exact s.property
    have hk : Initialized k := by
      intro v hv
      apply hplug v
      have hmem : v ∈ C.before ++ k.2.src ++ C.after :=
        List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hv)))
      convert hmem using 1
      exact Context.src_plug C k.2
    have hctx : ContextReach b k.tgt s.tgt :=
      contextReach_iff_context.mpr ⟨C, C.sideIn_of_leavesIn_plug k.2 hplug⟩
    obtain ⟨u, hu⟩ := transformer_exists_increment hm.tgt_le
    obtain ⟨v, hv⟩ := transformer_exists_increment he.tgt_le
    have hv' : s.tgt = ρ.tgt + v := hv
    refine ⟨toZ k.tgt - toZ ρ.tgt, (hS _).mpr ⟨⟨k, hk⟩, hm, rfl⟩,
      u, v, ?_, ?_⟩
    · rw [transformer_delta_of_eq_add hu, transformer_delta_of_eq_add hv']
    · rw [← hu, ← hv']
      exact hctx
  · rintro ⟨a, ha, u, v, hpair, hreach⟩
    have hleft : a = natToInt u := by
      funext i
      simpa only [Fin.append_left] using congrFun hpair (Fin.castAdd d i)
    have hright : z = natToInt v := by
      funext i
      simpa only [Fin.append_right] using congrFun hpair (Fin.natAdd d i)
    obtain ⟨⟨⟨k, p⟩, hk⟩, hm, ha'⟩ := (hS a).mp ha
    change a = toZ k - toZ ρ.tgt at ha'
    have ek : k = ρ.tgt + u := by
      apply toZ_injective
      rw [toZ_add]
      have e : toZ k - toZ ρ.tgt = toZ u := ha'.symm.trans hleft
      rw [← e]
      abel
    subst k
    obtain ⟨C, hC⟩ := contextReach_iff_context.mp hreach
    let s : IRun b :=
      ⟨⟨ρ.tgt + v, C.plug p⟩, C.leavesIn_plug hC p hk⟩
    have hsub : Subrun (⟨ρ.tgt + u, p⟩ : Run b) s.val := ⟨C, rfl⟩
    refine ⟨s, runEmb_of_subrun (runEmb_of_rootMatch hm) hsub
      (transformer_le_add ρ.tgt v), ?_⟩
    change z = toZ (ρ.tgt + v) - toZ ρ.tgt
    exact hright.trans (transformer_delta_of_eq_add (x := ρ.tgt) (a := v) rfl).symm

/-- Lemma 4.11, M4.7. The nullary sum is the singleton zero. -/
theorem embeddingDeltas_leaf (c : NVec d) (hc : c ∈ Initial b) :
    embeddingDeltas (⟨c, .leaf c⟩ : Run b) = transformerImage b c {0} := by
  apply embeddingDeltas_root_image (⟨c, .leaf c⟩ : Run b) {0}
  intro a
  constructor
  · intro ha
    have ha0 : a = 0 := ha
    refine ⟨⟨⟨c, .leaf c⟩, (leavesIn_singleton (Initial b) c).mpr hc⟩,
      .leaf c, ?_⟩
    change a = toZ c - toZ c
    simpa only [sub_self] using ha0
  · rintro ⟨⟨s, hs⟩, hm, ha⟩
    have es : s = ⟨c, .leaf c⟩ := by
      cases hm
      rfl
    subst s
    change a = toZ c - toZ c at ha
    change a = 0
    simpa only [sub_self] using ha

private theorem transformer_unary_match_inv
    {x y : NVec d} {r : ZVec d} {hr : r ∈ b.unaryRules}
    {p : Derivation b x} {hy : toZ y = toZ x + r} {s : Run b}
    (hm : RootMatch RunEmb ⟨y, .unary r hr p hy⟩ s) :
    ∃ (x' y' : NVec d) (p' : Derivation b x')
      (hy' : toZ y' = toZ x' + r),
      s = ⟨y', .unary r hr p' hy'⟩ ∧ RunEmb ⟨x, p⟩ ⟨x', p'⟩ := by
  cases hm with
  | unary ht he => exact ⟨_, _, _, _, rfl, he⟩

/-- Lemma 4.11, M4.7, risk 5.4. Root matching retains the unary action. -/
theorem embeddingDeltas_unary {x y : NVec d} (r : ZVec d)
    (hr : r ∈ b.unaryRules) (p : Derivation b x)
    (hp : LeavesIn (Initial b) p.src) (hy : toZ y = toZ x + r) :
    embeddingDeltas (⟨y, .unary r hr p hy⟩ : Run b) =
      transformerImage b y (embeddingDeltas ⟨x, p⟩) := by
  apply embeddingDeltas_root_image (⟨y, .unary r hr p hy⟩ : Run b)
    (embeddingDeltas ⟨x, p⟩)
  intro a
  constructor
  · rintro ⟨⟨⟨x', p'⟩, hp'⟩, he, ha⟩
    obtain ⟨u, rfl⟩ := transformer_exists_increment (show x ≤ x' from he.tgt_le)
    refine ⟨⟨⟨y + u, .unary r hr p' (unary_raise_eq hy u)⟩, hp'⟩,
      .unary (transformer_le_add y u) he, ?_⟩
    change a = toZ (x + u) - toZ x at ha
    change a = toZ (y + u) - toZ y
    rw [ha]
    simp only [toZ_add]
    abel
  · rintro ⟨⟨s, hs⟩, hm, ha⟩
    obtain ⟨x', y', p', hy', rfl, he⟩ := transformer_unary_match_inv hm
    refine ⟨⟨⟨x', p'⟩, hs⟩, he, ?_⟩
    change a = toZ y' - toZ y at ha
    change a = toZ x' - toZ x
    rw [ha, hy', hy]
    abel

private theorem transformer_binary_match_inv
    {x y z : NVec d} {r : ZVec d} {hr : r ∈ b.binaryRules}
    {p : Derivation b x} {q : Derivation b y}
    {hz : toZ z = toZ x + toZ y + r} {s : Run b}
    (hm : RootMatch RunEmb ⟨z, .binary r hr p q hz⟩ s) :
    ∃ (x' y' z' : NVec d) (p' : Derivation b x') (q' : Derivation b y')
      (hz' : toZ z' = toZ x' + toZ y' + r),
      s = ⟨z', .binary r hr p' q' hz'⟩ ∧
      RunEmb ⟨x, p⟩ ⟨x', p'⟩ ∧ RunEmb ⟨y, q⟩ ⟨y', q'⟩ := by
  cases hm with
  | binary ht he₁ he₂ => exact ⟨_, _, _, _, _, _, rfl, he₁, he₂⟩

/-- Lemma 4.11, M4.7, risks 5.4–5.5. Sum the increments of the
two matched children before applying the root transformer. -/
theorem embeddingDeltas_binary {x y z : NVec d} (r : ZVec d)
    (hr : r ∈ b.binaryRules) (p : Derivation b x) (q : Derivation b y)
    (hp : LeavesIn (Initial b) p.src) (hq : LeavesIn (Initial b) q.src)
    (hz : toZ z = toZ x + toZ y + r) :
    embeddingDeltas (⟨z, .binary r hr p q hz⟩ : Run b) =
      transformerImage b z (embeddingDeltas ⟨x, p⟩ + embeddingDeltas ⟨y, q⟩) := by
  apply embeddingDeltas_root_image (⟨z, .binary r hr p q hz⟩ : Run b)
    (embeddingDeltas ⟨x, p⟩ + embeddingDeltas ⟨y, q⟩)
  intro a
  constructor
  · rintro ⟨a₁, ⟨⟨⟨x', p'⟩, hp'⟩, he₁, h₁⟩,
      a₂, ⟨⟨⟨y', q'⟩, hq'⟩, he₂, h₂⟩, rfl⟩
    obtain ⟨u, rfl⟩ :=
      transformer_exists_increment (show x ≤ x' from he₁.tgt_le)
    obtain ⟨v, rfl⟩ :=
      transformer_exists_increment (show y ≤ y' from he₂.tgt_le)
    refine ⟨⟨⟨z + (u + v), .binary r hr p' q' (binary_raise_eq hz u v)⟩,
      (leavesIn_append (Initial b) p'.src q'.src).mpr ⟨hp', hq'⟩⟩,
      .binary (transformer_le_add z (u + v)) he₁ he₂, ?_⟩
    change a₁ = toZ (x + u) - toZ x at h₁
    change a₂ = toZ (y + v) - toZ y at h₂
    change a₁ + a₂ = toZ (z + (u + v)) - toZ z
    rw [h₁, h₂]
    simp only [toZ_add]
    abel
  · rintro ⟨⟨s, hs⟩, hm, ha⟩
    obtain ⟨x', y', z', p', q', hz', rfl, he₁, he₂⟩ :=
      transformer_binary_match_inv hm
    obtain ⟨hp', hq'⟩ :=
      (leavesIn_append (Initial b) p'.src q'.src).mp hs
    refine ⟨toZ x' - toZ x, ⟨⟨⟨x', p'⟩, hp'⟩, he₁, rfl⟩,
      toZ y' - toZ y, ⟨⟨⟨y', q'⟩, hq'⟩, he₂, rfl⟩, ?_⟩
    change a = toZ z' - toZ z at ha
    rw [ha, hz', hz]
    abel

private theorem runPeriods_of_transformer_image {ρ : IRun b}
    {P : AddSubmonoid (ZVec d)} (hP : AsymptoticallyDefinable P)
    (h : embeddingDeltas ρ.val = transformerImage b ρ.tgt (P : Set (ZVec d))) :
    AsymptoticallyDefinable (runPeriods ρ) := by
  apply asymptoticallyDefinable_relImage P (Transformer b ρ.tgt) (runPeriods ρ)
    hP (transformer_asymptoticallyDefinable b ρ.tgt)
  intro y
  change y ∈ embeddingDeltas ρ.val ↔ ∃ x ∈ P, Fin.append x y ∈ Transformer b ρ.tgt
  rw [h] <;> rfl

/-- Lemma 4.11, M4.7. Structural induction with the three root equations. -/
theorem runPeriods_asymptoticallyDefinable (r : IRun b) :
    AsymptoticallyDefinable (runPeriods r) := by
  rcases r with ⟨⟨x, p⟩, hp⟩
  revert hp
  induction p with
  | leaf c =>
      intro hp
      have hc := (leavesIn_singleton (Initial b) c).mp hp
      let f : ZVec (d + d) →+ ZVec d := 0
      let P := (Transformer b c).map f
      have hP : AsymptoticallyDefinable P :=
        asymptoticallyDefinable_map (transformer_asymptoticallyDefinable b c) f
      have hzero : (P : Set (ZVec d)) = {0} := by
        apply Set.ext
        intro z
        constructor
        · rintro ⟨v, _, rfl⟩
          rfl
        · intro hz
          have e : z = 0 := hz
          rw [e]
          exact P.zero_mem
      apply runPeriods_of_transformer_image (P := P) hP
      rw [hzero]
      exact embeddingDeltas_leaf c hc
  | @unary x y r hr p hy ih =>
      intro hp
      have hp' : LeavesIn (Initial b) p.src := hp
      let s : IRun b := ⟨⟨x, p⟩, hp'⟩
      apply runPeriods_of_transformer_image (P := runPeriods s) (ih hp')
      exact embeddingDeltas_unary r hr p hp' hy
  | @binary x y z r hr p q hz ihp ihq =>
      intro h
      obtain ⟨hp, hq⟩ := (leavesIn_append (Initial b) p.src q.src).mp h
      let s : IRun b := ⟨⟨x, p⟩, hp⟩
      let t : IRun b := ⟨⟨y, q⟩, hq⟩
      have hsum :
          ((runPeriods s ⊔ runPeriods t : AddSubmonoid (ZVec d)) : Set (ZVec d)) =
            embeddingDeltas ⟨x, p⟩ + embeddingDeltas ⟨y, q⟩ := by
        apply Set.ext
        intro u
        exact AddSubmonoid.mem_sup
      apply runPeriods_of_transformer_image (P := runPeriods s ⊔ runPeriods t)
        (asymptoticallyDefinable_sup (ihp hp) (ihq hq))
      rw [hsum]
      exact embeddingDeltas_binary r hr p q hp hq hz

structure DirectedIRun (b : Bvas d) where
  base : IRun b
  cone : RatCone d
  cone_fg : cone.FG
  cone_nonneg : ∀ x ∈ cone, 0 ≤ x

def DirectedIRun.concretization (w : DirectedIRun b) : Set (IRun b) :=
  {r | IRunEmb w.base r ∧ zToQ (toZ r.tgt - toZ w.base.tgt) ∈ w.cone}

def DirectedIRun.periods (w : DirectedIRun b) : AddSubmonoid (ZVec d) :=
  runPeriods w.base ⊓ w.cone.toAddSubmonoid.comap zToQ

def DirectedIRun.linearPeriods (w : DirectedIRun b) : AddSubmonoid (ZVec d) :=
  closedLin w.periods

def linearPeriodsNat (w : DirectedIRun b) : AddSubmonoid (NVec d) :=
  w.linearPeriods.comap natToInt

def directedTargets (w : DirectedIRun b) : Set (NVec d) :=
  IRun.tgt '' w.concretization

def linearEnvelope (w : DirectedIRun b) : Set (NVec d) :=
  {w.base.tgt} + (linearPeriodsNat w : Set (NVec d))

def DirectedEdge (u v : DirectedIRun b) : Prop :=
  ∃ α ∈ u.concretization, ∃ β ∈ v.concretization, Subrun α.val β.val

def rebase (w : DirectedIRun b) (r : IRun b) : DirectedIRun b :=
  { w with base := r }

/-- Lemma 3.12 and §4.2, M4.7. Exact targets with their original periods. -/
theorem directedTargets_eq (w : DirectedIRun b) :
    directedTargets w = {w.base.tgt} + (w.periods.comap natToInt : Set (NVec d)) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨r, ⟨he, hC⟩, rfl⟩
    have hle : w.base.tgt ≤ r.tgt := he.1
    have hd : natToInt (r.tgt - w.base.tgt) =
        toZ r.tgt - toZ w.base.tgt :=
      natToInt_sub_of_le hle
    refine ⟨w.base.tgt, rfl, r.tgt - w.base.tgt, ?_, ?_⟩
    · change natToInt (r.tgt - w.base.tgt) ∈ w.periods
      rw [hd]
      exact ⟨⟨r, he, rfl⟩, hC⟩
    · funext i
      have hi : w.base.tgt i ≤ r.tgt i := hle i
      change w.base.tgt i + (r.tgt i - w.base.tgt i) = r.tgt i
      omega
  · rintro ⟨a, ha, n, hn, rfl⟩
    have ha' : a = w.base.tgt := ha
    subst a
    change natToInt n ∈ w.periods at hn
    obtain ⟨⟨r, he, hd⟩, hC⟩ := hn
    change natToInt n = toZ r.tgt - toZ w.base.tgt at hd
    refine ⟨r, ⟨he, ?_⟩, ?_⟩
    · change zToQ (toZ r.tgt - toZ w.base.tgt) ∈ w.cone
      rw [← hd]
      exact hC
    · apply toZ_injective
      rw [toZ_add]
      change toZ r.tgt = toZ w.base.tgt + natToInt n
      rw [hd]
      abel

/-- Lemma 3.12, M4.7. The restricted monoid supplies the almost-linear
input to safe linearization. -/
theorem directed_periods_asymptoticallyDefinable (w : DirectedIRun b) :
    AsymptoticallyDefinable w.periods := by
  exact asymptoticallyDefinable_restrict
    (runPeriods_asymptoticallyDefinable w.base) w.cone_fg

private theorem directed_map_comap_of_nonneg (P : AddSubmonoid (ZVec d))
    (hP : ∀ z ∈ P, 0 ≤ z) :
    (P.comap natToInt).map natToInt = P := by
  apply le_antisymm
  · rintro z ⟨n, hn, rfl⟩
    exact hn
  · intro z hz
    have heq : natToInt (toN z) = z := toZ_toN (hP z hz)
    refine ⟨toN z, ?_, heq⟩
    change natToInt (toN z) ∈ P
    rwa [heq]

/-- Lemma 3.12, M4.7. The integer and natural presentations have the
same periods, including after closure. -/
theorem directed_periods_transport (w : DirectedIRun b) :
    (w.periods.comap natToInt).map natToInt = w.periods ∧
    (linearPeriodsNat w).map natToInt = w.linearPeriods := by
  have hnonneg : ∀ z : ZVec d, zToQ z ∈ w.cone → 0 ≤ z := by
    intro z hz i
    have hi : (0 : ℚ) ≤ (z i : ℚ) := w.cone_nonneg (zToQ z) hz i
    exact_mod_cast hi
  have hmem : ∀ z ∈ w.periods, zToQ z ∈ w.cone :=
    fun _ hz => hz.2
  have hsub : (coneOf w.periods : Set (QVec d)) ⊆ (w.cone : Set (QVec d)) :=
    MinkowskiWeylAux.coneOf_le_of_mem w.periods w.cone hmem
  have hcl : closure (coneOf w.periods : Set (QVec d)) ⊆
      (w.cone : Set (QVec d)) :=
    closure_minimal hsub (fg_cone_closed w.cone_fg)
  constructor
  · exact directed_map_comap_of_nonneg w.periods
      (fun z hz => hnonneg z (hmem z hz))
  · change (w.linearPeriods.comap natToInt).map natToInt = w.linearPeriods
    apply directed_map_comap_of_nonneg
    intro z hz
    exact hnonneg z (hcl (((mem_closedLin w.periods z).1 hz).2))

/-- Lemma 3.12, M4.7. Closed linear periods are finitely generated. -/
theorem directed_linearPeriods_fg (w : DirectedIRun b) : w.linearPeriods.FG := by
  exact closedLin_fg (directed_periods_asymptoticallyDefinable w)

/-- Lemma 3.13, M4.7, risk 5.5. Retain the shift arising from the
actual larger occurrence before taking the closed linearization. -/
theorem directed_edge_shift {u v : DirectedIRun b} (h : DirectedEdge u v)
    (hC : u.cone ≤ v.cone) :
    ∃ z ∈ v.periods, {z} + (u.periods : Set (ZVec d)) ⊆ v.periods := by
  obtain ⟨α, ⟨huα, _⟩, β, ⟨hvβ, hβC⟩, hsub⟩ := h
  let z : ZVec d := toZ β.tgt - toZ v.base.tgt
  have hz : z ∈ v.periods := ⟨⟨β, hvβ, rfl⟩, hβC⟩
  refine ⟨z, hz, ?_⟩
  rintro y ⟨s, hs, p, hp, rfl⟩
  have hs' : s = z := hs
  subst s
  obtain ⟨⟨γ, huγ, hγ⟩, hpC⟩ := hp
  obtain ⟨δ, hαδ, _, hbal, _⟩ :=
    irun_amalgamation (ρ := u.base) (α := α) (β := γ) huα huγ
  obtain ⟨ε, hβε, hdiff⟩ :=
    replace_subrun_embedding (α := α) (β := β) (α' := δ) hsub hαδ
  refine ⟨⟨ε, irunEmb_trans hvβ hβε, ?_⟩, ?_⟩
  · change (toZ β.tgt - toZ v.base.tgt) + p = toZ ε.tgt - toZ v.base.tgt
    change toZ u.base.tgt + toZ δ.tgt = toZ α.tgt + toZ γ.tgt at hbal
    change toZ ε.tgt - toZ β.tgt = toZ δ.tgt - toZ α.tgt at hdiff
    change p = toZ γ.tgt - toZ u.base.tgt at hγ
    funext i
    have hb := congrFun hbal i
    have hd := congrFun hdiff i
    have hg := congrFun hγ i
    simp only [Pi.add_apply, Pi.sub_apply] at hb hd hg ⊢
    omega
  · change zToQ (z + p) ∈ v.cone
    rw [map_add]
    exact v.cone.add_mem hβC (hC hpC)

/-- Lemma 3.13, M4.7. Monotonicity along a cone-compatible edge. -/
theorem directed_linearPeriods_mono {u v : DirectedIRun b}
    (h : DirectedEdge u v) (hC : u.cone ≤ v.cone) :
    u.linearPeriods ≤ v.linearPeriods := by
  obtain ⟨z, _, hz⟩ := directed_edge_shift h hC
  exact closedLin_le_of_translate (P := u.periods) (Q := v.periods) (a := z) hz

/-- Lemma 7.4, M4.7. Both containment of runs and control of the
rebased increments are needed when a node receives a smaller face. -/
theorem directed_rebase {w : DirectedIRun b} {r : IRun b}
    (hr : r ∈ w.concretization) :
    (rebase w r).concretization ⊆ w.concretization ∧
    (rebase w r).periods ≤ w.linearPeriods := by
  constructor
  · rintro s ⟨hrs, hsC⟩
    refine ⟨irunEmb_trans hr.1 hrs, ?_⟩
    have hd : toZ s.tgt - toZ w.base.tgt =
        (toZ r.tgt - toZ w.base.tgt) + (toZ s.tgt - toZ r.tgt) := by
      abel
    change zToQ (toZ s.tgt - toZ w.base.tgt) ∈ w.cone
    rw [hd, map_add]
    exact w.cone.add_mem hr.2 hsC
  · have hself : r ∈ (rebase w r).concretization := by
      refine ⟨irunEmb_refl r, ?_⟩
      change zToQ (toZ r.tgt - toZ r.tgt) ∈ w.cone
      simpa only [sub_self, map_zero] using w.cone.zero_mem
    have hedge : DirectedEdge (rebase w r) w :=
      ⟨r, hself, r, hr, subrun_refl r.val⟩
    have hcone : (rebase w r).cone ≤ w.cone := le_rfl
    exact le_trans (closedLin_extensive (rebase w r).periods)
      (directed_linearPeriods_mono hedge hcone)

end BvasReach.M4
