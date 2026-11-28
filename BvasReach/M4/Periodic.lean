import Mathlib.Order.WellQuasiOrder
import Mathlib.GroupTheory.Finiteness
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Periodic orders and cylindric sets

Milestone M4.1: finite generation of integer periodic sets is equivalent to
well-quasi-ordering by the periodic order.

The orthant argument uses the product of the periodic order and the
componentwise natural order. All results include dimension zero.
-/

namespace BvasReach.M4

open scoped BigOperators Pointwise

abbrev NVec (d : ℕ) := Fin d → ℕ
abbrev ZVec (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

section Casts

/-- The coordinatewise embedding of natural vectors into integer vectors. -/
def natToInt : NVec d →+ ZVec d where
  toFun x i := (x i : ℤ)
  map_zero' := by
    funext i
    exact Nat.cast_zero
  map_add' x y := by
    funext i
    exact Nat.cast_add (x i) (y i)

@[simp]
theorem natToInt_apply (x : NVec d) (i : Fin d) :
    natToInt x i = (x i : ℤ) :=
  rfl

@[simp]
theorem natToInt_zero :
    natToInt (0 : NVec d) = 0 :=
  map_zero natToInt

@[simp]
theorem natToInt_add (x y : NVec d) :
    natToInt (x + y) = natToInt x + natToInt y :=
  map_add natToInt x y

theorem natToInt_injective :
    Function.Injective (natToInt : NVec d → ZVec d) := by
  intro x y h
  funext i
  have hi := congrFun h i
  change (x i : ℤ) = (y i : ℤ) at hi
  exact Int.ofNat.inj hi

@[simp]
theorem natToInt_eq_iff {x y : NVec d} :
    natToInt x = natToInt y ↔ x = y :=
  ⟨fun h => natToInt_injective h, congrArg natToInt⟩

/-- Natural subtraction agrees with integer subtraction under comparison. -/
theorem natToInt_sub_of_le {x y : NVec d} (h : y ≤ x) :
    natToInt (x - y) = natToInt x - natToInt y := by
  funext i
  change ((x i - y i : ℕ) : ℤ) = (x i : ℤ) - (y i : ℤ)
  exact Nat.cast_sub (h i)

end Casts

section PeriodicOrder

variable {M : Type*} [AddCommMonoid M]

/-- The translation preorder associated with an additive submonoid. -/
def PLe (P : AddSubmonoid M) (x y : M) : Prop :=
  ∃ p ∈ P, y = x + p

/-- An unbundled relation is a WQO on a specified set. -/
def WQOOn {α : Type*} (S : Set α) (r : α → α → Prop) : Prop :=
  WellQuasiOrdered (fun x y : S => r x.val y.val)

/-- Closure under translation by the period monoid. -/
def Cylindric (P : AddSubmonoid M) (S : Set M) : Prop :=
  S + (P : Set M) ⊆ S

/-- A finite union of translates of the period monoid. -/
def FinitaryCylindric (P : AddSubmonoid M) (S : Set M) : Prop :=
  ∃ B : Finset M, S = (B : Set M) + (P : Set M)

theorem PLe.refl (P : AddSubmonoid M) (x : M) :
    PLe P x x :=
  ⟨0, P.zero_mem, (add_zero x).symm⟩

theorem PLe.trans {P : AddSubmonoid M} {x y z : M}
    (hxy : PLe P x y) (hyz : PLe P y z) :
    PLe P x z := by
  rcases hxy with ⟨p, hp, hxy⟩
  rcases hyz with ⟨q, hq, hyz⟩
  refine ⟨p + q, P.add_mem hp hq, ?_⟩
  rw [hyz, hxy, add_assoc]

theorem PLe.add_left {P : AddSubmonoid M} {x y : M}
    (b : M) (hxy : PLe P x y) :
    PLe P (b + x) (b + y) := by
  rcases hxy with ⟨p, hp, hxy⟩
  refine ⟨p, hp, ?_⟩
  rw [hxy, add_assoc]

theorem PLe.mono {P Q : AddSubmonoid M} (hPQ : P ≤ Q)
    {x y : M} (hxy : PLe P x y) :
    PLe Q x y := by
  rcases hxy with ⟨p, hp, hxy⟩
  exact ⟨p, hPQ hp, hxy⟩

@[simp]
theorem pLe_zero_iff (P : AddSubmonoid M) (x : M) :
    PLe P 0 x ↔ x ∈ P := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa only [zero_add] using hp
  · intro hx
    exact ⟨x, hx, (zero_add x).symm⟩

theorem PLe.nat_le {P : AddSubmonoid (NVec d)} {x y : NVec d}
    (hxy : PLe P x y) :
    x ≤ y := by
  rcases hxy with ⟨p, hp, rfl⟩
  intro i
  change x i ≤ x i + p i
  exact Nat.le_add_right _ _

theorem PLe.antisymm_nat {P : AddSubmonoid (NVec d)}
    {x y : NVec d} (hxy : PLe P x y) (hyx : PLe P y x) :
    x = y := by
  funext i
  exact le_antisymm (hxy.nat_le i) (hyx.nat_le i)

/-- Integer periodic orders are antisymmetric when all periods are nonnegative. -/
theorem PLe.antisymm_of_nonnegative
    {P : AddSubmonoid (ZVec d)}
    (hP : ∀ p ∈ P, ∀ i, 0 ≤ p i)
    {x y : ZVec d} (hxy : PLe P x y) (hyx : PLe P y x) :
    x = y := by
  rcases hxy with ⟨p, hp, hxy⟩
  rcases hyx with ⟨q, hq, hyx⟩
  funext i
  have hp' := hP p hp i
  have hq' := hP q hq i
  have he₁ := congrFun hxy i
  have he₂ := congrFun hyx i
  change y i = x i + p i at he₁
  change x i = y i + q i at he₂
  linarith

end PeriodicOrder

section FiniteGeneration

variable {M : Type*} [AddCommMonoid M]
variable {ι : Type*} [Fintype ι]

/-- Evaluation of a finite family of natural coefficients. -/
def linearCombination (g : ι → M) : (ι → ℕ) →+ M where
  toFun a := ∑ i, a i • g i
  map_zero' := by
    simp
  map_add' a b := by
    change (∑ i, (a i + b i) • g i) =
      (∑ i, a i • g i) + ∑ i, b i • g i
    simp only [add_nsmul, Finset.sum_add_distrib]

@[simp]
theorem linearCombination_apply (g : ι → M) (a : ι → ℕ) :
    linearCombination g a = ∑ i, a i • g i :=
  rfl

theorem linearCombination_mem (P : AddSubmonoid M)
    (g : ι → M) (hg : ∀ i, g i ∈ P) (a : ι → ℕ) :
    linearCombination g a ∈ P := by
  change (∑ i, a i • g i) ∈ P
  -- CHECK: argument order of AddSubmonoid.sum_mem and AddSubmonoid.nsmul_mem.
  exact P.sum_mem (fun i _ => P.nsmul_mem (hg i) (a i))

/-- Each generator is a combination with one coefficient equal to one. -/
theorem generator_is_linearCombination (g : ι → M) (i : ι) :
    ∃ a : ι → ℕ, linearCombination g a = g i := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  change (∑ j, (if j = i then 1 else 0 : ℕ) • g j) = g i
  calc
    (∑ j, (if j = i then 1 else 0 : ℕ) • g j) =
        ∑ j, if j = i then g i else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hji : j = i
      · subst j
        simp
      · simp [hji]
    _ = g i := by simp

/-- Membership in a finitely indexed additive closure is a coefficient formula. -/
theorem mem_closure_range_iff (g : ι → M) (x : M) :
    x ∈ AddSubmonoid.closure (Set.range g) ↔
      ∃ a : ι → ℕ, linearCombination g a = x := by
  constructor
  · intro hx
    let R : AddSubmonoid M :=
      { carrier := Set.range (linearCombination g)
        zero_mem' := ⟨0, map_zero (linearCombination g)⟩
        add_mem' := by
          rintro u v ⟨a, rfl⟩ ⟨b, rfl⟩
          exact ⟨a + b, map_add (linearCombination g) a b⟩ }
    have hgen : Set.range g ⊆ R := by
      rintro z ⟨i, rfl⟩
      exact generator_is_linearCombination g i
    have hle : AddSubmonoid.closure (Set.range g) ≤ R :=
      AddSubmonoid.closure_le.mpr hgen
    exact hle hx
  · rintro ⟨a, rfl⟩
    exact linearCombination_mem
      (AddSubmonoid.closure (Set.range g)) g
      (fun i => AddSubmonoid.subset_closure ⟨i, rfl⟩) a

/-- Finite generation can be expressed using a family indexed by `Fin k`. -/
theorem fg_iff_exists_fin_generators (P : AddSubmonoid M) :
    P.FG ↔
      ∃ (k : ℕ) (g : Fin k → M),
        AddSubmonoid.closure (Set.range g) = P := by
  classical
  constructor
  · rintro ⟨B, hB⟩
    -- CHECK: availability of Fintype.equivFin through the specified imports.
    let e : Fin (Fintype.card ↥B) ≃ ↥B :=
      (Fintype.equivFin ↥B).symm
    let g : Fin (Fintype.card ↥B) → M := fun i => (e i).val
    refine ⟨Fintype.card ↥B, g, ?_⟩
    have hrange : Set.range g = (B : Set M) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).property
      · intro hx
        refine ⟨e.symm ⟨x, hx⟩, ?_⟩
        simp [g]
    rw [hrange]
    exact hB
  · rintro ⟨k, g, hg⟩
    refine ⟨Finset.univ.image g, ?_⟩
    have hrange :
        ((Finset.univ.image g : Finset M) : Set M) = Set.range g := by
      ext x
      simp
    rw [hrange]
    exact hg

/-- A finite generating family together with its complete coefficient formula. -/
theorem fg_exists_fin_generators (P : AddSubmonoid M) (hP : P.FG) :
    ∃ (k : ℕ) (g : Fin k → M),
      (∀ i, g i ∈ P) ∧
      ∀ x : M, x ∈ P ↔
        ∃ a : NVec k, linearCombination g a = x := by
  obtain ⟨k, g, hg⟩ := (fg_iff_exists_fin_generators P).mp hP
  refine ⟨k, g, ?_, ?_⟩
  · intro i
    rw [← hg]
    exact AddSubmonoid.subset_closure ⟨i, rfl⟩
  · intro x
    rw [← hg]
    exact mem_closure_range_iff g x

/-- Dickson's lemma, including the empty product. -/
theorem nvec_wqo (d : ℕ) :
    WellQuasiOrdered (fun x y : NVec d => x ≤ y) :=
  WellQuasiOrdered.pi
    (fun _ : Fin d =>
      (wellQuasiOrdered_le :
        WellQuasiOrdered (fun a b : ℕ => a ≤ b)))

/-- A finitely generated additive monoid is WQO by its periodic order.

The proof transfers Dickson's lemma along the surjective coefficient map.
-/
theorem periodic_wqo_of_fg (P : AddSubmonoid M) (hP : P.FG) :
    WQOOn (P : Set M) (PLe P) := by
  obtain ⟨k, g, hg, hrep⟩ := fg_exists_fin_generators P hP
  let f :
      (fun a b : NVec k => a ≤ b) →r
        (fun x y : P => PLe P x.val y.val) :=
    ⟨fun a =>
        ⟨linearCombination g a, linearCombination_mem P g hg a⟩,
      by
        intro a b hab
        refine ⟨linearCombination g (b - a),
          linearCombination_mem P g hg (b - a), ?_⟩
        change linearCombination g b =
          linearCombination g a + linearCombination g (b - a)
        rw [← map_add]
        apply congrArg (linearCombination g)
        funext i
        change b i = a i + (b i - a i)
        simpa only [Nat.add_comm] using
          (Nat.sub_add_cancel (hab i)).symm⟩
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a, ha⟩ := (hrep x.val).mp x.property
    refine ⟨a, ?_⟩
    exact Subtype.ext ha
  exact (nvec_wqo k).of_surjective f hf

end FiniteGeneration

section NaturalConverse

/-- The sum of the coordinates of a natural vector. -/
def coordinateSum (x : NVec d) : ℕ :=
  ∑ i, x i

@[simp]
theorem coordinateSum_zero :
    coordinateSum (0 : NVec d) = 0 := by
  simp [coordinateSum]

@[simp]
theorem coordinateSum_add (x y : NVec d) :
    coordinateSum (x + y) = coordinateSum x + coordinateSum y := by
  change (∑ i, (x i + y i)) = (∑ i, x i) + ∑ i, y i
  exact Finset.sum_add_distrib

theorem coordinateSum_eq_zero_iff (x : NVec d) :
    coordinateSum x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    funext i
    have hi : x i ≤ coordinateSum x := by
      -- CHECK: Finset.single_le_sum's nonnegativity argument.
      exact Finset.single_le_sum
        (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
    rw [hx] at hi
    change x i = 0
    exact le_antisymm hi (Nat.zero_le _)
  · rintro rfl
    exact coordinateSum_zero

theorem coordinateSum_pos {x : NVec d} (hx : x ≠ 0) :
    0 < coordinateSum x :=
  Nat.pos_of_ne_zero
    (fun h => hx ((coordinateSum_eq_zero_iff x).mp h))

/-- A strict periodic comparison in the natural cone increases the norm. -/
theorem coordinateSum_lt_of_pLe_ne
    {P : AddSubmonoid (NVec d)} {x y : NVec d}
    (hxy : PLe P x y) (hne : x ≠ y) :
    coordinateSum x < coordinateSum y := by
  rcases hxy with ⟨p, hp, rfl⟩
  have hp0 : p ≠ 0 := by
    intro hp0
    apply hne
    simp [hp0]
  have hpSum := coordinateSum_pos hp0
  rw [coordinateSum_add]
  linarith

/-- Minimal nonzero elements of a natural periodic monoid. -/
def natMinimalNonzero (P : AddSubmonoid (NVec d)) : Set (NVec d) :=
  {x | x ∈ P ∧ x ≠ 0 ∧
    ∀ y, y ∈ P → y ≠ 0 → PLe P y x → y = x}

/-- Every nonzero natural period lies above a minimal nonzero period. -/
theorem exists_natMinimalNonzero_le
    (P : AddSubmonoid (NVec d)) {x : NVec d}
    (hx : x ∈ P) (hx0 : x ≠ 0) :
    ∃ m ∈ natMinimalNonzero P, PLe P m x := by
  classical
  let R : ℕ → Prop := fun n =>
    ∃ y : NVec d,
      y ∈ P ∧ y ≠ 0 ∧ PLe P y x ∧ coordinateSum y = n
  have hex : ∃ n, R n :=
    ⟨coordinateSum x, x, hx, hx0, PLe.refl P x, rfl⟩
  obtain ⟨m, hmP, hm0, hmx, hmSum⟩ := Nat.find_spec hex
  refine ⟨m, ⟨hmP, hm0, ?_⟩, hmx⟩
  intro y hyP hy0 hym
  by_contra hyne
  have hlt : coordinateSum y < coordinateSum m :=
    coordinateSum_lt_of_pLe_ne hym hyne
  have hmin : Nat.find hex ≤ coordinateSum y :=
    Nat.find_min' hex
      ⟨y, hyP, hy0, PLe.trans hym hmx, rfl⟩
  rw [hmSum] at hlt
  exact (Nat.not_lt_of_ge hmin) hlt

/-- Minimal nonzero periods form a finite antichain under the WQO hypothesis. -/
theorem natMinimalNonzero_finite
    (P : AddSubmonoid (NVec d))
    (hP : WQOOn (P : Set (NVec d)) (PLe P)) :
    (natMinimalNonzero P).Finite := by
  let A : Set P := {x | x.val ∈ natMinimalNonzero P}
  have hanti :
      IsAntichain (fun x y : P => PLe P x.val y.val) A := by
    intro x hx y hy hne hxy
    apply hne
    apply Subtype.ext
    exact hy.2.2 x.val x.property hx.2.1 hxy
  have hA : A.Finite := hanti.finite_of_wellQuasiOrdered hP
  apply (hA.image (fun x : P => x.val)).subset
  intro x hx
  exact ⟨⟨x, hx.1⟩, hx, rfl⟩

/-- The natural-cone converse, by induction on the sum of coordinates. -/
theorem nat_periodic_fg_of_wqo
    (P : AddSubmonoid (NVec d))
    (hP : WQOOn (P : Set (NVec d)) (PLe P)) :
    P.FG := by
  classical
  have hfinite := natMinimalNonzero_finite P hP
  let B : Finset (NVec d) := hfinite.toFinset
  have hB : ∀ x, x ∈ B ↔ x ∈ natMinimalNonzero P := by
    intro x
    simp [B]
  refine ⟨B, le_antisymm ?_ ?_⟩
  · apply AddSubmonoid.closure_le.mpr
    intro x hx
    exact ((hB x).mp hx).1
  · have hgen :
        ∀ n : ℕ, ∀ x : NVec d,
          coordinateSum x = n →
          x ∈ P →
          x ∈ AddSubmonoid.closure (B : Set (NVec d)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro x hxn hx
          by_cases hx0 : x = 0
          · subst x
            exact (AddSubmonoid.closure (B : Set (NVec d))).zero_mem
          obtain ⟨m, hm, hmx⟩ := exists_natMinimalNonzero_le P hx hx0
          rcases hmx with ⟨p, hp, hxp⟩
          have hmPos : 0 < coordinateSum m :=
            coordinateSum_pos hm.2.1
          have hsum :
              coordinateSum x = coordinateSum m + coordinateSum p := by
            rw [hxp, coordinateSum_add]
          have hpLt : coordinateSum p < n := by
            linarith
          have hpGen :
              p ∈ AddSubmonoid.closure (B : Set (NVec d)) :=
            ih (coordinateSum p) hpLt p rfl hp
          have hmGen :
              m ∈ AddSubmonoid.closure (B : Set (NVec d)) :=
            AddSubmonoid.subset_closure ((hB m).mpr hm)
          rw [hxp]
          exact (AddSubmonoid.closure (B : Set (NVec d))).add_mem
            hmGen hpGen
    intro x hx
    exact hgen (coordinateSum x) x rfl hx

theorem nat_periodic_fg_iff_wqo (P : AddSubmonoid (NVec d)) :
    P.FG ↔ WQOOn (P : Set (NVec d)) (PLe P) :=
  ⟨periodic_wqo_of_fg P, nat_periodic_fg_of_wqo P⟩

end NaturalConverse

section Orthants

/-- Flip precisely the coordinates marked `true`. -/
def signFlip (s : Fin d → Bool) : ZVec d →+ ZVec d where
  toFun z i := if s i then -z i else z i
  map_zero' := by
    funext i
    change (if s i then -(0 : ℤ) else 0) = 0
    cases s i <;> simp
  map_add' x y := by
    funext i
    change (if s i then -(x i + y i) else x i + y i) =
      (if s i then -x i else x i) +
        (if s i then -y i else y i)
    cases s i <;> simp [add_comm]

@[simp]
theorem signFlip_apply (s : Fin d → Bool) (z : ZVec d) (i : Fin d) :
    signFlip s z i = if s i then -z i else z i :=
  rfl

@[simp]
theorem signFlip_signFlip (s : Fin d → Bool) (z : ZVec d) :
    signFlip s (signFlip s z) = z := by
  funext i
  cases hs : s i <;> simp [signFlip_apply, hs]

theorem signFlip_injective (s : Fin d → Bool) :
    Function.Injective (signFlip s) := by
  intro x y h
  have h' := congrArg (signFlip s) h
  simpa only [signFlip_signFlip] using h'

/-- The additive parametrization of an integer orthant by natural vectors. -/
def orthantMap (s : Fin d → Bool) : NVec d →+ ZVec d :=
  (signFlip s).comp natToInt

@[simp]
theorem orthantMap_apply (s : Fin d → Bool) (x : NVec d) (i : Fin d) :
    orthantMap s x i = if s i then -(x i : ℤ) else (x i : ℤ) :=
  rfl

theorem orthantMap_injective (s : Fin d → Bool) :
    Function.Injective (orthantMap s) :=
  (signFlip_injective s).comp natToInt_injective

/-- Pull an integer periodic monoid back to the natural cone in one orthant. -/
def orthantMonoid (P : AddSubmonoid (ZVec d))
    (s : Fin d → Bool) : AddSubmonoid (NVec d) :=
  P.comap (orthantMap s)

@[simp]
theorem mem_orthantMonoid
    (P : AddSubmonoid (ZVec d)) (s : Fin d → Bool) (x : NVec d) :
    x ∈ orthantMonoid P s ↔ signFlip s (natToInt x) ∈ P :=
  Iff.rfl

/-- The orthant order requires both componentwise and periodic comparison. -/
theorem orthant_pLe_iff
    (P : AddSubmonoid (ZVec d))
    (s : Fin d → Bool)
    (x y : NVec d) :
    PLe (orthantMonoid P s) x y ↔
      x ≤ y ∧
      PLe P (signFlip s (natToInt x)) (signFlip s (natToInt y)) := by
  change PLe (orthantMonoid P s) x y ↔
    x ≤ y ∧ PLe P (orthantMap s x) (orthantMap s y)
  constructor
  · intro hxy
    refine ⟨hxy.nat_le, ?_⟩
    rcases hxy with ⟨p, hp, hxy⟩
    refine ⟨orthantMap s p, hp, ?_⟩
    rw [hxy, map_add]
  · rintro ⟨hxy, q, hq, heq⟩
    let p : NVec d := y - x
    have hdecomp : y = x + p := by
      funext i
      change y i = x i + (y i - x i)
      simpa only [Nat.add_comm] using
        (Nat.sub_add_cancel (hxy i)).symm
    have hh :
        orthantMap s x + orthantMap s p =
          orthantMap s x + q := by
      calc
        orthantMap s x + orthantMap s p =
            orthantMap s (x + p) := (map_add (orthantMap s) x p).symm
        _ = orthantMap s y := congrArg (orthantMap s) hdecomp.symm
        _ = orthantMap s x + q := heq
    have hpmap : orthantMap s p = q := add_left_cancel hh
    refine ⟨p, ?_, hdecomp⟩
    change orthantMap s p ∈ P
    rw [hpmap]
    exact hq

/-- Restriction to an orthant preserves WQO after adjoining componentwise order. -/
theorem orthant_wqo
    {P : AddSubmonoid (ZVec d)}
    (hP : WQOOn (P : Set (ZVec d)) (PLe P))
    (s : Fin d → Bool) :
    WQOOn
      (orthantMonoid P s : Set (NVec d))
      (PLe (orthantMonoid P s)) := by
  have hprod :
      WellQuasiOrdered
        (fun a b : NVec d × P =>
          a.1 ≤ b.1 ∧ PLe P a.2.val b.2.val) :=
    (nvec_wqo d).prod hP
  intro f
  let F : ℕ → NVec d × P := fun n =>
    ((f n).val, ⟨orthantMap s (f n).val, (f n).property⟩)
  obtain ⟨m, n, hmn, hle, hperiod⟩ := hprod F
  refine ⟨m, n, hmn, ?_⟩
  apply (orthant_pLe_iff P s (f m).val (f n).val).mpr
  exact ⟨hle, hperiod⟩

/-- Every integer vector has a natural-vector representative in an orthant. -/
theorem exists_orthant_representation (z : ZVec d) :
    ∃ (s : Fin d → Bool) (x : NVec d), orthantMap s x = z := by
  let s : Fin d → Bool := fun i =>
    match z i with
    | Int.ofNat _ => false
    | Int.negSucc _ => true
  let x : NVec d := fun i =>
    match z i with
    | Int.ofNat n => n
    | Int.negSucc n => n + 1
  refine ⟨s, x, ?_⟩
  funext i
  change (if s i then -(x i : ℤ) else (x i : ℤ)) = z i
  -- CHECK: definitional reduction of the negSucc branch in this Lean version.
  cases hzi : z i <;> simp only [s, x, hzi] <;> rfl

end Orthants

section IntegerConverse

/-- A WQO integer periodic monoid is generated by finitely many orthant generators. -/
theorem periodic_fg_of_wqo
    (P : AddSubmonoid (ZVec d))
    (hP : WQOOn (P : Set (ZVec d)) (PLe P)) :
    P.FG := by
  classical
  have horthant : ∀ s : Fin d → Bool, (orthantMonoid P s).FG := by
    intro s
    exact nat_periodic_fg_of_wqo (orthantMonoid P s) (orthant_wqo hP s)
  let G : (Fin d → Bool) → Finset (NVec d) :=
    fun s => Classical.choose (horthant s)
  have hG : ∀ s,
      AddSubmonoid.closure (G s : Set (NVec d)) = orthantMonoid P s := by
    intro s
    exact Classical.choose_spec (horthant s)
  let B : Finset (ZVec d) :=
    Finset.univ.biUnion (fun s : Fin d → Bool =>
      (G s).image (orthantMap s))
  have hBmem (s : Fin d → Bool) (x : NVec d) (hx : x ∈ G s) :
      orthantMap s x ∈ B := by
    apply Finset.mem_biUnion.mpr
    exact ⟨s, Finset.mem_univ s, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hBsub : (B : Set (ZVec d)) ⊆ P := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzs
    have hxcl : x ∈ AddSubmonoid.closure (G s : Set (NVec d)) :=
      AddSubmonoid.subset_closure hx
    rw [hG s] at hxcl
    exact hxcl
  let R : AddSubmonoid (ZVec d) :=
    AddSubmonoid.closure (B : Set (ZVec d))
  have hmap (s : Fin d → Bool) :
      orthantMonoid P s ≤ R.comap (orthantMap s) := by
    rw [← hG s]
    apply AddSubmonoid.closure_le.mpr
    intro x hx
    change orthantMap s x ∈ R
    exact AddSubmonoid.subset_closure (hBmem s x hx)
  refine ⟨B, le_antisymm (AddSubmonoid.closure_le.mpr hBsub) ?_⟩
  intro z hz
  obtain ⟨s, x, hxz⟩ := exists_orthant_representation z
  have hx : x ∈ orthantMonoid P s := by
    change orthantMap s x ∈ P
    rw [hxz]
    exact hz
  have hxr : orthantMap s x ∈ R := hmap s hx
  rw [hxz] at hxr
  exact hxr

/-- Lemma 2.1, valid in every dimension and without pointedness assumptions. -/
theorem periodic_fg_iff_wqo
    (d : ℕ) (P : AddSubmonoid (ZVec d)) :
    P.FG ↔ WQOOn (P : Set (ZVec d)) (PLe P) :=
  ⟨periodic_wqo_of_fg P, periodic_fg_of_wqo P⟩

end IntegerConverse

section FiniteBases

variable {α : Type*} {r : α → α → Prop}

/-- Restricting the underlying set preserves WQO. -/
theorem WQOOn.mono {S T : Set α}
    (hS : WQOOn S r) (hTS : T ⊆ S) :
    WQOOn T r := by
  intro f
  obtain ⟨m, n, hmn, hrel⟩ :=
    hS (fun n => ⟨(f n).val, hTS (f n).property⟩)
  exact ⟨m, n, hmn, hrel⟩

/-- Every WQO admits a finite set of predecessors covering its entire type.

This uses only the sequence characterization of WQO, so no reflexivity or
transitivity hypothesis is needed.
-/
theorem wqo_exists_finset_basis (h : WellQuasiOrdered r) :
    ∃ B : Finset α, ∀ x : α, ∃ b ∈ B, r b x := by
  classical
  by_contra hnone
  have hstep : ∀ B : Finset α, ∃ x : α, ∀ b ∈ B, ¬ r b x := by
    intro B
    by_contra hbad
    apply hnone
    refine ⟨B, ?_⟩
    intro x
    by_contra hx
    apply hbad
    refine ⟨x, ?_⟩
    intro b hb hbx
    exact hx ⟨b, hb, hbx⟩
  let pick : Finset α → α := fun B => Classical.choose (hstep B)
  have hpick (B : Finset α) :
      ∀ b ∈ B, ¬ r b (pick B) :=
    Classical.choose_spec (hstep B)
  let A : ℕ → Finset α :=
    Nat.rec ∅ (fun _ B => insert (pick B) B)
  have hsucc (n : ℕ) : A n ⊆ A (n + 1) := by
    change A n ⊆ insert (pick (A n)) (A n)
    exact Finset.subset_insert _ _
  have hmono : Monotone A := by
    -- CHECK: monotone_nat_of_le_succ for the Finset inclusion order.
    exact monotone_nat_of_le_succ hsucc
  obtain ⟨m, n, hmn, hrel⟩ := h (fun n => pick (A n))
  have hm : pick (A m) ∈ A (m + 1) := by
    change pick (A m) ∈ insert (pick (A m)) (A m)
    exact Finset.mem_insert_self _ _
  have hmem : pick (A m) ∈ A n :=
    hmono (Nat.succ_le_of_lt hmn) hm
  exact hpick (A n) (pick (A m)) hmem hrel

/-- Every subset of a WQO has a finite basis consisting of its own elements. -/
theorem wqoOn_finite_basis
    {S T : Set α} (hS : WQOOn S r) (hTS : T ⊆ S) :
    ∃ B : Finset α,
      (B : Set α) ⊆ T ∧
      ∀ x ∈ T, ∃ b ∈ B, r b x := by
  classical
  obtain ⟨C, hC⟩ :=
    wqo_exists_finset_basis (hS.mono hTS)
  refine ⟨C.image Subtype.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact b.property
  · intro x hx
    obtain ⟨b, hb, hbx⟩ := hC ⟨x, hx⟩
    exact ⟨b.val, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hbx⟩

end FiniteBases

section CylindricSets

variable {M : Type*} [AddCommMonoid M]
variable {Q : AddSubmonoid M} {S T : Set M}

/-- A finite union of period translates is closed under the periods. -/
theorem FinitaryCylindric.cylindric
    (hS : FinitaryCylindric Q S) :
    Cylindric Q S := by
  rcases hS with ⟨B, rfl⟩
  rintro x ⟨y, hy, q, hq, rfl⟩
  rcases hy with ⟨b, hb, p, hp, rfl⟩
  exact ⟨b, hb, p + q, Q.add_mem hp hq, (add_assoc b p q).symm⟩

/-- A finite union of translates of a finitely generated monoid is WQO.

The finite base point is retained as an equality tag in the product WQO.
-/
theorem FinitaryCylindric.wqo
    (hS : FinitaryCylindric Q S) (hQ : Q.FG) :
    WQOOn S (PLe Q) := by
  classical
  rcases hS with ⟨B, rfl⟩
  letI : IsPreorder ↥B (@Eq ↥B) :=
    { refl := fun _ => rfl
      trans := fun _ _ _ h₁ h₂ => h₁.trans h₂ }
  letI : Std.Refl (@Eq ↥B) := ⟨fun _ => rfl⟩
  have hB : WellQuasiOrdered (@Eq ↥B) :=
    Finite.wellQuasiOrdered _
  have hQw : WellQuasiOrdered (fun p q : Q => PLe Q p.val q.val) :=
    periodic_wqo_of_fg Q hQ
  let f : ↥B × Q → ((B : Set M) + (Q : Set M)) :=
    fun t =>
      ⟨t.1.val + t.2.val,
        ⟨t.1.val, t.1.property, t.2.val, t.2.property, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rcases hx with ⟨b, hb, p, hp, hbp⟩
    refine ⟨(⟨b, hb⟩, ⟨p, hp⟩), ?_⟩
    exact Subtype.ext hbp
  let F :
      (fun a b : ↥B × Q =>
        a.1 = b.1 ∧ PLe Q a.2.val b.2.val) →r
      (fun x y : ((B : Set M) + (Q : Set M)) =>
        PLe Q x.val y.val) :=
    ⟨f, by
      intro a b hab
      have hbase : a.1.val = b.1.val :=
        congrArg Subtype.val hab.1
      change PLe Q (a.1.val + a.2.val) (b.1.val + b.2.val)
      rw [← hbase]
      exact PLe.add_left a.1.val hab.2⟩
  exact (hB.prod hQw).of_surjective F hf

/-- Each translate of a finitely generated periodic monoid is WQO. -/
theorem translated_periodic_wqo
    (Q : AddSubmonoid M) (hQ : Q.FG) (b : M) :
    WQOOn ({b} + (Q : Set M)) (PLe Q) := by
  apply FinitaryCylindric.wqo (Q := Q) _ hQ
  refine ⟨{b}, ?_⟩
  simp

/-- Finite generation of the periods turns cylindric WQOs into finite unions. -/
theorem finitaryCylindric_iff_wqo
    (Q : AddSubmonoid M)
    (hQ : Q.FG) (S : Set M)
    (hS : Cylindric Q S) :
    FinitaryCylindric Q S ↔ WQOOn S (PLe Q) := by
  constructor
  · intro h
    exact h.wqo hQ
  · intro h
    obtain ⟨B, hBS, hcover⟩ :=
      wqoOn_finite_basis h (Set.Subset.refl S)
    refine ⟨B, ?_⟩
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨b, hb, p, hp, hxp⟩ := hcover x hx
      exact ⟨b, hb, p, hp, hxp.symm⟩
    · rintro x ⟨b, hb, p, hp, rfl⟩
      exact hS ⟨b, hBS hb, p, hp, rfl⟩

/-- A cylindric subset of a finitary cylindric set is finitary. -/
theorem finitaryCylindric_of_subset
    (hQ : Q.FG)
    (hS : Cylindric Q S)
    (hT : FinitaryCylindric Q T)
    (hST : S ⊆ T) :
    FinitaryCylindric Q S :=
  (finitaryCylindric_iff_wqo Q hQ S hS).mpr
    ((hT.wqo hQ).mono hST)

/-- Semilinearity of finitary cylindric sets in any additive commutative monoid. -/
theorem finitaryCylindric_isSemilinearSet
    (hQ : Q.FG) (hS : FinitaryCylindric Q S) :
    IsSemilinearSet S := by
  rcases hS with ⟨B, rfl⟩
  exact
    (IsSemilinearSet.of_finite B.finite_toSet).add
      (IsSemilinearSet.of_fg hQ)

end CylindricSets

section VectorSemilinearity

/-- Integer finitary cylindric sets are semilinear. -/
theorem FinitaryCylindric.isSemilinearSet
    {Q : AddSubmonoid (ZVec d)} {S : Set (ZVec d)}
    (hQ : Q.FG) (hS : FinitaryCylindric Q S) :
    IsSemilinearSet S :=
  finitaryCylindric_isSemilinearSet hQ hS

/-- Natural finitary cylindric sets are semilinear in the configuration space. -/
theorem FinitaryCylindric.isSemilinearSet_nat
    {Q : AddSubmonoid (NVec d)} {S : Set (NVec d)}
    (hQ : Q.FG) (hS : FinitaryCylindric Q S) :
    IsSemilinearSet S :=
  finitaryCylindric_isSemilinearSet hQ hS

end VectorSemilinearity

end BvasReach.M4
