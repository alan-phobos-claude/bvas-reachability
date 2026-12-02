import BvasReach.M4.MinkowskiWeyl
import Mathlib.Data.Fin.Tuple.Basic

namespace BvasReach.M4

open scoped BigOperators Pointwise
open MinkowskiWeylAux Filter

variable {d e : ℕ}

def zImage (S : Set (NVec d)) : Set (ZVec d) :=
  natToInt '' S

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
  ∃ (k : ℕ) (a : Fin k → ZVec d) (P : Fin k → AddSubmonoid (ZVec d)),
    (∀ i, AsymptoticallyDefinable (P i)) ∧
    S = ⋃ i, ({a i} + (P i : Set (ZVec d)))

private theorem formulaCongr {S T : Set (QVec d)} (h : HasConeFormula S)
    (he : ∀ x, x ∈ T ↔ x ∈ S) : HasConeFormula T :=
  (Set.ext he : T = S) ▸ h

private theorem allForm {ι : Type*} (s : Finset ι) (F : ι → Set (QVec d))
    (h : ∀ i, HasConeFormula (F i)) :
    HasConeFormula {x | ∀ i ∈ s, x ∈ F i} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.half 0, by simp [ConeFormula.Holds, dotQ_zero_left]⟩
  | insert i s _ ih =>
    obtain ⟨p, hp⟩ := h i
    obtain ⟨q, hq⟩ := ih
    refine ⟨.conj p q, fun x => ?_⟩
    change (∀ j ∈ insert i s, x ∈ F j) ↔ _
    rw [Finset.forall_mem_insert]
    exact and_congr (hp x) (hq x)

private theorem someForm {ι : Type*} (s : Finset ι) (F : ι → Set (QVec d))
    (h : ∀ i, HasConeFormula (F i)) :
    HasConeFormula {x | ∃ i ∈ s, x ∈ F i} := by
  classical
  have hc i : HasConeFormula (F i)ᶜ := by
    obtain ⟨p, hp⟩ := h i
    exact ⟨.neg p, fun x => not_congr (hp x)⟩
  obtain ⟨p, hp⟩ := allForm s _ hc
  refine ⟨.neg p, fun x => ?_⟩
  change (∃ i ∈ s, x ∈ F i) ↔ ¬ p.Holds x
  simp [← hp]

private theorem fgFormula {C : RatCone d} (h : C.FG) : RatDefinableCone C := by
  obtain ⟨E, hE⟩ := fg_finite_rational_halfspaces h
  exact formulaCongr (allForm E (fun a => {x | 0 ≤ dotQ a x})
    (fun a => ⟨.half a, fun _ => Iff.rfl⟩)) hE

private theorem dotAdd (a x y : QVec d) : dotQ a (x+y) = dotQ a x + dotQ a y := by
  simp [dotQ, mul_add, Finset.sum_add_distrib]

private theorem dotSub (a x y : QVec d) : dotQ a (x-y) = dotQ a x - dotQ a y := by
  simp [dotQ, mul_sub, Finset.sum_sub_distrib]

private theorem dotSplit (a : QVec (d+e)) (x : QVec d) (y : QVec e) :
    dotQ a (Fin.append x y) =
      dotQ (fun i => a (Fin.castAdd e i)) x + dotQ (fun i => a (Fin.natAdd d i)) y := by
  unfold dotQ
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem dotPair (a x : QVec d) (b y : QVec e) :
    dotQ (Fin.append a b) (Fin.append x y) = dotQ a x + dotQ b y := by
  rw [dotSplit]
  simp only [Fin.append_left, Fin.append_right]

private def weakCone (E : Finset (QVec d)) : RatCone d where
  carrier := {x | ∀ a ∈ E, 0 ≤ dotQ a x}
  zero_mem' := by simp [dotQ_zero_right]
  add_mem' := fun hx hy a ha => (dotAdd a _ _).symm ▸ add_nonneg (hx a ha) (hy a ha)
  smul_mem := fun {t x} ht hx a ha => by
    show 0 ≤ dotQ a (t • x)
    rw [dotQ_smul_right]
    exact mul_nonneg ht (hx a ha)

private theorem weakFG (E : Finset (QVec d)) : (weakCone E).FG :=
  (fgCone_iff_finite_halfspaces _).2 (by
    obtain ⟨F, hF⟩ := clear_halfspace_denominators E
    exact ⟨F, hF⟩)

private def eps (n : ℕ) : ℚ := (((n+1 : ℕ) : ℚ))⁻¹

private theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

private theorem eps_limit : Tendsto eps atTop (nhds 0) := by
  exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℚ)).congr fun n => by simp [eps, one_div]

private theorem rayClosure {S : Set (QVec d)} {x y : QVec d}
    (h : ∀ n, x + eps n • y ∈ S) : x ∈ closure S := by
  have lim : Tendsto (fun n => x + eps n • y) atTop (nhds x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (eps_limit.smul (tendsto_const_nhds (x := y)))
  exact isClosed_closure.mem_of_tendsto lim (.of_forall fun n => subset_closure (h n))

-- A row of slope c in a common positive slack variable.
private def cut (c b : ℚ) : Prop := if c < 0 then 0 < b else 0 ≤ b

private theorem eventualRow (c b : ℚ) :
    (∀ᶠ n in atTop, 0 ≤ c * eps n + b) ↔ cut c b := by
  have lim : Tendsto (fun n => c * eps n + b) atTop (nhds b) := by
    simpa using ((tendsto_const_nhds (x := c)).mul eps_limit).add
      (tendsto_const_nhds (x := b))
  by_cases hc : c < 0
  · rw [cut, if_pos hc]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := h.exists
      linarith [mul_neg_of_neg_of_pos hc (eps_pos n)]
    · intro hb
      exact (lim.eventually_const_lt hb).mono fun _ h => h.le
  · rw [cut, if_neg hc]
    exact ⟨ge_of_tendsto lim, fun hb => .of_forall fun n =>
      add_nonneg (mul_nonneg (le_of_not_gt hc) (eps_pos n).le) hb⟩

private theorem cutForm (c : ℚ) (a : QVec d) :
    HasConeFormula {x | cut c (dotQ a x)} := by
  by_cases hc : c < 0
  · exact ⟨.neg (.half (-a)), by simp [cut, hc, ConeFormula.Holds, dotQ_neg_left]⟩
  · exact ⟨.half a, by simp [cut, hc, ConeFormula.Holds]⟩

private def bias (b : Bool) : ℚ := if b then 0 else -1

private def signedRow {A : Finset (QVec d)} (s : ↥A → Bool) (i : ↥A) : QVec d :=
  if s i then i.1 else -i.1

private def cell {A : Finset (QVec d)} (s : ↥A → Bool) (x : QVec d) : Prop :=
  ∀ i, cut (bias (s i)) (dotQ (signedRow s i) x)

private theorem cell_iff {A : Finset (QVec d)} (s : ↥A → Bool) (x : QVec d) :
    cell s x ↔ ∀ i, s i = true ↔ 0 ≤ dotQ i.1 x := by
  apply forall_congr'
  intro i
  cases h : s i <;> simp [cut, bias, signedRow, h, dotQ_neg_left]

private theorem atoms (p : ConeFormula d) :
    ∃ A : Finset (QVec d), ∀ x y, (∀ a ∈ A, (0 ≤ dotQ a x ↔ 0 ≤ dotQ a y)) →
      (p.Holds x ↔ p.Holds y) := by
  classical
  induction p with
  | half a => exact ⟨{a}, fun x y h => h a (by simp)⟩
  | neg _ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨A, fun x y h => not_congr (hA x y h)⟩
  | conj _ _ ih jh =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := jh
    exact ⟨A ∪ B, fun x y h => and_congr
      (hA x y fun a ha => h a (Finset.mem_union_left _ ha))
      (hB x y fun a ha => h a (Finset.mem_union_right _ ha))⟩

private theorem cells {S : Set (QVec d)} (h : HasConeFormula S) :
    ∃ (A : Finset (QVec d)) (B : Finset (↥A → Bool)),
      (∀ x, x ∈ S ↔ ∃ s ∈ B, cell s x) ∧ ∀ s ∈ B, ∃ y, cell s y := by
  classical
  obtain ⟨p, hp⟩ := h
  obtain ⟨A, hA⟩ := atoms p
  let B := Finset.univ.filter (fun s : ↥A → Bool => ∃ y ∈ S, cell s y)
  have spec s : s ∈ B ↔ ∃ y ∈ S, cell s y := by simp [B]
  refine ⟨A, B, ?_, fun s hs => ?_⟩
  · intro x
    constructor
    · intro hx
      let s (i : ↥A) := decide (0 ≤ dotQ i.1 x)
      have hs : cell s x := (cell_iff _ _).2 (by simp [s])
      exact ⟨s, (spec s).2 ⟨x, hx, hs⟩, hs⟩
    · rintro ⟨s, hs, hx⟩
      obtain ⟨y, hy, hsy⟩ := (spec s).1 hs
      apply (hp x).2
      apply (hA y x ?_).1 ((hp y).1 hy)
      intro a ha
      exact ((cell_iff s y).1 hsy ⟨a, ha⟩).symm.trans ((cell_iff s x).1 hx ⟨a, ha⟩)
  · obtain ⟨y, _, hy⟩ := (spec s).1 hs
    exact ⟨y, hy⟩

private theorem projectCell {A : Finset (QVec (d+e))} (s : ↥A → Bool) :
    HasConeFormula {y : QVec e | ∃ x : QVec d, cell s (Fin.append x y)} := by
  classical
  let v := signedRow s
  let L (i : ↥A) : QVec d := -(fun j => v i (Fin.castAdd e j))
  let R (i : ↥A) : QVec (e+1) := Fin.cons (bias (s i)) (fun j => v i (Fin.natAdd d j))
  obtain ⟨E, hE⟩ := project_halfspaces d L R
  apply formulaCongr (allForm E (fun b => {y | cut (b 0) (dotQ (tail b) y)})
    (fun b => cutForm _ _))
  intro y
  let row (n : ℕ) (x : QVec d) (i : ↥A) :=
    0 ≤ bias (s i) * eps n + dotQ (v i) (Fin.append x y)
  have elim (n : ℕ) : (∃ x, ∀ i, row n x i) ↔
      ∀ b ∈ E, 0 ≤ b 0 * eps n + dotQ (tail b) y := by
    simp only [← dotQ_cons, ← hE]
    apply exists_congr
    intro x
    apply forall_congr'
    intro i
    change 0 ≤ _ + dotQ (v i) (Fin.append x y) ↔
      dotQ (-(fun j => v i (Fin.castAdd e j))) x ≤ dotQ (R i) _
    rw [dotSplit, dotQ_cons, show tail (R i) = (fun j => v i (Fin.natAdd d j)) from rfl,
      show R i 0 = bias (s i) from rfl, dotQ_neg_left]
    constructor <;> intro h <;> linarith
  have cert : (∀ᶠ n in atTop, ∃ x, ∀ i, row n x i) ↔
      ∀ b ∈ E, cut (b 0) (dotQ (tail b) y) := by
    simp only [elim, eventually_all_finset, eventualRow]
  apply Iff.trans ?_ cert
  constructor
  · rintro ⟨x, hx⟩
    have H : ∀ᶠ n in atTop, ∀ i, row n x i :=
      eventually_all.2 fun i => (eventualRow _ _).2 (hx i)
    exact H.mono fun n hn => ⟨x, hn⟩
  · intro h
    obtain ⟨n, x, hx⟩ := h.exists
    exact ⟨x, fun i => by
      have hi := hx i
      have ht := eps_pos n
      change cut (bias (s i)) (dotQ (v i) (Fin.append x y))
      cases hs : s i <;> simp [row, cut, bias, hs] at hi ⊢ <;> linarith⟩

theorem hasConeFormula_project {S : Set (QVec (d + e))}
    (h : HasConeFormula S) :
    HasConeFormula {y : QVec e | ∃ x : QVec d, Fin.append x y ∈ S} := by
  obtain ⟨A, B, hB, _⟩ := cells h
  apply formulaCongr (someForm B _ (fun s => projectCell (d := d) (e := e) s))
  intro y
  change (∃ x, Fin.append x y ∈ S) ↔ ∃ s ∈ B, ∃ x, cell s (Fin.append x y)
  simp only [hB]
  exact ⟨fun ⟨x,s,hs,hx⟩ => ⟨s,hs,x,hx⟩, fun ⟨s,hs,x,hx⟩ => ⟨x,s,hs,hx⟩⟩

private def changeRows (f : QVec d → QVec e) : ConeFormula d → ConeFormula e
  | .half a => .half (f a)
  | .neg p => .neg (changeRows f p)
  | .conj p q => .conj (changeRows f p) (changeRows f q)

private theorem evalRows (f : QVec d → QVec e) (p : ConeFormula d)
    (x : QVec d) (y : QVec e) (h : ∀ a, dotQ (f a) y = dotQ a x) :
    (changeRows f p).Holds y ↔ p.Holds x := by
  induction p <;> simp_all [changeRows, ConeFormula.Holds]

private def PairForm (F : QVec d → QVec e → Prop) : Prop :=
  ∃ p : ConeFormula (d+e), ∀ x y, p.Holds (Fin.append x y) ↔ F x y

private theorem pullPair {k : ℕ} {S : Set (QVec k)} (h : HasConeFormula S)
    (F : QVec d → QVec e → QVec k) (f : QVec k → QVec (d+e))
    (hf : ∀ a x y, dotQ (f a) (Fin.append x y) = dotQ a (F x y)) :
    PairForm (fun x y => F x y ∈ S) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨changeRows f p, fun x y =>
    (evalRows f p _ _ fun a => hf a x y).trans (hp _).symm⟩

private theorem leftPair (e : ℕ) {S : Set (QVec d)} (h : HasConeFormula S) :
    PairForm (fun x (_ : QVec e) => x ∈ S) :=
  pullPair h (fun x _ => x) (fun a => Fin.append a (0 : QVec e))
    (by simp [dotPair, dotQ_zero_left])

private theorem projectAnd {F G : QVec d → QVec e → Prop} {S : Set (QVec e)}
    (hf : PairForm F) (hg : PairForm G) (h : ∀ y, y ∈ S ↔ ∃ x, F x y ∧ G x y) :
    HasConeFormula S := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  let r := ConeFormula.conj p q
  have hr : HasConeFormula {w | r.Holds w} := ⟨r, fun _ => Iff.rfl⟩
  apply formulaCongr (hasConeFormula_project (d := d) (e := e) hr)
  intro y
  change y ∈ S ↔ ∃ x, r.Holds (Fin.append x y)
  simpa only [r, ConeFormula.Holds, hp, hq] using h y

private theorem fraction {P : AddSubmonoid (ZVec d)} {x : QVec d} (hx : x ∈ coneOf P) :
    ∃ n : ℕ, 0 < n ∧ ∃ p ∈ P, x = (n : ℚ)⁻¹ • zToQ p := by
  obtain ⟨n, hn, p, hp, he⟩ := (mem_coneOf_iff P x).1 hx
  refine ⟨n, hn, p, hp, ?_⟩
  rw [← he, smul_smul, inv_mul_cancel₀ (by positivity : (n : ℚ) ≠ 0), one_smul]

private theorem multiple {P : AddSubmonoid (ZVec d)} {z : ZVec d} (h : zToQ z ∈ coneOf P) :
    ∃ n : ℕ, 0 < n ∧ n • z ∈ P := by
  obtain ⟨n, hn, p, hp, he⟩ := (mem_coneOf_iff P _).1 h
  exact ⟨n, hn, (zToQ_injective ((zToQ_nsmul n z).trans he)).symm ▸ hp⟩

theorem asymptoticallyDefinable_inf {P Q : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) (hQ : AsymptoticallyDefinable Q) :
    AsymptoticallyDefinable (P ⊓ Q) := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  refine ⟨.conj p q, fun x => ?_⟩
  change x ∈ coneOf (P ⊓ Q) ↔ _
  rw [coneOf_inf, RatCone.mem_inf]
  exact and_congr (hp x) (hq x)

theorem asymptoticallyDefinable_sup {P Q : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) (hQ : AsymptoticallyDefinable Q) :
    AsymptoticallyDefinable (P ⊔ Q) := by
  apply projectAnd (leftPair d hP) (pullPair hQ (fun x y : QVec d => y-x)
    (fun a => Fin.append (-a) a) (by intros; rw [dotPair, dotQ_neg_left, dotSub]; ring))
  intro y
  constructor
  · intro hy
    obtain ⟨n, hn, z, hz, rfl⟩ := fraction hy
    obtain ⟨p, hp, q, hq, rfl⟩ := AddSubmonoid.mem_sup.mp hz
    have ht : 0 ≤ (n : ℚ)⁻¹ := by positivity
    refine ⟨_, (coneOf P).smul_mem ht (zToQ_mem_coneOf hp), ?_⟩
    have hq' := (coneOf Q).smul_mem ht (zToQ_mem_coneOf hq)
    simp only [map_add, smul_add, add_sub_cancel_left]
    exact hq'
  · rintro ⟨x, hx, hd⟩
    have h := (coneOf (P ⊔ Q)).add_mem (coneOf_mono (le_sup_left : P ≤ P ⊔ Q) hx)
      (coneOf_mono (le_sup_right : Q ≤ P ⊔ Q) hd)
    rw [add_sub_cancel] at h
    exact h

private theorem partsExt {α : Type*} {u v : Fin (d+e) → α}
    (hl : ∀ i, u (Fin.castAdd e i) = v (Fin.castAdd e i))
    (hr : ∀ i, u (Fin.natAdd d i) = v (Fin.natAdd d i)) : u = v :=
  funext (Fin.addCases (motive := fun i => u i = v i) hl hr)

theorem asymptoticallyDefinable_relImage
    (P : AddSubmonoid (ZVec d)) (R : AddSubmonoid (ZVec (d + e)))
    (T : AddSubmonoid (ZVec e))
    (hP : AsymptoticallyDefinable P) (hR : AsymptoticallyDefinable R)
    (hT : ∀ y, y ∈ T ↔ ∃ x ∈ P, Fin.append x y ∈ R) :
    AsymptoticallyDefinable T := by
  obtain ⟨r, hr⟩ := hR
  apply projectAnd (leftPair e hP)
    (G := fun x y => Fin.append x y ∈ coneOf R) ⟨r, fun x y => (hr _).symm⟩
  intro y
  constructor
  · intro hy
    obtain ⟨n, hn, b, hb, rfl⟩ := fraction hy
    obtain ⟨a, ha, hab⟩ := (hT b).1 hb
    have ht : 0 ≤ (n : ℚ)⁻¹ := by positivity
    refine ⟨_, (coneOf P).smul_mem ht (zToQ_mem_coneOf ha), ?_⟩
    have he : Fin.append ((n : ℚ)⁻¹ • zToQ a) ((n : ℚ)⁻¹ • zToQ b) =
        (n : ℚ)⁻¹ • zToQ (Fin.append a b) := by
      apply partsExt <;> intro i <;> simp only [Fin.append_left, Fin.append_right,
        Pi.smul_apply, zToQ_apply]
    rw [he]
    exact (coneOf R).smul_mem ht (zToQ_mem_coneOf hab)
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨m, hm, w, hw, he⟩ := (mem_coneOf_iff R _).1 hxy
    let a : ZVec d := fun i => w (Fin.castAdd e i)
    let b : ZVec e := fun i => w (Fin.natAdd d i)
    have ha : (m : ℚ) • x = zToQ a := by
      funext i
      simpa only [a, zToQ_apply, Pi.smul_apply, Fin.append_left] using congrFun he (Fin.castAdd e i)
    have hb : (m : ℚ) • y = zToQ b := by
      funext i
      simpa only [b, zToQ_apply, Pi.smul_apply, Fin.append_right] using congrFun he (Fin.natAdd d i)
    obtain ⟨n, hn, hp⟩ := multiple (P := P) (z := a)
      (ha ▸ (coneOf P).smul_mem (by positivity : 0 ≤ (m : ℚ)) hx)
    have pair : Fin.append (n • a) (n • b) = n • w := by
      apply partsExt <;> intro i <;> simp only [a, b, Fin.append_left, Fin.append_right, Pi.smul_apply]
    refine (mem_coneOf_iff T y).2 ⟨n*m, Nat.mul_pos hn hm, n • b,
      (hT _).2 ⟨_, hp, pair.symm ▸ R.nsmul_mem hw n⟩, ?_⟩
    rw [Nat.cast_mul, ← smul_smul, hb, zToQ_nsmul]

private def coords (s : Fin e → Fin d) : ZVec d →+ ZVec e where
  toFun x := x ∘ s
  map_zero' := rfl
  map_add' _ _ := rfl

-- The integral graph is a lattice in the whole space; no rational extension of f is needed.
theorem asymptoticallyDefinable_map {P : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) (f : ZVec d →+ ZVec e) :
    AsymptoticallyDefinable (P.map f) := by
  let G := (f.comp (coords (Fin.castAdd e)) - coords (Fin.natAdd d)).ker
  let R := latticeConeIntersection G (weakCone ∅)
  have graph (x : ZVec d) (y : ZVec e) : Fin.append x y ∈ R ↔ f x = y := by
    have h0 : zToQ (Fin.append x y) ∈ weakCone ∅ := by
      show ∀ a ∈ (∅ : Finset (QVec (d+e))), 0 ≤ dotQ a (zToQ (Fin.append x y))
      simp
    rw [mem_latticeConeIntersection, and_iff_left h0, AddMonoidHom.mem_ker,
      AddMonoidHom.sub_apply, sub_eq_zero]
    change f (fun i => Fin.append x y (Fin.castAdd e i)) =
      (fun i => Fin.append x y (Fin.natAdd d i)) ↔ _
    simp only [Fin.append_left, Fin.append_right]
  apply asymptoticallyDefinable_relImage P R _ hP
    (fgFormula (coneOf_fg (group_inter_fgCone_fg G (weakFG ∅))))
  intro y
  change (∃ x ∈ P, f x = y) ↔ _
  simp only [graph]

theorem asymptoticallyDefinable_restrict {P : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) {C : RatCone d} (hC : C.FG) :
    AsymptoticallyDefinable (P ⊓ C.toAddSubmonoid.comap zToQ) := by
  apply asymptoticallyDefinable_inf hP
  let M := C.toAddSubmonoid.comap zToQ
  have he : coneOf M = C := by
    refine le_antisymm (coneOf_le_of_mem M C fun _ h => h) ?_
    intro x hx
    obtain ⟨n, hn, z, hz⟩ := integer_multiple x
    have hzC : zToQ z ∈ C := by rw [hz]; exact C.smul_mem (by positivity) hx
    exact (mem_coneOf_iff M x).2 ⟨n, hn, z, hzC, hz.symm⟩
  change RatDefinableCone (coneOf M)
  rw [he]
  exact fgFormula hC

private theorem closureFG {C : RatCone d} (h : RatDefinableCone C) : C.topologicalClosure.FG := by
  classical
  obtain ⟨A, B, cover, inhabited⟩ := cells h
  let K (s : ↥A → Bool) := weakCone (Finset.univ.image (signedRow s))
  have memK (s : ↥A → Bool) (x : QVec d) :
      x ∈ K s ↔ ∀ i, 0 ≤ dotQ (signedRow s i) x := by
    change (∀ b ∈ Finset.univ.image (signedRow s), 0 ≤ dotQ b x) ↔ _
    refine ⟨fun h i => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), fun h b hb => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact h i
  have fg (s : ↥A → Bool) : (K s).FG := weakFG _
  choose G hG using fg
  have inside (s) (x : QVec d) (hx : cell s x) : x ∈ K s := by
    apply (memK s x).2
    intro i
    have hi := hx i
    unfold cut at hi
    split at hi <;> first | exact le_of_lt hi | exact hi
  have limit (s) (hs : s ∈ B) : K s ≤ C.topologicalClosure := by
    obtain ⟨y, hy⟩ := inhabited s hs
    intro x hx
    apply (RatCone.mem_topologicalClosure C x).2
    apply rayClosure (y := y)
    intro n
    apply (cover _).2
    refine ⟨s, hs, fun i => ?_⟩
    have hl := (memK s x).1 hx i
    have hr := hy i
    rw [dotAdd, dotQ_smul_right]
    have hn := eps_pos n
    unfold cut at hr ⊢
    split_ifs at hr ⊢ <;> positivity
  let D := B.biUnion G
  have contains : (C : Set (QVec d)) ⊆ coneSpan (D : Set (QVec d)) := by
    intro x hx
    obtain ⟨s, hs, hc⟩ := (cover x).1 hx
    apply coneSpan_mono (S := (G s : Set (QVec d))) (fun b hb => Finset.mem_biUnion.2 ⟨s,hs,hb⟩)
    rw [hG s]
    exact inside s x hc
  refine ⟨D, le_antisymm (coneSpan_le.2 ?_)
    (closure_minimal contains (fg_cone_closed (show (coneSpan (D : Set (QVec d))).FG from ⟨D,rfl⟩)))⟩
  intro g hg
  obtain ⟨s, hs, hm⟩ := Finset.mem_biUnion.1 hg
  apply limit s hs
  rw [← hG s]
  exact subset_coneSpan _ hm

theorem closedLin_fg {P : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) : (closedLin P).FG := by
  have he : closedLin P = latticeConeIntersection (groupHull P) (coneOf P).topologicalClosure :=
    SetLike.ext fun _ => Iff.rfl
  rw [he]
  exact group_inter_fgCone_fg _ (closureFG hP)

private theorem pieceForm (b : QVec d) {V : Set (QVec d)} (hV : HasConeFormula V) :
    HasConeFormula {x : QVec d | ∃ t : ℚ, 0 < t ∧ x - t • b ∈ V} := by
  have pos : HasConeFormula {u : QVec 1 | 0 < u 0} := by
    refine ⟨.neg (.half (fun _ => -1)), fun u => ?_⟩
    simp [ConeFormula.Holds, dotQ, Fin.sum_univ_one]
  refine projectAnd (leftPair d pos) (pullPair hV (fun (u : QVec 1) x => x - u 0 • b)
    (fun a => Fin.append (fun _ : Fin 1 => -dotQ a b) a) ?_) ?_
  · intro a u x
    rw [dotPair, dotSub, dotQ_smul_right]
    simp only [dotQ, Fin.sum_univ_one]
    ring
  · intro x
    exact ⟨fun ⟨t, ht, hv⟩ => ⟨fun _ => t, ht, hv⟩, fun ⟨u, hu, hv⟩ => ⟨u 0, hu, hv⟩⟩

private theorem absorbPiece {P D : AddSubmonoid (ZVec d)} {a : ZVec d}
    (h : ∀ q ∈ D, a + q ∈ P) {w : QVec d} (hw : w ∈ coneOf D) :
    zToQ a + w ∈ coneOf P := by
  obtain ⟨n, hn, q, hq, he⟩ := (mem_coneOf_iff D _).1 hw
  have ha : a ∈ P := by simpa using h 0 D.zero_mem
  refine (mem_coneOf_iff P _).2 ⟨n, hn, n • a + q, ?_, ?_⟩
  · cases n with
    | zero => omega
    | succ m =>
      rw [succ_nsmul, add_assoc]
      exact P.add_mem (P.nsmul_mem ha m) (h q hq)
  · rw [smul_add, he, map_add, zToQ_nsmul]

theorem almostSemilinear_periodic_asymptoticallyDefinable
    (P : AddSubmonoid (ZVec d)) (h : AlmostSemilinear (P : Set (ZVec d))) :
    AsymptoticallyDefinable P := by
  obtain ⟨k, a, D, hD, hP⟩ := h
  have pieces z : z ∈ P ↔ ∃ i, ∃ q ∈ D i, a i + q = z := by
    change z ∈ (P : Set _) ↔ _
    simp only [hP, Set.mem_iUnion, Set.mem_add, Set.mem_singleton_iff, exists_eq_left,
      SetLike.mem_coe]
  let S (i : Fin k) := {x : QVec d | ∃ t : ℚ, 0 < t ∧ x - t • zToQ (a i) ∈ coneOf (D i)}
  have cert i : HasConeFormula (S i) := pieceForm _ (hD i)
  apply formulaCongr (someForm Finset.univ S cert)
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn, z, hz, rfl⟩ := fraction hx
    obtain ⟨i, q, hq, rfl⟩ := (pieces z).1 hz
    refine ⟨i, Finset.mem_univ _, (n : ℚ)⁻¹, by positivity, ?_⟩
    rw [map_add, smul_add, add_sub_cancel_left]
    exact (coneOf (D i)).smul_mem (by positivity) (zToQ_mem_coneOf hq)
  · rintro ⟨i, _, t, ht, hv⟩
    have h := absorbPiece (P := P) (D := D i) (a := a i)
      (fun q hq => (pieces _).2 ⟨i,q,hq,rfl⟩)
      ((coneOf (D i)).smul_mem (inv_pos.mpr ht).le hv)
    have hx := (coneOf P).smul_mem ht.le h
    simp only [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hx
    simp only [add_sub_cancel] at hx
    exact hx

theorem AlmostSemilinear.image_addMonoidHom {S : Set (ZVec d)}
    (h : AlmostSemilinear S) (f : ZVec d →+ ZVec e) :
    AlmostSemilinear (f '' S) := by
  obtain ⟨k, a, D, hD, rfl⟩ := h
  refine ⟨k, fun i => f (a i), fun i => (D i).map f,
    fun i => asymptoticallyDefinable_map (hD i) f, ?_⟩
  simp only [Set.image_iUnion, Set.image_add f, Set.image_singleton]
  rfl

theorem AlmostSemilinear.translate {S : Set (ZVec d)}
    (h : AlmostSemilinear S) (a : ZVec d) :
    AlmostSemilinear ((fun x => a + x) '' S) := by
  obtain ⟨k, b, D, hD, rfl⟩ := h
  refine ⟨k, fun i => a + b i, D, hD, ?_⟩
  rw [Set.image_iUnion]
  congr 1
  funext i
  simp only [Set.singleton_add, Set.image_image, add_assoc]

-- Choose a finite core with the *integral* span of P. One translate by the
-- sum of its generators absorbs each group offset after enough repetitions.
private theorem finiteCore (P : AddSubmonoid (ZVec d)) :
    ∃ M : AddSubmonoid (ZVec d), M ≤ P ∧ M.FG ∧ ∃ p ∈ M,
      ∀ g ∈ groupHull P, ∃ r : ℕ, g + r • p ∈ M := by
  classical
  let V := Submodule.span ℤ (P : Set (ZVec d))
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ)
    (P : Set (ZVec d))).1 (IsNoetherian.noetherian V)
  let M := AddSubmonoid.closure (s : Set (ZVec d))
  obtain ⟨k, b, hb⟩ := finset_range s
  have hm i : b i ∈ M := AddSubmonoid.subset_closure (hb ▸ Set.mem_range_self i)
  have hG : groupHull P ≤ V.toAddSubgroup :=
    (AddSubgroup.closure_le _).2 fun _ hx => Submodule.subset_span hx
  refine ⟨M, AddSubmonoid.closure_le.2 hs,
    (AddSubmonoid.fg_iff _).2 ⟨_, rfl, s.finite_toSet⟩,
    ∑ i, b i, M.sum_mem (fun i _ => hm i), ?_⟩
  intro g hg
  have hg' : g ∈ Submodule.span ℤ (Set.range b) := by rw [hb, ← he]; exact hG hg
  -- CHECK: Submodule.mem_span_range_iff_exists_fun
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hg'
  let r := ∑ i, (-(c i)).toNat
  refine ⟨r, ?_⟩
  rw [← hc, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply M.sum_mem
  intro i _
  have bound : (-(c i)).toNat ≤ r :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (-(c j)).toNat) (Finset.mem_univ i)
  have hnon : 0 ≤ c i + (r : ℤ) := by omega
  have eq : (((c i + (r : ℤ)).toNat : ℕ) : ℤ) = c i + (r : ℤ) := Int.toNat_of_nonneg hnon
  have hh : ((c i + (r : ℤ)).toNat : ℕ) • b i = c i • b i + r • b i := by
    calc
      _ = (((c i + (r : ℤ)).toNat : ℤ)) • b i := (natCast_zsmul _ _).symm
      _ = _ := by rw [eq, add_smul]; simp
  exact hh ▸ M.nsmul_mem (hm i) _

-- At p the tight facets of the finite core vanish on the entire group.
-- Only its slack facets constrain how closely we must approximate q.
private theorem buffered {P M : AddSubmonoid (ZVec d)} (hle : M ≤ P) (hfg : M.FG)
    {p : ZVec d} (hp : p ∈ M) (hit : ∀ g ∈ groupHull P, ∃ r : ℕ, g + r • p ∈ M)
    {q : ZVec d} (hq : q ∈ closedLin P) : zToQ (p+q) ∈ coneOf P := by
  classical
  obtain ⟨E, rows⟩ := fg_finite_rational_halfspaces (coneOf_fg hfg)
  obtain ⟨hqg, hqc⟩ := (mem_closedLin P q).1 hq
  have ann {a} (ha : a ∈ E) (hz : dotQ a (zToQ p) = 0) :
      ∀ g ∈ groupHull P, dotQ a (zToQ g) = 0 := by
    have nn (g) (hg : g ∈ groupHull P) : 0 ≤ dotQ a (zToQ g) := by
      obtain ⟨r, hr⟩ := hit g hg
      simpa only [map_add, zToQ_nsmul, dotAdd, dotQ_smul_right, hz, mul_zero, add_zero]
        using (rows _).1 (zToQ_mem_coneOf hr) a ha
    intro g hg
    have neg := nn (-g) ((groupHull P).neg_mem hg)
    rw [map_neg, dotQ_comm, dotQ_neg_left, dotQ_comm] at neg
    linarith [nn g hg]
  let U : Set (QVec d) := ⋂ a : ↥E,
    {y | 0 < dotQ a.1 (zToQ p) → dotQ a.1 y < dotQ a.1 (zToQ (p+q))}
  have hopen : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro a
    by_cases h : 0 < dotQ a.1 (zToQ p)
    · simp only [h, true_implies]
      apply isOpen_lt _ continuous_const
      unfold dotQ
      fun_prop
    · simp [h]
  have hnear : zToQ q ∈ U := by
    apply Set.mem_iInter.2
    intro a
    change 0 < _ → _ < _
    rw [map_add, dotAdd]
    exact fun h => lt_add_of_pos_left _ h
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hqc U hopen hnear
  have hd : zToQ (p+q) - y ∈ coneOf M := by
    apply (rows _).2
    intro a ha
    rw [dotSub]
    apply sub_nonneg.2
    rcases ((rows _).1 (zToQ_mem_coneOf hp) a ha).lt_or_eq with h | h
    · exact (Set.mem_iInter.1 hyU ⟨a, ha⟩ h).le
    · obtain ⟨n, _, z, hz, rfl⟩ := fraction hy
      rw [dotQ_smul_right, ann ha h.symm z (mem_groupHull_of_mem hz), map_add, dotAdd,
        ann ha h.symm q hqg, ← h]
      simp
  have hm := (coneOf P).add_mem (coneOf_mono hle hd) hy
  simpa only [sub_add_cancel] using hm

private theorem rayFromStep (P : AddSubmonoid (ZVec d)) {x : ZVec d}
    (hx : x ∈ groupHull P) {N : ℕ} (hN : 0 < N) (hs : N • x ∈ P)
    (hit : ∀ g ∈ groupHull P, ∃ r : ℕ, g + r • (N • x) ∈ P)
    (g : ZVec d) (hg : g ∈ groupHull P) :
    ∃ r : ℕ, ∀ n : ℕ, g + (r+n) • x ∈ P := by
  classical
  choose r hr using fun i : Fin N =>
    hit (g + i.val • x) ((groupHull P).add_mem hg ((groupHull P).nsmul_mem hx _))
  let R := ∑ i, r i
  refine ⟨R*N, fun n => ?_⟩
  let i : Fin N := ⟨n % N, Nat.mod_lt n hN⟩
  have bound : r i ≤ R := Finset.single_le_sum (fun j _ => Nat.zero_le (r j)) (Finset.mem_univ i)
  have hm := P.add_mem (hr i) (P.nsmul_mem hs (R - r i + n/N))
  have count : i.val + (R + n/N)*N = R*N + n := by
    change n%N + (R + n/N)*N = R*N + n
    rw [Nat.add_mul]
    have h := Nat.mod_add_div n N
    rw [Nat.mul_comm N (n/N)] at h
    omega
  rw [add_assoc, ← add_nsmul, show r i + (R - r i + n/N) = R + n/N by omega,
    ← mul_smul, add_assoc, ← add_nsmul, count] at hm
  exact hm

theorem exists_center_translate (P : AddSubmonoid (ZVec d)) :
    ∃ p ∈ P, ∀ g ∈ groupHull P,
      ∀ x ∈ ({p} + (closedLin P : Set (ZVec d))),
        ∃ r : ℕ, ∀ n : ℕ, g + (r + n) • x ∈ P := by
  obtain ⟨M, hle, fg, p, hp, hit⟩ := finiteCore P
  have hp' := hle hp
  refine ⟨p+p, P.add_mem hp' hp', ?_⟩
  intro g hg x hx
  obtain ⟨b, hb, q, hq, rfl⟩ := hx
  have eb : b = p+p := hb
  subst b
  obtain ⟨N, hN, hw⟩ := multiple (buffered hle fg hp hit hq)
  cases N with
  | zero => omega
  | succ k =>
    let w := k • p + (k+1) • (p+q)
    have hw' : w ∈ P := P.add_mem (P.nsmul_mem hp' k) hw
    have step : (k+1) • (p+p+q) = p+w := by
      rw [add_assoc p p q, nsmul_add, succ_nsmul p k]
      dsimp [w]
      abel
    apply rayFromStep P (N := k+1) _ (Nat.succ_pos k) (step.symm ▸ P.add_mem hp' hw') _ g hg
    · exact (groupHull P).add_mem (mem_groupHull_of_mem (P.add_mem hp' hp')) ((mem_closedLin P q).1 hq).1
    · intro z hz
      obtain ⟨r, hr⟩ := hit z hz
      refine ⟨r, ?_⟩
      rw [step, nsmul_add, ← add_assoc]
      exact P.add_mem (hle hr) (P.nsmul_mem hw' r)

theorem closedLin_le_of_translate {P Q : AddSubmonoid (ZVec d)}
    {a : ZVec d} (h : {a} + (P : Set (ZVec d)) ⊆ Q) :
    closedLin P ≤ closedLin Q := by
  have shift (p) (hp : p ∈ P) : a+p ∈ Q := h ⟨a,rfl,p,hp,rfl⟩
  have ha : a ∈ Q := by simpa using shift 0 P.zero_mem
  have grp : groupHull P ≤ groupHull Q := by
    apply (AddSubgroup.closure_le _).2
    intro p hp
    simpa using (groupHull Q).sub_mem (mem_groupHull_of_mem (shift p hp)) (mem_groupHull_of_mem ha)
  have sub : coneOf P ≤ (coneOf Q).topologicalClosure := by
    apply coneOf_le_of_mem
    intro p hp
    apply ((coneOf Q).mem_topologicalClosure _).2
    apply rayClosure (y := zToQ a)
    intro n
    have hh := (coneOf Q).smul_mem (eps_pos n).le
      (zToQ_mem_coneOf (shift _ (P.nsmul_mem hp (n+1))))
    simp only [map_add, zToQ_nsmul, smul_add, smul_smul, eps,
      inv_mul_cancel₀ (by positivity : ((n+1 : ℕ) : ℚ) ≠ 0), one_smul] at hh
    rwa [add_comm]
  intro x hx
  obtain ⟨hg, hc⟩ := (mem_closedLin P x).1 hx
  exact (mem_closedLin Q x).2 ⟨grp hg, closure_minimal
    (fun y hy => ((coneOf Q).mem_topologicalClosure y).1 (sub hy)) isClosed_closure hc⟩

end BvasReach.M4
