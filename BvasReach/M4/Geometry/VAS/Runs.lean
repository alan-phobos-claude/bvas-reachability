import BvasReach.M4.Geometry.VAS
import Mathlib.Data.List.Forall2
import Mathlib.Order.WellFoundedSet

noncomputable section

namespace BvasReach.M4.VAS

open Relation

variable {d : ℕ}

abbrev Word (d : ℕ) := List (ZVec d)
abbrev Mark (d : ℕ) := ZVec d × NVec d

inductive Trace (A : List (ZVec d)) :
    NVec d → List (Mark d) → NVec d → Prop where
  | nil (x) : Trace A x [] x
  | cons {x y z a rest} :
      a ∈ A → natToInt y = natToInt x + a →
      Trace A y rest z → Trace A x ((a, y) :: rest) z

structure Run (A : List (ZVec d)) where
  src : NVec d
  dst : NVec d
  marks : List (Mark d)
  valid : Trace A src marks dst

variable {A : List (ZVec d)}

def Run.word (r : Run A) : Word d := r.marks.map Prod.fst

def Run.ends (r : Run A) : NVec (d + d) := Fin.append r.src r.dst

def Executes (A : List (ZVec d)) (x : NVec d) (w : Word d) (y : NVec d) : Prop :=
  ∃ marks : List (Mark d), marks.map Prod.fst = w ∧ Trace A x marks y

def MarkLE (p q : Mark d) : Prop := p.1 = q.1 ∧ p.2 ≤ q.2

def RunLE (r s : Run A) : Prop :=
  r.src ≤ s.src ∧ r.dst ≤ s.dst ∧ List.SublistForall₂ MarkLE r.marks s.marks

/-- Reachability with a prescribed list of marks to retain. -/
private def Covers (A : List (ZVec d)) (ms : List (Mark d)) (x y : NVec d) :=
  ∃ k, Trace A x k y ∧ List.SublistForall₂ MarkLE ms k

private theorem coversEmpty : Covers A [] = CanReach A := by
  funext x y
  apply propext
  constructor
  · rintro ⟨k, h, -⟩
    induction h with
    | nil => exact ReflTransGen.refl
    | cons ha he _ ih => exact ReflTransGen.head (r := Step A) ⟨_, ha, he⟩ ih
  · intro h
    refine ReflTransGen.head_induction_on (r := Step A)
      (motive := fun s _ => Covers A [] s y) h ⟨[], .nil _, .nil⟩ ?_
    rintro s u ⟨a, ha, he⟩ _ ⟨k, ht, _⟩
    exact ⟨(a, u) :: k, .cons ha he ht, .nil⟩

theorem canReach_iff_executes (x y : NVec d) :
    CanReach A x y ↔ ∃ w, Executes A x w y := by
  rw [← coversEmpty]
  constructor
  · rintro ⟨k, h, _⟩; exact ⟨_, k, rfl, h⟩
  · rintro ⟨_, k, _, h⟩; exact ⟨k, h, .nil⟩

private def Tests (s : ZVec d) (w : Word d) :=
  ∀ j ≤ w.length, ∀ i : Fin d, 0 ≤ s i + (w.take j).sum i

private def Admits (A : List (ZVec d)) (s : ZVec d) (w : Word d) (y : NVec d) :=
  (∀ a ∈ w, a ∈ A) ∧ natToInt y = s + w.sum ∧ Tests s w

private theorem admitsStep (x y : NVec d) (a : ZVec d) (w : Word d) :
    Admits A (natToInt x) (a :: w) y ↔ a ∈ A ∧ Admits A (natToInt x + a) w y := by
  have tail : Tests (natToInt x) (a :: w) ↔ Tests (natToInt x + a) w := by
    constructor
    · intro h j hj i
      simpa only [List.take_succ_cons, List.sum_cons, Pi.add_apply, add_assoc]
        using h (j+1) (Nat.succ_le_succ hj) i
    · intro h j hj i
      cases j with
      | zero => simp [natToInt_apply]
      | succ j =>
        simpa only [List.take_succ_cons, List.sum_cons, Pi.add_apply, add_assoc]
          using h j (Nat.le_of_succ_le_succ hj) i
  simp only [Admits, List.forall_mem_cons, List.sum_cons, tail, add_assoc, and_assoc]

theorem executes_iff_prefixes (x y : NVec d) (w : Word d) :
    Executes A x w y ↔
      (∀ a ∈ w, a ∈ A) ∧ natToInt y = natToInt x + w.sum ∧
      ∀ j ≤ w.length, ∀ i : Fin d, 0 ≤ natToInt x i + (w.take j).sum i := by
  change _ ↔ Admits A (natToInt x) w y
  constructor
  · rintro ⟨ms, rfl, h⟩
    induction h with
    | nil => simp [Admits, Tests, natToInt_apply]
    | cons ha he _ ih => exact (admitsStep _ _ _ _).2 ⟨ha, he ▸ ih⟩
  · induction w generalizing x with
    | nil =>
      intro h
      obtain rfl : y = x := natToInt_injective (by simpa using h.2.1)
      exact ⟨[], rfl, .nil _⟩
    | cons a w ih =>
      intro h
      obtain ⟨ha, ht⟩ := (admitsStep _ _ _ _).1 h
      let s := natToInt x + a
      have hz : natToInt (fun i => (s i).toNat) = s := by
        funext i
        apply Int.toNat_of_nonneg
        simpa [s] using ht.2.2 0 (Nat.zero_le _) i
      change Admits A s w y at ht
      rw [← hz] at ht
      obtain ⟨ms, hm, tr⟩ := ih _ ht
      exact ⟨(a, _) :: ms, congrArg (List.cons a) hm, .cons ha hz tr⟩

private theorem shiftEq {x y : NVec d} {a : ZVec d}
    (h : natToInt y = natToInt x + a) (t : NVec d) :
    natToInt (y + t) = natToInt (x + t) + a := by
  simp only [natToInt_add, h, add_right_comm]

theorem executes_translate {x y : NVec d} {w : Word d}
    (hw : Executes A x w y) (t : NVec d) :
    Executes A (x + t) w (y + t) := by
  obtain ⟨ha, he, hp⟩ := (executes_iff_prefixes _ _ _).1 hw
  refine (executes_iff_prefixes _ _ _).2 ⟨ha, shiftEq he t, ?_⟩
  intro j hj i
  have h := hp j hj i
  simp only [natToInt_add, Pi.add_apply, natToInt_apply] at h ⊢
  omega

private theorem joinTrace {x y z : NVec d} {m n : List (Mark d)} (h : Trace A x m y) :
    Trace A y n z → Trace A x (m ++ n) z := by
  induction h with
  | nil => exact id
  | cons ha he _ ih => exact fun k => .cons ha he (ih k)

/-- Combine two executions sharing a capacity, carrying the idle counters along. -/
private theorem executeTogether {c u v s t : NVec d} {p q : Word d}
    (h : Executes A (c + u) p (c + v)) (k : Executes A (c + s) q (c + t)) :
    Executes A (c + (u + s)) (p ++ q) (c + (v + t)) := by
  obtain ⟨m, hm, h₁⟩ := executes_translate h s
  obtain ⟨n, hn, h₂⟩ := executes_translate k v
  rw [show c + s + v = c + v + s by ac_rfl] at h₂
  exact ⟨m ++ n, by simp only [List.map_append, hm, hn],
    by simpa only [add_assoc, add_comm, add_left_comm] using joinTrace h₁ h₂⟩

theorem executes_repeat {c x y : NVec d} {w : Word d}
    (hw : Executes A (c + x) w (c + y)) (n : ℕ) :
    Executes A (c + n • x) (List.replicate n w).flatten (c + n • y) := by
  induction n with
  | zero => simpa using (show Executes A c [] c from ⟨[], rfl, .nil _⟩)
  | succ n ih =>
    simpa only [List.replicate_succ, List.flatten_cons, succ_nsmul, add_comm]
      using executeTogether hw ih

theorem runLE_wqo (A : List (ZVec d)) :
    WellQuasiOrdered (RunLE (A := A)) := by
  letI : IsPreorder (Mark d) MarkLE :=
    { refl := fun p => ⟨rfl, le_refl _⟩
      trans := fun _ _ _ h k => ⟨h.1.trans k.1, le_trans h.2 k.2⟩ }
  have letters : Set.PartiallyWellOrderedOn {p : Mark d | p.1 ∈ A} MarkLE := by
    intro f
    obtain ⟨g, hg⟩ := (nvec_wqo d).exists_monotone_subseq (fun n => (f n).1.2)
    -- CHECK: Set.Finite.exists_lt_map_eq_of_forall_mem
    obtain ⟨i, j, hij, he⟩ := A.finite_toSet.exists_lt_map_eq_of_forall_mem
      (f := fun n : ℕ => (f (g n)).1.1) (fun n => (f (g n)).2)
    exact ⟨_, _, g.strictMono hij, he, hg i j hij.le⟩
  let W := {l : List (Mark d) // ∀ p ∈ l, p.1 ∈ A}
  have words : WellQuasiOrdered (fun s t : W => List.SublistForall₂ MarkLE s.val t.val) :=
    Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ MarkLE letters
  have alphabet {x y ms} (h : Trace A x ms y) : ∀ p ∈ ms, p.1 ∈ A := by
    induction h with
    | nil => simp
    | cons ha _ _ ih => exact List.forall_mem_cons.2 ⟨ha, ih⟩
  intro f
  exact ((nvec_wqo d).prod ((nvec_wqo d).prod words))
    (fun n => ((f n).src, (f n).dst, ⟨_, alphabet (f n).valid⟩))

private theorem appendZero {M : Type*} [Zero M] :
    Fin.append (0 : Fin d → M) (0 : Fin d → M) = 0 := by
  refine funext (Fin.addCases (m := d) (n := d) ?_ ?_) <;> intro i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]

private theorem appendAdd {M : Type*} [Add M] (x y s t : Fin d → M) :
    Fin.append (x + s) (y + t) = Fin.append x y + Fin.append s t := by
  refine funext (Fin.addCases (m := d) (n := d) ?_ ?_) <;> intro i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.add_apply]

def offsetPairs (A : List (ZVec d)) (c : NVec d) : Set (ZVec (d + d)) :=
  {z | ∃ u v : NVec d, z = natToInt (Fin.append u v) ∧ CanReach A (c + u) (c + v)}

def Transformer (A : List (ZVec d)) (c : NVec d) : AddSubmonoid (ZVec (d + d)) where
  carrier := offsetPairs A c
  zero_mem' := ⟨0, 0, by rw [appendZero, natToInt_zero], ReflTransGen.refl⟩
  add_mem' := by
    rintro _ _ ⟨u, v, rfl, h⟩ ⟨s, t, rfl, k⟩
    obtain ⟨p, hp⟩ := (canReach_iff_executes _ _).1 h
    obtain ⟨q, hq⟩ := (canReach_iff_executes _ _).1 k
    exact ⟨u+s, v+t, by rw [appendAdd, natToInt_add],
      (canReach_iff_executes _ _).2 ⟨_, executeTogether hp hq⟩⟩

def relComp (R S : AddSubmonoid (ZVec (d + d))) : AddSubmonoid (ZVec (d + d)) where
  carrier := {z | ∃ x y t : ZVec d, z = Fin.append x t ∧
    Fin.append x y ∈ R ∧ Fin.append y t ∈ S}
  zero_mem' := ⟨0, 0, 0, appendZero.symm, by simpa only [appendZero] using R.zero_mem,
    by simpa only [appendZero] using S.zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨x, y, t, rfl, h, k⟩ ⟨u, v, w, rfl, h', k'⟩
    exact ⟨x+u, y+v, t+w, (appendAdd ..).symm,
      by simpa only [appendAdd] using R.add_mem h h',
      by simpa only [appendAdd] using S.add_mem k k'⟩

def Run.period (r : Run A) : AddSubmonoid (ZVec (d + d)) :=
  r.marks.foldl (fun R p => relComp R (Transformer A p.2)) (Transformer A r.src)

/-- Read a packed submonoid as a binary relation on natural offsets. -/
private def Models (R : AddSubmonoid (ZVec (d + d))) (P : NVec d → NVec d → Prop) :=
  ∀ z, z ∈ R ↔ ∃ u v, z = natToInt (Fin.append u v) ∧ P u v

private theorem castParts {x y : ZVec d} {u v : NVec d} :
    Fin.append x y = natToInt (Fin.append u v) ↔ x = natToInt u ∧ y = natToInt v := by
  simp only [funext_iff, Fin.forall_fin_add, Fin.append_left, Fin.append_right, natToInt_apply]

private theorem modelsComp {R S : AddSubmonoid (ZVec (d + d))} {P Q}
    (h : Models R P) (k : Models S Q) : Models (relComp R S) (Comp P Q) := by
  intro z
  constructor
  · rintro ⟨x, y, t, rfl, hx, ht⟩
    obtain ⟨u, i, hi, hp⟩ := (h _).1 hx
    obtain ⟨j, v, hj, hq⟩ := (k _).1 ht
    obtain ⟨rfl, rfl⟩ := castParts.1 hi
    obtain ⟨he, rfl⟩ := castParts.1 hj
    cases natToInt_injective he
    exact ⟨u, v, castParts.2 ⟨rfl, rfl⟩, i, hp, hq⟩
  · rintro ⟨u, v, rfl, i, hp, hq⟩
    have pair (s t : NVec d) := @castParts d (natToInt s) (natToInt t) s t
    exact ⟨natToInt u, natToInt i, natToInt v, ((pair u v).2 ⟨rfl, rfl⟩).symm,
      (h _).2 ⟨u, i, (pair u i).2 ⟨rfl, rfl⟩, hp⟩,
      (k _).2 ⟨i, v, (pair i v).2 ⟨rfl, rfl⟩, hq⟩⟩

private def atOffsets (c f : NVec d) (P : NVec d → NVec d → Prop) (u v : NVec d) :=
  P (c + u) (f + v)

private theorem modelsGap (A : List (ZVec d)) (c : NVec d) :
    Models (Transformer A c) (atOffsets c c (CanReach A)) := fun _ => Iff.rfl

/-- Scan the larger trace until the embedding retains its first action. -/
private theorem firstMatch {c b x z : NVec d} {a : ZVec d} {k ms : List (Mark d)}
    (hb : natToInt b = natToInt c + a) (ht : Trace A x k z) :
    List.SublistForall₂ MarkLE ((a,b) :: ms) k →
    ∃ t, CanReach A x (c+t) ∧ Covers A ms (b+t) z := by
  induction ht with
  | nil => intro e; cases e
  | @cons x B z act rest ha hs ht ih =>
    intro e
    cases e with
    | cons hm em =>
      change a = act ∧ b ≤ B at hm
      obtain ⟨rfl, hle⟩ := hm
      -- CHECK: exists_add_of_le (pointwise instance)
      obtain ⟨t, rfl⟩ := exists_add_of_le hle
      have hx : x = c+t := natToInt_injective (add_right_cancel (hs.symm.trans (shiftEq hb t)))
      subst x
      exact ⟨t, ReflTransGen.refl, rest, ht, em⟩
    | cons_right em =>
      obtain ⟨t, h, tail⟩ := ih em
      exact ⟨t, ReflTransGen.head (r := Step A) ⟨_, ha, hs⟩ h, tail⟩

private theorem coverStep {c b f : NVec d} {a : ZVec d} {ms : List (Mark d)}
    (ha : a ∈ A) (hb : natToInt b = natToInt c + a) :
    atOffsets c f (Covers A ((a,b) :: ms)) =
      Comp (atOffsets c c (CanReach A)) (atOffsets b f (Covers A ms)) := by
  funext u v
  apply propext
  constructor
  · rintro ⟨k, ht, e⟩; exact firstMatch hb ht e
  · rintro ⟨t, gap, k, ht, e⟩
    change CanReach A (c+u) (c+t) at gap
    rw [← coversEmpty] at gap
    obtain ⟨g, hg, -⟩ := gap
    refine ⟨g ++ ((a,b+t) :: k), joinTrace hg (.cons ha (shiftEq hb t) ht), ?_⟩
    clear hg
    induction g with
    | nil => exact .cons ⟨rfl, le_self_add⟩ e
    | cons _ _ ih => exact .cons_right ih

/-- The accumulator already accounts for the gap at the current configuration. -/
private theorem foldModel {c f : NVec d} {ms} (h : Trace A c ms f) :
    ∀ {R P}, Models R (Comp P (atOffsets c c (CanReach A))) →
      Models (ms.foldl (fun S p => relComp S (Transformer A p.2)) R)
        (Comp P (atOffsets c f (Covers A ms))) := by
  induction h with
  | nil => simpa only [List.foldl_nil, coversEmpty] using (fun {R P} h => h :
      ∀ {R P}, Models R (Comp P (atOffsets _ _ (CanReach A))) → Models R (Comp P (atOffsets _ _ (CanReach A))))
  | cons ha he _ ih =>
    intro R P hR
    rw [List.foldl_cons, coverStep ha he, ← comp_assoc]
    exact ih (modelsComp hR (modelsGap A _))

theorem mem_runPeriod_iff_extension (r : Run A) (z : ZVec (d + d)) :
    z ∈ r.period ↔ ∃ s : Run A, RunLE r s ∧
      natToInt s.ends = natToInt r.ends + z := by
  have h := foldModel r.valid (R := Transformer A r.src) (P := Eq)
  simp only [eq_comp] at h
  unfold Run.period
  rw [h (modelsGap A r.src) z]
  constructor
  · rintro ⟨u, v, rfl, k, ht, e⟩
    refine ⟨⟨_, _, k, ht⟩, ⟨le_self_add, le_self_add, e⟩, ?_⟩
    change natToInt (Fin.append (r.src+u) (r.dst+v)) = _
    rw [appendAdd, natToInt_add]
  · rintro ⟨s, ⟨hs, hd, e⟩, he⟩
    obtain ⟨u, hu⟩ := exists_add_of_le hs
    obtain ⟨v, hv⟩ := exists_add_of_le hd
    refine ⟨u, v, ?_, s.marks, ?_, e⟩
    · exact add_left_cancel (by
        simpa only [Run.ends, hu, hv, appendAdd, natToInt_add] using he.symm)
    · simpa only [← hu, ← hv] using s.valid

end BvasReach.M4.VAS
