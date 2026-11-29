import BvasReach.M4.Geometry.VAS
import Mathlib.Data.List.Forall2

/-! # Executions, the run order, and integer transformer relations -/

noncomputable section

namespace BvasReach.M4.VAS

variable {d : ℕ}

abbrev Word (d : ℕ) := List (ZVec d)
abbrev Mark (d : ℕ) := ZVec d × NVec d

/-- Each letter records the action and the configuration immediately after it. -/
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

def Executes (A : List (ZVec d)) (x : NVec d) (w : Word d) (y : NVec d) :
    Prop :=
  ∃ marks : List (Mark d), marks.map Prod.fst = w ∧ Trace A x marks y

/-- Leroux 2012 §4, plan §4. Words present the frozen reachability relation. -/
theorem canReach_iff_executes (x y : NVec d) :
    CanReach A x y ↔ ∃ w, Executes A x w y := by
  sorry

/-- Leroux 2012 §§4–5, plan §4. At a specified endpoint the displacement
equation and nonnegativity of every prefix characterize executability. -/
theorem executes_iff_prefixes (x y : NVec d) (w : Word d) :
    Executes A x w y ↔
      (∀ a ∈ w, a ∈ A) ∧ natToInt y = natToInt x + w.sum ∧
      ∀ j ≤ w.length, ∀ i : Fin d, 0 ≤ natToInt x i + (w.take j).sum i := by
  sorry

/-- Leroux 2012 Lemma 5.2, plan §4. Execution is monotone under translation. -/
theorem executes_translate {x y : NVec d} {w : Word d}
    (hw : Executes A x w y) (t : NVec d) :
    Executes A (x + t) w (y + t) := by
  sorry

/-- Leroux 2012 Lemmas 5.2 and 5.15, plan §4. Repeat at fixed capacity,
keeping the unused inputs and accumulated outputs as offsets. -/
theorem executes_repeat {c x y : NVec d} {w : Word d}
    (hw : Executes A (c + x) w (c + y)) (n : ℕ) :
    Executes A (c + n • x) (List.replicate n w).flatten (c + n • y) := by
  sorry

def MarkLE (p q : Mark d) : Prop := p.1 = q.1 ∧ p.2 ≤ q.2

def RunLE (r s : Run A) : Prop :=
  r.src ≤ s.src ∧ r.dst ≤ s.dst ∧ List.SublistForall₂ MarkLE r.marks s.marks

/-- Leroux 2012 Lemma 4.1, plan §4. Higman's alphabet is restricted to the
finite action list. The counter component uses Dickson's order. -/
theorem markedWords_wqo (A : List (ZVec d)) :
    WQOOn {l : List (Mark d) | ∀ p ∈ l, p.1 ∈ A}
      (List.SublistForall₂ MarkLE) := by
  sorry

/-- Leroux 2012 Lemma 4.1, plan §4. Run comparison is transitive. -/
theorem runLE_trans {r s t : Run A} :
    RunLE r s → RunLE s t → RunLE r t := by
  sorry

/-- Leroux 2012 Lemma 4.1, plan §4. The two endpoints and the marked word
give a product WQO, including on runs of length zero. -/
theorem runLE_wqo (A : List (ZVec d)) :
    WellQuasiOrdered (RunLE (A := A)) := by
  sorry

/-- The gaps execute at consecutive capacities. A retained action crosses a
gap boundary with the same offset on either side. -/
def Weaves (A : List (ZVec d)) :
    NVec d → List (Mark d) → NVec d → NVec d → Word d → Prop
  | c, [], u, v, w => Executes A (c + u) w (c + v)
  | c, (a, b) :: rest, u, v, w =>
      ∃ (t : NVec d) (p q : Word d),
        w = p ++ (a :: q) ∧ Executes A (c + u) p (c + t) ∧
        Weaves A b rest t v q

/-- Leroux 2012 Lemma 4.1, plan §4. The embedding describes gaps in the
particular larger run, including the initial and terminal gaps. -/
theorem runLE_iff_weaves (r s : Run A) :
    RunLE r s ↔ ∃ u v, s.src = r.src + u ∧ s.dst = r.dst + v ∧
      Weaves A r.src r.marks u v s.word := by
  sorry

def offsetPairs (A : List (ZVec d)) (c : NVec d) : Set (ZVec (d + d)) :=
  {z | ∃ u v : NVec d, z = natToInt (Fin.append u v) ∧
    CanReach A (c + u) (c + v)}

/-- Leroux 2012 Lemma 5.2, plan §4. The empty run and translated
concatenation give the two submonoid laws. -/
theorem offsetPairs_closed (A : List (ZVec d)) (c : NVec d) :
    0 ∈ offsetPairs A c ∧
    ∀ ⦃p q⦄, p ∈ offsetPairs A c → q ∈ offsetPairs A c →
      p + q ∈ offsetPairs A c := by
  sorry

def Transformer (A : List (ZVec d)) (c : NVec d) :
    AddSubmonoid (ZVec (d + d)) where
  carrier := offsetPairs A c
  zero_mem' := (offsetPairs_closed A c).1
  add_mem' := fun ha hb => (offsetPairs_closed A c).2 ha hb

def composedPairs (R S : AddSubmonoid (ZVec (d + d))) :
    Set (ZVec (d + d)) :=
  {z | ∃ x y t : ZVec d, z = Fin.append x t ∧
    Fin.append x y ∈ R ∧ Fin.append y t ∈ S}

/-- Leroux 2012 Lemma 5.1, plan §4. Composition adds middle witnesses. -/
theorem composedPairs_closed (R S : AddSubmonoid (ZVec (d + d))) :
    0 ∈ composedPairs R S ∧
    ∀ ⦃p q⦄, p ∈ composedPairs R S → q ∈ composedPairs R S →
      p + q ∈ composedPairs R S := by
  sorry

def relComp (R S : AddSubmonoid (ZVec (d + d))) :
    AddSubmonoid (ZVec (d + d)) where
  carrier := composedPairs R S
  zero_mem' := (composedPairs_closed R S).1
  add_mem' := fun ha hb => (composedPairs_closed R S).2 ha hb

/-- There is one transformer per configuration, even on a zero-step run. -/
def Run.period (r : Run A) : AddSubmonoid (ZVec (d + d)) :=
  r.marks.foldl (fun R p => relComp R (Transformer A p.2))
    (Transformer A r.src)

/-- Leroux 2012 §5 and Lemma 6.1, plan §4. Eliminating the intermediate
offsets from a weave gives exactly the composed transformer. -/
theorem mem_runPeriod_iff_weaves (r : Run A) (z : ZVec (d + d)) :
    z ∈ r.period ↔ ∃ (u v : NVec d) (w : Word d),
      z = natToInt (Fin.append u v) ∧ Weaves A r.src r.marks u v w := by
  sorry

/-- Leroux 2012 Lemma 6.1, plan §4. Periods are exactly the endpoint
increments realized by extensions of this run. -/
theorem mem_runPeriod_iff_extension (r : Run A) (z : ZVec (d + d)) :
    z ∈ r.period ↔ ∃ s : Run A, RunLE r s ∧
      natToInt s.ends = natToInt r.ends + z := by
  sorry

end BvasReach.M4.VAS
