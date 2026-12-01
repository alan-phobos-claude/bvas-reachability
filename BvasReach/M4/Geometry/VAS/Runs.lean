import BvasReach.M4.Geometry.VAS
import Mathlib.Data.List.Forall2
import Mathlib.Order.WellFoundedSet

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

private theorem vasR1_trace_reachable {x y : NVec d} {ms : List (Mark d)}
    (ht : Trace A x ms y) : CanReach A x y := by
  induction ht with
  | nil => exact Relation.ReflTransGen.refl
  | cons ha he _ ih =>
    exact Relation.ReflTransGen.head (r := Step A) ⟨_, ha, he⟩ ih

/-- Leroux 2012 §4, plan §4. Words present the frozen reachability relation. -/
theorem canReach_iff_executes (x y : NVec d) :
    CanReach A x y ↔ ∃ w, Executes A x w y := by
  constructor
  · intro h
    refine Relation.ReflTransGen.head_induction_on (r := Step A) (b := y)
      (motive := fun s _ => ∃ w, Executes A s w y) h ?_ ?_
    · exact ⟨[], [], rfl, Trace.nil y⟩
    · intro s u hsu _ ih
      obtain ⟨a, ha, he⟩ := hsu
      obtain ⟨w, ms, hm, ht⟩ := ih
      exact ⟨a :: w, (a, u) :: ms, congrArg (List.cons a) hm,
        Trace.cons ha he ht⟩
  · rintro ⟨w, ms, hm, ht⟩
    exact vasR1_trace_reachable ht

private theorem vasR1_empty_ends {x y : NVec d}
    (h : Executes A x [] y) : x = y := by
  obtain ⟨ms, hm, ht⟩ := h
  cases ht with
  | nil => rfl
  | cons => cases hm

private theorem vasR1_exec_cons {x y : NVec d} {a : ZVec d} {w : Word d} :
    Executes A x (a :: w) y ↔
      ∃ z : NVec d, a ∈ A ∧ natToInt z = natToInt x + a ∧
        Executes A z w y := by
  constructor
  · rintro ⟨ms, hm, ht⟩
    cases ht with
    | nil => cases hm
    | cons ha he ht' =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hm
      exact ⟨_, ha, he, _, rfl, ht'⟩
  · rintro ⟨z, ha, he, ms, hm, ht⟩
    exact ⟨(a, z) :: ms, congrArg (List.cons a) hm, Trace.cons ha he ht⟩

/-- Leroux 2012 §§4–5, plan §4. At a specified endpoint the displacement
equation and nonnegativity of every prefix characterize executability. -/
theorem executes_iff_prefixes (x y : NVec d) (w : Word d) :
    Executes A x w y ↔
      (∀ a ∈ w, a ∈ A) ∧ natToInt y = natToInt x + w.sum ∧
      ∀ j ≤ w.length, ∀ i : Fin d, 0 ≤ natToInt x i + (w.take j).sum i := by
  induction w generalizing x with
  | nil =>
    constructor
    · intro h
      have hxy := vasR1_empty_ends h
      subst y
      refine ⟨by simp, by simp, ?_⟩
      intro j hj i
      simp [natToInt_apply]
    · rintro ⟨_, he, _⟩
      have hy : y = x := natToInt_injective (by simpa using he)
      subst y
      exact ⟨[], rfl, Trace.nil x⟩
  | cons a w ih =>
    constructor
    · intro h
      obtain ⟨z, ha, hz, hw⟩ := vasR1_exec_cons.mp h
      obtain ⟨hA, he, hp⟩ := (ih z).mp hw
      refine ⟨?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ha
        · exact hA b hb'
      · simpa only [List.sum_cons, hz, add_assoc] using he
      · intro j hj i
        cases j with
        | zero => simp [natToInt_apply]
        | succ k =>
          have hk := hp k (Nat.le_of_succ_le_succ hj) i
          have hzi : natToInt z i = natToInt x i + a i := congrFun hz i
          simpa only [List.take_succ_cons, List.sum_cons, Pi.add_apply, hzi,
            add_assoc] using hk
    · rintro ⟨hA, he, hp⟩
      have hn (i : Fin d) : 0 ≤ natToInt x i + a i := by
        have h1 := hp 1 (Nat.succ_le_succ (Nat.zero_le w.length)) i
        change 0 ≤ natToInt x i + ([a] : Word d).sum i at h1
        simpa only [List.sum_cons, List.sum_nil, add_zero] using h1
      let z : NVec d := fun i => (natToInt x i + a i).toNat
      have hz : natToInt z = natToInt x + a := by
        funext i
        change ((natToInt x i + a i).toNat : ℤ) = natToInt x i + a i
        exact Int.toNat_of_nonneg (hn i)
      apply vasR1_exec_cons.mpr
      refine ⟨z, hA a (by simp), hz, (ih z).mpr ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · intro b hb
        exact hA b (List.mem_cons_of_mem a hb)
      · simpa only [List.sum_cons, hz, add_assoc] using he
      · intro j hj i
        have hk := hp (j + 1) (Nat.succ_le_succ hj) i
        have hzi : natToInt z i = natToInt x i + a i := congrFun hz i
        simpa only [List.take_succ_cons, List.sum_cons, Pi.add_apply, hzi,
          add_assoc] using hk

/-- Leroux 2012 Lemma 5.2, plan §4. Execution is monotone under translation. -/
theorem executes_translate {x y : NVec d} {w : Word d}
    (hw : Executes A x w y) (t : NVec d) :
    Executes A (x + t) w (y + t) := by
  obtain ⟨hA, he, hp⟩ := (executes_iff_prefixes x y w).mp hw
  apply (executes_iff_prefixes (x + t) (y + t) w).mpr
  refine ⟨hA, ?_, ?_⟩
  · simp only [natToInt_add, he, add_assoc, add_comm, add_left_comm]
  · intro j hj i
    have hk := hp j hj i
    have ht : 0 ≤ natToInt t i := by simp [natToInt_apply]
    simp only [natToInt_add, Pi.add_apply]
    omega

private theorem vasR1_trace_append {s t u : NVec d} {ms ns : List (Mark d)}
    (h : Trace A s ms t) :
    Trace A t ns u → Trace A s (ms ++ ns) u := by
  induction h with
  | nil => intro k; exact k
  | cons ha he _ ih =>
    intro k
    exact Trace.cons ha he (ih k)

private theorem vasR1_exec_append {s t u : NVec d} {v w : Word d} :
    Executes A s v t → Executes A t w u → Executes A s (v ++ w) u := by
  rintro ⟨ms, hm, h⟩ ⟨ns, hn, k⟩
  exact ⟨ms ++ ns, by simp only [List.map_append, hm, hn],
    vasR1_trace_append h k⟩

/-- Leroux 2012 Lemmas 5.2 and 5.15, plan §4. Repeat at fixed capacity,
keeping the unused inputs and accumulated outputs as offsets. -/
theorem executes_repeat {c x y : NVec d} {w : Word d}
    (hw : Executes A (c + x) w (c + y)) (n : ℕ) :
    Executes A (c + n • x) (List.replicate n w).flatten (c + n • y) := by
  induction n with
  | zero =>
    simpa using (show Executes A c [] c from ⟨[], rfl, Trace.nil c⟩)
  | succ n ih =>
    have hfirst := executes_translate hw (n • x)
    have hrest := executes_translate ih y
    have hmid : c + y + n • x = c + n • x + y := by ac_rfl
    rw [hmid] at hfirst
    have h := vasR1_exec_append hfirst hrest
    simp only [List.replicate_succ, List.flatten_cons, succ_nsmul]
    simpa only [add_assoc, add_comm, add_left_comm] using h

def MarkLE (p q : Mark d) : Prop := p.1 = q.1 ∧ p.2 ≤ q.2

def RunLE (r s : Run A) : Prop :=
  r.src ≤ s.src ∧ r.dst ≤ s.dst ∧ List.SublistForall₂ MarkLE r.marks s.marks

private theorem runsWqo_markPreorder (d : ℕ) : IsPreorder (Mark d) MarkLE :=
  { refl := fun p => ⟨rfl, le_refl p.2⟩
    trans := fun _ _ _ hpq hqr =>
      ⟨Eq.trans hpq.1 hqr.1, le_trans hpq.2 hqr.2⟩ }

/-- Leroux 2012 Lemma 4.1, plan §4. Higman's alphabet is restricted to the
finite action list. The counter component uses Dickson's order. -/
theorem markedWords_wqo (A : List (ZVec d)) :
    WQOOn {l : List (Mark d) | ∀ p ∈ l, p.1 ∈ A}
      (List.SublistForall₂ MarkLE) := by
  letI : IsPreorder (Mark d) MarkLE := runsWqo_markPreorder d
  have hletters : Set.PartiallyWellOrderedOn {p : Mark d | p.1 ∈ A} MarkLE := by
    intro f
    obtain ⟨g, hg⟩ :=
      (nvec_wqo d).exists_monotone_subseq (fun n => (f n).1.2)
    -- CHECK: Set.Finite.exists_lt_map_eq_of_forall_mem
    obtain ⟨i, j, hij, heq⟩ :=
      A.finite_toSet.exists_lt_map_eq_of_forall_mem
        (f := fun n : ℕ => (f (g n)).1.1) (fun n => (f (g n)).2)
    exact ⟨g i, g j, g.strictMono hij, heq, hg i j hij.le⟩
  exact Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ MarkLE hletters

/-- Leroux 2012 Lemma 4.1, plan §4. Run comparison is transitive. -/
theorem runLE_trans {r s t : Run A} :
    RunLE r s → RunLE s t → RunLE r t := by
  letI : IsPreorder (Mark d) MarkLE := runsWqo_markPreorder d
  intro hrs hst
  exact ⟨le_trans hrs.1 hst.1, le_trans hrs.2.1 hst.2.1,
    trans_of (List.SublistForall₂ (MarkLE (d := d))) hrs.2.2 hst.2.2⟩

private theorem runsWqo_traceAlphabet {x z : NVec d} {l : List (Mark d)}
    (h : Trace A x l z) : ∀ p ∈ l, p.1 ∈ A := by
  induction h with
  | nil _ => simp
  | cons ha _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with heq | htail
    · subst p
      exact ha
    · exact ih p htail

/-- Leroux 2012 Lemma 4.1, plan §4. The two endpoints and the marked word
give a product WQO, including on runs of length zero. -/
theorem runLE_wqo (A : List (ZVec d)) :
    WellQuasiOrdered (RunLE (A := A)) := by
  let W := {l : List (Mark d) // ∀ p ∈ l, p.1 ∈ A}
  have hw : WellQuasiOrdered (fun x y : W => List.SublistForall₂ MarkLE x.1 y.1) :=
    markedWords_wqo A
  have hp := (nvec_wqo d).prod ((nvec_wqo d).prod hw)
  let encode (r : Run A) : NVec d × NVec d × W :=
    (r.src, r.dst, ⟨r.marks, runsWqo_traceAlphabet r.valid⟩)
  intro f
  obtain ⟨i, j, hij, h⟩ := hp (fun n => encode (f n))
  exact ⟨i, j, hij, h⟩

/-- The gaps execute at consecutive capacities. A retained action crosses a
gap boundary with the same offset on either side. -/
def Weaves (A : List (ZVec d)) :
    NVec d → List (Mark d) → NVec d → NVec d → Word d → Prop
  | c, [], u, v, w => Executes A (c + u) w (c + v)
  | c, (a, b) :: rest, u, v, w =>
      ∃ (t : NVec d) (p q : Word d),
        w = p ++ (a :: q) ∧ Executes A (c + u) p (c + t) ∧
        Weaves A b rest t v q

private theorem rwWeaveOffset {x y : NVec d} (h : x ≤ y) :
    ∃ t : NVec d, y = x + t := by
  refine ⟨fun i => y i - x i, ?_⟩
  funext i
  have hi : x i ≤ y i := h i
  change y i = x i + (y i - x i)
  omega

private theorem rwWeaveLeAdd (x t : NVec d) : x ≤ x + t := by
  intro i
  change x i ≤ x i + t i
  omega

-- When both steps have action a, their offset is the same at either end.
private theorem rwWeaveCross {c b C B t : NVec d} {a : ZVec d}
    (h : natToInt b = natToInt c + a)
    (H : natToInt B = natToInt C + a) :
    C = c + t ↔ B = b + t := by
  constructor
  · intro hc
    funext i
    have h₁ : (b i : ℤ) = (c i : ℤ) + a i := congrFun h i
    have h₂ : (B i : ℤ) = (C i : ℤ) + a i := congrFun H i
    have h₃ : C i = c i + t i := congrFun hc i
    change B i = b i + t i
    omega
  · intro hb
    funext i
    have h₁ : (b i : ℤ) = (c i : ℤ) + a i := congrFun h i
    have h₂ : (B i : ℤ) = (C i : ℤ) + a i := congrFun H i
    have h₃ : B i = b i + t i := congrFun hb i
    change C i = c i + t i
    omega

private theorem rwWeaveHead {x b z : NVec d} {a : ZVec d}
    {k : List (Mark d)} (h : Trace A x ((a, b) :: k) z) :
    a ∈ A ∧ natToInt b = natToInt x + a ∧ Trace A b k z := by
  cases h with
  | cons ha hb ht => exact ⟨ha, hb, ht⟩

private theorem rwWeaveCut (g : List (Mark d)) :
    ∀ {k : List (Mark d)} {x z : NVec d}, Trace A x (g ++ k) z →
      ∃ y, Trace A x g y ∧ Trace A y k z := by
  induction g with
  | nil =>
    intro k x z h
    exact ⟨x, .nil x, h⟩
  | cons m g ih =>
    intro k x z h
    rcases m with ⟨a, b⟩
    obtain ⟨ha, hb, ht⟩ := rwWeaveHead (a := a) (b := b) (k := g ++ k) h
    obtain ⟨y, hg, hk⟩ := ih ht
    exact ⟨y, .cons ha hb hg, hk⟩

-- An executable word prefix starting at the actual source specifies not
-- only the actions but also all the marks of that prefix.
private theorem rwWeaveStrip {x y : NVec d} {g : List (Mark d)}
    (hg : Trace A x g y) :
    ∀ {z : NVec d} {l : List (Mark d)} {w : Word d}, Trace A x l z →
      l.map Prod.fst = g.map Prod.fst ++ w →
      ∃ k : List (Mark d), l = g ++ k ∧ k.map Prod.fst = w ∧ Trace A y k z := by
  induction hg with
  | nil x =>
    intro z l w hl he
    exact ⟨l, rfl, he, hl⟩
  | @cons x b y a g ha hb hg ih =>
    intro z l w hl he
    cases l with
    | nil => cases he
    | cons m l =>
      rcases m with ⟨a', b'⟩
      change a' :: l.map Prod.fst = a :: (g.map Prod.fst ++ w) at he
      obtain ⟨haa, he'⟩ := List.cons.inj he
      subst a'
      obtain ⟨_, hb', ht⟩ := rwWeaveHead hl
      have hbb : b' = b := natToInt_injective (hb'.trans hb.symm)
      subst b'
      obtain ⟨k, hk, hkw, hkt⟩ := ih ht he'
      exact ⟨k, congrArg (List.cons (a, b)) hk, hkw, hkt⟩

private theorem rwWeaveFirst {m : Mark d} {l k : List (Mark d)} :
    List.SublistForall₂ MarkLE (m :: l) k →
      ∃ (g : List (Mark d)) (n : Mark d) (j : List (Mark d)),
        k = g ++ (n :: j) ∧ MarkLE m n ∧ List.SublistForall₂ MarkLE l j := by
  induction k with
  | nil =>
    intro h
    cases h
  | cons b k ih =>
    intro h
    cases h with
    | cons hm ht => exact ⟨[], b, k, rfl, hm, ht⟩
    | cons_right ht =>
      obtain ⟨g, n, j, he, hm, hj⟩ := ih ht
      exact ⟨b :: g, n, j, congrArg (List.cons b) he, hm, hj⟩

private theorem rwWeaveSkip (g : List (Mark d)) {l k : List (Mark d)}
    (h : List.SublistForall₂ MarkLE l k) :
    List.SublistForall₂ MarkLE l (g ++ k) := by
  induction g with
  | nil => exact h
  | cons m g ih => exact .cons_right ih

private theorem rwWeaveOfEmbedding {c f : NVec d} {l : List (Mark d)}
    (hr : Trace A c l f) :
    ∀ {u v : NVec d} {k : List (Mark d)}, Trace A (c + u) k (f + v) →
      List.SublistForall₂ MarkLE l k → Weaves A c l u v (k.map Prod.fst) := by
  induction hr with
  | nil c =>
    intro u v k hs _
    simp only [Weaves]
    exact ⟨k, rfl, hs⟩
  | @cons c b f a rest ha hb hr ih =>
    intro u v k hs he
    obtain ⟨g, m, ks, hk, hm, htail⟩ := rwWeaveFirst he
    rcases m with ⟨a', b'⟩
    change a = a' ∧ b ≤ b' at hm
    obtain ⟨haa, hle⟩ := hm
    subst a'
    subst k
    obtain ⟨C, hg, hj⟩ := rwWeaveCut g hs
    obtain ⟨_, hb', hks⟩ := rwWeaveHead hj
    obtain ⟨t, hbt⟩ := rwWeaveOffset hle
    have hct : C = c + t := (rwWeaveCross hb hb').mpr hbt
    rw [hct] at hg
    rw [hbt] at hks
    simp only [Weaves]
    refine ⟨t, g.map Prod.fst, ks.map Prod.fst, ?_, ⟨g, rfl, hg⟩, ?_⟩
    · simp only [List.map_append, List.map_cons]
    · exact ih (u := t) (v := v) hks htail

private theorem rwEmbeddingOfWeave {c f : NVec d} {l : List (Mark d)}
    (hr : Trace A c l f) :
    ∀ {u v : NVec d} {k : List (Mark d)}, Trace A (c + u) k (f + v) →
      Weaves A c l u v (k.map Prod.fst) → List.SublistForall₂ MarkLE l k := by
  induction hr with
  | nil c =>
    intro u v k hs hw
    exact .nil
  | @cons c b f a rest ha hb hr ih =>
    intro u v k hs hw
    simp only [Weaves] at hw
    obtain ⟨t, p, q, hword, hp, hwq⟩ := hw
    obtain ⟨g, hg, htr⟩ := hp
    rw [← hg] at hword
    obtain ⟨j, hj, hjw, hjt⟩ := rwWeaveStrip htr hs hword
    cases j with
    | nil => cases hjw
    | cons m j =>
      rcases m with ⟨a', b'⟩
      change a' :: j.map Prod.fst = a :: q at hjw
      obtain ⟨haa, heq⟩ := List.cons.inj hjw
      subst a'
      obtain ⟨_, hb', ht⟩ := rwWeaveHead hjt
      have hbt : b' = b + t := (rwWeaveCross (t := t) hb hb').mp rfl
      rw [hbt] at ht
      rw [← heq] at hwq
      have htail := ih (u := t) (v := v) ht hwq
      have hm : MarkLE (a, b) (a, b') := by
        refine ⟨rfl, ?_⟩
        change b ≤ b'
        rw [hbt]
        exact rwWeaveLeAdd b t
      rw [hj]
      exact rwWeaveSkip g (.cons hm htail)

/-- Leroux 2012 Lemma 4.1, plan §4. The embedding describes gaps in the
particular larger run, including the initial and terminal gaps. -/
theorem runLE_iff_weaves (r s : Run A) :
    RunLE r s ↔ ∃ u v, s.src = r.src + u ∧ s.dst = r.dst + v ∧
      Weaves A r.src r.marks u v s.word := by
  constructor
  · rintro ⟨hsrc, hdst, he⟩
    obtain ⟨u, hu⟩ := rwWeaveOffset hsrc
    obtain ⟨v, hv⟩ := rwWeaveOffset hdst
    have hs := s.valid
    rw [hu, hv] at hs
    exact ⟨u, v, hu, hv, rwWeaveOfEmbedding r.valid hs he⟩
  · rintro ⟨u, v, hu, hv, hw⟩
    have hs := s.valid
    rw [hu, hv] at hs
    refine ⟨?_, ?_, rwEmbeddingOfWeave r.valid hs hw⟩
    · rw [hu]
      exact rwWeaveLeAdd r.src u
    · rw [hv]
      exact rwWeaveLeAdd r.dst v

def offsetPairs (A : List (ZVec d)) (c : NVec d) : Set (ZVec (d + d)) :=
  {z | ∃ u v : NVec d, z = natToInt (Fin.append u v) ∧
    CanReach A (c + u) (c + v)}

private theorem vasR1_append_zero {M : Type*} [Zero M] :
    Fin.append (0 : Fin d → M) (0 : Fin d → M) = 0 := by
  refine funext (Fin.addCases (m := d) (n := d) (fun i => ?_) (fun i => ?_))
  · simp only [Fin.append_left, Pi.zero_apply]
  · simp only [Fin.append_right, Pi.zero_apply]

private theorem vasR1_append_add {M : Type*} [Add M]
    (x y x' y' : Fin d → M) :
    Fin.append (x + x') (y + y') = Fin.append x y + Fin.append x' y' := by
  refine funext (Fin.addCases (m := d) (n := d) (fun i => ?_) (fun i => ?_))
  · simp only [Pi.add_apply, Fin.append_left]
  · simp only [Pi.add_apply, Fin.append_right]

private theorem vasR1_reach_shift {x y : NVec d}
    (h : CanReach A x y) (t : NVec d) : CanReach A (x + t) (y + t) := by
  obtain ⟨w, hw⟩ := (canReach_iff_executes x y).mp h
  exact (canReach_iff_executes _ _).mpr ⟨w, executes_translate hw t⟩

/-- Leroux 2012 Lemma 5.2, plan §4. The empty run and translated
concatenation give the two submonoid laws. -/
theorem offsetPairs_closed (A : List (ZVec d)) (c : NVec d) :
    0 ∈ offsetPairs A c ∧
    ∀ ⦃p q⦄, p ∈ offsetPairs A c → q ∈ offsetPairs A c →
      p + q ∈ offsetPairs A c := by
  constructor
  · refine ⟨0, 0, ?_, Relation.ReflTransGen.refl⟩
    rw [vasR1_append_zero, natToInt_zero]
  · rintro p q ⟨u, v, rfl, h⟩ ⟨s, t, rfl, k⟩
    refine ⟨u + s, v + t, ?_, ?_⟩
    · rw [vasR1_append_add, natToInt_add]
    · refine canReach_trans (y := c + (v + s)) ?_ ?_
      · simpa only [add_assoc] using (vasR1_reach_shift h s)
      · simpa only [add_assoc, add_comm, add_left_comm] using
          (vasR1_reach_shift k v)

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
  constructor
  · refine ⟨0, 0, 0, (vasR1_append_zero (M := ℤ) (d := d)).symm, ?_, ?_⟩
    · simpa only [vasR1_append_zero] using R.zero_mem
    · simpa only [vasR1_append_zero] using S.zero_mem
  · rintro p q ⟨x, y, t, rfl, hR, hS⟩ ⟨x', y', t', rfl, kR, kS⟩
    refine ⟨x + x', y + y', t + t', (vasR1_append_add x t x' t').symm, ?_, ?_⟩
    · simpa only [vasR1_append_add] using R.add_mem hR kR
    · simpa only [vasR1_append_add] using S.add_mem hS kS

def relComp (R S : AddSubmonoid (ZVec (d + d))) :
    AddSubmonoid (ZVec (d + d)) where
  carrier := composedPairs R S
  zero_mem' := (composedPairs_closed R S).1
  add_mem' := fun ha hb => (composedPairs_closed R S).2 ha hb

/-- There is one transformer per configuration, even on a zero-step run. -/
def Run.period (r : Run A) : AddSubmonoid (ZVec (d + d)) :=
  r.marks.foldl (fun R p => relComp R (Transformer A p.2))
    (Transformer A r.src)

private theorem r4_append_parts {x y x' y' : ZVec d}
    (h : Fin.append x y = Fin.append x' y') : x = x' ∧ y = y' := by
  constructor
  · funext i
    simpa only [Fin.append_left] using congrFun h (Fin.castAdd d i)
  · funext i
    simpa only [Fin.append_right] using congrFun h (Fin.natAdd d i)

private theorem r4_cast_append (u v : NVec d) :
    natToInt (Fin.append u v) = Fin.append (natToInt u) (natToInt v) := by
  funext i
  refine Fin.addCases (m := d) (n := d) (motive := fun j =>
    natToInt (Fin.append u v) j = Fin.append (natToInt u) (natToInt v) j) ?_ ?_ i
  · intro j
    simp only [natToInt_apply, Fin.append_left]
  · intro j
    simp only [natToInt_apply, Fin.append_right]

private theorem r4_relComp_assoc (R S T : AddSubmonoid (ZVec (d + d))) :
    relComp (relComp R S) T = relComp R (relComp S T) := by
  apply SetLike.ext
  intro z
  constructor
  · rintro ⟨x, m, t, hz, hxm, hmt⟩
    obtain ⟨x', y, m', h, hxy, hym⟩ := hxm
    obtain ⟨hx, hm⟩ := r4_append_parts h
    subst x'
    subst m'
    exact ⟨x, y, t, hz, hxy, ⟨y, m, t, rfl, hym, hmt⟩⟩
  · rintro ⟨x, y, t, hz, hxy, hyt⟩
    obtain ⟨y', m, t', h, hym, hmt⟩ := hyt
    obtain ⟨hy, ht⟩ := r4_append_parts h
    subst y'
    subst t'
    exact ⟨x, m, t, hz, ⟨x, y, m, rfl, hxy, hym⟩, hmt⟩

private theorem r4_fold_push (ms : List (Mark d))
    (R S : AddSubmonoid (ZVec (d + d))) :
    ms.foldl (fun Q p => relComp Q (Transformer A p.2)) (relComp R S) =
      relComp R (ms.foldl (fun Q p => relComp Q (Transformer A p.2)) S) := by
  induction ms generalizing S with
  | nil => rfl
  | cons p ms ih =>
      simp only [List.foldl_cons]
      rw [r4_relComp_assoc]
      exact ih (relComp S (Transformer A p.2))

private theorem r4_fold_mem (ms : List (Mark d)) (c : NVec d) (z : ZVec (d + d)) :
    z ∈ ms.foldl (fun R p => relComp R (Transformer A p.2)) (Transformer A c) ↔
      ∃ (u v : NVec d) (w : Word d),
        z = natToInt (Fin.append u v) ∧ Weaves A c ms u v w := by
  induction ms generalizing c z with
  | nil =>
      constructor
      · rintro ⟨u, v, hz, hr⟩
        obtain ⟨w, hw⟩ := (canReach_iff_executes (A := A) (c + u) (c + v)).1 hr
        exact ⟨u, v, w, hz, hw⟩
      · rintro ⟨u, v, w, hz, hw⟩
        exact ⟨u, v, hz, (canReach_iff_executes (A := A) (c + u) (c + v)).2 ⟨w, hw⟩⟩
  | cons m ms ih =>
      rcases m with ⟨a, b⟩
      simp only [List.foldl_cons]
      rw [r4_fold_push (A := A) ms (Transformer A c) (Transformer A b)]
      constructor
      · rintro ⟨x, y, s, hz, hxy, hys⟩
        obtain ⟨u, k, huk, hr⟩ := hxy
        obtain ⟨k', v, q, hkv, hq⟩ := (ih b (Fin.append y s)).1 hys
        obtain ⟨hx, hy⟩ := r4_append_parts (huk.trans (r4_cast_append u k))
        obtain ⟨hy', hs⟩ := r4_append_parts (hkv.trans (r4_cast_append k' v))
        have hkk : k = k' := natToInt_injective (hy.symm.trans hy')
        subst k'
        obtain ⟨p, hp⟩ := (canReach_iff_executes (A := A) (c + u) (c + k)).1 hr
        refine ⟨u, v, p ++ (a :: q), ?_, ⟨k, p, q, rfl, hp, hq⟩⟩
        rw [hz, hx, hs, r4_cast_append]
      · rintro ⟨u, v, w, hz, hw⟩
        obtain ⟨k, p, q, _, hp, hq⟩ := hw
        refine ⟨natToInt u, natToInt k, natToInt v, hz.trans (r4_cast_append u v), ?_, ?_⟩
        · exact ⟨u, k, (r4_cast_append u k).symm,
            (canReach_iff_executes (A := A) (c + u) (c + k)).2 ⟨p, hp⟩⟩
        · exact (ih b _).2 ⟨k, v, q, (r4_cast_append k v).symm, hq⟩

/-- Leroux 2012 §5 and Lemma 6.1, plan §4. Eliminating the intermediate
offsets from a weave gives exactly the composed transformer. -/
theorem mem_runPeriod_iff_weaves (r : Run A) (z : ZVec (d + d)) :
    z ∈ r.period ↔ ∃ (u v : NVec d) (w : Word d),
      z = natToInt (Fin.append u v) ∧ Weaves A r.src r.marks u v w := by
  exact r4_fold_mem (A := A) r.marks r.src z

private theorem r4_trace_append {x y : NVec d} {m : List (Mark d)}
    (hm : Trace A x m y) :
    ∀ {z : NVec d} {n : List (Mark d)}, Trace A y n z → Trace A x (m ++ n) z := by
  induction hm with
  | nil =>
      intro z n hn
      exact hn
  | cons ha he hrest ih =>
      intro z n hn
      exact Trace.cons ha he (ih hn)

private theorem r4_weave_exec {x z : NVec d} {ms : List (Mark d)}
    (h : Trace A x ms z) :
    ∀ (u v : NVec d) (w : Word d), Weaves A x ms u v w →
      Executes A (x + u) w (z + v) := by
  induction h with
  | nil =>
      intro u v w hw
      exact hw
  | @cons x y z a rest ha he hrest ih =>
      intro u v w hw
      obtain ⟨t, p, q, hword, hp, hq⟩ := hw
      obtain ⟨m, hm, htr⟩ := hp
      obtain ⟨n, hn, htr'⟩ := ih t v q hq
      have hs : natToInt (y + t) = natToInt (x + t) + a := by
        simp only [natToInt_add, he]
        exact add_right_comm _ _ _
      refine ⟨m ++ ((a, y + t) :: n), ?_, r4_trace_append htr (Trace.cons ha hs htr')⟩
      simpa only [List.map_append, List.map_cons, hm, hn] using hword.symm

private theorem r4_ends_shift (r s : Run A) (u v : NVec d)
    (hu : s.src = r.src + u) (hv : s.dst = r.dst + v) :
    natToInt s.ends = natToInt r.ends + natToInt (Fin.append u v) := by
  have hp : s.ends = r.ends + Fin.append u v := by
    change Fin.append s.src s.dst = Fin.append r.src r.dst + Fin.append u v
    rw [hu, hv]
    funext i
    refine Fin.addCases (m := d) (n := d) (motive := fun j =>
      Fin.append (r.src + u) (r.dst + v) j =
        (Fin.append r.src r.dst + Fin.append u v) j) ?_ ?_ i
    · intro j
      simp only [Pi.add_apply, Fin.append_left]
    · intro j
      simp only [Pi.add_apply, Fin.append_right]
  rw [hp, natToInt_add]

/-- Leroux 2012 Lemma 6.1, plan §4. Periods are exactly the endpoint
increments realized by extensions of this run. -/
theorem mem_runPeriod_iff_extension (r : Run A) (z : ZVec (d + d)) :
    z ∈ r.period ↔ ∃ s : Run A, RunLE r s ∧
      natToInt s.ends = natToInt r.ends + z := by
  rw [mem_runPeriod_iff_weaves]
  constructor
  · rintro ⟨u, v, w, hz, hw⟩
    obtain ⟨marks, hword, htrace⟩ := r4_weave_exec r.valid u v w hw
    let s : Run A := ⟨r.src + u, r.dst + v, marks, htrace⟩
    refine ⟨s, (runLE_iff_weaves r s).2 ?_, ?_⟩
    · refine ⟨u, v, rfl, rfl, ?_⟩
      have hs : s.word = w := hword
      rw [hs]
      exact hw
    · rw [hz]
      exact r4_ends_shift r s u v rfl rfl
  · rintro ⟨s, hrs, he⟩
    obtain ⟨u, v, hu, hv, hw⟩ := (runLE_iff_weaves r s).1 hrs
    refine ⟨u, v, s.word, ?_, hw⟩
    exact add_left_cancel (he.symm.trans (r4_ends_shift r s u v hu hv))

end BvasReach.M4.VAS
