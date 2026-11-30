import BvasReach.M4.Geometry.VAS.Production
import Mathlib.Algebra.Order.Field.Rat

/-! # Positive circulations and their realization by executable words -/

noncomputable section

namespace BvasReach.M4.VAS

open scoped BigOperators

variable {d : ℕ} {A : List (ZVec d)}

abbrev EdgeIndex (G : ProductionGraph d) := ↥G.edges

def Balanced {K : Type*} [AddCommMonoid K] (G : ProductionGraph d)
    (f : EdgeIndex G → K) : Prop := by
  classical
  exact ∀ s ∈ G.vertices,
    (∑ e : EdgeIndex G, if e.val.src = s then f e else 0) =
    (∑ e : EdgeIndex G, if e.val.dst = s then f e else 0)

noncomputable def edgeCount (G : ProductionGraph d) (p : List (Arc d))
    (e : EdgeIndex G) : ℕ := by
  classical
  exact p.count e.val

def flowEffect (G : ProductionGraph d) (f : EdgeIndex G → ℚ) :
    Fin d → ℚ :=
  fun i => ∑ e : EdgeIndex G, f e * (e.val.act i : ℚ)

def HasSupport (I : Finset (Fin d)) (x : Fin d → ℚ) : Prop :=
  ∀ i, 0 ≤ x i ∧ (0 < x i ↔ i ∈ I)

def FlowWitness (D : ProductionDescription d) (u v : Fin d → ℚ)
    (f : EdgeIndex D.graph → ℚ) : Prop :=
  HasSupport D.inputSupport u ∧ HasSupport D.outputSupport v ∧
  (∀ e, 0 < f e) ∧ Balanced D.graph f ∧
  ∀ i, v i - u i = flowEffect D.graph f i

def region (D : ProductionDescription d) : Set (Fin (d + d) → ℚ) :=
  {z | ∃ (u v : Fin d → ℚ) (f : EdgeIndex D.graph → ℚ),
    z = Fin.append u v ∧ FlowWitness D u v f}

private theorem circCounts_weighted {M : Type*} [AddCommMonoid M]
    {G : ProductionGraph d} {s t : Vertex d} {p : List (Arc d)}
    (hp : Walk G s p t) (w : Arc d → M) :
    (∑ e : EdgeIndex G, edgeCount G p e • w e.val) = (p.map w).sum := by
  classical
  induction hp with
  | nil => simp [edgeCount]
  | @cons a p t ha _ ih =>
    let j : EdgeIndex G := ⟨a, ha⟩
    have step (e : EdgeIndex G) :
        edgeCount G (a :: p) e • w e.val =
          (if e = j then w a else 0) + edgeCount G p e • w e.val := by
      by_cases h : e = j
      · subst e
        simp [j, edgeCount, add_nsmul, add_comm]
      · have hval : a ≠ e.val := by
          intro heq
          exact h (Subtype.ext heq.symm)
        simp only [edgeCount, List.count_cons_of_ne hval, if_neg h, zero_add]
    simp_rw [step]
    rw [Finset.sum_add_distrib, ih]
    simp

private theorem circCounts_boundary {G : ProductionGraph d}
    {s t : Vertex d} {p : List (Arc d)} (hp : Walk G s p t)
    (mark : Vertex d → ℕ) :
    (p.map (fun a => mark a.src)).sum + mark t =
      (p.map (fun a => mark a.dst)).sum + mark s := by
  induction hp with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem circCounts_coord (p : List (Arc d)) (i : Fin d) :
    (p.map (fun a => (a.act i : ℚ))).sum =
      (((p.map Arc.act).sum i : ℤ) : ℚ) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, Int.cast_add, ih]

/-- Leroux 2012 §5.3, plan §4. Counting a closed walk gives balance and
recovers the displacement of its word. -/
theorem cycle_counts (G : ProductionGraph d) {s : Vertex d}
    {p : List (Arc d)} (hp : Walk G s p s) :
    Balanced G (edgeCount G p) ∧
    ∀ i : Fin d, flowEffect G (fun e => (edgeCount G p e : ℚ)) i =
      (((p.map Arc.act).sum i : ℤ) : ℚ) := by
  classical
  constructor
  · intro u _
    let mark : Vertex d → ℕ := fun x => if x = u then 1 else 0
    have tally (v : Arc d → Vertex d) :
        (∑ e : EdgeIndex G, if v e.val = u then edgeCount G p e else 0) =
          (p.map (fun a => mark (v a))).sum := by
      rw [← circCounts_weighted hp (fun a => mark (v a))]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : v e.val = u <;> simp [mark, h, nsmul_eq_mul]
    have hclosed := Nat.add_right_cancel (circCounts_boundary hp mark)
    exact (tally Arc.src).trans (hclosed.trans (tally Arc.dst).symm)
  · intro i
    have hw := circCounts_weighted hp (fun a => (a.act i : ℚ))
    simpa only [flowEffect, nsmul_eq_mul] using
      hw.trans (circCounts_coord p i)

private theorem euler46_restore_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k l : ι → ℕ) (c : ι)
    (h : ∀ i, l i + (if i = c then 1 else 0) = k i)
    (P : ι → Prop) [DecidablePred P] :
    (∑ i, if P i then l i else 0) + (if P c then 1 else 0) =
      ∑ i, if P i then k i else 0 := by
  have hsum :
      (∑ i, if P i then l i else 0) +
        (∑ i : ι, if i = c then (if P c then 1 else 0 : ℕ) else 0) =
      ∑ i, if P i then k i else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = c
    · subst i
      by_cases hp : P c
      · simpa [hp] using h c
      · simp [hp]
    · by_cases hp : P i
      · simpa [hi, hp] using h i
      · simp [hi, hp]
  -- CHECK: Finset.sum_ite_eq'
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using hsum

private theorem euler46_walk_append {G : ProductionGraph d}
    {a b t : Vertex d} {p q : List (Arc d)} (hp : Walk G a p b) :
    Walk G b q t → Walk G a (p ++ q) t := by
  induction hp with
  | nil _ => exact fun hq => hq
  | cons he _ ih => exact fun hq => Walk.cons he (ih hq)

-- Construct an open walk whose remaining multiplicities are balanced.
-- Every vertex visited by the walk has exhausted its outgoing multiplicities.
open Classical in
private theorem euler46_exhaust (G : ProductionGraph d)
    (hends : ∀ e ∈ G.edges, e.src ∈ G.vertices ∧ e.dst ∈ G.vertices)
    (n : ℕ) :
    ∀ (k : EdgeIndex G → ℕ) (a b : Vertex d),
      a ∈ G.vertices → (∑ i, k i) ≤ n →
      (∀ v ∈ G.vertices,
        (∑ i : EdgeIndex G, if i.val.src = v then k i else 0) +
            (if b = v then 1 else 0) =
          (∑ i : EdgeIndex G, if i.val.dst = v then k i else 0) +
            (if a = v then 1 else 0)) →
      ∃ (p : List (Arc d)) (r : EdgeIndex G → ℕ),
        Walk G a p b ∧
        (∀ i, edgeCount G p i + r i = k i) ∧
        Balanced G r ∧
        (∀ i : EdgeIndex G, i.val.src = a → r i = 0) ∧
        ∀ e ∈ p, ∀ i : EdgeIndex G, i.val.src = e.dst → r i = 0 := by
  classical
  induction n using Nat.strongRecOn
  rename_i n ih
  intro k a b ha hbound hdeg
  by_cases hout : ∃ c : EdgeIndex G, c.val.src = a ∧ 0 < k c
  · obtain ⟨c, hca, hc⟩ := hout
    subst a
    let l : EdgeIndex G → ℕ := fun i => if i = c then k i - 1 else k i
    have hrestore (i : EdgeIndex G) :
        l i + (if i = c then 1 else 0) = k i := by
      by_cases hi : i = c
      · subst i
        simp [l] <;> omega
      · simp [l, hi]
    have hmass : (∑ i, l i) + 1 = ∑ i, k i := by
      simpa using euler46_restore_sum k l c hrestore (fun _ => True)
    have hlt : (∑ i, l i) < n := by omega

    -- Removing c moves the required start to its destination.
    obtain ⟨p, r, hp, hpCount, hrBal, hrStart, hrVisit⟩ :=
      ih (∑ i, l i) hlt l c.val.dst b (hends c.val c.property).2
        (le_refl _) (by
          intro v hv
          have ho := euler46_restore_sum k l c hrestore
            (fun i => i.val.src = v)
          have hi := euler46_restore_sum k l c hrestore
            (fun i => i.val.dst = v)
          have h := hdeg v hv
          rw [← ho, ← hi] at h
          omega)

    -- The remaining flow may still depart from the original start.
    -- Exhaust it there with a closed walk, then take c and follow p.
    have hrBound : (∑ i, r i) ≤ ∑ i, l i := by
      apply Finset.sum_le_sum
      intro i _
      have h := hpCount i
      omega
    obtain ⟨q, u, hq, hqCount, huBal, huStart, huVisit⟩ :=
      ih (∑ i, l i) hlt r c.val.src c.val.src ha hrBound
        (by
          intro v hv
          rw [hrBal v hv])
    refine ⟨q ++ (c.val :: p), u,
      euler46_walk_append hq (Walk.cons c.property hp), ?_,
      huBal, huStart, ?_⟩
    · intro i
      have hjoin :
          edgeCount G (q ++ (c.val :: p)) i =
            edgeCount G q i +
              (edgeCount G p i + (if i = c then 1 else 0)) := by
        by_cases hi : i = c
        · subst i
          simp [edgeCount, List.count_append, List.count_cons_self]
        · have hne : c.val ≠ i.val := fun h => hi (Subtype.ext h.symm)
          -- CHECK: List.count_cons_of_ne
          simp [edgeCount, List.count_append, List.count_cons_of_ne hne, hi]
      have h₁ := hpCount i
      have h₂ := hqCount i
      have h₃ := hrestore i
      rw [hjoin]
      omega
    · intro e he i hi
      rcases List.mem_append.mp he with heq | hecp
      · exact huVisit e heq i hi
      · have hz : r i = 0 := by
          rcases List.mem_cons.mp hecp with hec | hep
          · subst e
            exact hrStart i hi
          · exact hrVisit e hep i hi
        have h := hqCount i
        omega
  · have hdry (i : EdgeIndex G) (hi : i.val.src = a) : k i = 0 := by
      by_contra hn
      exact hout ⟨i, hi, by omega⟩
    have hzero :
        (∑ i : EdgeIndex G, if i.val.src = a then k i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i.val.src = a
      · simp [hi, hdry i hi]
      · simp [hi]
    have hba : b = a := by
      by_contra hne
      have h := hdeg a ha
      rw [hzero, if_neg hne, if_pos rfl] at h
      omega
    subst b
    refine ⟨[], k, Walk.nil ha, ?_, ?_, hdry, ?_⟩
    · intro i
      simp [edgeCount]
    · intro v hv
      exact Nat.add_right_cancel (hdeg v hv)
    · intro e he
      cases he

private theorem euler46_along_walk {G : ProductionGraph d}
    {P : Vertex d → Prop} (hstep : ∀ e ∈ G.edges, P e.src → P e.dst)
    {a b : Vertex d} {q : List (Arc d)} (hq : Walk G a q b) :
    P a → P b := by
  induction hq with
  | nil _ => exact fun h => h
  | cons he _ ih => exact fun h => ih (hstep _ he h)

/-- Leroux 2012 §5.3, plan §4. The directed Euler circuit starts at the
specified vertex and uses exactly the given multiplicity of each edge. The
edgeless case at an existing vertex admits the empty circuit. -/
theorem euler_circuit (G : ProductionGraph d) (s : Vertex d)
    (hs : s ∈ G.vertices)
    (hends : ∀ e ∈ G.edges, e.src ∈ G.vertices ∧ e.dst ∈ G.vertices)
    (hconn : StronglyConnected G) (k : EdgeIndex G → ℕ)
    (hk : ∀ e, 0 < k e) (hbal : Balanced G k) :
    ∃ p, Walk G s p s ∧ ∀ e, edgeCount G p e = k e := by
  classical
  obtain ⟨p, r, hp, hcount, _, hstart, hvisit⟩ :=
    euler46_exhaust G hends (∑ i, k i) k s s hs (le_refl _)
      (by
        intro v hv
        rw [hbal v hv])
  let exhausted (v : Vertex d) : Prop :=
    ∀ i : EdgeIndex G, i.val.src = v → r i = 0
  have hstep : ∀ e ∈ G.edges, exhausted e.src → exhausted e.dst := by
    intro e he hsrc
    let i : EdgeIndex G := ⟨e, he⟩
    have hz : r i = 0 := hsrc i rfl
    have htotal := hcount i
    have hpos := hk i
    have hused : 0 < edgeCount G p i := by omega
    -- CHECK: List.count_pos_iff
    have hmem : i.val ∈ p := List.count_pos_iff.mp (by
      simpa only [edgeCount] using hused)
    exact hvisit e hmem
  refine ⟨p, hp, ?_⟩
  intro i
  obtain ⟨q, hq⟩ := hconn s hs i.val.src (hends i.val i.property).1
  have hdry : exhausted i.val.src :=
    euler46_along_walk (P := exhausted) hstep hq hstart
  simpa only [hdry i rfl, Nat.add_zero] using hcount i

private theorem circTotal_append {G : ProductionGraph d}
    {s t u : Vertex d} {p q : List (Arc d)}
    (hp : Walk G s p t) (hq : Walk G t q u) :
    Walk G s (p ++ q) u := by
  revert hq
  induction hp with
  | nil => exact fun h => h
  | cons he _ ih => exact fun h => Walk.cons he (ih h)

private theorem circTotal_trace_effect (I : Finset (Fin d))
    {x y : NVec d} {ms : List (Mark d)} (h : Trace A x ms y) :
    natToInt y =
      natToInt x + ((projectedArcs I x ms).map Arc.act).sum := by
  induction h with
  | nil => simp [projectedArcs]
  | cons _ hstep _ ih =>
    simpa only [projectedArcs, List.map_cons, List.sum_cons, ← add_assoc,
      ← hstep] using ih

private theorem circTotal_run_effect (g : ProductionTriple A)
    (r : Run A) (n : ℕ)
    (hs : r.src = g.capacity + n • g.input)
    (ht : r.dst = g.capacity + n • g.output) :
    ((projectedArcs g.bounded r.src r.marks).map Arc.act).sum =
      n • (natToInt g.output - natToInt g.input) := by
  have hsrc : natToInt r.src =
      natToInt g.capacity + n • natToInt g.input := by
    rw [hs, natToInt_add, map_nsmul]
  have hdst : natToInt r.dst =
      natToInt g.capacity + n • natToInt g.output := by
    rw [ht, natToInt_add, map_nsmul]
  have he := circTotal_trace_effect g.bounded r.valid
  rw [hsrc, hdst, add_assoc] at he
  have hc : n • natToInt g.output = n • natToInt g.input +
      ((projectedArcs g.bounded r.src r.marks).map Arc.act).sum :=
    add_left_cancel he
  rw [smul_sub, eq_sub_iff_add_eq]
  exact (add_comm _ _).trans hc.symm

/-- Leroux 2012 Lemma 5.14, plan §4. Include the scale-one witness along
with one witness per edge, ensuring a positive divisor with an empty edge set. -/
theorem total_cycle_at_scale (g : ProductionTriple A) :
    ∃ (n : ℕ) (p : List (Arc d)), 0 < n ∧
      Walk g.graph g.special p g.special ∧
      (∀ e : EdgeIndex g.graph, 0 < edgeCount g.graph p e) ∧
      (p.map Arc.act).sum = n • (natToInt g.output - natToInt g.input) := by
  classical
  have cover (S : Finset (EdgeIndex g.graph)) :
      ∃ (n : ℕ) (p : List (Arc d)), 0 < n ∧
        Walk g.graph g.special p g.special ∧
        (∀ e ∈ S, e.val ∈ p) ∧
        (p.map Arc.act).sum = n • (natToInt g.output - natToInt g.input) := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨w, hw⟩ := (canReach_iff_executes _ _).mp g.reachable
      obtain ⟨ms, _, htrace⟩ := hw
      let r : Run A := ⟨g.capacity + g.input, g.capacity + g.output, ms, htrace⟩
      have hs : r.src = g.capacity + (1 : ℕ) • g.input := by simp [r]
      have ht : r.dst = g.capacity + (1 : ℕ) • g.output := by simp [r]
      have hr : r ∈ g.runs := ⟨1, hs, ht⟩
      exact ⟨1, projectedArcs g.bounded r.src r.marks, by decide,
        g.run_cycle hr, by simp, circTotal_run_effect g r 1 hs ht⟩
    | @insert e S _ ih =>
      obtain ⟨n, p, hn, hp, hcover, hsum⟩ := ih
      have he : e.val ∈ g.transitions :=
        (g.graph_finite.2.mem_toFinset).mp e.property
      obtain ⟨r, hr, hhit⟩ := he
      let q := projectedArcs g.bounded r.src r.marks
      have hq : Walk g.graph g.special q g.special := g.run_cycle hr
      obtain ⟨k, hs, ht⟩ := hr
      have hsumq : (q.map Arc.act).sum =
          k • (natToInt g.output - natToInt g.input) :=
        circTotal_run_effect g r k hs ht
      refine ⟨n + k, p ++ q, by omega, circTotal_append hp hq, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with hje | hj
        · subst j
          exact List.mem_append.mpr (Or.inr hhit)
        · exact List.mem_append.mpr (Or.inl (hcover j hj))
      · simp only [List.map_append, List.sum_append, hsum, hsumq, add_nsmul]
  obtain ⟨n, p, hn, hp, hcover, hsum⟩ := cover Finset.univ
  refine ⟨n, p, hn, hp, ?_, hsum⟩
  intro e
  simpa only [edgeCount, List.count_pos_iff] using hcover e (Finset.mem_univ e)

/-- Leroux 2012 Lemma 5.14, plan §4. Divide total-cycle counts by their
positive scale to certify the triple itself. -/
theorem triple_mem_region (g : ProductionTriple A) :
    Fin.append (fun i => (g.input i : ℚ)) (fun i => (g.output i : ℚ)) ∈
      region (productionDescription g) := by
  classical
  obtain ⟨n, p, hn, hp, hpos, hdisp⟩ := total_cycle_at_scale g
  obtain ⟨hbal, heffect⟩ := cycle_counts g.graph hp
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
  let f : EdgeIndex g.graph → ℚ :=
    fun e => (n : ℚ)⁻¹ * (edgeCount g.graph p e : ℚ)
  refine ⟨(fun i => (g.input i : ℚ)), (fun i => (g.output i : ℚ)),
    f, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨Nat.cast_nonneg _, by simp [productionDescription]⟩
  · intro i
    exact ⟨Nat.cast_nonneg _, by simp [productionDescription]⟩
  · intro e
    exact mul_pos (inv_pos.mpr hnq) (by exact_mod_cast hpos e)
  · intro s hs
    have factorSum (v : Arc d → Vertex d) :
        (∑ e : EdgeIndex g.graph, if v e.val = s then f e else 0) =
          (n : ℚ)⁻¹ *
            ((∑ e : EdgeIndex g.graph,
              if v e.val = s then edgeCount g.graph p e else 0 : ℕ) : ℚ) := by
      -- CHECK: Nat.cast_sum
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : v e.val = s <;> simp [h, f]
    exact (factorSum Arc.src).trans
      ((congrArg (fun k : ℕ => (n : ℚ)⁻¹ * (k : ℚ)) (hbal s hs)).trans
        (factorSum Arc.dst).symm)
  · intro i
    have hscaled : (((p.map Arc.act).sum i : ℤ) : ℚ) =
        (n : ℚ) * ((g.output i : ℚ) - (g.input i : ℚ)) := by
      rw [hdisp]
      simp only [Pi.smul_apply, Pi.sub_apply, natToInt_apply]
      simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    symm
    calc
      flowEffect g.graph f i =
          (n : ℚ)⁻¹ * flowEffect g.graph
            (fun e => (edgeCount g.graph p e : ℚ)) i := by
              simp only [flowEffect, f, Finset.mul_sum, mul_assoc]
      _ = (g.output i : ℚ) - (g.input i : ℚ) := by
        rw [heffect i, hscaled, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnq), one_mul]

/-- Both access legs are based cycles after projection and executable words
before projection. Their counts will be charged to the circulation. -/
structure Reserve (g : ProductionTriple A) where
  scale : ℕ
  stock : NVec d
  exactZeros : ∀ i, stock i = 0 ↔ i ∈ g.bounded
  entry : List (Arc d)
  exitPath : List (Arc d)
  entryWalk : Walk g.graph g.special entry g.special
  exitWalk : Walk g.graph g.special exitPath g.special
  enter : Executes A (g.capacity + scale • g.input)
    (entry.map Arc.act) (g.capacity + stock)
  leave : Executes A (g.capacity + stock)
    (exitPath.map Arc.act) (g.capacity + scale • g.output)

private theorem reserve_join_traces (I : Finset (Fin d))
    {x y z : NVec d} {l m : List (Mark d)} (hl : Trace A x l y) :
    Trace A y m z →
      Trace A x (l ++ m) z ∧
        projectedArcs I x (l ++ m) =
          projectedArcs I x l ++ projectedArcs I y m := by
  induction hl with
  | nil x =>
      intro hm
      exact ⟨hm, rfl⟩
  | cons ha hxy ht ih =>
      intro hm
      obtain ⟨htm, hsplit⟩ := ih hm
      refine ⟨Trace.cons ha hxy htm, ?_⟩
      simp only [List.cons_append, projectedArcs, hsplit]

private theorem reserve_project_leg (G : ProductionGraph d) (I : Finset (Fin d))
    {x y : NVec d} {l : List (Mark d)} (hl : Trace A x l y) :
    (∀ e ∈ projectedArcs I x l, e ∈ G.edges) →
    projectState I y ∈ G.vertices →
      Walk G (projectState I x) (projectedArcs I x l) (projectState I y) ∧
        (projectedArcs I x l).map Arc.act = l.map Prod.fst := by
  induction hl with
  | nil x =>
      intro _ hx
      exact ⟨Walk.nil hx, rfl⟩
  | @cons x y z a rest ha hxy ht ih =>
      intro he hz
      let e₀ : Arc d := ⟨projectState I x, a, projectState I y⟩
      change (∀ e ∈ e₀ :: projectedArcs I y rest, e ∈ G.edges) at he
      obtain ⟨hw, hword⟩ :=
        ih (fun e hem => he e (List.mem_cons_of_mem e₀ hem)) hz
      refine ⟨Walk.cons (e := e₀) (he e₀ List.mem_cons_self) hw, ?_⟩
      change a :: (projectedArcs I y rest).map Arc.act = a :: rest.map Prod.fst
      rw [hword]

/-- Leroux 2012 Lemma 5.15, plan §4. Split a simultaneous intraproduction
at the stock configuration and project each leg separately. -/
theorem reserve_exists (g : ProductionTriple A) : Nonempty (Reserve g) := by
  classical
  obtain ⟨h, hh, hzero⟩ := g.simultaneous_growth
  change ∃ n : ℕ,
    CanReach A (g.capacity + n • g.input) (g.capacity + h) ∧
    CanReach A (g.capacity + h) (g.capacity + n • g.output) at hh
  obtain ⟨n, hin, hout⟩ := hh
  let x := g.capacity + n • g.input
  let y := g.capacity + h
  let z := g.capacity + n • g.output
  obtain ⟨_, l, _, hl⟩ := (canReach_iff_executes (A := A) x y).mp hin
  obtain ⟨_, m, _, hm⟩ := (canReach_iff_executes (A := A) y z).mp hout
  obtain ⟨hlm, hsplit⟩ := reserve_join_traces g.bounded hl hm
  let r : Run A := ⟨x, z, l ++ m, hlm⟩
  have hr : r ∈ g.runs := ⟨n, rfl, rfl⟩
  have hx : projectState g.bounded x = g.special :=
    (g.projected_endpoints (r := r) hr).1
  have hz : projectState g.bounded z = g.special :=
    (g.projected_endpoints (r := r) hr).2
  have hy : projectState g.bounded y = g.special := by
    funext i
    by_cases hi : i ∈ g.bounded
    · simp only [y, ProductionTriple.special, projectState, if_pos hi,
        Pi.add_apply, (hzero i).2 hi, add_zero]
    · simp only [ProductionTriple.special, projectState, if_neg hi]
  let p := projectedArcs g.bounded x l
  let s := projectedArcs g.bounded y m
  have hedges (e : Arc d) (he : e ∈ p ++ s) : e ∈ g.graph.edges := by
    change e ∈ g.graph_finite.2.toFinset
    apply (Set.Finite.mem_toFinset g.graph_finite.2).2
    refine ⟨r, hr, ?_⟩
    change e ∈ projectedArcs g.bounded x (l ++ m)
    rw [hsplit]
    exact he
  obtain ⟨hp, hpword⟩ := reserve_project_leg g.graph g.bounded hl
    (fun e he => hedges e (List.mem_append.mpr (Or.inl he)))
    (by rw [hy]; exact g.graph_incidence.1)
  obtain ⟨hs, hsword⟩ := reserve_project_leg g.graph g.bounded hm
    (fun e he => hedges e (List.mem_append.mpr (Or.inr he)))
    (by rw [hz]; exact g.graph_incidence.1)
  exact ⟨{
    scale := n
    stock := h
    exactZeros := hzero
    entry := p
    exitPath := s
    entryWalk := by simpa only [hx, hy] using hp
    exitWalk := by simpa only [hy, hz] using hs
    enter := ⟨l, hpword.symm, hl⟩
    leave := ⟨m, hsword.symm, hm⟩
  }⟩

/-- Leroux 2012 Lemma 5.15, plan §4. One positive multiplier clears a
finite rational family and dominates prescribed integer costs on its support. -/
theorem scale_above {ι : Type*} [Fintype ι] (q : ι → ℚ) (cost : ι → ℕ)
    (hn : ∀ i, 0 ≤ q i) (hz : ∀ i, q i = 0 → cost i = 0) :
    ∃ (N : ℕ) (k : ι → ℕ), 0 < N ∧
      ∀ i, (N : ℚ) * q i = (k i : ℚ) ∧ cost i ≤ k i := by
  classical
  let b : ι → ℕ := fun i => (cost i + 1) * (q i).den
  let N : ℕ := Finset.univ.lcm b
  have hb (i : ι) : 0 < b i :=
    Nat.mul_pos (Nat.succ_pos (cost i)) (q i).den_pos
  -- CHECK: Finset.lcm_ne_zero_iff through the transitive GCDMonoid import.
  have hN : N ≠ 0 :=
    (Finset.lcm_ne_zero_iff (s := Finset.univ) (f := b)).2
      (fun i _ => ne_of_gt (hb i))
  have hlocal (i : ι) :
      ∃ k : ℕ, (N : ℚ) * q i = (k : ℚ) ∧ cost i ≤ k := by
    by_cases hq : q i = 0
    · exact ⟨0, by simp [hq], by simp [hz i hq]⟩
    have hdvd : b i ∣ N := Finset.dvd_lcm (f := b) (Finset.mem_univ i)
    obtain ⟨t, ht⟩ := hdvd
    have htpos : 0 < t := by
      apply Nat.pos_of_ne_zero
      intro ht0
      apply hN
      simpa only [ht0, Nat.mul_zero] using ht
    let m := (q i).num.toNat
    have hmZ : (m : ℤ) = (q i).num :=
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hn i))
    have hmQ : (m : ℚ) = ((q i).num : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hmZ
    have hne : (q i).num ≠ 0 := fun he => hq (Rat.num_eq_zero.mp he)
    have hmpos : 0 < m := by omega
    refine ⟨(cost i + 1) * (t * m), ?_, ?_⟩
    · calc
        (N : ℚ) * q i =
            ((cost i + 1 : ℕ) : ℚ) * ((t : ℚ) * (((q i).den : ℚ) * q i)) := by
              rw [ht]
              simp only [b, Nat.cast_mul]
              ring
        _ = _ := by simp only [Nat.cast_mul, Rat.den_mul_eq_num, hmQ]
    · have htm : 1 ≤ t * m := Nat.mul_pos htpos hmpos
      calc
        cost i ≤ cost i + 1 := by omega
        _ = (cost i + 1) * 1 := by simp
        _ ≤ (cost i + 1) * (t * m) := Nat.mul_le_mul_left _ htm
  exact ⟨N, fun i => Classical.choose (hlocal i), Nat.pos_of_ne_zero hN,
    fun i => Classical.choose_spec (hlocal i)⟩

private theorem residualCounts_zeroCost (x : NVec d) (u : Fin d → ℚ)
    (hs : ∀ i, 0 < u i ↔ 0 < x i) (m : ℕ) (i : Fin d)
    (hz : u i = 0) : (m • x) i = 0 := by
  have hx : x i = 0 := by
    by_contra hn
    exact (ne_of_gt ((hs i).2 (Nat.pos_of_ne_zero hn))) hz
  simp [Pi.smul_apply, hx]

private theorem residualCounts_balance (G : ProductionGraph d)
    (M : ℚ) (f : EdgeIndex G → ℚ) (r t k : EdgeIndex G → ℕ)
    (hf : Balanced G f) (hr : Balanced G r) (ht : Balanced G t)
    (hsplit : ∀ e, M * f e = ((r e + t e + k e : ℕ) : ℚ)) :
    Balanced G k := by
  classical
  intro s hs
  have hside (side : EdgeIndex G → Vertex d) :
      M * (∑ e, if side e = s then f e else 0) =
        ((∑ e, if side e = s then r e else 0 : ℕ) : ℚ) +
        ((∑ e, if side e = s then t e else 0 : ℕ) : ℚ) +
        ((∑ e, if side e = s then k e else 0 : ℕ) : ℚ) := by
    simp only [Finset.mul_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : side e = s
    · simpa only [if_pos he, Nat.cast_add] using hsplit e
    · simp [he]
  have hsrc := hside (fun e => e.val.src)
  have hdst := hside (fun e => e.val.dst)
  rw [hf s hs, hr s hs, ht s hs, hdst] at hsrc
  exact (Nat.cast_inj (R := ℚ)).mp (add_left_cancel hsrc.symm)

private theorem residualCounts_effectSplit (G : ProductionGraph d)
    (M : ℚ) (f : EdgeIndex G → ℚ) (r t k : EdgeIndex G → ℕ)
    (hsplit : ∀ e, M * f e = ((r e + t e + k e : ℕ) : ℚ)) (i : Fin d) :
    M * flowEffect G f i =
      flowEffect G (fun e => (r e : ℚ)) i +
      flowEffect G (fun e => (t e : ℚ)) i +
      flowEffect G (fun e => (k e : ℚ)) i := by
  classical
  simp only [flowEffect, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← mul_assoc, hsplit e]
  simp only [Nat.cast_add, add_mul]

private theorem residualCounts_execEffect (c x y : NVec d) (w : Word d)
    (hw : Executes A (c + x) w (c + y)) (i : Fin d) :
    ((w.sum i : ℤ) : ℚ) = (y i : ℚ) - (x i : ℚ) := by
  have he := congrFun
    (((executes_iff_prefixes (A := A) (c + x) (c + y) w).mp hw).2.1) i
  change ((c i + y i : ℕ) : ℤ) =
    ((c i + x i : ℕ) : ℤ) + w.sum i at he
  simp only [Nat.cast_add] at he
  have hz : w.sum i = (y i : ℤ) - (x i : ℤ) := by omega
  simpa using congrArg (fun z : ℤ => (z : ℚ)) hz

/-- Leroux 2012 Lemma 5.15, plan §4. Clear endpoints and flow together.
After paying for both access legs, the residual integral circulation is
strictly positive on every edge. -/
theorem residual_counts (g : ProductionTriple A) (R : Reserve g)
    (u v : Fin d → ℚ) (f : EdgeIndex g.graph → ℚ)
    (hf : FlowWitness (productionDescription g) u v f) :
    ∃ (N : ℕ) (a b : NVec d) (k : EdgeIndex g.graph → ℕ), 0 < N ∧
      (∀ i, (N : ℚ) * u i = ((R.scale • g.input + a) i : ℚ) ∧
            (N : ℚ) * v i = ((R.scale • g.output + b) i : ℚ)) ∧
      (∀ e, (N : ℚ) * f e =
        ((edgeCount g.graph R.entry e + edgeCount g.graph R.exitPath e + k e : ℕ) : ℚ)) ∧
      (∀ e, 0 < k e) ∧ Balanced g.graph k ∧
      (∀ i, flowEffect g.graph (fun e => (k e : ℚ)) i = (b i : ℚ) - (a i : ℚ)) := by
  classical
  rcases hf with ⟨hu, hv, hpos, hbal, hflow⟩
  change Balanced g.graph f at hbal
  change ∀ i, v i - u i = flowEffect g.graph f i at hflow
  let r : EdgeIndex g.graph → ℕ := edgeCount g.graph R.entry
  let t : EdgeIndex g.graph → ℕ := edgeCount g.graph R.exitPath
  let q : (Fin d ⊕ (Fin d ⊕ EdgeIndex g.graph)) → ℚ :=
    Sum.elim u (Sum.elim v f)
  let cost : (Fin d ⊕ (Fin d ⊕ EdgeIndex g.graph)) → ℕ :=
    Sum.elim (R.scale • g.input)
      (Sum.elim (R.scale • g.output) (fun e => r e + t e + 1))
  have hn : ∀ j, 0 ≤ q j := by
    intro j
    rcases j with i | j
    · exact (hu i).1
    · rcases j with i | e
      · exact (hv i).1
      · exact (hpos e).le
  have hz : ∀ j, q j = 0 → cost j = 0 := by
    intro j
    rcases j with i | j
    · exact residualCounts_zeroCost g.input u
        (fun j => by simpa [productionDescription] using (hu j).2) R.scale i
    · rcases j with i | e
      · exact residualCounts_zeroCost g.output v
          (fun j => by simpa [productionDescription] using (hv j).2) R.scale i
      · intro he
        exact ((ne_of_gt (hpos e)) he).elim
  obtain ⟨N, w, hN, hw⟩ := scale_above q cost hn hz
  let a : NVec d := fun i => w (.inl i) - (R.scale • g.input) i
  let b : NVec d := fun i => w (.inr (.inl i)) - (R.scale • g.output) i
  let k : EdgeIndex g.graph → ℕ := fun e => w (.inr (.inr e)) - (r e + t e)
  have splitCast (x z : ℕ) (hle : x ≤ z) :
      (z : ℚ) = ((x + (z - x) : ℕ) : ℚ) :=
    congrArg (fun n : ℕ => (n : ℚ)) (show z = x + (z - x) by omega)
  have hend (i : Fin d) :
      (N : ℚ) * u i = ((R.scale • g.input + a) i : ℚ) ∧
      (N : ℚ) * v i = ((R.scale • g.output + b) i : ℚ) := by
    constructor
    · exact (hw (.inl i)).1.trans
        (splitCast ((R.scale • g.input) i) (w (.inl i)) (hw (.inl i)).2)
    · exact (hw (.inr (.inl i))).1.trans
        (splitCast ((R.scale • g.output) i) (w (.inr (.inl i))) (hw (.inr (.inl i))).2)
  have hfloor (e : EdgeIndex g.graph) :
      r e + t e + 1 ≤ w (.inr (.inr e)) := (hw (.inr (.inr e))).2
  have hedge (e : EdgeIndex g.graph) :
      (N : ℚ) * f e = ((r e + t e + k e : ℕ) : ℚ) := by
    have h := hfloor e
    exact (hw (.inr (.inr e))).1.trans
      (splitCast (r e + t e) (w (.inr (.inr e))) (by omega))
  have hk (e : EdgeIndex g.graph) : 0 < k e := by
    have h := hfloor e
    dsimp only [k]
    omega
  obtain ⟨hr, her⟩ := cycle_counts g.graph R.entryWalk
  obtain ⟨ht, het⟩ := cycle_counts g.graph R.exitWalk
  refine ⟨N, a, b, k, hN, hend, hedge, hk, ?_, ?_⟩
  · exact residualCounts_balance g.graph (N : ℚ) f r t k hbal hr ht hedge
  · intro i
    have hentry : flowEffect g.graph (fun e => (r e : ℚ)) i =
        (R.stock i : ℚ) - ((R.scale • g.input) i : ℚ) :=
      (her i).trans (residualCounts_execEffect g.capacity (R.scale • g.input)
        R.stock (R.entry.map Arc.act) R.enter i)
    have hexit : flowEffect g.graph (fun e => (t e : ℚ)) i =
        ((R.scale • g.output) i : ℚ) - (R.stock i : ℚ) :=
      (het i).trans (residualCounts_execEffect g.capacity R.stock
        (R.scale • g.output) (R.exitPath.map Arc.act) R.leave i)
    have he := residualCounts_effectSplit g.graph (N : ℚ) f r t k hedge i
    rw [← hflow i, mul_sub, (hend i).2, (hend i).1, hentry, hexit] at he
    simp only [Pi.add_apply, Nat.cast_add] at he
    linarith only [he]

private theorem circR_takeWalk (g : ProductionTriple A)
    {s t : Vertex d} {q : List (Arc d)} (hq : Walk g.graph s q t) (j : ℕ) :
    ∃ u, Walk g.graph s (q.take j) u := by
  induction hq generalizing j with
  | @nil s hs =>
      exact ⟨s, by simpa using (Walk.nil (G := g.graph) hs)⟩
  | @cons e q t he hq ih =>
      cases j with
      | zero =>
          refine ⟨e.src, ?_⟩
          simpa only [List.take_zero] using
            (Walk.nil (G := g.graph) (g.graph_incidence.2 e he).1)
      | succ j =>
          obtain ⟨u, hu⟩ := ih j
          exact ⟨u, by simpa only [List.take_succ_cons] using (Walk.cons he hu)⟩

private theorem circR_smul_at (n : ℕ) (x : NVec d) (i : Fin d) :
    (n • x) i = n * x i := by
  change n • (x i) = n * x i
  exact nsmul_eq_mul n (x i)

/-- Leroux 2012 Lemma 5.15, plan §4. A single stock multiplier covers every
prefix of the chosen circuit. The bounded coordinates follow the walk states. -/
theorem circuit_prefix_reserve (g : ProductionTriple A) (R : Reserve g)
    {p : List (Arc d)} (hp : Walk g.graph g.special p g.special) :
    ∃ m : ℕ, 0 < m ∧ ∀ j ≤ p.length, ∀ i : Fin d,
      0 ≤ natToInt (g.capacity + m • R.stock) i +
        ((p.map Arc.act).take j).sum i := by
  classical
  let cost : Fin (p.length + 1) × Fin d → ℕ :=
    fun t => (-(((p.map Arc.act).take t.1.val).sum t.2)).toNat
  let m : ℕ := (Finset.univ.sup cost).succ
  refine ⟨m, Nat.zero_lt_succ _, ?_⟩
  intro j hj i
  by_cases hi : i ∈ g.bounded
  · obtain ⟨u, hu⟩ := circR_takeWalk g hp j
    obtain ⟨n, _, hn⟩ := g.walk_coordinates hu i hi
    simp only [List.map_take, natToInt_apply] at hn
    simp only [natToInt_apply, Pi.add_apply, circR_smul_at, (R.exactZeros i).2 hi,
      mul_zero, add_zero]
    omega
  · let t : Fin (p.length + 1) × Fin d := (⟨j, Nat.lt_succ_of_le hj⟩, i)
    let delta : ℤ := ((p.map Arc.act).take j).sum i
    have ht : cost t ≤ Finset.univ.sup cost :=
      Finset.le_sup (f := cost) (Finset.mem_univ t)
    have hc : (-delta).toNat ≤ m := ht.trans (Nat.le_succ _)
    have hpos : 0 < R.stock i :=
      Nat.pos_of_ne_zero (fun h => hi ((R.exactZeros i).1 h))
    have hs : (-delta).toNat ≤ (m • R.stock) i := by
      rw [circR_smul_at]
      exact hc.trans (Nat.le_mul_of_pos_right m hpos)
    -- CHECK: Int.self_le_toNat, Int.ofNat_le
    have hz : -delta ≤ ((m • R.stock) i : ℤ) :=
      (Int.self_le_toNat (-delta)).trans (Int.ofNat_le.mpr hs)
    change 0 ≤ ((g.capacity i + (m • R.stock) i : ℕ) : ℤ) + delta
    rw [Nat.cast_add]
    omega

private theorem circR_walk_labels (g : ProductionTriple A)
    {s t : Vertex d} {q : List (Arc d)} (hq : Walk g.graph s q t) :
    ∀ a ∈ q.map Arc.act, a ∈ A := by
  induction hq with
  | nil hs => simp
  | @cons e q t he hq ih =>
      intro a ha
      simp only [List.map_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact (g.graph_incidence.2 e he).2.1
      · exact ih a ha

/-- Leroux 2012 Lemma 5.15, plan §4. Translate the executable middle word
by the remaining inputs and accumulated outputs on each of its `m` copies. -/
theorem pump_residual_circuit (g : ProductionTriple A) (R : Reserve g)
    {p : List (Arc d)} (hp : Walk g.graph g.special p g.special)
    (a b : NVec d) (he : (p.map Arc.act).sum = natToInt b - natToInt a) :
    ∃ m : ℕ, 0 < m ∧
      Executes A (g.capacity + m • (R.stock + a))
        (List.replicate m (p.map Arc.act)).flatten
        (g.capacity + m • (R.stock + b)) := by
  obtain ⟨m, hm, hbuf⟩ := circuit_prefix_reserve g R hp
  let c : NVec d := g.capacity + m • R.stock
  have hone : Executes A (c + a) (p.map Arc.act) (c + b) := by
    apply (executes_iff_prefixes (c + a) (c + b) (p.map Arc.act)).2
    refine ⟨circR_walk_labels g hp, ?_, ?_⟩
    · rw [he, natToInt_add c b, natToInt_add c a]
      funext i
      change natToInt c i + natToInt b i =
        (natToInt c i + natToInt a i) + (natToInt b i - natToInt a i)
      omega
    · intro j hj i
      have hstay : 0 ≤ natToInt c i + ((p.map Arc.act).take j).sum i :=
        hbuf j (by simpa only [List.length_map] using hj) i
      have ha : 0 ≤ natToInt a i := by
        change (0 : ℤ) ≤ (a i : ℤ)
        exact Nat.cast_nonneg _
      simp only [natToInt_add c a, Pi.add_apply]
      omega
  refine ⟨m, hm, ?_⟩
  simpa only [c, smul_add, add_assoc] using
    (executes_repeat (c := c) (x := a) (y := b) hone m)

private theorem circR_reach_of_word {x y : NVec d} {w : Word d}
    (hw : Executes A x w y) : CanReach A x y :=
  (canReach_iff_executes x y).2 ⟨w, hw⟩

/-- Leroux 2012 Lemma 5.15, plan §4. Concatenate the repeated access,
residual, and exit words. Return one positive common scale for both endpoints. -/
theorem region_realized (g : ProductionTriple A) {z : Fin (d + d) → ℚ}
    (hz : z ∈ region (productionDescription g)) :
    ∃ (N : ℕ) (x y : NVec d), 0 < N ∧
      (∀ i, (N : ℚ) * z i = ((Fin.append x y i : ℕ) : ℚ)) ∧
      CanReach A (g.capacity + x) (g.capacity + y) := by
  classical
  rcases hz with ⟨u, v, f, rfl, hf⟩
  obtain ⟨R⟩ := reserve_exists g
  obtain ⟨N, a, b, k, hN, huv, _, hk, hbal, heffect⟩ :=
    residual_counts g R u v f hf
  obtain ⟨p, hp, hcnt⟩ := euler_circuit g.graph g.special g.graph_incidence.1
    (fun e he => ⟨(g.graph_incidence.2 e he).1, (g.graph_incidence.2 e he).2.2⟩)
    g.graph_connected k hk hbal
  have he : (p.map Arc.act).sum = natToInt b - natToInt a := by
    funext i
    have hc := (cycle_counts g.graph hp).2 i
    simp only [hcnt] at hc
    change (p.map Arc.act).sum i = (b i : ℤ) - (a i : ℤ)
    apply Int.cast_injective (α := ℚ)
    simpa only [Int.cast_sub, Int.cast_natCast] using (hc.symm.trans (heffect i))
  obtain ⟨m, hm, hmid⟩ := pump_residual_circuit g R hp a b he
  refine ⟨m * N, m • (R.scale • g.input + a), m • (R.scale • g.output + b),
    Nat.mul_pos hm hN, ?_, ?_⟩
  · have scale_coord (q : ℚ) (t : NVec d) (i : Fin d)
        (h : (N : ℚ) * q = (t i : ℚ)) :
        ((m * N : ℕ) : ℚ) * q = ((m • t) i : ℚ) := by
      calc
        ((m * N : ℕ) : ℚ) * q = (m : ℚ) * ((N : ℚ) * q) := by
          rw [Nat.cast_mul, mul_assoc]
        _ = (m : ℚ) * (t i : ℚ) := congrArg (fun r : ℚ => (m : ℚ) * r) h
        _ = ((m • t) i : ℚ) := by rw [circR_smul_at m t i, Nat.cast_mul]
    refine Fin.addCases (m := d) (n := d) ?_ ?_
    · intro i
      simpa only [Fin.append_left] using
        (scale_coord (u i) (R.scale • g.input + a) i (huv i).1)
    · intro i
      simpa only [Fin.append_right] using
        (scale_coord (v i) (R.scale • g.output + b) i (huv i).2)
  · have hentry : Executes A (g.capacity + (R.scale • g.input + a))
        (R.entry.map Arc.act) (g.capacity + (R.stock + a)) := by
      simpa only [add_assoc] using (executes_translate R.enter a)
    have hexit : Executes A (g.capacity + (R.stock + b))
        (R.exitPath.map Arc.act) (g.capacity + (R.scale • g.output + b)) := by
      simpa only [add_assoc] using (executes_translate R.leave b)
    exact canReach_trans (circR_reach_of_word (executes_repeat (c := g.capacity) hentry m))
      (canReach_trans (circR_reach_of_word hmid)
        (circR_reach_of_word (executes_repeat (c := g.capacity) hexit m)))

end BvasReach.M4.VAS
