import BvasReach.M4.Geometry.VAS.Runs
import Mathlib.Order.WithBot

/-! # Production triples and finiteness at fixed capacity -/

noncomputable section

namespace BvasReach.M4.VAS

variable {d : ℕ} {A : List (ZVec d)}

structure ProductionTriple (A : List (ZVec d)) where
  input : NVec d
  capacity : NVec d
  output : NVec d
  reachable : CanReach A (capacity + input) (capacity + output)

namespace ProductionTriple

def runs (g : ProductionTriple A) : Set (Run A) :=
  {r | ∃ n : ℕ, r.src = g.capacity + n • g.input ∧
    r.dst = g.capacity + n • g.output}

def visited (g : ProductionTriple A) : Set (NVec d) :=
  {q | ∃ n : ℕ, CanReach A (g.capacity + n • g.input) q ∧
    CanReach A q (g.capacity + n • g.output)}

def intra (g : ProductionTriple A) : Set (NVec d) :=
  {h | g.capacity + h ∈ g.visited}

noncomputable def bounded (g : ProductionTriple A) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter (fun i => ∃ b : ℕ, ∀ q ∈ g.visited, q i ≤ b)

private theorem prodIntra_shift {x y : NVec d} (hr : CanReach A x y)
    (z : NVec d) : CanReach A (x + z) (y + z) := by
  obtain ⟨w, hw⟩ := (canReach_iff_executes (A := A) x y).mp hr
  exact (canReach_iff_executes (A := A) _ _).mpr ⟨w, executes_translate hw z⟩

private theorem prodIntra_insert_visit (g : ProductionTriple A) {q h : NVec d}
    (hq : q ∈ g.visited) (hh : h ∈ g.intra) : q + h ∈ g.visited := by
  obtain ⟨n, qin, qout⟩ := hq
  obtain ⟨m, hin, hout⟩ := hh
  refine ⟨m + n, ?_, ?_⟩
  · apply canReach_trans (y := (g.capacity + n • g.input) + h)
    · simpa only [add_nsmul, add_assoc, add_left_comm, add_comm] using
        (prodIntra_shift hin (n • g.input))
    · exact prodIntra_shift qin h
  · apply canReach_trans (y := (g.capacity + n • g.output) + h)
    · exact prodIntra_shift qout h
    · simpa only [add_nsmul, add_assoc, add_left_comm, add_comm] using
        (prodIntra_shift hout (n • g.output))

/-- Leroux 2012 §5.1, plan §4. Intraproductions are periodic. -/
theorem intra_closed (g : ProductionTriple A) :
    0 ∈ g.intra ∧ ∀ ⦃h k⦄, h ∈ g.intra → k ∈ g.intra → h + k ∈ g.intra := by
  constructor
  · have hr : CanReach A g.capacity g.capacity := Relation.ReflTransGen.refl
    refine ⟨0, ?_, ?_⟩ <;> simpa only [zero_nsmul, add_zero] using hr
  · intro h k hh hk
    change g.capacity + (h + k) ∈ g.visited
    rw [← add_assoc]
    exact prodIntra_insert_visit g (q := g.capacity + h) hh hk

/-- Leroux 2012 Lemma 5.5, plan §4. A whole witnessing run can be shifted
between the entry and exit legs of an intraproduction. -/
theorem visited_add_intra (g : ProductionTriple A) {q h : NVec d}
    (hq : q ∈ g.visited) (hh : h ∈ g.intra) : q + h ∈ g.visited := by
  exact prodIntra_insert_visit g hq hh

/-- Leroux 2012 Lemma 5.6, plan §4. Comparable visited configurations give
an intraproduction dominating their difference. -/
theorem intra_of_comparable (g : ProductionTriple A) {q t : NVec d}
    (hq : q ∈ g.visited) (ht : t ∈ g.visited) (hle : q ≤ t) :
    ∃ h ∈ g.intra, t ≤ q + h := by
  obtain ⟨v, rfl⟩ : ∃ v : NVec d, t = q + v := by
    refine ⟨t - q, ?_⟩
    funext i
    change t i = q i + (t i - q i)
    have hi : q i ≤ t i := hle i
    omega
  obtain ⟨m, qin, qout⟩ := hq
  obtain ⟨n, tin, tout⟩ := ht
  let x : NVec d := m • g.input
  let y : NVec d := m • g.output
  refine ⟨v + x + y, ?_, ?_⟩
  · refine ⟨n + m, ?_, ?_⟩
    · apply canReach_trans (y := (q + v) + x)
      · simpa only [x, add_nsmul, add_assoc] using (prodIntra_shift tin x)
      · simpa only [x, y, add_assoc, add_left_comm, add_comm] using
          (prodIntra_shift qout (v + x))
    · apply canReach_trans (y := (q + v) + y)
      · simpa only [x, y, add_assoc, add_left_comm, add_comm] using
          (prodIntra_shift qin (v + y))
      · simpa only [y, add_nsmul, add_assoc] using (prodIntra_shift tout y)
  · intro i
    change q i + v i ≤ q i + (v i + x i + y i)
    omega

private theorem prodIntra_bounded_iff (g : ProductionTriple A) (i : Fin d) :
    i ∈ g.bounded ↔ ∃ b : ℕ, ∀ q ∈ g.visited, q i ≤ b := by
  classical
  simp only [bounded, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem prodIntra_zero_of_bounded (g : ProductionTriple A) {h : NVec d}
    (hh : h ∈ g.intra) (i : Fin d) (hi : i ∈ g.bounded) : h i = 0 := by
  obtain ⟨b, hb⟩ := (prodIntra_bounded_iff g i).mp hi
  by_contra hn
  have pump (n : ℕ) : ∃ q ∈ g.visited, n ≤ q i := by
    induction n with
    | zero =>
      exact ⟨g.capacity + h, hh, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨q, hq, hnq⟩ := ih
      refine ⟨q + h, visited_add_intra g hq hh, ?_⟩
      change n + 1 ≤ q i + h i
      omega
  obtain ⟨q, hq, hlarge⟩ := pump (b + 1)
  have hsmall := hb q hq
  omega

private theorem prodIntra_pos_of_unbounded (g : ProductionTriple A) (i : Fin d)
    (hi : i ∉ g.bounded) : ∃ h ∈ g.intra, 0 < h i := by
  classical
  have hw : WellQuasiOrdered (fun x y : g.visited => x.val ≤ y.val) := by
    intro f
    exact nvec_wqo d (fun n => (f n).val)
  obtain ⟨B, hB⟩ := wqo_exists_finset_basis hw
  by_contra hnone
  apply hi
  apply (prodIntra_bounded_iff g i).mpr
  refine ⟨B.sup (fun u => u.val i), ?_⟩
  intro t ht
  obtain ⟨b, hb, hbt⟩ := hB ⟨t, ht⟩
  obtain ⟨h, hh, hdom⟩ :=
    intra_of_comparable g (q := b.val) (t := t) b.property ht hbt
  have hz : h i = 0 := by
    by_contra hn
    exact hnone ⟨h, hh, by omega⟩
  have hc : t i ≤ b.val i + h i := hdom i
  have hle : t i ≤ b.val i := by simpa only [hz, add_zero] using hc
  -- CHECK: Finset.le_sup is available through the transitive imports.
  exact hle.trans (Finset.le_sup (f := fun u : g.visited => u.val i) hb)

/-- Leroux 2012 Lemma 5.7, plan §4. One intraproduction grows every
unbounded coordinate and vanishes on all bounded coordinates. -/
theorem simultaneous_growth (g : ProductionTriple A) :
    ∃ h ∈ g.intra, ∀ i, h i = 0 ↔ i ∈ g.bounded := by
  classical
  have single (j : Fin d) : ∃ k ∈ g.intra, j ∉ g.bounded → 0 < k j := by
    by_cases hj : j ∈ g.bounded
    · exact ⟨0, (intra_closed g).1, fun hn => (hn hj).elim⟩
    · obtain ⟨k, hk, hpos⟩ := prodIntra_pos_of_unbounded g j hj
      exact ⟨k, hk, fun _ => hpos⟩
  have collect (s : Finset (Fin d)) :
      ∃ h ∈ g.intra, ∀ i ∈ s, i ∉ g.bounded → 0 < h i := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨0, (intra_closed g).1, by simp⟩
    | insert j s _ ih =>
      obtain ⟨h, hh, hs⟩ := ih
      obtain ⟨k, hk, hj⟩ := single j
      refine ⟨h + k, (intra_closed g).2 hh hk, ?_⟩
      intro i hi hn
      change 0 < h i + k i
      rcases Finset.mem_insert.mp hi with hij | his
      · subst i
        have hp := hj hn
        omega
      · have hp := hs i his hn
        omega
  obtain ⟨h, hh, hpos⟩ := collect Finset.univ
  refine ⟨h, hh, ?_⟩
  intro i
  constructor
  · intro hz
    by_contra hn
    have hp := hpos i (Finset.mem_univ i) hn
    omega
  · exact prodIntra_zero_of_bounded g hh i

end ProductionTriple

abbrev Vertex (d : ℕ) := Fin d → WithTop ℕ

def projectState (I : Finset (Fin d)) (q : NVec d) : Vertex d :=
  fun i => if i ∈ I then (q i : WithTop ℕ) else ⊤

structure Arc (d : ℕ) where
  src : Vertex d
  act : ZVec d
  dst : Vertex d

structure ProductionGraph (d : ℕ) where
  vertices : Finset (Vertex d)
  edges : Finset (Arc d)

/-- A walk records actual edge occurrences, including their labels. -/
inductive Walk (G : ProductionGraph d) :
    Vertex d → List (Arc d) → Vertex d → Prop where
  | nil {s} : s ∈ G.vertices → Walk G s [] s
  | cons {e p t} : e ∈ G.edges → Walk G e.dst p t →
      Walk G e.src (e :: p) t

def StronglyConnected (G : ProductionGraph d) : Prop :=
  ∀ s ∈ G.vertices, ∀ t ∈ G.vertices, ∃ p, Walk G s p t

def projectedArcs (I : Finset (Fin d)) :
    NVec d → List (Mark d) → List (Arc d)
  | _, [] => []
  | x, (a, y) :: rest =>
      ⟨projectState I x, a, projectState I y⟩ :: projectedArcs I y rest

namespace ProductionTriple

def special (g : ProductionTriple A) : Vertex d :=
  projectState g.bounded g.capacity

def states (g : ProductionTriple A) : Set (Vertex d) :=
  projectState g.bounded '' g.visited

/-- An edge must occur in a single witnessing run. Its two endpoints
being visited separately would give a different graph. -/
def transitions (g : ProductionTriple A) : Set (Arc d) :=
  {e | ∃ r ∈ g.runs, e ∈ projectedArcs g.bounded r.src r.marks}

private theorem pg2_coord_bound (g : ProductionTriple A) {i : Fin d}
    (hi : i ∈ g.bounded) : ∃ b : ℕ, ∀ q ∈ g.visited, q i ≤ b := by
  classical
  simpa only [bounded, Finset.mem_filter, Finset.mem_univ, true_and] using hi

private theorem pg2_trace_reach {x z : NVec d} {l : List (Mark d)}
    (ht : Trace A x l z) : CanReach A x z :=
  (canReach_iff_executes (A := A) x z).2 ⟨l.map Prod.fst, l, rfl, ht⟩

private theorem pg2_trace_fields (g : ProductionTriple A) (n : ℕ)
    {x z : NVec d} {l : List (Mark d)} (ht : Trace A x l z) :
    CanReach A (g.capacity + n • g.input) x →
    CanReach A z (g.capacity + n • g.output) →
    ∀ e ∈ projectedArcs g.bounded x l,
      e.src ∈ g.states ∧ e.act ∈ A ∧ e.dst ∈ g.states := by
  induction ht with
  | nil x =>
      intro _ _ e he
      simp [projectedArcs] at he
  | @cons x y z a rest ha hxy hrest ih =>
      intro hin hout e he
      have hstep : CanReach A x y :=
        Relation.ReflTransGen.single (show Step A x y from ⟨a, ha, hxy⟩)
      have hyin := canReach_trans hin hstep
      simp only [projectedArcs, List.mem_cons] at he
      rcases he with he | he
      · subst e
        have hyout := canReach_trans (pg2_trace_reach hrest) hout
        have hx : x ∈ g.visited := ⟨n, hin, canReach_trans hstep hyout⟩
        have hy : y ∈ g.visited := ⟨n, hyin, hyout⟩
        exact ⟨⟨x, hx, rfl⟩, ha, ⟨y, hy, rfl⟩⟩
      · exact ih hyin hout e he

private theorem pg2_transition_fields (g : ProductionTriple A) {e : Arc d}
    (he : e ∈ g.transitions) :
    e.src ∈ g.states ∧ e.act ∈ A ∧ e.dst ∈ g.states := by
  rcases he with ⟨r, hr, hm⟩
  rcases hr with ⟨n, hx, hz⟩
  have hin : CanReach A (g.capacity + n • g.input) r.src := by
    rw [hx] <;> exact Relation.ReflTransGen.refl
  have hout : CanReach A r.dst (g.capacity + n • g.output) := by
    rw [hz] <;> exact Relation.ReflTransGen.refl
  exact pg2_trace_fields g n r.valid hin hout e hm

/-- Leroux 2012 §5.2, plan §4. Coordinate bounds give finite vertex sets,
and the finite action alphabet then gives finite transition sets. -/
theorem graph_finite (g : ProductionTriple A) :
    g.states.Finite ∧ g.transitions.Finite := by
  classical
  have hb (i : Fin d) : ∃ b : ℕ, ∀ q ∈ g.visited, i ∈ g.bounded → q i ≤ b := by
    by_cases hi : i ∈ g.bounded
    · obtain ⟨b, h⟩ := pg2_coord_bound g hi
      exact ⟨b, fun q hq _ => h q hq⟩
    · exact ⟨0, fun _ _ h => (hi h).elim⟩
  let B (i : Fin d) : ℕ := Classical.choose (hb i)
  let f : ((i : Fin d) → Fin (B i + 1)) → Vertex d :=
    fun v => projectState g.bounded (fun i => (v i).val)
  have hS : g.states.Finite := by
    apply (Finset.univ.image f).finite_toSet.subset
    rintro s ⟨q, hq, rfl⟩
    let v (i : Fin d) : Fin (B i + 1) :=
      ⟨min (q i) (B i), Nat.lt_succ_of_le (min_le_right _ _)⟩
    refine Finset.mem_image.mpr ⟨v, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i ∈ g.bounded
    · have hqi : q i ≤ B i := Classical.choose_spec (hb i) q hq hi
      simp [f, projectState, v, hi, min_eq_left hqi]
    · simp [f, projectState, hi]
  letI : Fintype ↥g.states := hS.fintype
  let mkEdge : (↥g.states × ↥A.toFinset × ↥g.states) → Arc d :=
    fun b => ⟨b.1.val, b.2.1.val, b.2.2.val⟩
  refine ⟨hS, (Finset.univ.image mkEdge).finite_toSet.subset ?_⟩
  intro e he
  obtain ⟨hs, ha, ht⟩ := pg2_transition_fields g he
  have ha' : e.act ∈ A.toFinset := by simpa using ha
  exact Finset.mem_image.mpr
    ⟨(⟨e.src, hs⟩, ⟨e.act, ha'⟩, ⟨e.dst, ht⟩), Finset.mem_univ _, rfl⟩

noncomputable def graph (g : ProductionTriple A) : ProductionGraph d :=
  ⟨g.graph_finite.1.toFinset, g.graph_finite.2.toFinset⟩

/-- Leroux 2012 §5.2, plan §4. The root exists even with no transitions.
Every recorded transition has endpoints in the graph and an allowed label. -/
theorem graph_incidence (g : ProductionTriple A) :
    g.special ∈ g.graph.vertices ∧ ∀ e ∈ g.graph.edges,
      e.src ∈ g.graph.vertices ∧ e.act ∈ A ∧ e.dst ∈ g.graph.vertices := by
  simp only [graph, Set.Finite.mem_toFinset]
  constructor
  · refine ⟨g.capacity, ?_, rfl⟩
    refine ⟨0, ?_, ?_⟩ <;>
      (simp only [zero_smul, add_zero]; exact Relation.ReflTransGen.refl)
  · intro e he
    exact pg2_transition_fields g he

private theorem pg2_project_scaled (g : ProductionTriple A) (u : NVec d)
    (hv : ∀ k : ℕ, g.capacity + k • u ∈ g.visited) (n : ℕ) :
    projectState g.bounded (g.capacity + n • u) = g.special := by
  funext i
  by_cases hi : i ∈ g.bounded
  · obtain ⟨b, hb⟩ := pg2_coord_bound g hi
    have hbig := hb _ (hv (b + 1))
    simp only [Pi.add_apply, Pi.smul_apply] at hbig
    have hm : g.capacity i + (b + 1) * u i ≤ b := by
      simpa only [nsmul_eq_mul, Nat.cast_id] using hbig
    have hu : u i = 0 := by
      by_contra hn
      have hpos : 1 ≤ u i := by omega
      have hle := Nat.mul_le_mul_left (b + 1) hpos
      rw [Nat.mul_one] at hle
      omega
    simp only [special, projectState, if_pos hi, Pi.add_apply, Pi.smul_apply,
      hu, smul_zero, add_zero]
  · simp [special, projectState, hi]

/-- Leroux 2012 Corollary 5.9, plan §4. Both endpoints project to the
special state for every scale, including scale zero. -/
theorem projected_endpoints (g : ProductionTriple A) {r : Run A}
    (hr : r ∈ g.runs) :
    projectState g.bounded r.src = g.special ∧
    projectState g.bounded r.dst = g.special := by
  obtain ⟨w, hw⟩ := (canReach_iff_executes (A := A) _ _).1 g.reachable
  have hk (k : ℕ) : CanReach A (g.capacity + k • g.input)
      (g.capacity + k • g.output) :=
    (canReach_iff_executes (A := A) _ _).2
      ⟨_, executes_repeat (c := g.capacity) (x := g.input) (y := g.output) hw k⟩
  obtain ⟨n, hs, ht⟩ := hr
  rw [hs, ht]
  exact ⟨pg2_project_scaled g g.input
      (fun k => ⟨k, Relation.ReflTransGen.refl, hk k⟩) n,
    pg2_project_scaled g g.output
      (fun k => ⟨k, hk k, Relation.ReflTransGen.refl⟩) n⟩

private theorem pg2_run_edges (g : ProductionTriple A) {r : Run A}
    (hr : r ∈ g.runs) :
    ∀ e ∈ projectedArcs g.bounded r.src r.marks, e ∈ g.graph.edges := by
  intro e he
  simp only [graph, Set.Finite.mem_toFinset]
  exact ⟨r, hr, he⟩

private theorem pg2_walk_of_trace (g : ProductionTriple A)
    {x z : NVec d} {l : List (Mark d)} (ht : Trace A x l z) :
    projectState g.bounded z ∈ g.graph.vertices →
    (∀ e ∈ projectedArcs g.bounded x l, e ∈ g.graph.edges) →
    Walk g.graph (projectState g.bounded x) (projectedArcs g.bounded x l)
      (projectState g.bounded z) := by
  induction ht with
  | nil x =>
      intro hx _
      exact Walk.nil hx
  | @cons x y z a rest ha hxy hrest ih =>
      intro hz he
      let e : Arc d := ⟨projectState g.bounded x, a, projectState g.bounded y⟩
      change ∀ f ∈ e :: projectedArcs g.bounded y rest, f ∈ g.graph.edges at he
      exact Walk.cons (e := e) (he e (List.mem_cons.mpr (Or.inl rfl)))
        (ih hz (fun f hf => he f (List.mem_cons.mpr (Or.inr hf))))

/-- Leroux 2012 Corollaries 5.9–5.10, plan §4. Projection preserves the
entire labelled run as a closed walk. -/
theorem run_cycle (g : ProductionTriple A) {r : Run A} (hr : r ∈ g.runs) :
    Walk g.graph g.special (projectedArcs g.bounded r.src r.marks) g.special := by
  obtain ⟨hs, ht⟩ := g.projected_endpoints hr
  have hv : projectState g.bounded r.dst ∈ g.graph.vertices := by
    rw [ht]
    exact g.graph_incidence.1
  have h := pg2_walk_of_trace g r.valid hv (pg2_run_edges g hr)
  simpa only [hs, ht] using h

private theorem pg2_join_traces (I : Finset (Fin d)) {x y : NVec d}
    {p : List (Mark d)} (hp : Trace A x p y) :
    ∀ {z : NVec d} {q : List (Mark d)}, Trace A y q z →
      Trace A x (p ++ q) z ∧
        projectedArcs I x (p ++ q) = projectedArcs I x p ++ projectedArcs I y q := by
  induction hp with
  | nil x =>
      intro z q hq
      exact ⟨hq, rfl⟩
  | @cons x y z a rest ha hxy hrest ih =>
      intro t q hq
      obtain ⟨h, heq⟩ := ih hq
      refine ⟨Trace.cons ha hxy h, ?_⟩
      simp only [List.cons_append, projectedArcs, heq]

private theorem pg2_access_legs (g : ProductionTriple A) {s : Vertex d}
    (hs : s ∈ g.graph.vertices) :
    (∃ p, Walk g.graph g.special p s) ∧ (∃ q, Walk g.graph s q g.special) := by
  have hs' : s ∈ g.states := by
    simpa only [graph, Set.Finite.mem_toFinset] using hs
  obtain ⟨v, hv, rfl⟩ := hs'
  obtain ⟨n, hin, hout⟩ := hv
  let x := g.capacity + n • g.input
  let z := g.capacity + n • g.output
  obtain ⟨_, p, _, hp⟩ := (canReach_iff_executes (A := A) x v).1 hin
  obtain ⟨_, q, _, hq⟩ := (canReach_iff_executes (A := A) v z).1 hout
  obtain ⟨htrace, hsplit⟩ := pg2_join_traces g.bounded hp hq
  let r : Run A := ⟨x, z, p ++ q, htrace⟩
  have hr : r ∈ g.runs := ⟨n, rfl, rfl⟩
  have hx : projectState g.bounded x = g.special := (g.projected_endpoints hr).1
  have hz : projectState g.bounded z = g.special := (g.projected_endpoints hr).2
  have hend : projectState g.bounded z ∈ g.graph.vertices := by
    rw [hz]
    exact g.graph_incidence.1
  have hall : ∀ e ∈ projectedArcs g.bounded x (p ++ q), e ∈ g.graph.edges :=
    pg2_run_edges g (r := r) hr
  rw [hsplit] at hall
  have win := pg2_walk_of_trace g hp hs
    (fun e he => hall e (List.mem_append.mpr (Or.inl he)))
  have wout := pg2_walk_of_trace g hq hend
    (fun e he => hall e (List.mem_append.mpr (Or.inr he)))
  rw [hx] at win
  rw [hz] at wout
  exact ⟨⟨_, win⟩, ⟨_, wout⟩⟩

private theorem pg2_append_walk {G : ProductionGraph d} {s t : Vertex d}
    {p : List (Arc d)} (hp : Walk G s p t) :
    ∀ {u : Vertex d} {q : List (Arc d)}, Walk G t q u → Walk G s (p ++ q) u := by
  induction hp with
  | nil hs =>
      intro u q hq
      exact hq
  | cons he ht ih =>
      intro u q hq
      exact Walk.cons he (ih hq)

/-- Leroux 2012 Corollary 5.10, plan §4. Split a projected run at a visit. -/
theorem graph_connected (g : ProductionTriple A) : StronglyConnected g.graph := by
  intro s hs t ht
  obtain ⟨p, hp⟩ := (pg2_access_legs g hs).2
  obtain ⟨q, hq⟩ := (pg2_access_legs g ht).1
  exact ⟨p ++ q, pg2_append_walk hp hq⟩

private theorem p3_intra_multiple (g : ProductionTriple A) {v : NVec d}
    (hv : v ∈ g.intra) (n : ℕ) : n • v ∈ g.intra := by
  induction n with
  | zero => simpa only [zero_nsmul] using g.intra_closed.1
  | succ n ih =>
    simpa only [succ_nsmul] using g.intra_closed.2 ih hv

private theorem p3_le_multiple (a k : ℕ) (hk : k ≠ 0) : a ≤ a * k := by
  have h : 1 ≤ k := by omega
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left a h

private theorem p3_intra_zero_on_bound (g : ProductionTriple A)
    {v : NVec d} (hv : v ∈ g.intra) {i : Fin d} (hi : i ∈ g.bounded) :
    v i = 0 := by
  classical
  have hb : ∃ b : ℕ, ∀ q ∈ g.visited, q i ≤ b := by
    simpa [bounded] using hi
  obtain ⟨b, hb⟩ := hb
  have hvis : g.capacity + (b + 1) • v ∈ g.visited :=
    p3_intra_multiple g hv (b + 1)
  have hc := hb _ hvis
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
  by_contra hn
  have hlarge := p3_le_multiple (b + 1) (v i) hn
  omega

/-- Leroux 2012 Corollary 5.11, plan §4. Distinct states of one graph
are incomparable in the canonical vertex type. -/
theorem states_antichain (g : ProductionTriple A) {s t : Vertex d}
    (hs : s ∈ g.graph.vertices) (ht : t ∈ g.graph.vertices) (hle : s ≤ t) :
    s = t := by
  classical
  have hs' : s ∈ g.states := by
    simpa only [graph, Set.Finite.mem_toFinset] using hs
  have ht' : t ∈ g.states := by
    simpa only [graph, Set.Finite.mem_toFinset] using ht
  obtain ⟨q, hq, rfl⟩ := hs'
  obtain ⟨r, hr, rfl⟩ := ht'
  obtain ⟨v, hv, hzeros⟩ := g.simultaneous_growth
  let M : ℕ := Finset.univ.sup q
  have hM (i : Fin d) : q i ≤ M := by
    -- CHECK: Finset.le_sup
    exact Finset.le_sup (f := q) (Finset.mem_univ i)
  have hbounded_le (i : Fin d) (hi : i ∈ g.bounded) : q i ≤ r i := by
    simpa [projectState, hi] using (hle i)
  have hr' : r + M • v ∈ g.visited :=
    g.visited_add_intra hr (p3_intra_multiple g hv M)
  have hlift : q ≤ r + M • v := by
    intro i
    change q i ≤ r i + (M • v) i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ g.bounded
    · have h := hbounded_le i hi
      omega
    · have hn : v i ≠ 0 := fun h => hi ((hzeros i).1 h)
      have h := p3_le_multiple M (v i) hn
      have h' := hM i
      omega
  obtain ⟨k, hk, hdom⟩ := g.intra_of_comparable hq hr' hlift
  funext i
  by_cases hi : i ∈ g.bounded
  · have h : (r + M • v) i ≤ (q + k) i := hdom i
    have hrq : r i ≤ q i := by
      simpa [Pi.add_apply, Pi.smul_apply, (hzeros i).2 hi,
        p3_intra_zero_on_bound g hk hi] using h
    have he := le_antisymm (hbounded_le i hi) hrq
    simp [projectState, hi, he]
  · simp [projectState, hi]

private theorem p3_cut_bad_walk (g : ProductionTriple A)
    {a b : Vertex d} {p : List (Arc d)} (hw : Walk g.graph a p b) :
    (a :: p.map Arc.dst).Pairwise (fun x y => ¬ x ≤ y) →
    ∀ u ∈ a :: p.map Arc.dst, u ∈ g.graph.vertices ∧
      ∃ q, Walk g.graph u q b ∧
        (u :: q.map Arc.dst).Pairwise (fun x y => ¬ x ≤ y) := by
  induction hw with
  | @nil a ha =>
    intro hb u hu
    have hue : u = a := by simpa using hu
    subst u
    exact ⟨ha, [], Walk.nil ha, hb⟩
  | @cons e p b he hw ih =>
    intro hb u hu
    rcases List.mem_cons.mp hu with hue | hu'
    · subst u
      exact ⟨(g.graph_incidence.2 e he).1, e :: p, Walk.cons he hw, hb⟩
    · exact ih (List.pairwise_cons.mp hb).2 u hu'

private theorem p3_erase_access_loops (g : ProductionTriple A)
    {a b : Vertex d} {p : List (Arc d)} (hw : Walk g.graph a p b) :
    ∃ q, Walk g.graph a q b ∧
      (a :: q.map Arc.dst).Pairwise (fun x y => ¬ x ≤ y) := by
  classical
  induction hw with
  | nil ha => exact ⟨[], Walk.nil ha, by simp⟩
  | @cons e p b he hw ih =>
    obtain ⟨q, hq, hbad⟩ := ih
    by_cases hrep : e.src ∈ e.dst :: q.map Arc.dst
    · exact (p3_cut_bad_walk g hq hbad e.src hrep).2
    · refine ⟨e :: q, Walk.cons he hq, List.pairwise_cons.mpr ⟨?_, hbad⟩⟩
      intro u hu hle
      have hu' : u ∈ e.dst :: q.map Arc.dst := hu
      have hvertex := (p3_cut_bad_walk g hq hbad u hu').1
      have heq : e.src = u :=
        g.states_antichain (g.graph_incidence.2 e he).1 hvertex hle
      exact hrep (heq.symm ▸ hu')

/-- Leroux 2012 Corollary 5.12, plan §4. Erasing loops gives an access
walk whose sequence of vertices is bad for the coordinate order. -/
theorem simple_access (g : ProductionTriple A) {s : Vertex d}
    (hs : s ∈ g.graph.vertices) :
    ∃ p, Walk g.graph g.special p s ∧
      (g.special :: p.map Arc.dst).Pairwise (fun x y => ¬ x ≤ y) := by
  obtain ⟨p, hp⟩ := g.graph_connected g.special g.graph_incidence.1 s hs
  exact p3_erase_access_loops g hp

private theorem p3_trace_arc_coordinate {I : Finset (Fin d)} {i : Fin d}
    (hi : i ∈ I) {x z : NVec d} {ms : List (Mark d)}
    (ht : Trace A x ms z) (e : Arc d) :
    e ∈ projectedArcs I x ms →
    ∀ m : ℕ, e.src i = (m : WithTop ℕ) →
      ∃ n : ℕ, e.dst i = (n : WithTop ℕ) ∧ (n : ℤ) = (m : ℤ) + e.act i := by
  induction ht with
  | nil x => simp [projectedArcs]
  | @cons x y z a rest ha hxy ht ih =>
    intro he
    change e ∈ (⟨projectState I x, a, projectState I y⟩ : Arc d) ::
      projectedArcs I y rest at he
    rcases List.mem_cons.mp he with heq | htail
    · subst e
      intro m hm
      change projectState I x i = (m : WithTop ℕ) at hm
      have hxm : x i = m := by simpa [projectState, hi] using hm
      have hd := congrFun hxy i
      change (y i : ℤ) = (x i : ℤ) + a i at hd
      refine ⟨y i, ?_, ?_⟩
      · change projectState I y i = (y i : WithTop ℕ)
        simp [projectState, hi]
      · exact hxm ▸ hd
    · exact ih htail

private theorem p3_walk_from_coordinate (g : ProductionTriple A)
    {i : Fin d} (hi : i ∈ g.bounded) {a b : Vertex d} {p : List (Arc d)}
    (hw : Walk g.graph a p b) :
    ∀ m : ℕ, a i = (m : WithTop ℕ) →
      ∃ n : ℕ, b i = (n : WithTop ℕ) ∧
        (n : ℤ) = (m : ℤ) + (p.map Arc.act).sum i := by
  induction hw with
  | nil ha =>
    intro m hm
    exact ⟨m, hm, by simp⟩
  | @cons e p b he hw ih =>
    intro m hm
    have htrans : e ∈ g.transitions := by
      simpa only [graph, Set.Finite.mem_toFinset] using he
    obtain ⟨r, _hr, her⟩ := htrans
    obtain ⟨k, hk, hstep⟩ := p3_trace_arc_coordinate hi r.valid e her m hm
    obtain ⟨n, hn, hsum⟩ := ih k hk
    refine ⟨n, hn, ?_⟩
    simp only [List.map_cons, List.sum_cons, Pi.add_apply]
    omega

/-- Leroux 2012 Corollary 5.12 and Lemma 5.15, plan §4. A word started at
the special state determines every bounded coordinate, with its signed sum. -/
theorem walk_coordinates (g : ProductionTriple A) {s : Vertex d}
    {p : List (Arc d)} (hp : Walk g.graph g.special p s) :
    ∀ i ∈ g.bounded, ∃ n : ℕ, s i = (n : WithTop ℕ) ∧
      (n : ℤ) = natToInt g.capacity i + (p.map Arc.act).sum i := by
  intro i hi
  have hm : g.special i = (g.capacity i : WithTop ℕ) := by
    simp [special, projectState, hi]
  exact p3_walk_from_coordinate g hi hp (g.capacity i) hm

end ProductionTriple

private theorem badWords_finite_bounds_aux {α γ : Type*}
    (alphabet : List α) (size : α → γ → ℕ) (P : α → γ → Prop)
    (h : ∀ a ∈ alphabet, ∃ N : ℕ, ∀ v, P a v → size a v ≤ N) :
    ∃ N : ℕ, ∀ a ∈ alphabet, ∀ v, P a v → size a v ≤ N := by
  induction alphabet with
  | nil =>
      exact ⟨0, by simp⟩
  | cons a alphabet ih =>
      obtain ⟨M, hM⟩ := h a (by simp)
      obtain ⟨N, hN⟩ := ih (by
        intro b hb
        exact h b (by simp [hb]))
      refine ⟨M + N, ?_⟩
      intro b hb v hv
      rcases List.mem_cons.mp hb with heq | hb
      · subst b
        have := hM v hv
        omega
      · have := hN b hb v hv
        omega

private theorem badWords_take_append_aux {α : Type*}
    (p v : List α) (n : ℕ) (hn : n ≤ p.length) :
    (p ++ v).take n = p.take n := by
  induction p generalizing n with
  | nil =>
      have hn0 : n = 0 := by simpa using hn
      subst n
      rfl
  | cons a p ih =>
      cases n with
      | zero => rfl
      | succ n =>
          have hn' : n ≤ p.length := by
            simp only [List.length_cons] at hn
            omega
          change a :: (p ++ v).take n = a :: p.take n
          exact congrArg (List.cons a) (ih n hn')

/-- Leroux 2012 Corollary 5.12, plan §4. The prefix tree of bad words
over a finite alphabet has bounded depth. The decoder is shared by every
word, which permits König's lemma even when the graphs vary. -/
theorem badWords_bounded {α β : Type*} (alphabet : List α)
    (leB : β → β → Prop) (hw : WellQuasiOrdered leB)
    (decode : List α → β) :
    ∃ N : ℕ, ∀ w : List α, (∀ a ∈ w, a ∈ alphabet) →
      (∀ j k : ℕ, j < k → k ≤ w.length →
        ¬ leB (decode (w.take j)) (decode (w.take k))) →
      w.length ≤ N := by
  classical
  let Good : List α → Prop := fun w =>
    (∀ a ∈ w, a ∈ alphabet) ∧
      (∀ j k : ℕ, j < k → k ≤ w.length →
        ¬ leB (decode (w.take j)) (decode (w.take k)))
  let U : List α → Prop := fun p =>
    ∀ N : ℕ, ∃ v : List α, Good (p ++ v) ∧ N ≤ (p ++ v).length
  by_contra hbounded
  have hroot : U [] := by
    intro N
    by_contra hN
    apply hbounded
    refine ⟨N, ?_⟩
    intro w ha hb
    by_contra hle
    apply hN
    refine ⟨w, ?_, ?_⟩
    · simpa only [List.nil_append] using
        (show Good w from ⟨ha, hb⟩)
    · simpa only [List.nil_append] using
        (show N ≤ w.length by omega)
  have hchild : ∀ p : List α, U p →
      ∃ a ∈ alphabet, U (p ++ [a]) := by
    intro p hp
    by_contra hchild
    have hb : ∀ a ∈ alphabet, ∃ N : ℕ, ∀ v : List α,
        Good ((p ++ [a]) ++ v) →
          ((p ++ [a]) ++ v).length ≤ N := by
      intro a ha
      by_contra hbound
      have hu : U (p ++ [a]) := by
        intro N
        by_contra hN
        apply hbound
        refine ⟨N, ?_⟩
        intro v hv
        by_contra hle
        apply hN
        exact ⟨v, hv, by omega⟩
      exact hchild ⟨a, ha, hu⟩
    obtain ⟨B, hB⟩ := badWords_finite_bounds_aux alphabet
      (fun a (v : List α) => ((p ++ [a]) ++ v).length)
      (fun a v => Good ((p ++ [a]) ++ v)) hb
    obtain ⟨v, hv, hlen⟩ := hp (B + p.length + 1)
    cases v with
    | nil =>
        simp only [List.append_nil] at hlen
        omega
    | cons a v =>
        have ha : a ∈ alphabet := hv.1 a (by simp)
        have heq : p ++ a :: v = (p ++ [a]) ++ v := by
          simp only [List.append_assoc, List.singleton_append]
        have hupper := hB a ha v (by
          rw [← heq]
          exact hv)
        rw [← heq] at hupper
        omega
  let S := {p : List α // U p}
  have hnext : ∀ p : S, ∃ q : S, ∃ a : α,
      q.val = p.val ++ [a] := by
    intro p
    obtain ⟨a, _, ha⟩ := hchild p.val p.property
    exact ⟨⟨p.val ++ [a], ha⟩, a, rfl⟩
  let next : S → S := fun p => Classical.choose (hnext p)
  let chain : ℕ → S :=
    Nat.rec ⟨[], hroot⟩ (fun _ p => next p)
  have hstep : ∀ n : ℕ, ∃ a : α,
      (chain (n + 1)).val = (chain n).val ++ [a] := by
    intro n
    exact Classical.choose_spec (hnext (chain n))
  have hlength : ∀ n : ℕ, (chain n).val.length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        obtain ⟨a, ha⟩ := hstep n
        rw [ha]
        simp only [List.length_append, List.length_cons,
          List.length_nil, ih]
  have htake : ∀ j k : ℕ, j ≤ k →
      (chain k).val.take j = (chain j).val := by
    intro j k
    induction k generalizing j with
    | zero =>
        intro hj
        have hj0 : j = 0 := by omega
        subst j
        rfl
    | succ k ih =>
        intro hj
        by_cases heq : j = k + 1
        · subst j
          exact List.take_of_length_le (le_of_eq (hlength (k + 1)))
        · have hjk : j ≤ k := by omega
          obtain ⟨a, ha⟩ := hstep k
          rw [ha]
          rw [badWords_take_append_aux (chain k).val [a] j
            (by rw [hlength]; exact hjk)]
          exact ih j hjk
  -- CHECK: WellQuasiOrdered uses the increasing-pair sequence formulation.
  obtain ⟨j, k, hjk, hrel⟩ :=
    hw (fun n => decode (chain n).val)
  obtain ⟨v, hv, _⟩ := (chain k).property 0
  have hjlen : j ≤ (chain k).val.length := by
    rw [hlength]
    omega
  have hklen : k ≤ (chain k).val.length := by
    rw [hlength]
  have tj : ((chain k).val ++ v).take j = (chain j).val :=
    (badWords_take_append_aux (chain k).val v j hjlen).trans
      (htake j k (by omega))
  have tk : ((chain k).val ++ v).take k = (chain k).val :=
    (badWords_take_append_aux (chain k).val v k hklen).trans
      (htake k k (by omega))
  have hnot := hv.2 j k hjk (by
    simp only [List.length_append, hlength]
    omega)
  apply hnot
  rw [tj, tk]
  exact hrel

private theorem prodUniform_walkFacts (g : ProductionTriple A)
    {u v : Vertex d} {p : List (Arc d)} (hp : Walk g.graph u p v) :
    v ∈ g.graph.vertices ∧ ∀ a ∈ p.map Arc.act, a ∈ A := by
  induction hp with
  | nil hu => exact ⟨hu, by simp⟩
  | @cons e p t he h ih =>
      refine ⟨ih.1, ?_⟩
      intro a ha
      change a ∈ e.act :: p.map Arc.act at ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact (g.graph_incidence.2 e he).2.1
      · exact ih.2 a ha'

private theorem prodUniform_walkTake (g : ProductionTriple A)
    {u v : Vertex d} {p : List (Arc d)} (hp : Walk g.graph u p v)
    (j : ℕ) (hj : j ≤ p.length) :
    Walk g.graph u (p.take j)
      ((u :: p.map Arc.dst)[j]'(by
        simp only [List.length_cons, List.length_map]
        omega)) := by
  induction hp generalizing j with
  | nil hu =>
      cases j with
      | zero => exact Walk.nil hu
      | succ j => simp at hj
  | @cons e p t he h ih =>
      cases j with
      | zero => exact Walk.nil (g.graph_incidence.2 e he).1
      | succ j =>
          exact Walk.cons he (ih j (Nat.le_of_succ_le_succ hj))

private theorem prodUniform_readWalk (g : ProductionTriple A)
    {s : Vertex d} {p : List (Arc d)} (hp : Walk g.graph g.special p s) :
    s = projectState g.bounded
      (fun i => (natToInt g.capacity i + (p.map Arc.act).sum i).toNat) := by
  classical
  funext i
  by_cases hi : i ∈ g.bounded
  · obtain ⟨n, hs, hn⟩ := g.walk_coordinates hp i hi
    rw [hs]
    show (n : WithTop ℕ) = (if i ∈ g.bounded then
      (((natToInt g.capacity i + (p.map Arc.act).sum i).toNat : ℕ) : WithTop ℕ) else ⊤)
    rw [if_pos hi, ← hn]
    simp
  · have hs := (prodUniform_walkFacts g hp).1
    change s ∈ g.graph_finite.1.toFinset at hs
    have hm : s ∈ g.states := (Set.Finite.mem_toFinset _).mp hs
    obtain ⟨q, _, heq⟩ := hm
    simpa only [projectState, if_neg hi] using (congrFun heq i).symm

private theorem prodUniform_wordCover {α : Type*} (L : List α) (n : ℕ) :
    ∃ B : List (List α), ∀ w : List α, w.length ≤ n →
      (∀ a ∈ w, a ∈ L) → w ∈ B := by
  induction n with
  | zero =>
      refine ⟨[[]], ?_⟩
      intro w hw _
      cases w with
      | nil => simp
      | cons a t => simp at hw
  | succ n ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨[] :: L.flatMap (fun a => B.map (fun t => a :: t)), ?_⟩
      intro w hw hall
      cases w with
      | nil => simp
      | cons a t =>
          apply List.mem_cons_of_mem
          apply List.mem_flatMap.mpr
          refine ⟨a, hall a (by simp), List.mem_map.mpr ⟨t, ?_, rfl⟩⟩
          exact hB t (Nat.le_of_succ_le_succ hw)
            (fun b hb => hall b (List.mem_cons_of_mem a hb))

/-- Leroux 2012 Corollary 5.12, plan §4. At fixed capacity and projection
the union of the vertex sets across all production triples is finite. -/
theorem states_uniform_finite (A : List (ZVec d)) (c : NVec d)
    (I : Finset (Fin d)) :
    {s : Vertex d | ∃ g : ProductionTriple A,
      g.capacity = c ∧ g.bounded = I ∧ s ∈ g.graph.vertices}.Finite := by
  classical
  let decode : List (ZVec d) → NVec d :=
    fun w i => (natToInt c i + w.sum i).toNat
  let out : List (ZVec d) → Vertex d := fun w => projectState I (decode w)
  have hmono {x y : NVec d} (hxy : x ≤ y) :
      projectState I x ≤ projectState I y := by
    intro i
    by_cases hi : i ∈ I
    · simp only [projectState, if_pos hi]
      have h : x i ≤ y i := hxy i
      exact_mod_cast h
    · simp [projectState, hi]
  obtain ⟨N, hN⟩ := badWords_bounded A (fun x y : NVec d => x ≤ y)
    (nvec_wqo d) decode
  obtain ⟨B, hB⟩ := prodUniform_wordCover A N
  apply (B.map out).finite_toSet.subset
  rintro s ⟨g, hc, hI, hs⟩
  obtain ⟨p, hp, hbad⟩ := g.simple_access hs
  have readWalk {r : List (Arc d)} {t : Vertex d}
      (hr : Walk g.graph g.special r t) : t = out (r.map Arc.act) := by
    simpa only [out, decode, hc, hI] using prodUniform_readWalk g hr
  have hall := (prodUniform_walkFacts g hp).2
  have hlen : (p.map Arc.act).length ≤ N := by
    apply hN (p.map Arc.act) hall
    intro j k hjk hk hle
    have hk' : k ≤ p.length := by simpa only [List.length_map] using hk
    have hj' : j ≤ p.length := by omega
    have hindex {m : ℕ} (hm : m ≤ p.length) :
        m < (g.special :: p.map Arc.dst).length := by
      simp only [List.length_cons, List.length_map]
      omega
    have hpos (m : ℕ) (hm : m ≤ p.length) :
        (g.special :: p.map Arc.dst)[m]'(hindex hm) =
          out ((p.map Arc.act).take m) := by
      simpa only [List.map_take] using
        readWalk (prodUniform_walkTake g hp m hm)
    -- CHECK: List.pairwise_iff_getElem takes the two bounds before the strict comparison.
    apply List.pairwise_iff_getElem.mp hbad j k (hindex hj') (hindex hk') hjk
    rw [hpos j hj', hpos k hk']
    exact hmono hle
  exact List.mem_map.mpr
    ⟨p.map Arc.act, hB _ hlen hall, (readWalk hp).symm⟩

structure ProductionDescription (d : ℕ) where
  graph : ProductionGraph d
  inputSupport : Finset (Fin d)
  outputSupport : Finset (Fin d)

noncomputable def productionDescription (g : ProductionTriple A) :
    ProductionDescription d :=
  ⟨g.graph, Finset.univ.filter (fun i => 0 < g.input i),
    Finset.univ.filter (fun i => 0 < g.output i)⟩

def descriptions (A : List (ZVec d)) (c : NVec d) :
    Set (ProductionDescription d) :=
  {D | ∃ g : ProductionTriple A, g.capacity = c ∧ productionDescription g = D}

/-- Leroux 2012 Corollary 5.12 with the support data used in Corollary
5.16, plan §4. All three fields range over finite families. -/
theorem productionDescriptions_finite (A : List (ZVec d)) (c : NVec d) :
    (descriptions A c).Finite := by
  classical
  let masks := (Finset.univ : Finset (Fin d)).powerset
  have hmasks (J : Finset (Fin d)) : J ∈ masks :=
    Finset.mem_powerset.mpr (fun _ _ => Finset.mem_univ _)
  let V : Finset (Vertex d) :=
    masks.biUnion (fun I => (states_uniform_finite A c I).toFinset)
  have hV (g : ProductionTriple A) (hc : g.capacity = c) :
      g.graph.vertices ⊆ V := by
    intro s hs
    apply Finset.mem_biUnion.mpr
    refine ⟨g.bounded, hmasks _, ?_⟩
    exact (Set.Finite.mem_toFinset (states_uniform_finite A c g.bounded)).mpr
      ⟨g, hc, rfl, hs⟩
  let E : Finset (Arc d) :=
    (V.product (A.toFinset.product V)).image
      (fun z => ⟨z.1, z.2.1, z.2.2⟩)
  have hE (g : ProductionTriple A) (hc : g.capacity = c) :
      g.graph.edges ⊆ E := by
    intro e he
    obtain ⟨hs, ha, ht⟩ := g.graph_incidence.2 e he
    apply Finset.mem_image.mpr
    refine ⟨(e.src, e.act, e.dst), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨hV g hc hs,
      Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ha, hV g hc ht⟩⟩
  let T := V.powerset.product (E.powerset.product (masks.product masks))
  let pack : Finset (Vertex d) × Finset (Arc d) ×
      Finset (Fin d) × Finset (Fin d) → ProductionDescription d :=
    fun z => ⟨⟨z.1, z.2.1⟩, z.2.2.1, z.2.2.2⟩
  apply (T.image pack).finite_toSet.subset
  rintro D ⟨g, hc, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(g.graph.vertices, g.graph.edges,
    (productionDescription g).inputSupport, (productionDescription g).outputSupport),
    ?_, rfl⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (hV g hc),
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (hE g hc),
      Finset.mem_product.mpr ⟨hmasks _, hmasks _⟩⟩⟩

end BvasReach.M4.VAS
