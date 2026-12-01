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

/-- Leroux 2012 §5.2, plan §4. Coordinate bounds give finite vertex sets,
and the finite action alphabet then gives finite transition sets. -/
theorem graph_finite (g : ProductionTriple A) :
    g.states.Finite ∧ g.transitions.Finite := by
  sorry

noncomputable def graph (g : ProductionTriple A) : ProductionGraph d :=
  ⟨g.graph_finite.1.toFinset, g.graph_finite.2.toFinset⟩

/-- Leroux 2012 §5.2, plan §4. The root exists even with no transitions.
Every recorded transition has endpoints in the graph and an allowed label. -/
theorem graph_incidence (g : ProductionTriple A) :
    g.special ∈ g.graph.vertices ∧ ∀ e ∈ g.graph.edges,
      e.src ∈ g.graph.vertices ∧ e.act ∈ A ∧ e.dst ∈ g.graph.vertices := by
  sorry

/-- Leroux 2012 Corollary 5.9, plan §4. Both endpoints project to the
special state for every scale, including scale zero. -/
theorem projected_endpoints (g : ProductionTriple A) {r : Run A}
    (hr : r ∈ g.runs) :
    projectState g.bounded r.src = g.special ∧
    projectState g.bounded r.dst = g.special := by
  sorry

/-- Leroux 2012 Corollaries 5.9–5.10, plan §4. Projection preserves the
entire labelled run as a closed walk. -/
theorem run_cycle (g : ProductionTriple A) {r : Run A} (hr : r ∈ g.runs) :
    Walk g.graph g.special (projectedArcs g.bounded r.src r.marks) g.special := by
  sorry

/-- Leroux 2012 Corollary 5.10, plan §4. Split a projected run at a visit. -/
theorem graph_connected (g : ProductionTriple A) : StronglyConnected g.graph := by
  sorry

/-- Leroux 2012 Corollary 5.11, plan §4. Distinct states of one graph
are incomparable in the canonical vertex type. -/
theorem states_antichain (g : ProductionTriple A) {s t : Vertex d}
    (hs : s ∈ g.graph.vertices) (ht : t ∈ g.graph.vertices) (hle : s ≤ t) :
    s = t := by
  sorry

/-- Leroux 2012 Corollary 5.12, plan §4. Erasing loops gives an access
walk whose sequence of vertices is bad for the coordinate order. -/
theorem simple_access (g : ProductionTriple A) {s : Vertex d}
    (hs : s ∈ g.graph.vertices) :
    ∃ p, Walk g.graph g.special p s ∧
      (g.special :: p.map Arc.dst).Pairwise (fun x y => ¬ x ≤ y) := by
  sorry

/-- Leroux 2012 Corollary 5.12 and Lemma 5.15, plan §4. A word started at
the special state determines every bounded coordinate, with its signed sum. -/
theorem walk_coordinates (g : ProductionTriple A) {s : Vertex d}
    {p : List (Arc d)} (hp : Walk g.graph g.special p s) :
    ∀ i ∈ g.bounded, ∃ n : ℕ, s i = (n : WithTop ℕ) ∧
      (n : ℤ) = natToInt g.capacity i + (p.map Arc.act).sum i := by
  sorry

end ProductionTriple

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
  sorry

/-- Leroux 2012 Corollary 5.12, plan §4. At fixed capacity and projection
the union of the vertex sets across all production triples is finite. -/
theorem states_uniform_finite (A : List (ZVec d)) (c : NVec d)
    (I : Finset (Fin d)) :
    {s : Vertex d | ∃ g : ProductionTriple A,
      g.capacity = c ∧ g.bounded = I ∧ s ∈ g.graph.vertices}.Finite := by
  sorry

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
  sorry

end BvasReach.M4.VAS
