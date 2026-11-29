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

/-- Leroux 2012 §5.1, plan §4. Intraproductions are periodic. -/
theorem intra_closed (g : ProductionTriple A) :
    0 ∈ g.intra ∧ ∀ ⦃h k⦄, h ∈ g.intra → k ∈ g.intra → h + k ∈ g.intra := by
  sorry

/-- Leroux 2012 Lemma 5.5, plan §4. A whole witnessing run can be shifted
between the entry and exit legs of an intraproduction. -/
theorem visited_add_intra (g : ProductionTriple A) {q h : NVec d}
    (hq : q ∈ g.visited) (hh : h ∈ g.intra) : q + h ∈ g.visited := by
  sorry

/-- Leroux 2012 Lemma 5.6, plan §4. Comparable visited configurations give
an intraproduction dominating their difference. -/
theorem intra_of_comparable (g : ProductionTriple A) {q t : NVec d}
    (hq : q ∈ g.visited) (ht : t ∈ g.visited) (hle : q ≤ t) :
    ∃ h ∈ g.intra, t ≤ q + h := by
  sorry

/-- Leroux 2012 Lemma 5.7, plan §4. One intraproduction grows every
unbounded coordinate and vanishes on all bounded coordinates. -/
theorem simultaneous_growth (g : ProductionTriple A) :
    ∃ h ∈ g.intra, ∀ i, h i = 0 ↔ i ∈ g.bounded := by
  sorry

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
