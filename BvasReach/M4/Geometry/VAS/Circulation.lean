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

/-- Leroux 2012 §5.3, plan §4. Counting a closed walk gives balance and
recovers the displacement of its word. -/
theorem cycle_counts (G : ProductionGraph d) {s : Vertex d}
    {p : List (Arc d)} (hp : Walk G s p s) :
    Balanced G (edgeCount G p) ∧
    ∀ i : Fin d, flowEffect G (fun e => (edgeCount G p e : ℚ)) i =
      (((p.map Arc.act).sum i : ℤ) : ℚ) := by
  sorry

/-- Leroux 2012 §5.3, plan §4. The directed Euler circuit starts at the
specified vertex and uses exactly the given multiplicity of each edge. The
edgeless case at an existing vertex admits the empty circuit. -/
theorem euler_circuit (G : ProductionGraph d) (s : Vertex d)
    (hs : s ∈ G.vertices)
    (hends : ∀ e ∈ G.edges, e.src ∈ G.vertices ∧ e.dst ∈ G.vertices)
    (hconn : StronglyConnected G) (k : EdgeIndex G → ℕ)
    (hk : ∀ e, 0 < k e) (hbal : Balanced G k) :
    ∃ p, Walk G s p s ∧ ∀ e, edgeCount G p e = k e := by
  sorry

/-- Leroux 2012 Lemma 5.14, plan §4. Include the scale-one witness along
with one witness per edge, ensuring a positive divisor with an empty edge set. -/
theorem total_cycle_at_scale (g : ProductionTriple A) :
    ∃ (n : ℕ) (p : List (Arc d)), 0 < n ∧
      Walk g.graph g.special p g.special ∧
      (∀ e : EdgeIndex g.graph, 0 < edgeCount g.graph p e) ∧
      (p.map Arc.act).sum = n • (natToInt g.output - natToInt g.input) := by
  sorry

/-- Leroux 2012 Lemma 5.14, plan §4. Divide total-cycle counts by their
positive scale to certify the triple itself. -/
theorem triple_mem_region (g : ProductionTriple A) :
    Fin.append (fun i => (g.input i : ℚ)) (fun i => (g.output i : ℚ)) ∈
      region (productionDescription g) := by
  sorry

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

/-- Leroux 2012 Lemma 5.15, plan §4. Split a simultaneous intraproduction
at the stock configuration and project each leg separately. -/
theorem reserve_exists (g : ProductionTriple A) : Nonempty (Reserve g) := by
  sorry

/-- Leroux 2012 Lemma 5.15, plan §4. One positive multiplier clears a
finite rational family and dominates prescribed integer costs on its support. -/
theorem scale_above {ι : Type*} [Fintype ι] (q : ι → ℚ) (cost : ι → ℕ)
    (hn : ∀ i, 0 ≤ q i) (hz : ∀ i, q i = 0 → cost i = 0) :
    ∃ (N : ℕ) (k : ι → ℕ), 0 < N ∧
      ∀ i, (N : ℚ) * q i = (k i : ℚ) ∧ cost i ≤ k i := by
  sorry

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
  sorry

/-- Leroux 2012 Lemma 5.15, plan §4. A single stock multiplier covers every
prefix of the chosen circuit. The bounded coordinates follow the walk states. -/
theorem circuit_prefix_reserve (g : ProductionTriple A) (R : Reserve g)
    {p : List (Arc d)} (hp : Walk g.graph g.special p g.special) :
    ∃ m : ℕ, 0 < m ∧ ∀ j ≤ p.length, ∀ i : Fin d,
      0 ≤ natToInt (g.capacity + m • R.stock) i +
        ((p.map Arc.act).take j).sum i := by
  sorry

/-- Leroux 2012 Lemma 5.15, plan §4. Translate the executable middle word
by the remaining inputs and accumulated outputs on each of its `m` copies. -/
theorem pump_residual_circuit (g : ProductionTriple A) (R : Reserve g)
    {p : List (Arc d)} (hp : Walk g.graph g.special p g.special)
    (a b : NVec d) (he : (p.map Arc.act).sum = natToInt b - natToInt a) :
    ∃ m : ℕ, 0 < m ∧
      Executes A (g.capacity + m • (R.stock + a))
        (List.replicate m (p.map Arc.act)).flatten
        (g.capacity + m • (R.stock + b)) := by
  sorry

/-- Leroux 2012 Lemma 5.15, plan §4. Concatenate the repeated access,
residual, and exit words. Return one positive common scale for both endpoints. -/
theorem region_realized (g : ProductionTriple A) {z : Fin (d + d) → ℚ}
    (hz : z ∈ region (productionDescription g)) :
    ∃ (N : ℕ) (x y : NVec d), 0 < N ∧
      (∀ i, (N : ℚ) * z i = ((Fin.append x y i : ℕ) : ℚ)) ∧
      CanReach A (g.capacity + x) (g.capacity + y) := by
  sorry

end BvasReach.M4.VAS
