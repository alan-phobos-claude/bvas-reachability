import BvasReach.M4.Geometry.VAS.Runs
import Mathlib.Order.WithBot

noncomputable section

namespace BvasReach.M4.VAS

variable {d : ℕ} {A : List (ZVec d)}

structure ProductionTriple (A : List (ZVec d)) where
  input : NVec d
  capacity : NVec d
  output : NVec d
  reachable : CanReach A (capacity + input) (capacity + output)

namespace ProductionTriple

variable (g : ProductionTriple A)

def runs : Set (Run A) :=
  {r | ∃ n : ℕ, r.src = g.capacity + n • g.input ∧
    r.dst = g.capacity + n • g.output}

def visited : Set (NVec d) :=
  {q | ∃ n : ℕ, CanReach A (g.capacity + n • g.input) q ∧
    CanReach A q (g.capacity + n • g.output)}

def intra : Set (NVec d) := {h | g.capacity + h ∈ g.visited}

noncomputable def bounded : Finset (Fin d) := by
  classical
  exact Finset.univ.filter (fun i => ∃ b : ℕ, ∀ q ∈ g.visited, q i ≤ b)

private theorem bound_iff {i : Fin d} :
    i ∈ g.bounded ↔ ∃ b : ℕ, ∀ q ∈ g.visited, q i ≤ b := by
  classical
  simp [bounded]

private theorem shiftReach {x y : NVec d} (h : CanReach A x y) (t : NVec d) :
    CanReach A (x + t) (y + t) := by
  obtain ⟨w, hw⟩ := (canReach_iff_executes _ _).1 h
  exact (canReach_iff_executes _ _).2 ⟨w, executes_translate hw t⟩

private theorem insertVisit {q h : NVec d} (hq : q ∈ g.visited) (hh : h ∈ g.intra) :
    q + h ∈ g.visited := by
  obtain ⟨n, a, b⟩ := hq
  obtain ⟨m, u, v⟩ := hh
  refine ⟨m + n, canReach_trans ?_ (shiftReach a h), canReach_trans (shiftReach b h) ?_⟩
  · simpa only [add_nsmul, add_assoc, add_comm, add_left_comm] using shiftReach u (n • g.input)
  · simpa only [add_nsmul, add_assoc, add_comm, add_left_comm] using shiftReach v (n • g.output)

private theorem capacityVisit : g.capacity ∈ g.visited := by
  refine ⟨0, ?_, ?_⟩ <;> simp only [zero_smul, add_zero] <;> exact Relation.ReflTransGen.refl

private def periods : AddSubmonoid (NVec d) where
  carrier := g.intra
  zero_mem' := by change g.capacity + 0 ∈ g.visited; simpa using g.capacityVisit
  add_mem' := by
    intro h k hh hk
    change g.capacity + (h + k) ∈ g.visited
    rw [← add_assoc]
    exact g.insertVisit hh hk

private theorem leScale (n k : ℕ) (hk : k ≠ 0) : n ≤ n * k := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (show 1 ≤ k by omega)

private theorem zeroBound {h : NVec d} (hh : h ∈ g.intra) {i : Fin d}
    (hi : i ∈ g.bounded) : h i = 0 := by
  obtain ⟨b, hb⟩ := g.bound_iff.mp hi
  have hvis : g.capacity + (b + 1) • h ∈ g.visited := g.periods.nsmul_mem hh _
  have small := hb _ hvis
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at small
  by_contra hn
  have large := leScale (b + 1) _ hn
  omega

private theorem comparable {q t : NVec d} (hq : q ∈ g.visited) (ht : t ∈ g.visited)
    (hle : q ≤ t) : ∃ k ∈ g.intra, t ≤ q + k := by
  -- CHECK: exists_add_of_le (pointwise instance)
  obtain ⟨v, rfl⟩ := exists_add_of_le hle
  obtain ⟨m, qin, qout⟩ := hq
  obtain ⟨n, tin, tout⟩ := ht
  let x := m • g.input
  let y := m • g.output
  refine ⟨v + x + y, ⟨n + m, ?_, ?_⟩, ?_⟩
  · apply canReach_trans (y := (q + v) + x)
    · simpa only [x, add_nsmul, add_assoc] using shiftReach tin x
    · simpa only [x, y, add_assoc, add_left_comm, add_comm] using shiftReach qout (v + x)
  · apply canReach_trans (y := (q + v) + y)
    · simpa only [x, y, add_assoc, add_left_comm, add_comm] using shiftReach qin (v + y)
    · simpa only [y, add_nsmul, add_assoc] using shiftReach tout y
  · intro i
    change q i + v i ≤ q i + (v i + x i + y i)
    omega

theorem simultaneous_growth :
    ∃ h ∈ g.intra, ∀ i, h i = 0 ↔ i ∈ g.bounded := by
  classical
  have hw : WellQuasiOrdered (fun x y : g.visited => x.val ≤ y.val) :=
    fun f => nvec_wqo d (fun n => (f n).val)
  obtain ⟨B, basis⟩ := wqo_exists_finset_basis hw
  have one (i : Fin d) : ∃ h : g.periods, h.val i = 0 → i ∈ g.bounded := by
    by_cases ex : ∃ h : g.periods, h.val i ≠ 0
    · obtain ⟨h, hh⟩ := ex
      exact ⟨h, fun hz => (hh hz).elim⟩
    refine ⟨0, fun _ => g.bound_iff.mpr ⟨B.sup (fun u => u.val i), ?_⟩⟩
    intro t ht
    obtain ⟨b, hb, hbt⟩ := basis ⟨t, ht⟩
    obtain ⟨k, hk, hdom⟩ := g.comparable b.property ht hbt
    have hz : k i = 0 := by
      by_contra hn
      exact ex ⟨⟨k, hk⟩, hn⟩
    have h : t i ≤ b.val i + k i := hdom i
    rw [hz, add_zero] at h
    exact h.trans (Finset.le_sup (f := fun u : g.visited => u.val i) hb)
  choose u hu using one
  let v : NVec d := ∑ i, (u i).val
  -- CHECK: AddSubmonoid.sum_mem
  have hv : v ∈ g.periods := g.periods.sum_mem (fun i _ => (u i).property)
  refine ⟨v, hv, fun i => ⟨?_, g.zeroBound hv⟩⟩
  intro hz
  apply hu i
  have h : (u i).val i ≤ v i := by
    dsimp only [v]
    rw [Finset.sum_apply]
    -- CHECK: Finset.single_le_sum
    exact Finset.single_le_sum (fun j _ => Nat.zero_le ((u j).val i)) (Finset.mem_univ i)
  omega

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

inductive Walk (G : ProductionGraph d) :
    Vertex d → List (Arc d) → Vertex d → Prop where
  | nil {s} : s ∈ G.vertices → Walk G s [] s
  | cons {e p t} : e ∈ G.edges → Walk G e.dst p t → Walk G e.src (e :: p) t

def StronglyConnected (G : ProductionGraph d) : Prop :=
  ∀ s ∈ G.vertices, ∀ t ∈ G.vertices, ∃ p, Walk G s p t

def projectedArcs (I : Finset (Fin d)) : NVec d → List (Mark d) → List (Arc d)
  | _, [] => []
  | x, (a, y) :: rest =>
      ⟨projectState I x, a, projectState I y⟩ :: projectedArcs I y rest

namespace ProductionTriple

variable (g : ProductionTriple A)

def special : Vertex d := projectState g.bounded g.capacity

def states : Set (Vertex d) := projectState g.bounded '' g.visited

def transitions : Set (Arc d) :=
  {e | ∃ r ∈ g.runs, e ∈ projectedArcs g.bounded r.src r.marks}

private theorem projectEq {I : Finset (Fin d)} {x y : NVec d} :
    projectState I x = projectState I y ↔ ∀ i ∈ I, x i = y i := by
  constructor
  · intro h i hi
    simpa [projectState, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ I <;> simp [projectState, hi, h]

private abbrev entryAt (n : ℕ) := g.capacity + n • g.input
private abbrev exitAt (n : ℕ) := g.capacity + n • g.output

private theorem scaledRoot (n : ℕ) :
    projectState g.bounded (g.entryAt n) = g.special ∧
    projectState g.bounded (g.exitAt n) = g.special := by
  have root (v : NVec d) (hv : v ∈ g.intra) :
      projectState g.bounded (g.capacity + n • v) = g.special := by
    apply projectEq.mpr
    intro i hi
    rw [Pi.add_apply, g.zeroBound (g.periods.nsmul_mem hv n) hi, add_zero]
  constructor <;> apply root <;> refine ⟨1, ?_, ?_⟩ <;>
    simp only [one_smul] <;> first | exact g.reachable | exact Relation.ReflTransGen.refl

theorem projected_endpoints {r : Run A} (hr : r ∈ g.runs) :
    projectState g.bounded r.src = g.special ∧
    projectState g.bounded r.dst = g.special := by
  obtain ⟨n, hx, hy⟩ := hr
  rw [hx, hy]
  exact g.scaledRoot n

/-- If the lower projection is represented, a comparable visit cannot strictly
increase any retained coordinate. Pump the upper visit before comparing lifts. -/
private theorem rigid {x t : NVec d} (hx : projectState g.bounded x ∈ g.states)
    (ht : t ∈ g.visited) (hle : x ≤ t) : ∀ i ∈ g.bounded, x i = t i := by
  obtain ⟨q, hq, eq⟩ := hx
  obtain ⟨v, hv, zeros⟩ := g.simultaneous_growth
  let m := Finset.univ.sup q
  have lift : q ≤ t + m • v := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ g.bounded
    · have h := projectEq.mp eq i hi
      have h' : x i ≤ t i := hle i
      omega
    · have large := leScale m (v i) (fun hz => hi ((zeros i).1 hz))
      have bound : q i ≤ m := Finset.le_sup (f := q) (Finset.mem_univ i)
      omega
  obtain ⟨k, hk, dom⟩ := g.comparable hq (g.insertVisit ht (g.periods.nsmul_mem hv m)) lift
  intro i hi
  have h : (t + m • v) i ≤ (q + k) i := dom i
  simp only [Pi.add_apply, g.zeroBound hk hi, add_zero] at h
  have hq' := projectEq.mp eq i hi
  have hx' : x i ≤ t i := hle i
  omega

private theorem traceReach {x z : NVec d} {l : List (Mark d)} (t : Trace A x l z) :
    CanReach A x z :=
  (canReach_iff_executes _ _).2 ⟨l.map Prod.fst, l, rfl, t⟩

private theorem asTrace {x z : NVec d} (h : CanReach A x z) : ∃ l, Trace A x l z := by
  obtain ⟨_, l, _, ht⟩ := (canReach_iff_executes _ _).1 h
  exact ⟨l, ht⟩

private abbrev Fits (n : ℕ) (x z : NVec d) :=
  CanReach A (g.entryAt n) x ∧ CanReach A z (g.exitAt n)

private theorem advance {n x y z a} (w : g.Fits n x z) (ha : a ∈ A)
    (hxy : natToInt y = natToInt x + a) : g.Fits n y z :=
  ⟨canReach_trans w.1 (Relation.ReflTransGen.single (show Step A x y from ⟨a, ha, hxy⟩)), w.2⟩

private theorem atStart {n x l z} (w : g.Fits n x z) (ht : Trace A x l z) :
    x ∈ g.visited := ⟨n, w.1, canReach_trans (traceReach ht) w.2⟩

private theorem fitsRun {r : Run A} (hr : r ∈ g.runs) : ∃ n, g.Fits n r.src r.dst := by
  obtain ⟨n, hs, ht⟩ := hr
  refine ⟨n, ?_, ?_⟩
  · rw [hs]; exact Relation.ReflTransGen.refl
  · rw [ht]; exact Relation.ReflTransGen.refl

private theorem headData {x z : NVec d} {m : Mark d} {l} (ht : Trace A x (m :: l) z) :
    m.1 ∈ A ∧ natToInt m.2 = natToInt x + m.1 ∧ Trace A m.2 l z := by
  cases ht with | cons ha he tail => exact ⟨ha, he, tail⟩

/-- Read an embedded suffix backwards. At a retained letter its smaller
destination is already represented. Rigidity makes the destinations equal
on the mask, so cancelling the common letter identifies the sources there. -/
private theorem pullSuffix {p q} (emb : List.SublistForall₂ (MarkLE (d := d)) p q) :
    ∀ {x z X Z n}, Trace A x p z → Trace A X q Z → g.Fits n X Z →
      projectState g.bounded z ∈ g.states → projectState g.bounded x ∈ g.states := by
  induction emb with
  | nil =>
    intro x z X Z n t _ _ hz
    cases t
    exact hz
  | cons_right _ ih =>
    intro x z X Z n t T w hz
    obtain ⟨ha, he, tail⟩ := headData T
    exact ih t tail (g.advance w ha he) hz
  | @cons m M p q hmark _ ih =>
    intro x z X Z n t T w hz
    obtain ⟨_, h, tail⟩ := headData t
    obtain ⟨ha, H, rest⟩ := headData T
    have w' := g.advance w ha H
    have same := g.rigid (ih tail rest w' hz) (g.atStart w' rest) hmark.2
    refine ⟨X, g.atStart w T, projectEq.mpr ?_⟩
    intro i hi
    have h₁ : (m.2 i : ℤ) = (x i : ℤ) + m.1 i := congrFun h i
    have h₂ : (M.2 i : ℤ) = (X i : ℤ) + M.1 i := congrFun H i
    rw [same i hi, (show m.1 = M.1 from hmark.1)] at h₁
    omega

private theorem maskCover (A : List (ZVec d)) (c : NVec d) (I : Finset (Fin d)) :
    ∃ V : Finset (Vertex d), ∀ g : ProductionTriple A,
      g.capacity = c → g.bounded = I → g.states ⊆ ↑V := by
  classical
  let S := {r : Run A | projectState I r.dst = projectState I c}
  have hw : WellQuasiOrdered (fun b r : S => RunLE b.val r.val) :=
    fun f => runLE_wqo A (fun n => (f n).val)
  obtain ⟨B, basis⟩ := wqo_exists_finset_basis hw
  refine ⟨B.image (fun b => projectState I b.val.src), ?_⟩
  intro g hc hI
  subst c
  subst I
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, hin, hout⟩ := hx
  obtain ⟨l, hl⟩ := asTrace hout
  let r : Run A := ⟨x, g.exitAt n, l, hl⟩
  have hr : r ∈ S := (g.scaledRoot n).2
  obtain ⟨b, hb, hbr⟩ := basis ⟨r, hr⟩
  have emb : RunLE b.val r := hbr
  have root : projectState g.bounded b.val.dst ∈ g.states := by
    rw [show projectState g.bounded b.val.dst = g.special from b.property]
    exact ⟨_, g.capacityVisit, rfl⟩
  have fit : g.Fits n r.src r.dst := ⟨hin, Relation.ReflTransGen.refl⟩
  have src := g.pullSuffix emb.2.2 b.val.valid r.valid fit root
  exact Finset.mem_image.mpr
    ⟨b, hb, projectEq.mpr (g.rigid src (show x ∈ g.visited from ⟨n, hin, hout⟩) emb.1)⟩

private def EdgeData (e : Arc d) : Prop :=
  ∃ x ∈ g.visited, ∃ y ∈ g.visited, e.src = projectState g.bounded x ∧
    e.dst = projectState g.bounded y ∧ e.act ∈ A ∧ natToInt y = natToInt x + e.act

private theorem inspectTrace {n x l z} (t : Trace A x l z) :
    g.Fits n x z → ∀ e ∈ projectedArcs g.bounded x l, g.EdgeData e := by
  induction t with
  | nil => simp [projectedArcs]
  | @cons x y z a l ha he tail ih =>
    intro w e hm
    have w' := g.advance w ha he
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, g.atStart w (.cons ha he tail), y, g.atStart w' tail, rfl, rfl, ha, he⟩
    · exact ih w' e hm

private theorem edgeData {e : Arc d} (he : e ∈ g.transitions) : g.EdgeData e := by
  obtain ⟨r, hr, hm⟩ := he
  obtain ⟨_, w⟩ := g.fitsRun hr
  exact g.inspectTrace r.valid w e hm

private theorem incidence {e : Arc d} (he : e ∈ g.transitions) :
    e.src ∈ g.states ∧ e.act ∈ A ∧ e.dst ∈ g.states := by
  obtain ⟨x, hx, y, hy, hs, ht, ha, _⟩ := g.edgeData he
  exact ⟨⟨x, hx, hs.symm⟩, ha, ⟨y, hy, ht.symm⟩⟩

private theorem covers (A : List (ZVec d)) (c : NVec d) :
    ∃ (V : Finset (Vertex d)) (E : Finset (Arc d)), ∀ g : ProductionTriple A,
      g.capacity = c → g.states ⊆ ↑V ∧ g.transitions ⊆ ↑E := by
  classical
  choose C hC using maskCover A c
  let V := Finset.univ.biUnion C
  let E := (V.product (A.toFinset.product V)).image
    (fun p => (⟨p.1, p.2.1, p.2.2⟩ : Arc d))
  refine ⟨V, E, ?_⟩
  intro g hc
  have hv : g.states ⊆ ↑V := by
    intro s hs
    exact Finset.mem_biUnion.mpr ⟨g.bounded, Finset.mem_univ _, hC _ g hc rfl hs⟩
  refine ⟨hv, ?_⟩
  intro e he
  obtain ⟨hs, ha, ht⟩ := g.incidence he
  exact Finset.mem_image.mpr ⟨(e.src, e.act, e.dst), Finset.mem_product.mpr
    ⟨hv hs, Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ha, hv ht⟩⟩, rfl⟩

theorem graph_finite : g.states.Finite ∧ g.transitions.Finite := by
  obtain ⟨V, E, cover⟩ := covers A g.capacity
  obtain ⟨hv, he⟩ := cover g rfl
  exact ⟨V.finite_toSet.subset hv, E.finite_toSet.subset he⟩

noncomputable def graph : ProductionGraph d :=
  ⟨g.graph_finite.1.toFinset, g.graph_finite.2.toFinset⟩

private theorem vertex_iff {s} : s ∈ g.graph.vertices ↔ s ∈ g.states :=
  Set.Finite.mem_toFinset _
private theorem edge_iff {e} : e ∈ g.graph.edges ↔ e ∈ g.transitions :=
  Set.Finite.mem_toFinset _

theorem graph_incidence :
    g.special ∈ g.graph.vertices ∧ ∀ e ∈ g.graph.edges,
      e.src ∈ g.graph.vertices ∧ e.act ∈ A ∧ e.dst ∈ g.graph.vertices := by
  simp only [graph, Set.Finite.mem_toFinset]
  exact ⟨⟨_, g.capacityVisit, rfl⟩, fun _ => g.incidence⟩

private theorem prependEdge (I : Finset (Fin d)) {u x p} (hp : Trace A u p x) :
    ∀ {q z e}, Trace A x q z → e ∈ projectedArcs I x q →
      ∃ l, Trace A u l z ∧ e ∈ projectedArcs I u l := by
  induction hp with
  | nil => exact fun ht he => ⟨_, ht, he⟩
  | cons ha heq _ ih =>
    intro q z e ht he
    obtain ⟨l, hl, hm⟩ := ih ht he
    exact ⟨_, Trace.cons ha heq hl, List.mem_cons_of_mem _ hm⟩

private theorem walkFit {n x l z} (t : Trace A x l z) :
    g.Fits n x z → Walk g.graph (projectState g.bounded x)
      (projectedArcs g.bounded x l) (projectState g.bounded z) := by
  induction t with
  | nil x =>
    intro w
    exact .nil (g.vertex_iff.mpr ⟨x, ⟨n, w.1, w.2⟩, rfl⟩)
  | @cons x y z a l ha he tail ih =>
    intro w
    let e : Arc d := ⟨projectState g.bounded x, a, projectState g.bounded y⟩
    refine Walk.cons (e := e) (g.edge_iff.mpr ?_) (ih (g.advance w ha he))
    obtain ⟨p, hp⟩ := asTrace w.1
    obtain ⟨q, hq⟩ := asTrace (canReach_trans (traceReach tail) w.2)
    have hm : e ∈ projectedArcs g.bounded x ((a, y) :: q) := List.mem_cons.mpr (.inl rfl)
    obtain ⟨ms, hms, hm'⟩ := prependEdge g.bounded hp (Trace.cons ha he hq) hm
    exact ⟨⟨_, _, ms, hms⟩, ⟨n, rfl, rfl⟩, hm'⟩

theorem run_cycle {r : Run A} (hr : r ∈ g.runs) :
    Walk g.graph g.special (projectedArcs g.bounded r.src r.marks) g.special := by
  obtain ⟨hs, ht⟩ := g.projected_endpoints hr
  obtain ⟨_, w⟩ := g.fitsRun hr
  simpa only [hs, ht] using g.walkFit r.valid w

private theorem joinWalk {G : ProductionGraph d} {s t p} (h : Walk G s p t) :
    ∀ {u q}, Walk G t q u → Walk G s (p ++ q) u := by
  induction h with
  | nil => exact fun hq => hq
  | cons he _ ih => exact fun hq => .cons he (ih hq)

theorem graph_connected : StronglyConnected g.graph := by
  have legs {s} (hs : s ∈ g.graph.vertices) :
      (∃ p, Walk g.graph g.special p s) ∧ (∃ q, Walk g.graph s q g.special) := by
    obtain ⟨x, ⟨n, hin, hout⟩, rfl⟩ := g.vertex_iff.mp hs
    obtain ⟨_, hp⟩ := asTrace hin
    obtain ⟨_, hq⟩ := asTrace hout
    have left := g.walkFit hp (n := n) ⟨Relation.ReflTransGen.refl, hout⟩
    have right := g.walkFit hq (n := n) ⟨hin, Relation.ReflTransGen.refl⟩
    rw [(g.scaledRoot n).1] at left
    rw [(g.scaledRoot n).2] at right
    exact ⟨⟨_, left⟩, ⟨_, right⟩⟩
  intro s hs t ht
  obtain ⟨_, hp⟩ := (legs hs).2
  obtain ⟨_, hq⟩ := (legs ht).1
  exact ⟨_, joinWalk hp hq⟩

private theorem walkValue {s t p i} (hi : i ∈ g.bounded) (hp : Walk g.graph s p t) :
    ∀ m : ℕ, s i = (m : WithTop ℕ) → ∃ n : ℕ, t i = (n : WithTop ℕ) ∧
      (n : ℤ) = (m : ℤ) + (p.map Arc.act).sum i := by
  induction hp with
  | nil => exact fun m hm => ⟨m, hm, by simp⟩
  | @cons e p t he _ ih =>
    intro m hm
    obtain ⟨x, _, y, _, hs, ht, _, eq⟩ := g.edgeData (g.edge_iff.mp he)
    have hx : x i = m := by simpa [hs, projectState, hi] using hm
    obtain ⟨n, hn, hsum⟩ := ih (y i) (by simp [ht, projectState, hi])
    have step : (y i : ℤ) = (x i : ℤ) + e.act i := congrFun eq i
    refine ⟨n, hn, ?_⟩
    simp only [List.map_cons, List.sum_cons, Pi.add_apply]
    omega

theorem walk_coordinates {s : Vertex d} {p : List (Arc d)}
    (hp : Walk g.graph g.special p s) :
    ∀ i ∈ g.bounded, ∃ n : ℕ, s i = (n : WithTop ℕ) ∧
      (n : ℤ) = natToInt g.capacity i + (p.map Arc.act).sum i := by
  intro i hi
  exact g.walkValue hi hp (g.capacity i) (by simp [special, projectState, hi])

end ProductionTriple

structure ProductionDescription (d : ℕ) where
  graph : ProductionGraph d
  inputSupport : Finset (Fin d)
  outputSupport : Finset (Fin d)

noncomputable def productionDescription (g : ProductionTriple A) :
    ProductionDescription d :=
  ⟨g.graph, Finset.univ.filter (fun i => 0 < g.input i),
    Finset.univ.filter (fun i => 0 < g.output i)⟩

def descriptions (A : List (ZVec d)) (c : NVec d) : Set (ProductionDescription d) :=
  {D | ∃ g : ProductionTriple A, g.capacity = c ∧ productionDescription g = D}

theorem productionDescriptions_finite (A : List (ZVec d)) (c : NVec d) :
    (descriptions A c).Finite := by
  classical
  obtain ⟨V, E, cover⟩ := ProductionTriple.covers A c
  let T := V.powerset.product (E.powerset.product
    (Finset.univ : Finset (Finset (Fin d) × Finset (Fin d))))
  let pack : Finset (Vertex d) × Finset (Arc d) × Finset (Fin d) × Finset (Fin d) →
      ProductionDescription d := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2.1, p.2.2.2⟩
  apply (T.image pack).finite_toSet.subset
  rintro _ ⟨g, hc, rfl⟩
  obtain ⟨hv, he⟩ := cover g hc
  apply Finset.mem_image.mpr
  refine ⟨(g.graph.vertices, g.graph.edges, (productionDescription g).inputSupport,
    (productionDescription g).outputSupport), ?_, rfl⟩
  apply Finset.mem_product.mpr
  constructor
  · exact Finset.mem_powerset.mpr (fun _ hs => hv (g.vertex_iff.mp hs))
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (fun _ hs => he (g.edge_iff.mp hs)), Finset.mem_univ _⟩

end BvasReach.M4.VAS
