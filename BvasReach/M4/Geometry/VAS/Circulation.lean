import BvasReach.M4.Geometry.VAS.Production
import Mathlib.Algebra.Order.Field.Rat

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

namespace CirculationAux

variable {G : ProductionGraph d} {a b t : Vertex d} {p q : List (Arc d)}

def readFlow (G : ProductionGraph d) (f : EdgeIndex G → ℚ) (w : Arc d → ℚ) :=
  ∑ e, f e * w e.val

def indicator (s x : Vertex d) : ℚ := by classical exact if x = s then 1 else 0

def boundary (s : Vertex d) (e : Arc d) := indicator s e.src - indicator s e.dst

def coord (i : Fin d) (e : Arc d) : ℚ := e.act i

def PathLaw (G : ProductionGraph d) (a b : Vertex d) (f : EdgeIndex G → ℚ) :=
  ∀ s ∈ G.vertices, readFlow G f (boundary s) = indicator s a - indicator s b

theorem balance_iff (G : ProductionGraph d) (a : Vertex d) (f : EdgeIndex G → ℚ) :
    Balanced G f ↔ PathLaw G a a f := by
  classical
  simp only [Balanced, PathLaw, readFlow, boundary, indicator, mul_sub,
    Finset.sum_sub_distrib, sub_self, sub_eq_zero, mul_ite, mul_one, mul_zero]

def counts (G : ProductionGraph d) (p : List (Arc d)) (i : EdgeIndex G) : ℕ := by
  classical exact p.count i.val

def ratCounts {ι : Type*} (k : ι → ℕ) (i : ι) : ℚ := k i

def chip {ι : Type*} (j i : ι) : ℕ := by classical exact if i = j then 1 else 0

theorem counts_cons (c : EdgeIndex G) (p : List (Arc d)) :
    counts G (c.val :: p) = chip c + counts G p := by
  classical
  funext i
  by_cases h : i = c
  · subst i; simp [counts, chip, List.count_cons_self, add_comm]
  · have hn : c.val ≠ i.val := fun he => h (Subtype.ext he.symm)
    -- CHECK: List.count_cons_of_ne
    simp [counts, chip, List.count_cons_of_ne hn, h]

theorem counts_append (G : ProductionGraph d) (p q : List (Arc d)) :
    counts G (p ++ q) = counts G p + counts G q := by
  classical
  funext i
  simp [counts, List.count_append]

theorem read_chip (c : EdgeIndex G) (k : EdgeIndex G → ℕ) (w : Arc d → ℚ) :
    readFlow G (ratCounts (chip c + k)) w = w c.val + readFlow G (ratCounts k) w := by
  classical
  have term (i : EdgeIndex G) : ratCounts (chip c + k) i * w i.val =
      (if i = c then w c.val else 0) + ratCounts k i * w i.val := by
    by_cases h : i = c <;> simp [h, ratCounts, chip, add_mul]
  simp [readFlow, term, Finset.sum_add_distrib]

theorem read_counts (hp : Walk G a p b) (w : Arc d → ℚ) :
    readFlow G (ratCounts (counts G p)) w = (p.map w).sum := by
  induction hp with
  | nil => simp [readFlow, ratCounts, counts]
  | @cons e p t he _ ih =>
    rw [counts_cons (⟨e, he⟩ : EdgeIndex G), read_chip, ih]
    rfl

theorem walk_law (hp : Walk G a p b) : PathLaw G a b (ratCounts (counts G p)) := by
  intro s _
  rw [read_counts hp]
  induction hp with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, boundary]; ring

theorem coord_sum (p : List (Arc d)) (i : Fin d) :
    (p.map (coord i)).sum = (((p.map Arc.act).sum i : ℤ) : ℚ) := by
  induction p with
  | nil => simp
  | cons e p ih => simp [coord, ih, List.sum_cons, Pi.add_apply]

theorem joinWalk (hp : Walk G a p b) : Walk G b q t → Walk G a (p ++ q) t := by
  induction hp with
  | nil => exact id
  | cons he _ ih => exact fun h => .cons he (ih h)

-- Drain at the current start, recording exactly where the residue cannot start.
theorem drain (g : ProductionTriple A) (n : ℕ) :
    ∀ (k : EdgeIndex g.graph → ℕ) (a b : Vertex d), a ∈ g.graph.vertices →
      (∑ i, k i) ≤ n → PathLaw g.graph a b (ratCounts k) →
      ∃ (p : List (Arc d)) (r : EdgeIndex g.graph → ℕ),
        Walk g.graph a p b ∧ k = counts g.graph p + r ∧
        PathLaw g.graph a a (ratCounts r) ∧
        ∀ i, 0 < r i → i.val.src ∉ a :: p.map Arc.dst := by
  classical
  induction n using Nat.strongRecOn
  rename_i n ih
  intro k a b ha hn law
  by_cases out : ∃ c : EdgeIndex g.graph, c.val.src = a ∧ 0 < k c
  · obtain ⟨c, hca, hc⟩ := out
    subst a
    obtain ⟨l, rfl⟩ : ∃ l : EdgeIndex g.graph → ℕ, k = chip c + l := by
      refine ⟨fun i => k i - chip c i, funext fun i => ?_⟩
      by_cases h : i = c <;> simp [chip, h] <;> omega
    have mass : (∑ i, (chip c + l) i) = 1 + ∑ i, l i := by
      have h1 : ∑ i, chip c i = 1 := by
        rw [Finset.sum_eq_single c (fun j _ hj => by simp [chip, hj]) (by simp)]
        simp [chip]
      simp only [Pi.add_apply, Finset.sum_add_distrib, h1]
    have lt : (∑ i, l i) < n := by omega
    obtain ⟨p, r, hp, splitL, balanced, skipP⟩ :=
      ih _ lt l c.val.dst b (g.graph_incidence.2 _ c.property).2.2 le_rfl (by
        intro s hs
        have h := law s hs
        rw [read_chip] at h
        dsimp only [boundary] at h
        linarith)
    have bound : (∑ i, r i) ≤ ∑ i, l i := by
      rw [splitL]
      apply Finset.sum_le_sum
      intro i _
      change r i ≤ counts g.graph p i + r i
      omega
    obtain ⟨q, u, hq, splitR, hu, skipQ⟩ :=
      ih _ lt r c.val.src c.val.src ha bound (by
        intro s hs
        simpa only [sub_self] using balanced s hs)
    refine ⟨q ++ (c.val :: p), u, joinWalk hq (.cons c.property hp), ?_, hu, ?_⟩
    · rw [counts_append, counts_cons c, splitL, splitR]
      ac_rfl
    · intro i hi
      have hr : 0 < r i := by
        rw [splitR]
        change 0 < counts g.graph q i + u i
        omega
      have h₁ := skipP i hr
      have h₂ := skipQ i hi
      simp only [List.map_append, List.map_cons, List.mem_cons, List.mem_append] at h₁ h₂ ⊢
      tauto
  · have dry (i : EdgeIndex g.graph) (h : i.val.src = a) : k i = 0 := by
      by_contra hn
      exact out ⟨i, h, Nat.pos_of_ne_zero hn⟩
    have nonpos : readFlow g.graph (ratCounts k) (boundary a) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      by_cases h : i.val.src = a
      · simp [ratCounts, dry i h]
      · by_cases ht : i.val.dst = a <;> simp [boundary, indicator, ratCounts, h, ht]
    have hab : b = a := by
      by_contra h
      rw [law a ha] at nonpos
      norm_num [indicator, h] at nonpos
    subst b
    refine ⟨[], k, .nil ha, by funext i; simp [counts], law, ?_⟩
    intro i hi
    simpa using (show i.val.src ≠ a from fun h => (ne_of_gt hi) (dry i h))

theorem positiveCircuit (g : ProductionTriple A) (k : EdgeIndex g.graph → ℕ)
    (hk : ∀ i, 0 < k i) (law : PathLaw g.graph g.special g.special (ratCounts k)) :
    ∃ p, Walk g.graph g.special p g.special ∧ counts g.graph p = k := by
  classical
  obtain ⟨p, r, hp, splitK, _, skip⟩ :=
    drain g _ k _ _ g.graph_incidence.1 le_rfl law
  let V := g.special :: p.map Arc.dst
  have dry (i : EdgeIndex g.graph) (h : i.val.src ∈ V) : r i = 0 := by
    by_contra hn
    exact skip i (Nat.pos_of_ne_zero hn) h
  have step (e : Arc d) (he : e ∈ g.graph.edges) (hs : e.src ∈ V) : e.dst ∈ V := by
    let i : EdgeIndex g.graph := ⟨e, he⟩
    have eq := congrFun splitK i
    change k i = counts g.graph p i + r i at eq
    rw [dry i hs, add_zero] at eq
    have pos : 0 < counts g.graph p i := eq ▸ hk i
    -- CHECK: List.count_pos_iff
    have hm : e ∈ p := List.count_pos_iff.mp pos
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, hm, rfl⟩)
  have along {x y : Vertex d} {q : List (Arc d)} (h : Walk g.graph x q y) :
      x ∈ V → y ∈ V := by
    induction h with
    | nil => exact id
    | cons he _ ih => exact fun hs => ih (step _ he hs)
  refine ⟨p, hp, funext fun i => ?_⟩
  obtain ⟨q, hq⟩ := g.graph_connected _ g.graph_incidence.1 _ (g.graph_incidence.2 _ i.2).1
  simpa only [Pi.add_apply, dry i (along hq List.mem_cons_self), add_zero] using
    (congrFun splitK i).symm

def Measured (g : ProductionTriple A) (n : ℕ) (p : List (Arc d)) :=
  Walk g.graph g.special p g.special ∧ ∀ i, (p.map (coord i)).sum =
    (n : ℚ) * ((g.output i : ℚ) - (g.input i : ℚ))

theorem traceDelta (I : Finset (Fin d)) {x y : NVec d} {ms : List (Mark d)}
    (h : Trace A x ms y) :
    natToInt y = natToInt x + ((projectedArcs I x ms).map Arc.act).sum := by
  induction h with
  | nil => simp [projectedArcs]
  | cons _ hstep _ ih =>
    simpa only [projectedArcs, List.map_cons, List.sum_cons, ← add_assoc, ← hstep] using ih

theorem measureRun (g : ProductionTriple A) (r : Run A) (n : ℕ)
    (hs : r.src = g.capacity + n • g.input) (ht : r.dst = g.capacity + n • g.output) :
    Measured g n (projectedArcs g.bounded r.src r.marks) := by
  refine ⟨g.run_cycle (r := r) ⟨n, hs, ht⟩, fun i => ?_⟩
  let delta := ((projectedArcs g.bounded r.src r.marks).map Arc.act).sum
  have h : (r.dst i : ℤ) = (r.src i : ℤ) + delta i := congrFun (traceDelta _ r.valid) i
  rw [ht, hs] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul] at h
  rw [coord_sum]
  exact_mod_cast (show delta i = (n : ℤ) * ((g.output i : ℤ) - (g.input i : ℤ)) by
    rw [mul_sub]; linarith only [h])

theorem measureReach (g : ProductionTriple A) (n : ℕ)
    (h : CanReach A (g.capacity + n • g.input) (g.capacity + n • g.output)) :
    ∃ p, Measured g n p := by
  obtain ⟨_, ms, _, hm⟩ := (canReach_iff_executes _ _).mp h
  exact ⟨_, measureRun g ⟨_, _, ms, hm⟩ n rfl rfl⟩

theorem cover (g : ProductionTriple A) (S : Finset (EdgeIndex g.graph)) :
    ∃ n p, 0 < n ∧ Measured g n p ∧ ∀ e ∈ S, e.val ∈ p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨p, hp⟩ := measureReach g 1 (by simpa using g.reachable)
    exact ⟨1, p, by decide, hp, by simp⟩
  | @insert e S _ ih =>
    obtain ⟨n, p, hn, hp, hall⟩ := ih
    have he : e.val ∈ g.transitions := g.graph_finite.2.mem_toFinset.mp e.property
    obtain ⟨r, ⟨k, hs, ht⟩, hit⟩ := he
    have hq := measureRun g r k hs ht
    refine ⟨n + k, p ++ _, by omega, ⟨joinWalk hp.1 hq.1, fun i => ?_⟩, ?_⟩
    · simp only [List.map_append, List.sum_append, hp.2, hq.2, Nat.cast_add, add_mul]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact List.mem_append.mpr (Or.inr hit)
      · exact List.mem_append.mpr (Or.inl (hall j h))

-- Clear denominators and pay the costs at once, with strict slack on the support.
theorem clearCosts {ι : Type*} [Fintype ι] (q : ι → ℚ) (cost : ι → ℕ)
    (hn : ∀ i, 0 ≤ q i) (hz : ∀ i, q i = 0 → cost i = 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ k : ι → ℕ,
      (∀ i, (N : ℚ) * q i = (cost i : ℚ) + (k i : ℚ)) ∧
      ∀ i, 0 < q i → 0 < k i := by
  classical
  let factor i := (cost i + 1) * (q i).den
  let N := Finset.univ.lcm factor
  -- CHECK: Finset.lcm_ne_zero_iff
  have hN : N ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ =>
    ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (q i).den_pos)
  have localSplit (i : ι) : ∃ k : ℕ, (N : ℚ) * q i = (cost i : ℚ) + k ∧
      (0 < q i → 0 < k) := by
    by_cases hq : q i = 0
    · exact ⟨0, by simp [hq, hz i hq], by simp [hq]⟩
    obtain ⟨t, ht⟩ : factor i ∣ N := Finset.dvd_lcm (f := factor) (Finset.mem_univ i)
    have htpos : 0 < t := Nat.pos_of_ne_zero (fun h => hN (by simpa [h] using ht))
    let a := (q i).num.toNat
    have hZ : (a : ℤ) = (q i).num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hn i))
    have hQ : (a : ℚ) = ((q i).num : ℚ) := by exact_mod_cast hZ
    have ha : 0 < a := by
      have h : (q i).num ≠ 0 := fun h => hq (Rat.num_eq_zero.mp h)
      omega
    let total := (cost i + 1) * (t * a)
    have eq : (N : ℚ) * q i = (total : ℚ) := calc
      _ = ((cost i + 1 : ℕ) : ℚ) * ((t : ℚ) * (((q i).den : ℚ) * q i)) := by
        rw [ht]; simp only [factor, Nat.cast_mul]; ring
      _ = _ := by simp only [total, Nat.cast_mul, hQ, Rat.den_mul_eq_num]
    have bound : cost i + 1 ≤ total := Nat.le_mul_of_pos_right _ (Nat.mul_pos htpos ha)
    refine ⟨total - cost i, eq.trans ?_, fun _ => by omega⟩
    exact_mod_cast (show total = cost i + (total - cost i) by omega)
  choose k eq pos using localSplit
  exact ⟨N, Nat.pos_of_ne_zero hN, k, eq, pos⟩

theorem walkFacts (g : ProductionTriple A) (hp : Walk g.graph a p b) :
    (∀ e ∈ p.map Arc.act, e ∈ A) ∧ ∀ j : ℕ, ∃ u, Walk g.graph a (p.take j) u := by
  induction hp with
  | @nil s hs => exact ⟨by simp, fun j => ⟨s, by simpa using (Walk.nil (G := g.graph) hs)⟩⟩
  | @cons e p t he _ ih =>
    constructor
    · exact List.forall_mem_cons.mpr ⟨(g.graph_incidence.2 e he).2.1, ih.1⟩
    · rintro (_ | j)
      · exact ⟨_, by simpa using (Walk.nil (G := g.graph) (g.graph_incidence.2 e he).1)⟩
      · obtain ⟨u, hu⟩ := ih.2 j
        exact ⟨u, by simpa using Walk.cons he hu⟩

theorem pump (g : ProductionTriple A) (stock a b : NVec d)
    (hz : ∀ i, stock i = 0 ↔ i ∈ g.bounded) (hp : Walk g.graph g.special p g.special)
    (he : ∀ i, (p.map (coord i)).sum = (b i : ℚ) - (a i : ℚ)) :
    ∃ m : ℕ, 0 < m ∧ CanReach A (g.capacity + m • (stock + a))
      (g.capacity + m • (stock + b)) := by
  classical
  let w := p.map Arc.act
  let debt (t : Fin (p.length + 1) × Fin d) := (-((w.take t.1.val).sum t.2)).toNat
  let m := (Finset.univ.sup debt).succ
  let c := g.capacity + m • stock
  obtain ⟨labels, walks⟩ := walkFacts g hp
  have one : Executes A (c + a) w (c + b) := by
    apply (executes_iff_prefixes _ _ _).2
    refine ⟨labels, ?_, ?_⟩
    · funext i
      have h := he i
      rw [coord_sum] at h
      have hi : w.sum i = (b i : ℤ) - (a i : ℤ) := by exact_mod_cast h
      change ((c i + b i : ℕ) : ℤ) = ((c i + a i : ℕ) : ℤ) + w.sum i
      simp only [Nat.cast_add]; omega
    · intro j hj i
      have hj' : j ≤ p.length := by simpa [w] using hj
      change 0 ≤ ((g.capacity i + (m • stock) i + a i : ℕ) : ℤ) + (w.take j).sum i
      simp only [Nat.cast_add]
      by_cases hi : i ∈ g.bounded
      · obtain ⟨u, hu⟩ := walks j
        obtain ⟨n, _, hn⟩ := g.walk_coordinates hu i hi
        have : (n : ℤ) = (g.capacity i : ℤ) + (w.take j).sum i := by
          simpa only [w, List.map_take, natToInt_apply] using hn
        omega
      · let t : Fin (p.length + 1) × Fin d := (⟨j, by omega⟩, i)
        have hd : debt t ≤ m := (Finset.le_sup (f := debt) (Finset.mem_univ t)).trans
          (Nat.le_succ _)
        have pos : 0 < stock i := Nat.pos_of_ne_zero (fun h => hi ((hz i).mp h))
        have : (-((w.take j).sum i)).toNat ≤ (m • stock) i :=
          hd.trans (by simpa only [Pi.smul_apply, smul_eq_mul] using Nat.le_mul_of_pos_right m pos)
        omega
  refine ⟨m, Nat.zero_lt_succ _, (canReach_iff_executes _ _).2
    ⟨(List.replicate m w).flatten, ?_⟩⟩
  simpa only [c, smul_add, add_assoc] using (executes_repeat (c := c) one m)

theorem flank {c x y : NVec d} (h : CanReach A (c + x) (c + y)) (z : NVec d) (m : ℕ) :
    CanReach A (c + m • (x + z)) (c + m • (y + z)) := by
  obtain ⟨w, hw⟩ := (canReach_iff_executes _ _).mp h
  have leg : Executes A (c + (x + z)) w (c + (y + z)) := by
    simpa only [add_assoc] using executes_translate hw z
  exact (canReach_iff_executes _ _).2 ⟨_, executes_repeat (c := c) leg m⟩

end CirculationAux

open CirculationAux

theorem triple_mem_region (g : ProductionTriple A) :
    Fin.append (fun i => (g.input i : ℚ)) (fun i => (g.output i : ℚ)) ∈
      region (productionDescription g) := by
  classical
  obtain ⟨n, p, hn, hp, hall⟩ := cover g Finset.univ
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
  let f := fun e => (n : ℚ)⁻¹ * ratCounts (counts g.graph p) e
  have read (w : Arc d → ℚ) : readFlow g.graph f w = (n : ℚ)⁻¹ * (p.map w).sum := by
    rw [← read_counts hp.1 w]
    simp only [readFlow, f, Finset.mul_sum, mul_assoc]
  refine ⟨(fun i => (g.input i : ℚ)), (fun i => (g.output i : ℚ)), f, rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact ⟨Nat.cast_nonneg _, by simp [productionDescription]⟩
  · intro i; exact ⟨Nat.cast_nonneg _, by simp [productionDescription]⟩
  · intro e
    have h : 0 < counts g.graph p e := List.count_pos_iff.mpr (hall e (Finset.mem_univ _))
    exact mul_pos (inv_pos.mpr hnq) (show (0 : ℚ) < (counts g.graph p e : ℚ) by exact_mod_cast h)
  · apply (balance_iff g.graph g.special f).mpr
    intro s hs
    have h := walk_law hp.1 s hs
    rw [read_counts hp.1] at h
    simp only [read, h, sub_self, mul_zero]
  · intro i
    change _ = readFlow g.graph f (coord i)
    rw [read, hp.2, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnq), one_mul]

theorem region_realized (g : ProductionTriple A) {z : Fin (d + d) → ℚ}
    (hz : z ∈ region (productionDescription g)) :
    ∃ (N : ℕ) (x y : NVec d), 0 < N ∧
      (∀ i, (N : ℚ) * z i = ((Fin.append x y i : ℕ) : ℚ)) ∧
      CanReach A (g.capacity + x) (g.capacity + y) := by
  classical
  rcases hz with ⟨u, v, f, rfl, hu, hv, hf, hb, he⟩
  obtain ⟨stock, ⟨t, hin, hout⟩, hstock⟩ := g.simultaneous_growth
  -- Only the scale of the stock visit matters. Pay for it with any projected
  -- run at that scale; its edges need not be the edges of the access legs.
  obtain ⟨p, hp⟩ := measureReach g t (canReach_trans hin hout)
  let x := t • g.input
  let y := t • g.output
  let q : (Fin d ⊕ (Fin d ⊕ EdgeIndex g.graph)) → ℚ := Sum.elim u (Sum.elim v f)
  let cost := Sum.elim x (Sum.elim y (counts g.graph p))
  have zeroCost {w : Fin d → ℚ} {s : NVec d} (i : Fin d)
      (h : 0 < w i ↔ 0 < s i) (hw : w i = 0) : (t • s) i = 0 := by
    have hn : ¬ 0 < s i := fun hs => (ne_of_gt (h.mpr hs)) hw
    have hs : s i = 0 := by omega
    simp [Pi.smul_apply, hs]
  obtain ⟨N, hN, l, splitL, pos⟩ := clearCosts q cost (by
    rintro (i | i | e)
    · exact (hu i).1
    · exact (hv i).1
    · exact (hf e).le) (by
    rintro (i | i | e) h
    · exact zeroCost (w := u) i (by simpa [productionDescription] using (hu i).2) h
    · exact zeroCost (w := v) i (by simpa [productionDescription] using (hv i).2) h
    · exact ((ne_of_gt (hf e)) h).elim)
  let a : NVec d := fun i => l (.inl i)
  let b : NVec d := fun i => l (.inr (.inl i))
  let k : EdgeIndex g.graph → ℕ := fun e => l (.inr (.inr e))
  have left (i) : (N : ℚ) * u i = (x i : ℚ) + (a i : ℚ) := splitL (.inl i)
  have right (i) : (N : ℚ) * v i = (y i : ℚ) + (b i : ℚ) := splitL (.inr (.inl i))
  have split (w : Arc d → ℚ) : (N : ℚ) * readFlow g.graph f w =
      (p.map w).sum + readFlow g.graph (ratCounts k) w := by
    rw [← read_counts hp.1]
    unfold readFlow
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have h : (N : ℚ) * f e = ratCounts (counts g.graph p) e + ratCounts k e :=
      splitL (.inr (.inr e))
    rw [← mul_assoc, h, add_mul]
  obtain ⟨s, hs, hcount⟩ := positiveCircuit g k (fun e => pos (.inr (.inr e)) (hf e)) (by
    intro j hj
    have old := walk_law hp.1 j hj
    rw [read_counts hp.1] at old
    have law := (balance_iff g.graph g.special f).mp hb j hj
    simpa only [law, old, sub_self, mul_zero, zero_add] using (split (boundary j)).symm)
  obtain ⟨m, hm, mid⟩ := pump g stock a b hstock hs (by
    intro i
    rw [← read_counts hs, hcount]
    have h := split (coord i)
    change ∀ i, v i - u i = readFlow g.graph f (coord i) at he
    rw [← he, mul_sub, right, left, hp.2, mul_sub] at h
    simp only [x, y, Pi.smul_apply, smul_eq_mul, Nat.cast_mul] at h
    linarith only [h])
  refine ⟨m * N, m • (x + a), m • (y + b), Nat.mul_pos hm hN, ?_,
    canReach_trans (flank hin a m) (canReach_trans mid (flank hout b m))⟩
  refine Fin.addCases (m := d) (n := d) ?_ ?_ <;> intro i
  · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Nat.cast_mul, Nat.cast_add, mul_assoc, left]
  · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Nat.cast_mul, Nat.cast_add, mul_assoc, right]

end BvasReach.M4.VAS
