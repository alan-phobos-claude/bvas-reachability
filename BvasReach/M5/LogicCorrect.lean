import BvasReach.M5.LogicMachine

namespace BvasReach.M5

private theorem lca_count_expand (s : Sequent) (x : Row (logic s).d)
    (j : Fin (table s).length) :
    (expand s x).count ((table s).get j) = (x j).toNat := by
  let f (k : Fin (table s).length) : Sequent :=
    List.replicate (x k).toNat ((table s).get k)
  have aux (js : List (Fin (table s).length)) :
      (js.flatMap f).count ((table s).get j) = js.count j * (x j).toNat := by
    induction js with
    | nil => simp
    | cons k ks ih =>
      rw [List.flatMap_cons, List.count_append, ih]
      by_cases h : k = j
      · subst k
        simp only [f, List.count_replicate_self, List.count_cons_self,
          Nat.add_mul, Nat.one_mul, Nat.add_comm]
      · have hk : (table s).get k ≠ (table s).get j :=
          fun e => h ((table_distinct s).injective_get e)
        have hz : (f k).count ((table s).get j) = 0 := by
          apply List.count_eq_zero_of_not_mem
          intro hm
          exact hk (List.eq_of_mem_replicate hm).symm
        rw [hz, Nat.zero_add, List.count_cons_of_ne h]
  change ((List.finRange (table s).length).flatMap f).count ((table s).get j) = _
  simpa only [List.count_finRange, Nat.one_mul] using aux (List.finRange (table s).length)

/-- M5.5A, multiset arithmetic for the classical adaptation of Proposition 4.1(2). -/
theorem expand_logicVec (s Γ : Sequent) (hi : Inside (table s) Γ) :
    (expand s (logicVec s Γ)).Perm Γ := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases ha : a ∈ table s
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact (lca_count_expand s (logicVec s Γ) j).trans (Int.toNat_natCast _)
  · have hg : a ∉ Γ := fun hm => ha (hi a hm)
    have he : a ∉ expand s (logicVec s Γ) := by
      intro hm
      unfold expand at hm
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hm
      have e : a = (table s).get j := List.eq_of_mem_replicate hj
      exact ha (List.mem_iff_get.mpr ⟨j, e.symm⟩)
    rw [List.count_eq_zero_of_not_mem he, List.count_eq_zero_of_not_mem hg]

theorem logicVec_expand (s : Sequent) (x : Row (logic s).d) (hx : 0 ≤ x) :
    logicVec s (expand s x) = x := by
  funext j
  change ((expand s x).count ((table s).get j) : ℤ) = x j
  rw [lca_count_expand s x j]
  exact Int.toNat_of_nonneg (hx j)

theorem logicVec_append (s Γ Δ : Sequent) :
    logicVec s (Γ ++ Δ) = logicVec s Γ + logicVec s Δ := by
  funext j
  change ((Γ ++ Δ).count ((table s).get j) : ℤ) =
    (Γ.count ((table s).get j) : ℤ) + (Δ.count ((table s).get j) : ℤ)
  simp only [List.count_append, Int.natCast_add]

abbrev LogicRun (s Γ : Sequent) :=
  Nonempty (ZTree (logic s).sys (logic s).root (logicVec s Γ))

private theorem lca_nonneg (s Γ : Sequent) : 0 ≤ logicVec s Γ := by
  intro j
  exact Int.natCast_nonneg (Γ.count ((table s).get j))

private theorem lca_move {s : Sequent} {B : LogicBlock} (hb : B ∈ logicBlocks s)
    (p q : LogicSlot) (used made Γ : Sequent)
    (ho : LogicOp.move p used made q ∈ B.ops) :
    Nonempty (ZTree (logic s).sys (logicNumber s p) (logicVec s (used ++ Γ))) →
    Nonempty (ZTree (logic s).sys (logicNumber s q) (logicVec s (made ++ Γ))) := by
  rintro ⟨t⟩
  have hop : LogicOp.move p used made q ∈ logicOps s := by
    unfold logicOps
    exact List.mem_flatMap.mpr ⟨B, hb, ho⟩
  have hm := (logic_move_mem s (logicNumber s p) (logicNumber s q)
    (logicVec s made - logicVec s used)).2 ⟨p, used, made, q, hop, rfl, rfl, rfl⟩
  have e : logicVec s (used ++ Γ) + (logicVec s made - logicVec s used) =
      logicVec s (made ++ Γ) := by
    rw [logicVec_append s used Γ, logicVec_append s made Γ]
    funext j
    change (logicVec s used j + logicVec s Γ j) + (logicVec s made j - logicVec s used j) =
      logicVec s made j + logicVec s Γ j
    omega
  rw [← e]
  refine ⟨ZTree.move hm t ?_⟩
  rw [e]
  exact lca_nonneg s (made ++ Γ)

theorem forward_repl (s l Γ : Sequent) (c : Formula)
    (he : LogicBlock.repl l c ∈ logicBlocks s) :
    LogicRun s (l ++ Γ) → LogicRun s (c :: Γ) := by
  intro ht
  have hs := lca_move he .run (.saved l c) l [] Γ (by simp [LogicBlock.ops]) ht
  exact lca_move he (.saved l c) .run [] [c] Γ (by simp [LogicBlock.ops]) hs

theorem forward_tensor (s Γ Δ : Sequent) (a b : Formula)
    (he : LogicBlock.tensor a b ∈ logicBlocks s) :
    LogicRun s (a :: Γ) → LogicRun s (b :: Δ) → LogicRun s (.tens a b :: (Γ ++ Δ)) := by
  intro ha hb
  obtain ⟨tl⟩ := lca_move he .run (.lhs a b) [a] [] Γ (by simp [LogicBlock.ops]) ha
  obtain ⟨tr⟩ := lca_move he .run (.rhs a b) [b] [] Δ (by simp [LogicBlock.ops]) hb
  refine lca_move he (.both a b) .run [] [.tens a b] (Γ ++ Δ) (by simp [LogicBlock.ops]) ?_
  change Nonempty (ZTree (logic s).sys (logicNumber s (.both a b)) (logicVec s (Γ ++ Δ)))
  rw [logicVec_append]
  have hj := (logic_join_mem s (logicNumber s (.lhs a b)) (logicNumber s (.rhs a b))
    (logicNumber s (.both a b))).2 ⟨a, b, he, rfl, rfl, rfl⟩
  exact ⟨ZTree.join hj tl tr⟩

theorem forward_promo (s u : Sequent) (a : Formula)
    (he : LogicBlock.promo a u ∈ logicBlocks s) :
    LogicRun s (a :: u) → LogicRun s (.bang a :: u) := by
  intro ht
  have hz : logicVec s [] = 0 := by
    funext j
    change (([] : Sequent).count ((table s).get j) : ℤ) = 0
    simp
  obtain ⟨tp⟩ := lca_move he .run (.pre a u) (a :: u) [] []
    (by simp [LogicBlock.ops]) (by simpa only [List.append_nil] using ht)
  change ZTree (logic s).sys (logicNumber s (.pre a u)) (logicVec s []) at tp
  rw [hz] at tp
  have hc := (logic_check_mem s (logicNumber s (.pre a u)) (logicNumber s (.doneP a u))).2
    ⟨a, u, he, rfl, rfl⟩
  have hd : Nonempty (ZTree (logic s).sys (logicNumber s (.doneP a u)) (logicVec s [])) := by
    rw [hz]
    exact ⟨ZTree.check hc tp⟩
  have hout := lca_move he (.doneP a u) .run [] (.bang a :: u) [] (by simp [LogicBlock.ops]) hd
  simpa only [List.append_nil] using hout

private theorem lca_block (s : Sequent) (c : Formula) {B : LogicBlock}
    (hc : c ∈ table s) (hb : B ∈ formulaBlocks s c) : B ∈ logicBlocks s := by
  unfold logicBlocks
  exact List.mem_flatMap.mpr ⟨c, hc, hb⟩

private theorem lca_start (s l : Sequent) (hb : LogicBlock.start l ∈ logicBlocks s) :
    LogicRun s l := by
  have hm := (logic_leaf_mem s (logic s).root (logicVec s l)).2 ⟨l, hb, rfl, rfl⟩
  exact ⟨ZTree.leaf hm (lca_nonneg s l)⟩

theorem logic_forward (s Γ : Sequent) (h : Scoped s Γ) :
    Nonempty (ZTree (logic s).sys (logic s).root (logicVec s Γ)) := by
  induction h with
  | initial p hi =>
    apply lca_start s [.atom p true, .atom p false]
    have hn : Formula.atom p false ∈ table s := hi _ (by simp)
    exact lca_block s (.atom p true) (hi _ (by simp)) (by simp [formulaBlocks, hn])
  | @exch Γ Δ _ hp _ ih =>
    have hv : logicVec s Γ = logicVec s Δ := by
      funext j
      exact congrArg (fun n : ℕ => (n : ℤ)) (hp.count ((table s).get j))
    rw [← hv]
    exact ih
  | unitI hi =>
    apply lca_start s [.one]
    exact lca_block s .one (hi _ (by simp)) (by simp [formulaBlocks])
  | @botI Γ hi _ ih =>
    exact forward_repl s [] Γ .bot
      (lca_block s .bot (hi _ (by simp)) (by simp [formulaBlocks])) ih
  | @parrI a b Γ hi _ ih =>
    exact forward_repl s [a, b] Γ (.parr a b)
      (lca_block s (.parr a b) (hi _ (by simp)) (by simp [formulaBlocks])) ih
  | @tensI a b Γ Δ hi _ _ ihl ihr =>
    exact forward_tensor s Γ Δ a b
      (lca_block s (.tens a b) (hi _ (by simp)) (by simp [formulaBlocks])) ihl ihr
  | @derel a Γ hi _ ih =>
    exact forward_repl s [a] Γ (.quest a)
      (lca_block s (.quest a) (hi _ (by simp)) (by simp [formulaBlocks])) ih
  | @weak a Γ hi _ ih =>
    exact forward_repl s [] Γ (.quest a)
      (lca_block s (.quest a) (hi _ (by simp)) (by simp [formulaBlocks])) ih
  | @contr a Γ hi _ ih =>
    exact forward_repl s [.quest a, .quest a] Γ (.quest a)
      (lca_block s (.quest a) (hi _ (by simp)) (by simp [formulaBlocks])) ih
  | @prom a U hi hu _ ih =>
    refine forward_promo s U a (lca_block s (.bang a) (hi _ (by simp)) ?_) ih
    change LogicBlock.promo a U ∈ (interfaces (questTable s)).map (LogicBlock.promo a)
    exact List.mem_map.mpr ⟨U, (mem_interfaces (questTable s) U).2 hu, rfl⟩

/-- M5.5A: interpretation of *all* states at a signed residual row. -/
def slotSpec (s : Sequent) (x : Row (logic s).d) : LogicSlot → Prop
  | .run => Scoped s (expand s x)
  | .saved l _ => Scoped s (l ++ expand s x)
  | .lhs a _ => Scoped s (a :: expand s x)
  | .rhs _ b => Scoped s (b :: expand s x)
  | .both a b => Scoped s (.tens a b :: expand s x)
  | .pre a u => Scoped s ((a :: u) ++ expand s x)
  | .doneP a u => x = 0 ∧ Scoped s (.bang a :: u)

def logicInv (s : Sequent) (q : Fin (logic s).n) (x : Row (logic s).d) : Prop :=
  0 ≤ x ∧ slotSpec s x ((logicLayout s).get q)

/-- One node with already interpreted children; inversion does not recurse on reachability. -/
inductive LogicLayer (s : Sequent) : Fin (logic s).n → Row (logic s).d → Prop where
  | leaf {q x} : (q,x) ∈ (logic s).sys.leaves → 0 ≤ x → LogicLayer s q x
  | move {p u q x} : (p,u,q) ∈ (logic s).sys.moves → logicInv s p x →
      0 ≤ x + u → LogicLayer s q (x + u)
  | join {p r q x y} : (p,r,q) ∈ (logic s).sys.joins →
      logicInv s p x → logicInv s r y → LogicLayer s q (x + y)
  | check {p q} : (p,q) ∈ (logic s).sys.checks → logicInv s p 0 → LogicLayer s q 0

section Layers
variable {s : Sequent} {q : Fin (logic s).n} {x : Row (logic s).d}

private theorem lcb_in_nil (s : Sequent) : Inside (table s) [] := by
  intro a ha
  cases ha

private theorem lcb_in_cons {a : Formula} {l : Sequent}
    (ha : a ∈ table s) (hl : Inside (table s) l) :
    Inside (table s) (a :: l) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact ha
  · exact hl b hb'

private theorem lcb_in_single {a : Formula} (ha : a ∈ table s) :
    Inside (table s) [a] :=
  lcb_in_cons ha (lcb_in_nil s)

private theorem lcb_in_app {l k : Sequent}
    (hl : Inside (table s) l) (hk : Inside (table s) k) :
    Inside (table s) (l ++ k) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hl a h
  · exact hk a h

private theorem lcb_scoped_inside {Γ : Sequent} (d : Scoped s Γ) :
    Inside (table s) Γ := by
  cases d <;> assumption

private theorem lcb_exchange {Γ Δ : Sequent} (hp : Γ.Perm Δ) (d : Scoped s Γ) :
    Scoped s Δ := by
  exact Scoped.exch (fun a ha => lcb_scoped_inside d a (hp.mem_iff.mpr ha)) hp d

private theorem lcb_in_expand (s : Sequent) (z : Row (logic s).d) :
    Inside (table s) (expand s z) := by
  intro a ha
  unfold expand at ha
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ha
  have he : a = (table s).get j := List.eq_of_mem_replicate hj
  exact he.symm ▸ List.get_mem (table s) j

private theorem lcb_canon {Γ : Sequent} (d : Scoped s Γ) :
    Scoped s (expand s (logicVec s Γ)) := by
  exact lcb_exchange (expand_logicVec s Γ (lcb_scoped_inside d)).symm d

private theorem lcb_count_nil (s : Sequent) : countRow s [] = 0 := by
  funext j
  change ((([] : Sequent).count ((table s).get j) : ℤ)) = 0
  simp

private theorem lcb_expand_zero (s : Sequent) : expand s 0 = [] := by
  have h := (expand_logicVec s [] (lcb_in_nil s)).eq_nil
  change expand s (countRow s []) = [] at h
  simpa only [lcb_count_nil] using h

-- A consuming move can be read backwards by putting back the entire used list.
private theorem lcb_take (s l : Sequent) (z : Row (logic s).d)
    (hl : Inside (table s) l) (hn : 0 ≤ z + (countRow s [] - countRow s l))
    (d : Scoped s (expand s z)) :
    Scoped s (l ++ expand s (z + (countRow s [] - countRow s l))) := by
  let w := z + (countRow s [] - countRow s l)
  have he : logicVec s (l ++ expand s w) = z := by
    rw [logicVec_append, logicVec_expand s w hn]
    change countRow s l + (z + (countRow s [] - countRow s l)) = z
    rw [lcb_count_nil]
    funext j
    change countRow s l j + (z j + (0 - countRow s l j)) = z j
    omega
  have hp := expand_logicVec s (l ++ expand s w) (lcb_in_app hl (lcb_in_expand s w))
  rw [he] at hp
  exact lcb_exchange hp d

private theorem lcb_put (s k : Sequent) (z : Row (logic s).d) (hz : 0 ≤ z)
    (d : Scoped s (k ++ expand s z)) :
    Scoped s (expand s (z + (countRow s k - countRow s []))) := by
  have he : logicVec s (k ++ expand s z) = z + (countRow s k - countRow s []) := by
    rw [logicVec_append, logicVec_expand s z hz, lcb_count_nil, sub_zero]
    exact add_comm _ _
  have h := lcb_canon d
  rw [he] at h
  exact h

private theorem lcb_merge {a b : Formula} (z w : Row (logic s).d)
    (hc : Formula.tens a b ∈ table s) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (dl : Scoped s (a :: expand s z)) (dr : Scoped s (b :: expand s w)) :
    Scoped s (.tens a b :: expand s (z + w)) := by
  have hi := lcb_in_app (lcb_in_expand s z) (lcb_in_expand s w)
  have hp := expand_logicVec s (expand s z ++ expand s w) hi
  rw [logicVec_append, logicVec_expand s z hz, logicVec_expand s w hw] at hp
  exact lcb_exchange (List.Perm.cons (.tens a b) hp.symm)
    (Scoped.tensI (lcb_in_cons hc hi) dl dr)

private theorem lcb_sub_self (a : Formula) : a ∈ a.subs := by
  cases a <;> simp [Formula.subs]

-- Logical information supplied by membership in the block generator.
private def lcb_good (s : Sequent) : LogicBlock → Prop
  | .start l => Scoped s l
  | .repl l c => Inside (table s) l ∧
      ∀ Γ : Sequent, Inside (table s) Γ → Scoped s (l ++ Γ) → Scoped s (c :: Γ)
  | .tensor a b => a ∈ table s ∧ b ∈ table s ∧ Formula.tens a b ∈ table s
  | .promo a u => Inside (table s) (a :: u) ∧ Inside (table s) (.bang a :: u) ∧
      u.Sublist (questTable s)

private theorem lcb_block {B : LogicBlock} (hb : B ∈ logicBlocks s) :
    lcb_good s B := by
  change B ∈ (table s).flatMap (formulaBlocks s) at hb
  obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp hb
  cases f with
  | atom p pol =>
      cases pol with
      | false => simp [formulaBlocks] at he
      | true =>
          by_cases hn : Formula.atom p false ∈ table s
          · simp only [formulaBlocks, if_pos hn, List.mem_singleton] at he
            subst B
            exact Scoped.initial p (lcb_in_cons hf (lcb_in_single hn))
          · simp [formulaBlocks, hn] at he
  | one =>
      simp only [formulaBlocks, List.mem_singleton] at he
      subst B
      exact Scoped.unitI (lcb_in_single hf)
  | bot =>
      simp only [formulaBlocks, List.mem_singleton] at he
      subst B
      exact ⟨lcb_in_nil s, fun Γ hΓ d => Scoped.botI (lcb_in_cons hf hΓ) d⟩
  | parr a b =>
      have ha : a ∈ table s := table_subs hf a (by simp [Formula.subs, lcb_sub_self])
      have hb' : b ∈ table s := table_subs hf b (by simp [Formula.subs, lcb_sub_self])
      simp only [formulaBlocks, List.mem_singleton] at he
      subst B
      exact ⟨lcb_in_cons ha (lcb_in_single hb'),
        fun Γ hΓ d => Scoped.parrI (lcb_in_cons hf hΓ) d⟩
  | tens a b =>
      have ha : a ∈ table s := table_subs hf a (by simp [Formula.subs, lcb_sub_self])
      have hb' : b ∈ table s := table_subs hf b (by simp [Formula.subs, lcb_sub_self])
      simp only [formulaBlocks, List.mem_singleton] at he
      subst B
      exact ⟨ha, hb', hf⟩
  | quest a =>
      have ha : a ∈ table s := table_subs hf a (by simp [Formula.subs, lcb_sub_self])
      simp only [formulaBlocks, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with e | e | e <;> subst B
      · exact ⟨lcb_in_single ha, fun Γ hΓ d => Scoped.derel (lcb_in_cons hf hΓ) d⟩
      · exact ⟨lcb_in_nil s, fun Γ hΓ d => Scoped.weak (lcb_in_cons hf hΓ) d⟩
      · exact ⟨lcb_in_cons hf (lcb_in_single hf),
          fun Γ hΓ d => Scoped.contr (lcb_in_cons hf hΓ) d⟩
  | bang a =>
      have ha : a ∈ table s := table_subs hf a (by simp [Formula.subs, lcb_sub_self])
      change B ∈ (interfaces (questTable s)).map (LogicBlock.promo a) at he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      have hs := (mem_interfaces (questTable s) u).mp hu
      have hi : Inside (table s) u := by
        intro c hc
        have hq : c ∈ questTable s := hs.subset hc
        change c ∈ (table s).filter Formula.isQuest at hq
        exact (List.mem_filter.mp hq).1
      exact ⟨lcb_in_cons ha hi, lcb_in_cons hf hi, hs⟩

private theorem lcb_get_run (s : Sequent) :
    (logicLayout s).get (logicNumber s .run) = .run :=
  logicNumber_spec s _ (by simp [logicLayout])

private theorem lcb_get_slot {B : LogicBlock} (hb : B ∈ logicBlocks s)
    {v : LogicSlot} (hv : v ∈ B.slots) :
    (logicLayout s).get (logicNumber s v) = v := by
  apply logicNumber_spec
  change v ∈ LogicSlot.run :: (logicBlocks s).flatMap LogicBlock.slots
  exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨B, hb, hv⟩))

-- State this over a single op so that eliminating list membership substitutes
-- all four fields of a move together.
private def lcb_moveOK (s : Sequent) : LogicOp → Prop
  | .move i l k j =>
      ∀ z : Row (logic s).d, 0 ≤ z →
        slotSpec s z ((logicLayout s).get (logicNumber s i)) →
        0 ≤ z + (countRow s k - countRow s l) →
        slotSpec s (z + (countRow s k - countRow s l))
          ((logicLayout s).get (logicNumber s j))
  | _ => True

private theorem lcb_block_moves {B : LogicBlock} {op : LogicOp}
    (hb : B ∈ logicBlocks s) (hop : op ∈ B.ops) : lcb_moveOK s op := by
  have good := lcb_block hb
  cases B with
  | start l =>
      simp only [LogicBlock.ops, List.mem_singleton] at hop
      subst op
      exact True.intro
  | repl l c =>
      have hs := lcb_get_slot hb (v := .saved l c) (by simp [LogicBlock.slots])
      simp only [LogicBlock.ops, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl
      · intro z _ d hn
        rw [lcb_get_run] at d
        rw [hs]
        exact lcb_take s l z good.1 hn d
      · intro z hz d _
        rw [hs] at d
        rw [lcb_get_run]
        exact lcb_put s [c] z hz (good.2 (expand s z) (lcb_in_expand s z) d)
  | tensor a b =>
      have hl := lcb_get_slot hb (v := .lhs a b) (by simp [LogicBlock.slots])
      have hr := lcb_get_slot hb (v := .rhs a b) (by simp [LogicBlock.slots])
      have hh := lcb_get_slot hb (v := .both a b) (by simp [LogicBlock.slots])
      simp only [LogicBlock.ops, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl | rfl | rfl
      · intro z _ d hn
        rw [lcb_get_run] at d
        rw [hl]
        exact lcb_take s [a] z (lcb_in_single good.1) hn d
      · intro z _ d hn
        rw [lcb_get_run] at d
        rw [hr]
        exact lcb_take s [b] z (lcb_in_single good.2.1) hn d
      · exact True.intro
      · intro z hz d _
        rw [hh] at d
        rw [lcb_get_run]
        exact lcb_put s [.tens a b] z hz d
  | promo a u =>
      have hp := lcb_get_slot hb (v := .pre a u) (by simp [LogicBlock.slots])
      have hd := lcb_get_slot hb (v := .doneP a u) (by simp [LogicBlock.slots])
      simp only [LogicBlock.ops, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl | rfl
      · intro z _ d hn
        rw [lcb_get_run] at d
        rw [hp]
        exact lcb_take s (a :: u) z good.1 hn d
      · exact True.intro
      · intro z hz d _
        rw [hd] at d
        change z = 0 ∧ Scoped s (.bang a :: u) at d
        rw [lcb_get_run]
        apply lcb_put s (.bang a :: u) z hz
        simpa only [d.1, lcb_expand_zero, List.append_nil] using d.2

private theorem lcb_layer (t : LogicLayer s q x) :
    slotSpec s x ((logicLayout s).get q) := by
  cases t with
  | @leaf q z hm _ =>
      obtain ⟨l, hb, rfl, rfl⟩ := (logic_leaf_mem s q z).mp hm
      change slotSpec s (countRow s l) ((logicLayout s).get (logicNumber s .run))
      rw [lcb_get_run]
      exact lcb_canon (s := s) (Γ := l) (lcb_block hb)
  | @move p v q z hm ih hn =>
      obtain ⟨i, l, k, j, ho, rfl, rfl, rfl⟩ := (logic_move_mem s p q v).mp hm
      change LogicOp.move i l k j ∈ (logicBlocks s).flatMap LogicBlock.ops at ho
      obtain ⟨B, hb, hop⟩ := List.mem_flatMap.mp ho
      exact (lcb_block_moves hb hop) z ih.1 ih.2 hn
  | @join p r q z w hm ih₁ ih₂ =>
      obtain ⟨a, b, hb, rfl, rfl, rfl⟩ := (logic_join_mem s p r q).mp hm
      have dl := ih₁.2
      have dr := ih₂.2
      rw [lcb_get_slot hb (v := .lhs a b) (by simp [LogicBlock.slots])] at dl
      rw [lcb_get_slot hb (v := .rhs a b) (by simp [LogicBlock.slots])] at dr
      rw [lcb_get_slot hb (v := .both a b) (by simp [LogicBlock.slots])]
      exact lcb_merge z w (lcb_block hb).2.2 ih₁.1 ih₂.1 dl dr
  | @check p q hm ih =>
      obtain ⟨a, u, hb, rfl, rfl⟩ := (logic_check_mem s p q).mp hm
      have d := ih.2
      rw [lcb_get_slot hb (v := .pre a u) (by simp [LogicBlock.slots])] at d
      change Scoped s ((a :: u) ++ expand s 0) at d
      rw [lcb_expand_zero, List.append_nil] at d
      rw [lcb_get_slot hb (v := .doneP a u) (by simp [LogicBlock.slots])]
      have good := lcb_block hb
      exact ⟨rfl, Scoped.prom good.2.1 good.2.2 d⟩

theorem inv_run (t : LogicLayer s q x) (h : (logicLayout s).get q = .run) :
    Scoped s (expand s x) := by
  have d := lcb_layer t
  rw [h] at d
  exact d

theorem inv_saved (t : LogicLayer s q x) {l c} (h : (logicLayout s).get q = .saved l c) :
    Scoped s (l ++ expand s x) := by
  have d := lcb_layer t
  rw [h] at d
  exact d

theorem inv_lhs (t : LogicLayer s q x) {a b} (h : (logicLayout s).get q = .lhs a b) :
    Scoped s (a :: expand s x) := by
  have d := lcb_layer t
  rw [h] at d
  exact d

theorem inv_rhs (t : LogicLayer s q x) {a b} (h : (logicLayout s).get q = .rhs a b) :
    Scoped s (b :: expand s x) := by
  have d := lcb_layer t
  rw [h] at d
  exact d

theorem inv_both (t : LogicLayer s q x) {a b} (h : (logicLayout s).get q = .both a b) :
    Scoped s (.tens a b :: expand s x) := by
  have d := lcb_layer t
  rw [h] at d
  exact d

theorem inv_pre (t : LogicLayer s q x) {a u} (h : (logicLayout s).get q = .pre a u) :
    Scoped s ((a :: u) ++ expand s x) := by
  have d := lcb_layer t
  rw [h] at d
  exact d

theorem inv_doneP (t : LogicLayer s q x) {a u} (h : (logicLayout s).get q = .doneP a u) :
    x = 0 ∧ Scoped s (.bang a :: u) := by
  have d := lcb_layer t
  rw [h] at d
  exact d

theorem logic_tree_inv (t : ZTree (logic s).sys q x) : logicInv s q x := by
  have step : ∀ {p : Fin (logic s).n} {z : Row (logic s).d},
      LogicLayer s p z → 0 ≤ z → logicInv s p z := by
    intro p z layer hz
    refine ⟨hz, ?_⟩
    cases e : (logicLayout s).get p with
    | run => exact inv_run layer e
    | saved l c => exact inv_saved layer e
    | lhs a b => exact inv_lhs layer e
    | rhs a b => exact inv_rhs layer e
    | both a b => exact inv_both layer e
    | pre a u => exact inv_pre layer e
    | doneP a u => exact inv_doneP layer e
  induction t with
  | leaf hm hz =>
      exact step (.leaf hm hz) hz
  | move hm _ hn ih =>
      exact step (.move hm ih hn) hn
  | join hm tl tr ih₁ ih₂ =>
      exact step (.join hm ih₁ ih₂) (ZTree.join hm tl tr).row_nonneg
  | check hm _ ih =>
      exact step (.check hm ih) (le_refl _)

end Layers

theorem logic_backward (s Γ : Sequent) (h : Inside (table s) Γ) :
    Nonempty (ZTree (logic s).sys (logic s).root (logicVec s Γ)) → Scoped s Γ := by
  rintro ⟨t⟩
  have d := (logic_tree_inv t).2
  change slotSpec s (logicVec s Γ) ((logicLayout s).get (logicNumber s .run)) at d
  rw [lcb_get_run] at d
  exact Scoped.exch h (expand_logicVec s Γ h) d

theorem cf_iff_accept (s : Sequent) : CutFree s ↔ Accept (logic s) :=
  (scoped_at_root s).trans ⟨logic_forward s s, logic_backward s s (inside_self_table s)⟩

end BvasReach.M5
