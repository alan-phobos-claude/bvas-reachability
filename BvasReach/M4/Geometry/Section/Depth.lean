import BvasReach.M4.Geometry.Section.Extend
import BvasReach.M4.Amalgamation

/-!
# Bounded branching depth after extension

arXiv:2609.15869, Lemma 4.1 and Claim 3. See `docs/M4.6-plan.md`
§2, step 2, and §4, structural reduction.
-/

namespace BvasReach.M4

open BranchingVAS

variable {d : ℕ} {b : Bvas d}

def Derivation.branchDepth :
    {x : NVec d} → Derivation b x → ℕ
  | _, .leaf _ => 0
  | _, .unary _ _ p _ => p.branchDepth
  | _, .binary _ _ p q _ => (max p.branchDepth q.branchDepth).succ

def IRun.branchDepth (α : IRun b) : ℕ :=
  α.val.2.branchDepth

def DepthReach (b : Bvas d) (k : ℕ) : Set (NVec d) :=
  {x | ∃ α : IRun b, α.tgt = x ∧ α.branchDepth ≤ k}

/-- arXiv:2609.15869, Proof 5.4, plan §2. Forget the depth bound. -/
theorem depthReach_subset_reachSet (b : Bvas d) (k : ℕ) :
    DepthReach b k ⊆ ReachSet b :=
  fun _ ⟨α, ht, _⟩ => mem_reachSet_iff_irun.mpr ⟨α, ht⟩

namespace DepthReduction

def SameTargetSize (α β : IRun b) : Prop :=
  α.tgt = β.tgt ∧ α.size = β.size

/-- Ordered child occurrences with their inherited initialization proofs. -/
def childrenOf :
    {x : NVec d} → (p : Derivation b x) →
      LeavesIn (Initial b) p.src → List (IRun b)
  | _, .leaf _, _ => []
  | _, .unary _ _ p _, h => [⟨⟨_, p⟩, h⟩]
  | _, .binary _ _ p q _, h =>
      let hs := (leavesIn_append (Initial b) p.src q.src).mp h
      [⟨⟨_, p⟩, hs.1⟩, ⟨⟨_, q⟩, hs.2⟩]

def children (α : IRun b) : List (IRun b) :=
  childrenOf α.val.2 α.property

abbrev Slot (α : IRun b) := Fin (children α).length

def child (α : IRun b) (i : Slot α) : IRun b :=
  (children α).get i

noncomputable def outsideCount (F : Finset (NVec d)) (α : IRun b) : ℕ := by
  classical
  exact ((children α).filter fun β => decide (β.tgt ∉ F)).length

def MinimalOutside (F : Finset (NVec d)) (α : IRun b) : Prop :=
  ∀ β : IRun b, SameTargetSize α β → outsideCount F α ≤ outsideCount F β

/-- The paper's `R(α)`. The subrun is taken in an arbitrary representative
of the target-and-size class. -/
noncomputable def support (S : Finset (IRun b)) (α : IRun b) :
    Finset (IRun b) := by
  classical
  exact S.filter fun σ =>
    ∃ β τ : IRun b,
      SameTargetSize α β ∧ Subrun τ.val β.val ∧ IRunEmb σ τ

/-- Claim 3's induction conclusion. The strict bound matters at a binary root. -/
def HasRepresentative (S : Finset (IRun b)) (α : IRun b) : Prop :=
  ∃ η : IRun (extendByReachable b (basisTargets S)),
    η.tgt = α.tgt ∧ η.branchDepth < (support S α).card

/-- arXiv:2609.15869, Lemma 4.1, plan §2. Support depends only on
the target and the number of nodes. -/
theorem support_congr (S : Finset (IRun b)) {α β : IRun b}
    (h : SameTargetSize α β) : support S α = support S β := by
  classical
  obtain ⟨ht, hs⟩ := h
  apply Finset.ext
  intro σ
  simp only [support, Finset.mem_filter]
  simp only [SameTargetSize, ht, hs]

/-- arXiv:2609.15869, Lemma 4.1, plan §2. A basis element below the
whole run witnesses nonempty support. -/
theorem support_nonempty {S : Finset (IRun b)} (hS : IsRunBasis S)
    (α : IRun b) : (support S α).Nonempty := by
  classical
  obtain ⟨σ, hσ, hemb⟩ := hS α
  refine ⟨σ, ?_⟩
  simp only [support, Finset.mem_filter]
  exact ⟨hσ, α, α, ⟨rfl, rfl⟩, subrun_refl α.val, hemb⟩

private theorem depthD1_replace_equivalent_subrun {α β γ : IRun b}
    (h : Subrun α.val β.val) (heq : SameTargetSize α γ) :
    ∃ δ : IRun b, SameTargetSize β δ ∧ Subrun γ.val δ.val := by
  rcases α with ⟨⟨x, p⟩, hp⟩
  rcases β with ⟨⟨y, q⟩, hq⟩
  rcases γ with ⟨⟨z, t⟩, ht⟩
  change x = z ∧ p.size = t.size at heq
  obtain ⟨hx, hs⟩ := heq
  subst z
  change ∃ C : Context b x y, C.plug p = q at h
  obtain ⟨C, hplug⟩ := h
  subst q
  change LeavesIn (Initial b) (C.plug p).src at hq
  have hside : C.SideIn (Initial b) :=
    C.sideIn_of_leavesIn_plug p hq
  refine ⟨⟨⟨y, C.plug t⟩, C.leavesIn_plug hside t ht⟩,
    ⟨rfl, ?_⟩, ⟨C, rfl⟩⟩
  change (C.plug p).size = (C.plug t).size
  rw [C.size_plug p, C.size_plug t, hs]

/-- arXiv:2609.15869, Lemma 4.1, plan §2. Plug an equivalent
representative into the context witnessing the subrun. -/
theorem support_subset_of_subrun (S : Finset (IRun b)) {α β : IRun b}
    (h : Subrun α.val β.val) : support S α ⊆ support S β := by
  classical
  intro σ hσ
  simp only [support, Finset.mem_filter] at hσ ⊢
  obtain ⟨hmem, γ, τ, heq, hτ, hemb⟩ := hσ
  obtain ⟨δ, hβδ, hγδ⟩ := depthD1_replace_equivalent_subrun h heq
  exact ⟨hmem, δ, τ, hβδ, subrun_trans hτ hγδ, hemb⟩

private theorem depthD1_of_mem_childrenOf {x : NVec d}
    (p : Derivation b x) (hp : LeavesIn (Initial b) p.src)
    (γ : IRun b) (hγ : γ ∈ childrenOf p hp) :
    Subrun γ.val ⟨x, p⟩ ∧ γ.size < p.size := by
  cases p with
  | leaf c =>
      simp [childrenOf] at hγ
  | unary r hr p hw =>
      simp only [childrenOf, List.mem_cons, List.not_mem_nil, or_false] at hγ
      subst γ
      refine ⟨subrun_unary, ?_⟩
      change p.size < p.size + 1
      omega
  | binary r hr p q hw =>
      simp only [childrenOf, List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with hleft | hright
      · subst γ
        refine ⟨subrun_left, ?_⟩
        change p.size < p.size + q.size + 1
        omega
      · subst γ
        refine ⟨subrun_right, ?_⟩
        change q.size < p.size + q.size + 1
        omega

/-- arXiv:2609.15869, Lemma 4.1, Claim 3, plan §2. Every indexed
child is an actual subrun and lies within the strong induction hypothesis. -/
theorem child_subrun_size (α : IRun b) (i : Slot α) :
    Subrun (child α i).val α.val ∧ (child α i).size < α.size := by
  exact depthD1_of_mem_childrenOf α.val.2 α.property (child α i)
    (List.get_mem (children α) i)

/-- arXiv:2609.15869, Lemma 4.1, Claim 3, plan §2. Choose a representative
minimizing the number of outside child occurrences. -/
theorem exists_minimal_outside (F : Finset (NVec d)) (α : IRun b) :
    ∃ β : IRun b, SameTargetSize α β ∧ MinimalOutside F β := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ γ : IRun b, SameTargetSize α γ ∧ outsideCount F γ = n
  have hex : ∃ n, P n :=
    ⟨outsideCount F α, α, ⟨rfl, rfl⟩, rfl⟩
  obtain ⟨β, hαβ, hcount⟩ := Nat.find_spec hex
  refine ⟨β, hαβ, ?_⟩
  intro γ hβγ
  have hαγ : SameTargetSize α γ :=
    ⟨hαβ.1.trans hβγ.1, hαβ.2.trans hβγ.2⟩
  rw [hcount]
  exact Nat.find_min' hex (show P (outsideCount F γ) from ⟨γ, hαγ, rfl⟩)

private theorem d2_distinct_slot_data (α : IRun b) (i j : Slot α)
    (hne : i ≠ j) :
    ∃ r ∈ b.binaryRules,
      toZ α.tgt = toZ (child α i).tgt + toZ (child α j).tgt + r ∧
      α.size = (child α i).size + (child α j).size + 1 ∧
      (children α = [child α i, child α j] ∨
       children α = [child α j, child α i]) := by
  rcases α with ⟨⟨w, p⟩, hp⟩
  cases p with
  | leaf c =>
    exact Fin.elim0 (show Fin 0 from i)
  | unary r hr p hw =>
    have hi1 : i.val < 1 := i.isLt
    have hj1 : j.val < 1 := j.isLt
    exact (hne (Fin.ext (by omega))).elim
  | binary r hr p q hw =>
    rcases i with ⟨m, hm⟩
    rcases j with ⟨n, hn⟩
    change m < 2 at hm
    change n < 2 at hn
    have hmn : m ≠ n := fun h => hne (Fin.ext h)
    have horder : (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0) := by
      omega
    rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨r, hr, hw, rfl, Or.inl rfl⟩
    · refine ⟨r, hr, ?_, ?_, Or.inr rfl⟩
      · exact hw.trans (congrArg (fun z : ZVec d => z + r)
          (add_comm (toZ p.rootTarget) (toZ q.rootTarget)))
      · exact congrArg (fun k : ℕ => k + 1) (Nat.add_comm p.size q.size)

private theorem d2_pair_outside_count (F : Finset (NVec d))
    {α u v : IRun b}
    (h : children α = [u, v] ∨ children α = [v, u]) :
    outsideCount F α =
      (if u.tgt ∈ F then 0 else 1) + (if v.tgt ∈ F then 0 else 1) := by
  classical
  rcases h with h | h <;>
    by_cases hu : u.tgt ∈ F <;>
    by_cases hv : v.tgt ∈ F <;>
    simp [outsideCount, h, List.filter_cons, hu, hv]

private theorem d2_recipient_balance {S : Finset (IRun b)}
    {p q σ : IRun b} (hemb : IRunEmb σ q) (hsupp : σ ∈ support S p) :
    ∃ u : IRun b, σ.tgt ∈ basisTargets S ∧
      toZ p.tgt + toZ q.tgt = toZ u.tgt + toZ σ.tgt ∧
      p.size + q.size = u.size + σ.size := by
  classical
  unfold support at hsupp
  obtain ⟨hσS, rep, τ, ⟨ht, hs⟩, hsub, hστ⟩ :=
    Finset.mem_filter.mp hsupp
  obtain ⟨γ, hτγ, _, hat, has⟩ := irun_amalgamation_size hστ hemb
  obtain ⟨u, _, hrt, hrs⟩ :=
    replace_subrun_embedding_size (α := τ) (β := rep) (α' := γ) hsub hτγ
  refine ⟨u, ?_, ?_, ?_⟩
  · unfold basisTargets
    exact Finset.mem_image.mpr ⟨σ, hσS, rfl⟩
  · change toZ σ.tgt + toZ γ.tgt = toZ τ.tgt + toZ q.tgt at hat
    change toZ u.tgt - toZ rep.tgt = toZ γ.tgt - toZ τ.tgt at hrt
    rw [← ht] at hrt
    funext k
    have ha := congrFun hat k
    have hr := congrFun hrt k
    simp only [Pi.add_apply, Pi.sub_apply] at ha hr ⊢
    omega
  · omega

/-- arXiv:2609.15869, Lemmas 3.4 and 4.1, Figure 4, plan §2.
Amalgamate at the witnessed occurrence in the representative of child `i`
and replace child `j` by `σ`. The balances preserve the whole target and size. -/
theorem transfer_to_sibling {S : Finset (IRun b)} (α : IRun b)
    (i j : Slot α) (hne : i ≠ j)
    (hi : (child α i).tgt ∉ basisTargets S)
    (hj : (child α j).tgt ∉ basisTargets S)
    {σ : IRun b} (hemb : IRunEmb σ (child α j))
    (hsupp : σ ∈ support S (child α i)) :
    ∃ β : IRun b, SameTargetSize α β ∧
      outsideCount (basisTargets S) β < outsideCount (basisTargets S) α := by
  classical
  obtain ⟨r, hr, hw, hs, hchildren⟩ := d2_distinct_slot_data α i j hne
  obtain ⟨u, hσF, htargets, hsizes⟩ := d2_recipient_balance hemb hsupp
  have hw' : toZ α.tgt = toZ u.tgt + toZ σ.tgt + r :=
    hw.trans (congrArg (fun z : ZVec d => z + r) htargets)
  let β : IRun b :=
    ⟨⟨α.tgt, .binary r hr u.val.2 σ.val.2 hw'⟩,
      (leavesIn_append (Initial b) u.val.2.src σ.val.2.src).mpr
        ⟨u.property, σ.property⟩⟩
  have hβ : children β = [u, σ] := rfl
  refine ⟨β, ⟨rfl, ?_⟩, ?_⟩
  · change α.size = u.size + σ.size + 1
    exact hs.trans (congrArg (fun k : ℕ => k + 1) hsizes)
  · have hold : outsideCount (basisTargets S) α = 2 := by
      rw [d2_pair_outside_count (basisTargets S) hchildren]
      simp [hi, hj]
    rw [hold, d2_pair_outside_count (basisTargets S) (Or.inl hβ)]
    by_cases hu : u.tgt ∈ basisTargets S <;> simp [hu, hσF]

private theorem d2_other_outside_slot (F : Finset (NVec d)) (α : IRun b)
    (htwo : 2 ≤ outsideCount F α) (i : Slot α) :
    ∃ j : Slot α, i ≠ j ∧ (child α i).tgt ∉ F ∧ (child α j).tgt ∉ F := by
  classical
  have hbound : outsideCount F α ≤ (children α).length := by
    unfold outsideCount
    exact List.length_filter_le _ _
  have hlen : 2 ≤ (children α).length := htwo.trans hbound
  obtain ⟨j, hne⟩ : ∃ j : Slot α, i ≠ j := by
    by_cases hz : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro hij
      have h1 : i.val = 1 := congrArg Fin.val hij
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro hij
      exact hz (congrArg Fin.val hij)
  obtain ⟨_, _, _, _, hchildren⟩ := d2_distinct_slot_data α i j hne
  rw [d2_pair_outside_count F hchildren] at htwo
  refine ⟨j, hne, ?_⟩
  by_cases hi : (child α i).tgt ∈ F
  · by_cases hj : (child α j).tgt ∈ F <;> simp [hi, hj] at htwo
  · refine ⟨hi, ?_⟩
    intro hj
    simp [hi, hj] at htwo

/-- arXiv:2609.15869, Lemma 4.1, Claim 3, plan §2. A basis element
below the other child witnesses strict inclusion at a minimizing binary root. -/
theorem child_support_strict {S : Finset (IRun b)} (hS : IsRunBasis S)
    (α : IRun b) (hm : MinimalOutside (basisTargets S) α)
    (htwo : 2 ≤ outsideCount (basisTargets S) α) (i : Slot α) :
    support S (child α i) ⊂ support S α := by
  classical
  obtain ⟨j, hne, hi, hj⟩ :=
    d2_other_outside_slot (basisTargets S) α htwo i
  obtain ⟨σ, hσS, hemb⟩ := hS (child α j)
  have hparent : σ ∈ support S α := by
    unfold support
    exact Finset.mem_filter.mpr
      ⟨hσS, α, child α j, ⟨rfl, rfl⟩, (child_subrun_size α j).1, hemb⟩
  refine ⟨support_subset_of_subrun S (α := child α i) (β := α)
    (child_subrun_size α i).1, ?_⟩
  intro hback
  obtain ⟨β, heq, hlt⟩ :=
    transfer_to_sibling α i j hne hi hj hemb (hback hparent)
  exact (not_lt_of_ge (hm β heq)) hlt

/-- arXiv:2609.15869, Lemma 4.1, Claim 3, first case, plan §2.
Cut all children in `F` and use the representative of the sole survivor
if there is one. This also handles leaves and fully cut roots. -/
theorem cut_at_most_one {S : Finset (IRun b)} (hS : IsRunBasis S)
    (α : IRun b) (hcount : outsideCount (basisTargets S) α ≤ 1)
    (ih : ∀ i : Slot α, (child α i).tgt ∉ basisTargets S →
      HasRepresentative S (child α i)) :
    HasRepresentative S α := by
  classical
  have seed (h : α.tgt ∈ Initial (extendByReachable b (basisTargets S))) :
      HasRepresentative S α := by
    refine ⟨⟨⟨α.tgt, .leaf α.tgt⟩, ?_⟩, rfl, ?_⟩
    · exact (leavesIn_singleton _ α.tgt).2 h
    · exact Finset.card_pos.mpr (support_nonempty hS α)
  have keep (i : Slot α) (hout : (child α i).tgt ∉ basisTargets S)
      (a : ZVec d) (ha : a ∈ (extendByReachable b (basisTargets S)).unaryRules)
      (hbal : toZ α.tgt = toZ (child α i).tgt + a) :
      HasRepresentative S α := by
    obtain ⟨η, ht, hd⟩ := ih i hout
    have hbal' : toZ α.tgt = toZ η.tgt + a := by
      rw [ht]
      exact hbal
    have hsub := support_subset_of_subrun S (α := child α i) (β := α)
      (child_subrun_size α i).1
    refine ⟨⟨⟨α.tgt, .unary a ha η.val.2 hbal'⟩, η.property⟩, rfl, ?_⟩
    change η.branchDepth < (support S α).card
    exact lt_of_lt_of_le hd (Finset.card_le_card hsub)
  rcases α with ⟨⟨w, p⟩, hinit⟩
  cases p with
  | leaf _ =>
      apply seed
      exact (initial_extend_iff (b := b) (basisTargets S) _).2
        (Or.inl ((leavesIn_singleton (Initial b) _).1 hinit))
  | @unary v w r hr p hw =>
      by_cases hv : v ∈ basisTargets S
      · apply seed
        exact (initial_extend_iff (b := b) (basisTargets S) w).2
          (Or.inr (Or.inl ⟨r, hr, v, hv, hw⟩))
      · exact keep ⟨0, by change 0 < 1; decide⟩ hv r
          ((unary_extend_iff (b := b) (basisTargets S) r).2 (Or.inl hr)) hw
  | @binary x y w r hr p q hw =>
      by_cases hx : x ∈ basisTargets S
      · by_cases hy : y ∈ basisTargets S
        · apply seed
          exact (initial_extend_iff (b := b) (basisTargets S) w).2
            (Or.inr (Or.inr ⟨r, hr, x, hx, y, hy, hw⟩))
        · refine keep ⟨1, by change 1 < 2; decide⟩ hy (r + toZ x) ?_ ?_
          · exact (unary_extend_iff (b := b) (basisTargets S) _).2
              (Or.inr ⟨r, hr, x, hx, rfl⟩)
          · change toZ w = toZ y + (r + toZ x)
            exact hw.trans (by ac_rfl)
      · by_cases hy : y ∈ basisTargets S
        · refine keep ⟨0, by change 0 < 2; decide⟩ hx (r + toZ y) ?_ ?_
          · exact (unary_extend_iff (b := b) (basisTargets S) _).2
              (Or.inr ⟨r, hr, y, hy, rfl⟩)
          · change toZ w = toZ x + (r + toZ y)
            exact hw.trans (by ac_rfl)
        · simp [outsideCount, children, childrenOf, List.filter_cons,
            IRun.tgt, Run.tgt, hx, hy] at hcount <;> omega

/-- arXiv:2609.15869, Lemma 4.1, Claim 3, second case, plan §2.
Strict support decrease at both children pays for the binary root. -/
theorem keep_two {S : Finset (IRun b)} (α : IRun b)
    (htwo : 2 ≤ outsideCount (basisTargets S) α)
    (hstrict : ∀ i : Slot α, support S (child α i) ⊂ support S α)
    (ih : ∀ i : Slot α, HasRepresentative S (child α i)) :
    HasRepresentative S α := by
  classical
  have hlen : 2 ≤ (children α).length := by
    refine le_trans htwo ?_
    unfold outsideCount
    exact List.length_filter_le _ _
  have join (i j : Slot α) (r : ZVec d) (hr : r ∈ b.binaryRules)
      (hbal : toZ α.tgt = toZ (child α i).tgt + toZ (child α j).tgt + r) :
      HasRepresentative S α := by
    obtain ⟨η₁, ht₁, hd₁⟩ := ih i
    obtain ⟨η₂, ht₂, hd₂⟩ := ih j
    have hbal' : toZ α.tgt = toZ η₁.tgt + toZ η₂.tgt + r := by
      rw [ht₁, ht₂]
      exact hbal
    have hr' : r ∈ (extendByReachable b (basisTargets S)).binaryRules := hr
    have hinit :=
      (leavesIn_append (Initial (extendByReachable b (basisTargets S)))
        η₁.val.2.src η₂.val.2.src).2 ⟨η₁.property, η₂.property⟩
    refine ⟨⟨⟨α.tgt, .binary r hr' η₁.val.2 η₂.val.2 hbal'⟩, hinit⟩,
      rfl, ?_⟩
    change (max η₁.branchDepth η₂.branchDepth).succ < (support S α).card
    rcases le_total η₁.branchDepth η₂.branchDepth with h | h
    · rw [max_eq_right h]
      exact lt_of_le_of_lt (Nat.succ_le_of_lt hd₂)
        (Finset.card_lt_card (hstrict j))
    · rw [max_eq_left h]
      exact lt_of_le_of_lt (Nat.succ_le_of_lt hd₁)
        (Finset.card_lt_card (hstrict i))
  rcases α with ⟨⟨w, p⟩, hinit⟩
  cases p with
  | leaf c =>
      change 2 ≤ 0 at hlen
      omega
  | unary r hr p hw =>
      change 2 ≤ 1 at hlen
      omega
  | binary r hr p q hw =>
      exact join ⟨0, by change 0 < 2; decide⟩ ⟨1, by change 1 < 2; decide⟩
        r hr hw

/-- arXiv:2609.15869, Lemma 4.1, Claim 3, plan §2. Strong induction
on size after choosing the minimizing representative at the current size. -/
theorem representative_lt_support {S : Finset (IRun b)} (hS : IsRunBasis S)
    (α : IRun b) : HasRepresentative S α := by
  have bySize (n : ℕ) :
      ∀ γ : IRun b, γ.size = n → HasRepresentative S γ := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro γ hγ
      obtain ⟨β, heq, hmin⟩ := exists_minimal_outside (basisTargets S) γ
      have hβsize : β.size = n := heq.2.symm.trans hγ
      have hchildren (i : Slot β) : HasRepresentative S (child β i) := by
        have hlt : (child β i).size < n := calc
          (child β i).size < β.size := (child_subrun_size β i).2
          _ = n := hβsize
        exact ih (child β i).size hlt (child β i) rfl
      have hβ : HasRepresentative S β := by
        by_cases hone : outsideCount (basisTargets S) β ≤ 1
        · exact cut_at_most_one hS β hone (fun i _ => hchildren i)
        · have htwo : 2 ≤ outsideCount (basisTargets S) β := by omega
          exact keep_two β htwo (child_support_strict hS β hmin htwo) hchildren
      obtain ⟨η, ht, hd⟩ := hβ
      refine ⟨η, ht.trans heq.1.symm, ?_⟩
      rw [support_congr S heq]
      exact hd
  exact bySize α.size α rfl

/-- arXiv:2609.15869, Lemma 4.1, plan §2. The cardinal bound is local
to the basis argument. If the basis is empty, `IsRunBasis` excludes `α`. -/
theorem basis_depth_bound {S : Finset (IRun b)} (hS : IsRunBasis S)
    (α : IRun b) :
    α.tgt ∈ DepthReach (extendByReachable b (basisTargets S)) (S.card - 1) := by
  classical
  obtain ⟨η, ht, hd⟩ := representative_lt_support hS α
  have hcard : (support S α).card ≤ S.card := by
    unfold support
    exact Finset.card_filter_le S _
  exact ⟨η, ht, by omega⟩

end DepthReduction

/-- arXiv:2609.15869, Lemma 4.1 and Proof 5.4, plan §§2, 4.
An existential depth bound for a reachability-preserving extension. -/
theorem exists_bounded_depth_extension (b : Bvas d) :
    ∃ F : Finset (NVec d), ∃ k : ℕ,
      (↑F : Set (NVec d)) ⊆ ReachSet b ∧
      ReachSet b = DepthReach (extendByReachable b F) k := by
  obtain ⟨S, hS⟩ := exists_run_basis b
  have hF := basisTargets_reachable S
  refine ⟨basisTargets S, S.card - 1, hF, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨α, rfl⟩ := mem_reachSet_iff_irun.mp hx
    exact DepthReduction.basis_depth_bound hS α
  · intro x hx
    rw [← reach_extend_eq hF]
    exact depthReach_subset_reachSet (extendByReachable b (basisTargets S)) (S.card - 1) hx

end BvasReach.M4
