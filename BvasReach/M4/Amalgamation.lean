import BvasReach.M4.RunOrder

namespace BvasReach.M4

open BranchingVAS

variable {d : ℕ} {b : Bvas d}

/-!
Size-preserving amalgamation.

The two target comparisons in `RunEmb` are both needed. Root comparisons
make the amalgamated root admissible. Comparisons against the whole runs
justify lifting embeddings through the two occurrence contexts.

The replacement lemma below strengthens
`replace_subrun_embedding_size` by retaining the occurrence of the
replacement. Its proof uses the same raised-context construction. Keeping
that occurrence is essential: the replacement need not embed into the
whole resulting run, since its target can exceed the whole target.
-/

private theorem amalgamation_exists_add
    {x y : NVec d} (h : x ≤ y) :
    ∃ a : NVec d, y = x + a := by
  refine ⟨fun i => y i - x i, ?_⟩
  funext i
  have hi : x i ≤ y i := h i
  change y i = x i + (y i - x i)
  omega

private theorem amalgamation_target
    {x y z : NVec d} (hxy : x ≤ y) (hxz : x ≤ z) :
    ∃ t : NVec d,
      y ≤ t ∧ z ≤ t ∧
        toZ x + toZ t = toZ y + toZ z := by
  obtain ⟨a, rfl⟩ := amalgamation_exists_add hxz
  refine ⟨y + a, ?_, ?_, ?_⟩
  · intro i
    change y i ≤ y i + a i
    omega
  · intro i
    have hi : x i ≤ y i := hxy i
    change x i + a i ≤ y i + a i
    omega
  · simp only [toZ_add]
    abel

private theorem amalgamation_le_of_balance
    {x y z t : NVec d}
    (heq : toZ x + toZ t = toZ y + toZ z)
    (hxy : x ≤ y) :
    z ≤ t := by
  intro i
  have hi : x i ≤ y i := hxy i
  have ei := congrFun heq i
  -- CHECK: definitional reduction of `toZ` to coordinatewise coercion.
  change (x i : ℤ) + (t i : ℤ) =
    (y i : ℤ) + (z i : ℤ) at ei
  show z i ≤ t i
  omega

private theorem amalgamation_initialized_subrun
    {ρ σ : Run b} (hsub : Subrun ρ σ)
    (hσ : Initialized σ) :
    Initialized ρ := by
  rcases ρ with ⟨x, p⟩
  rcases σ with ⟨y, q⟩
  change ∃ C : Context b x y, C.plug p = q at hsub
  obtain ⟨C, hC⟩ := hsub
  subst hC
  change LeavesIn (Initial b) p.src
  intro c hc
  apply hσ c
  change c ∈ (C.plug p).src
  rw [Context.src_plug]
  simp only [List.mem_append]
  tauto

/-- Replacement with the inserted occurrence retained explicitly. -/
private theorem amalgamation_replace
    {α β α' : IRun b}
    (hsub : Subrun α.val β.val)
    (hemb : IRunEmb α α') :
    ∃ β' : IRun b,
      IRunEmb β β' ∧
      Subrun α'.val β'.val ∧
      toZ β'.val.tgt - toZ β.val.tgt =
        toZ α'.val.tgt - toZ α.val.tgt ∧
      α.size + β'.size = α'.size + β.size := by
  rcases α with ⟨⟨x, p⟩, hp⟩
  rcases β with ⟨⟨y, q⟩, hq⟩
  rcases α' with ⟨⟨z, p'⟩, hp'⟩
  have hle : x ≤ z :=
    (show RunEmb ⟨x, p⟩ ⟨z, p'⟩ from hemb).tgt_le
  obtain ⟨a, hz⟩ := amalgamation_exists_add hle
  subst z

  -- Fix the context indices before substituting its plugged derivation.
  change ∃ C : Context b x y, C.plug p = q at hsub
  obtain ⟨C, hC⟩ := hsub
  subst q

  have hside : C.SideIn (Initial b) :=
    C.sideIn_of_leavesIn_plug p hq
  let β' : IRun b :=
    ⟨⟨y + a, (C.raise a).plug p'⟩,
      (C.raise a).leavesIn_plug
        ((C.sideIn_raise a (Initial b)).mpr hside) p' hp'⟩

  refine ⟨β', ?_, ?_, ?_, ?_⟩
  · exact C.plug_raise_embedding a p p' hemb
  · exact ⟨C.raise a, rfl⟩
  · change toZ (y + a) - toZ y =
      toZ (x + a) - toZ x
    simp only [toZ_add]
    abel
  · change p.size + ((C.raise a).plug p').size =
      p'.size + (C.plug p).size
    simp only [Context.size_plug, Context.nodeCount_raise]
    omega

/--
The source need not itself be packaged as an initialized run. The two
upper runs supply initialization for every constructed side branch.
-/
private def AmalgamationAt (ρ : Run b) : Prop :=
  ∀ α β : IRun b,
    RunEmb ρ α.val →
    RunEmb ρ β.val →
    ∃ σ : IRun b,
      IRunEmb α σ ∧ IRunEmb β σ ∧
      toZ ρ.tgt + toZ σ.val.tgt =
        toZ α.val.tgt + toZ β.val.tgt ∧
      ρ.size + σ.size = α.size + β.size

/--
Lift amalgamation at the matched roots through both occurrence contexts.
The first replacement inserts the root amalgam into `α`; the second
inserts the resulting run into `β`.
-/
private theorem amalgamation_of_root
    {ρ : Run b}
    (H :
      ∀ α β : IRun b,
        RootMatch RunEmb ρ α.val →
        RootMatch RunEmb ρ β.val →
        ∃ κ : IRun b,
          IRunEmb α κ ∧ IRunEmb β κ ∧
          toZ ρ.tgt + toZ κ.val.tgt =
            toZ α.val.tgt + toZ β.val.tgt ∧
          ρ.size + κ.size = α.size + β.size) :
    AmalgamationAt ρ := by
  intro α β hρα hρβ
  obtain ⟨_, a, hsuba, hmatcha⟩ :=
    (runEmb_iff ρ α.val).mp hρα
  obtain ⟨_, c, hsubc, hmatchc⟩ :=
    (runEmb_iff ρ β.val).mp hρβ

  let aI : IRun b :=
    ⟨a, amalgamation_initialized_subrun hsuba α.property⟩
  let cI : IRun b :=
    ⟨c, amalgamation_initialized_subrun hsubc β.property⟩

  obtain ⟨κ, haκ, hcκ, hκt, hκs⟩ :=
    H aI cI hmatcha hmatchc
  obtain ⟨τ, hατ, hκτ, hτt, hτs⟩ :=
    amalgamation_replace
      (α := aI) (β := α) (α' := κ) hsuba haκ

  have hbalanceτ :
      toZ ρ.tgt + toZ τ.val.tgt =
        toZ α.val.tgt + toZ cI.val.tgt := by
    funext i
    have e₁ := congrFun hκt i
    have e₂ := congrFun hτt i
    simp only [Pi.add_apply, Pi.sub_apply] at e₁ e₂ ⊢
    omega

  have hcτ : IRunEmb cI τ :=
    runEmb_of_subrun hcκ hκτ
      (amalgamation_le_of_balance hbalanceτ hρα.tgt_le)

  obtain ⟨σ, hβσ, hτσ, hσt, hσs⟩ :=
    amalgamation_replace
      (α := cI) (β := β) (α' := τ) hsubc hcτ

  have hbalanceσ :
      toZ ρ.tgt + toZ σ.val.tgt =
        toZ α.val.tgt + toZ β.val.tgt := by
    funext i
    have e₁ := congrFun hbalanceτ i
    have e₂ := congrFun hσt i
    simp only [Pi.add_apply, Pi.sub_apply] at e₁ e₂ ⊢
    omega

  have hασ : IRunEmb α σ :=
    runEmb_of_subrun hατ hτσ
      (amalgamation_le_of_balance
        (hbalanceσ.trans (add_comm _ _)) hρβ.tgt_le)

  refine ⟨σ, hασ, hβσ, hbalanceσ, ?_⟩
  omega

/-!
Explicit inversion lemmas keep the structural induction independent of
the names generated by dependent elimination of two root matches.
-/

private theorem amalgamation_leaf_inv
    {c : NVec d} {α : Run b}
    (h : RootMatch RunEmb ⟨c, .leaf c⟩ α) :
    α = ⟨c, .leaf c⟩ := by
  -- CHECK: dependent elimination through the sigma-indexed `RootMatch`.
  cases h
  rfl

private theorem amalgamation_unary_inv
    {v w : NVec d} {r : ZVec d}
    {hr : r ∈ b.unaryRules}
    {p : Derivation b v}
    {hw : toZ w = toZ v + r}
    {α : Run b}
    (h : RootMatch RunEmb ⟨w, .unary r hr p hw⟩ α) :
    ∃ (v' w' : NVec d) (p' : Derivation b v')
      (hw' : toZ w' = toZ v' + r),
      α = ⟨w', .unary r hr p' hw'⟩ ∧
      w ≤ w' ∧
      RunEmb ⟨v, p⟩ ⟨v', p'⟩ := by
  -- CHECK: dependent elimination through the sigma-indexed `RootMatch`.
  cases h with
  | unary ht hp =>
      exact ⟨_, _, _, _, rfl, ht, hp⟩

private theorem amalgamation_binary_inv
    {v₁ v₂ w : NVec d} {r : ZVec d}
    {hr : r ∈ b.binaryRules}
    {p₁ : Derivation b v₁} {p₂ : Derivation b v₂}
    {hw : toZ w = toZ v₁ + toZ v₂ + r}
    {α : Run b}
    (h : RootMatch RunEmb
      ⟨w, .binary r hr p₁ p₂ hw⟩ α) :
    ∃ (v₁' v₂' w' : NVec d)
      (p₁' : Derivation b v₁') (p₂' : Derivation b v₂')
      (hw' : toZ w' = toZ v₁' + toZ v₂' + r),
      α = ⟨w', .binary r hr p₁' p₂' hw'⟩ ∧
      w ≤ w' ∧
      RunEmb ⟨v₁, p₁⟩ ⟨v₁', p₁'⟩ ∧
      RunEmb ⟨v₂, p₂⟩ ⟨v₂', p₂'⟩ := by
  -- CHECK: dependent elimination through the sigma-indexed `RootMatch`.
  cases h with
  | binary ht h₁ h₂ =>
      exact ⟨_, _, _, _, _, _, rfl, ht, h₁, h₂⟩

private theorem amalgamation_derivation
    {x : NVec d} (p : Derivation b x) :
    AmalgamationAt ⟨x, p⟩ := by
  induction p with
  | leaf c =>
      apply amalgamation_of_root
      intro α β hA hB
      have ha : α.val = ⟨c, .leaf c⟩ :=
        amalgamation_leaf_inv hA
      have hb : β.val = ⟨c, .leaf c⟩ :=
        amalgamation_leaf_inv hB
      have hab : α = β := Subtype.ext (ha.trans hb.symm)
      subst β
      refine ⟨α, irunEmb_refl α, irunEmb_refl α, ?_, ?_⟩
      · simp only [ha]
      · simp only [IRun.size, ha]

  | @unary v w r hr p hw ih =>
      apply amalgamation_of_root
      intro α β hA hB
      rcases α with ⟨α, hα⟩
      rcases β with ⟨β, hβ⟩
      obtain ⟨vA, wA, pA, hwA, rfl, htA, hpA⟩ :=
        amalgamation_unary_inv hA
      obtain ⟨vB, wB, pB, hwB, rfl, htB, hpB⟩ :=
        amalgamation_unary_inv hB

      obtain ⟨s, hAs, hBs, hchild, hsize⟩ :=
        ih
          (⟨⟨vA, pA⟩, hα⟩ : IRun b)
          (⟨⟨vB, pB⟩, hβ⟩ : IRun b)
          hpA hpB
      change toZ v + toZ s.val.tgt =
        toZ vA + toZ vB at hchild
      change p.size + s.val.2.size =
        pA.size + pB.size at hsize

      obtain ⟨t, hAt, hBt, htarget⟩ :=
        amalgamation_target htA htB

      have hrule : toZ t = toZ s.val.tgt + r := by
        funext i
        have e₀ := congrFun hw i
        have eA := congrFun hwA i
        have eB := congrFun hwB i
        have ec := congrFun hchild i
        have et := congrFun htarget i
        simp only [Pi.add_apply] at e₀ eA eB ec et ⊢
        omega

      let q : IRun b :=
        ⟨⟨t, .unary r hr s.val.2 hrule⟩, s.property⟩
      refine ⟨q, ?_, ?_, ?_, ?_⟩
      · exact runEmb_of_rootMatch (.unary hAt hAs)
      · exact runEmb_of_rootMatch (.unary hBt hBs)
      · exact htarget
      · -- CHECK: constructor reduction of `Derivation.size`.
        change (p.size + 1) + (s.val.2.size + 1) =
          (pA.size + 1) + (pB.size + 1)
        omega

  | @binary v₁ v₂ w r hr p₁ p₂ hw ih₁ ih₂ =>
      apply amalgamation_of_root
      intro α β hA hB
      rcases α with ⟨α, hα⟩
      rcases β with ⟨β, hβ⟩
      obtain ⟨vA₁, vA₂, wA, pA₁, pA₂, hwA,
          rfl, htA, hpA₁, hpA₂⟩ :=
        amalgamation_binary_inv hA
      obtain ⟨vB₁, vB₂, wB, pB₁, pB₂, hwB,
          rfl, htB, hpB₁, hpB₂⟩ :=
        amalgamation_binary_inv hB

      have hαsrc :
          LeavesIn (Initial b) (pA₁.src ++ pA₂.src) := hα
      have hβsrc :
          LeavesIn (Initial b) (pB₁.src ++ pB₂.src) := hβ
      obtain ⟨hα₁, hα₂⟩ :=
        (leavesIn_append (Initial b) pA₁.src pA₂.src).mp hαsrc
      obtain ⟨hβ₁, hβ₂⟩ :=
        (leavesIn_append (Initial b) pB₁.src pB₂.src).mp hβsrc

      obtain ⟨s₁, hAs₁, hBs₁, hchild₁, hsize₁⟩ :=
        ih₁
          (⟨⟨vA₁, pA₁⟩, hα₁⟩ : IRun b)
          (⟨⟨vB₁, pB₁⟩, hβ₁⟩ : IRun b)
          hpA₁ hpB₁
      obtain ⟨s₂, hAs₂, hBs₂, hchild₂, hsize₂⟩ :=
        ih₂
          (⟨⟨vA₂, pA₂⟩, hα₂⟩ : IRun b)
          (⟨⟨vB₂, pB₂⟩, hβ₂⟩ : IRun b)
          hpA₂ hpB₂

      change toZ v₁ + toZ s₁.val.tgt =
        toZ vA₁ + toZ vB₁ at hchild₁
      change toZ v₂ + toZ s₂.val.tgt =
        toZ vA₂ + toZ vB₂ at hchild₂
      change p₁.size + s₁.val.2.size =
        pA₁.size + pB₁.size at hsize₁
      change p₂.size + s₂.val.2.size =
        pA₂.size + pB₂.size at hsize₂

      obtain ⟨t, hAt, hBt, htarget⟩ :=
        amalgamation_target htA htB

      have hrule :
          toZ t = toZ s₁.val.tgt + toZ s₂.val.tgt + r := by
        funext i
        have e₀ := congrFun hw i
        have eA := congrFun hwA i
        have eB := congrFun hwB i
        have ec₁ := congrFun hchild₁ i
        have ec₂ := congrFun hchild₂ i
        have et := congrFun htarget i
        simp only [Pi.add_apply] at e₀ eA eB ec₁ ec₂ et ⊢
        omega

      let q : IRun b :=
        ⟨⟨t, .binary r hr s₁.val.2 s₂.val.2 hrule⟩,
          (leavesIn_append
            (Initial b) s₁.val.2.src s₂.val.2.src).mpr
              ⟨s₁.property, s₂.property⟩⟩
      refine ⟨q, ?_, ?_, ?_, ?_⟩
      · exact runEmb_of_rootMatch (.binary hAt hAs₁ hAs₂)
      · exact runEmb_of_rootMatch (.binary hBt hBs₁ hBs₂)
      · exact htarget
      · -- CHECK: constructor reduction of `Derivation.size`.
        change
          (p₁.size + p₂.size + 1) +
              (s₁.val.2.size + s₂.val.2.size + 1) =
            (pA₁.size + pA₂.size + 1) +
              (pB₁.size + pB₂.size + 1)
        omega

/--
Size-preserving amalgamation with an unrestricted common lower run and
initialized upper runs.
-/
theorem run_amalgamation
    {ρ : Run b} {α β : IRun b}
    (hρα : RunEmb ρ α.val) (hρβ : RunEmb ρ β.val) :
    ∃ σ : IRun b,
      IRunEmb α σ ∧ IRunEmb β σ ∧
      toZ ρ.tgt + toZ σ.val.tgt =
        toZ α.val.tgt + toZ β.val.tgt ∧
      ρ.size + σ.size = α.size + β.size := by
  rcases ρ with ⟨x, p⟩
  exact amalgamation_derivation p α β hρα hρβ

/-- Lemma 3.10 / Appendix B, including preservation of node counts. -/
theorem irun_amalgamation
    {ρ α β : IRun b}
    (hρα : IRunEmb ρ α) (hρβ : IRunEmb ρ β) :
    ∃ σ : IRun b,
      IRunEmb α σ ∧ IRunEmb β σ ∧
      toZ ρ.val.tgt + toZ σ.val.tgt =
        toZ α.val.tgt + toZ β.val.tgt ∧
      ρ.size + σ.size = α.size + β.size := by
  exact run_amalgamation (ρ := ρ.val) hρα hρβ

/-- Explicit size-oriented name for downstream use in M4.6. -/
theorem irun_amalgamation_size
    {ρ α β : IRun b}
    (hρα : IRunEmb ρ α) (hρβ : IRunEmb ρ β) :
    ∃ σ : IRun b,
      IRunEmb α σ ∧ IRunEmb β σ ∧
      toZ ρ.val.tgt + toZ σ.val.tgt =
        toZ α.val.tgt + toZ β.val.tgt ∧
      ρ.size + σ.size = α.size + β.size :=
  irun_amalgamation hρα hρβ

end BvasReach.M4
