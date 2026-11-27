import BvasReach.Reduction

/-!
# Inductive invariants, Theorem 3.3, and separators from a checker

This file splits `Separators` (M2) into its two genuinely different ingredients:

* **M3**, a `Checker`: codes for subsets of `ℕ^d` such that every semilinear set has a code (in
  Mathlib's sense, `IsSemilinearSet`), together with a computable test of "this code denotes an
  inductive invariant that excludes the target".
* **M4**, `Theorem33`: the specialisation of Theorem 3.3 of Bizière–Leroux–Sutre
  (arXiv:2607.09558). Every unreachable target is excluded by a semilinear inductive invariant.

`separators_of_checker` combines them. Soundness (`mem_of_reachable`) is proved here.

The intended `Checker` uses Presburger formulas as codes. Mathlib's
`FirstOrder.Language.presburger.definable_iff_isSemilinearSet` (Ginsburg–Spanier) gives
representability, and the test reduces to deciding Presburger sentences, which Mathlib does not
yet do.
-/

namespace BvasReach

open BranchingVAS

variable {d : ℕ}

/-- A natural-number vector viewed in `ℤ^d`. -/
def toZ (v : Fin d → ℕ) : Fin d → ℤ := fun i => (v i : ℤ)

/-- A nonnegative integer vector viewed in `ℕ^d`. -/
def toN (v : Fin d → ℤ) : Fin d → ℕ := fun i => (v i).toNat

theorem toZ_toN {v : Fin d → ℤ} (hv : 0 ≤ v) : toZ (toN v) = v := by
  funext i
  exact Int.toNat_of_nonneg (hv i)

/-- `I ⊆ ℕ^d` is an inductive invariant of `b`: it contains the nonnegative axioms and is closed
under every rule application whose result is nonnegative. -/
def IsInductive (b : Bvas d) (I : Set (Fin d → ℕ)) : Prop :=
  (∀ a ∈ b.axioms, ∀ w, toZ w = a → w ∈ I) ∧
  (∀ v ∈ I, ∀ r ∈ b.unaryRules, ∀ w, toZ w = toZ v + r → w ∈ I) ∧
  (∀ v₁ ∈ I, ∀ v₂ ∈ I, ∀ r ∈ b.binaryRules, ∀ w, toZ w = toZ v₁ + toZ v₂ + r → w ∈ I)

/-- **Soundness of invariants.** Every reachable configuration lies in every inductive
invariant. -/
theorem mem_of_reachable {b : Bvas d} {I : Set (Fin d → ℕ)} (hI : IsInductive b I)
    {t : Fin d → ℤ} (ht : b.Reachable t) : ∃ w ∈ I, toZ w = t := by
  induction ht with
  | base hmem hcfg =>
    exact ⟨_, hI.1 _ hmem _ (toZ_toN hcfg), toZ_toN hcfg⟩
  | unary _ hr hcfg hw ih =>
    obtain ⟨u, hu, rfl⟩ := ih
    subst hw
    exact ⟨_, hI.2.1 u hu _ hr _ (toZ_toN hcfg), toZ_toN hcfg⟩
  | binary _ _ hr hcfg hw ih₁ ih₂ =>
    obtain ⟨u₁, hu₁, rfl⟩ := ih₁
    obtain ⟨u₂, hu₂, rfl⟩ := ih₂
    subst hw
    exact ⟨_, hI.2.2 u₁ hu₁ u₂ hu₂ _ hr _ (toZ_toN hcfg), toZ_toN hcfg⟩

/-- **Theorem 3.3** of Bizière–Leroux–Sutre, specialised to a single target: every unreachable
target is excluded by a semilinear inductive invariant. This is milestone M4. -/
def Theorem33 : Prop :=
  ∀ (d : ℕ) (b : Bvas d) (t : Fin d → ℤ), ¬ b.Reachable t →
    ∃ I : Set (Fin d → ℕ), IsSemilinearSet I ∧ IsInductive b I ∧ ∀ w ∈ I, toZ w ≠ t

/-- **M3's deliverable.** Codes for subsets of `ℕ^d` that can represent every semilinear set,
with a computable and correct separator test. -/
structure Checker where
  /-- Codes, for example Presburger formulas. -/
  Code : Type
  [prim : Primcodable Code]
  /-- The subset of `ℕ^d` denoted by a code. -/
  denote : (d : ℕ) → Code → Set (Fin d → ℕ)
  /-- Every semilinear set has a code. -/
  represent : ∀ (d : ℕ) (I : Set (Fin d → ℕ)), IsSemilinearSet I → ∃ c, denote d c = I
  /-- The separator test. -/
  check : Input → Code → Bool
  computable : @Computable₂ Input Code Bool _ prim _ check
  spec : ∀ p c, check p c = true ↔
    IsInductive p.2.1 (denote p.1 c) ∧ ∀ w ∈ denote p.1 c, toZ w ≠ p.2.2

/-- **M3 + M4 ⇒ Separators.** Codes are natural numbers through `Encodable.decode`. -/
noncomputable def separators_of_checker (C : Checker) (h : Theorem33) : Separators := by
  letI := C.prim
  exact
  { check := fun p n => (Encodable.decode (α := C.Code) n).elim false (C.check p)
    computable := by
      have hd : Computable₂ fun (_ : Input) (n : ℕ) => Encodable.decode (α := C.Code) n :=
        Computable.decode.comp₂ Primrec₂.right.to_comp
      refine Computable.of_eq (Computable.option_casesOn hd (Computable.const false)
        (C.computable.comp₂ (Computable.fst.comp₂ Primrec₂.left.to_comp)
          Primrec₂.right.to_comp)) fun x => ?_
      dsimp only
      cases Encodable.decode (α := C.Code) x.2 <;> rfl
    sound := by
      intro p n hn hreach
      cases hdec : Encodable.decode (α := C.Code) n with
      | none => simp [hdec] at hn
      | some c =>
        rw [hdec] at hn
        obtain ⟨hI, hex⟩ := (C.spec p c).1 hn
        obtain ⟨w, hw, hwt⟩ := mem_of_reachable hI hreach
        exact hex w hw hwt
    complete := by
      intro p hp
      obtain ⟨I, hsl, hI, hex⟩ := h p.1 p.2.1 p.2.2 hp
      obtain ⟨c, rfl⟩ := C.represent p.1 I hsl
      refine ⟨Encodable.encode c, ?_⟩
      rw [Encodable.encodek]
      exact (C.spec p c).2 ⟨hI, hex⟩ }

/-- **The formal-conjectures target, from M3 and M4.** -/
theorem reachability_decidable_of_checker (C : Checker) (h : Theorem33) :
    ComputablePred fun p : Σ d : ℕ, Bvas d × (Fin d → ℤ) => p.2.1.Reachable p.2.2 :=
  reachability_decidable_of (separators_of_checker C h)

end BvasReach
