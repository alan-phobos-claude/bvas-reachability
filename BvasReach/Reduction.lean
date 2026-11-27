import BvasReach.Basic

/-!
# M2: the top-level reduction

`ComputablePred Reach` follows from two semi-decision procedures:

* `reach_re` (M1): reachable targets are certified by enumerating derivations.
* `not_reach_re`: unreachable targets are certified by any computable, sound and complete
  checker of non-reachability certificates. These are packaged as `Separators`.

The intended instance of `Separators` checks codes of semilinear sets for being inductive
invariants that exclude the target. Soundness is easy, by induction on `Reachable`. Computability
of the checker is M3, the semilinear / Presburger library. Completeness is Theorem 3.3 of
Bizière–Leroux–Sutre (M4), together with every semilinear set having a code (M3).
-/

namespace BvasReach

open BranchingVAS

/-- A computable, sound and complete checker for certificates of non-reachability, indexed by
natural-number codes. -/
structure Separators where
  /-- `check p c = true` means that code `c` certifies that the target of `p` is unreachable. -/
  check : Input → ℕ → Bool
  computable : Computable₂ check
  sound : ∀ p c, check p c = true → ¬ Reach p
  complete : ∀ p, ¬ Reach p → ∃ c, check p c = true

/-- A predicate with computably checkable certificates is r.e. -/
theorem re_of_exists_check {q : Input → Prop} (f : Input → ℕ → Bool) (hf : Computable₂ f)
    (h : ∀ a, q a ↔ ∃ c, f a c = true) : REPred q := by
  have hpr := Partrec.rfind hf.partrec₂
  refine (Partrec.dom_re hpr).of_eq fun a => ?_
  rw [h a]
  constructor
  · intro hd
    have hs := Nat.rfind_spec (Part.get_mem hd)
    exact ⟨_, (Part.mem_some_iff.1 hs).symm⟩
  · rintro ⟨c, hc⟩
    obtain ⟨n, hn, -⟩ := Nat.rfind_min' (p := f a) hc
    exact Part.dom_iff_mem.2 ⟨n, hn⟩

/-- Non-reachability is r.e., given separators. -/
theorem not_reach_re (S : Separators) : REPred fun p => ¬ Reach p :=
  re_of_exists_check S.check S.computable fun p =>
    ⟨S.complete p, fun ⟨c, hc⟩ => S.sound p c hc⟩

/-- Reachability is computable, given separators (and M1). -/
theorem reach_computable (S : Separators) : ComputablePred Reach :=
  ComputablePred.computable_iff_re_compl_re'.2 ⟨reach_re, not_reach_re S⟩

/-- **The formal-conjectures target, conditional on `Separators`.** -/
theorem reachability_decidable_of (S : Separators) :
    ComputablePred fun p : Σ d : ℕ, Bvas d × (Fin d → ℤ) => p.2.1.Reachable p.2.2 :=
  reach_computable S

end BvasReach
