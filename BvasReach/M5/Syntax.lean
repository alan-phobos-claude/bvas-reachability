import Mathlib.Data.List.Basic

namespace BvasReach.M5

/-- M5.1, Lazić–Schmitz §§2.1–2.2: negation-normal propositional MELL. -/
inductive Formula where
  | atom : ℕ → Bool → Formula
  | tens : Formula → Formula → Formula
  | parr : Formula → Formula → Formula
  | one : Formula
  | bot : Formula
  | bang : Formula → Formula
  | quest : Formula → Formula
  deriving DecidableEq

def Formula.dual : Formula → Formula
  | .atom n b => .atom n (Bool.not b)
  | .tens a b => .parr a.dual b.dual
  | .parr a b => .tens a.dual b.dual
  | .one => .bot
  | .bot => .one
  | .bang a => .quest a.dual
  | .quest a => .bang a.dual

abbrev Sequent := List Formula

theorem dual_dual (a : Formula) : a.dual.dual = a := by
  induction a <;> simp [Formula.dual, *]

end BvasReach.M5
