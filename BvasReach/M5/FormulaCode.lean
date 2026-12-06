import BvasReach.M5.Syntax
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Pairing

namespace BvasReach.M5

/-- M5.1: disjoint tags with smaller child codes, using Mathlib's natural pairing. -/
def Formula.code : Formula → ℕ
  | .one => 0
  | .bot => 1
  | .atom p false => 2 + 6*p
  | .atom p true => 2 + 6*p + 1
  | .tens a b => 2 + 6 * Nat.pair a.code b.code + 2
  | .parr a b => 2 + 6 * Nat.pair a.code b.code + 3
  | .bang a => 2 + 6 * a.code + 4
  | .quest a => 2 + 6 * a.code + 5

def Formula.readFuel : ℕ → ℕ → Formula
  | 0, _ => .one
  | h+1, n =>
    if n = 0 then .one else if n = 1 then .bot else
    let k := (n-2) / 6
    match (n-2) % 6 with
    | 0 => .atom k false
    | 1 => .atom k true
    | 2 => .tens (readFuel h (Nat.unpair k).1) (readFuel h (Nat.unpair k).2)
    | 3 => .parr (readFuel h (Nat.unpair k).1) (readFuel h (Nat.unpair k).2)
    | 4 => .bang (readFuel h k)
    | _ => .quest (readFuel h k)

def Formula.readCode (n : ℕ) : Formula := readFuel (n+1) n

theorem Formula.readFuel_code (a : Formula) (h : ℕ) (hh : a.code < h) :
    readFuel h a.code = a := by sorry

theorem Formula.code_readFuel (n h : ℕ) (hh : n < h) :
    (readFuel h n).code = n := by sorry

theorem Formula.read_code (a : Formula) : readCode (code a) = a :=
  readFuel_code a _ (Nat.lt_succ_self _)

theorem Formula.code_read (n : ℕ) : code (readCode n) = n :=
  code_readFuel n _ (Nat.lt_succ_self _)

def formulaEquiv : Formula ≃ ℕ :=
  ⟨Formula.code, Formula.readCode, Formula.read_code, Formula.code_read⟩

instance formulaPrimcodable : Primcodable Formula := Primcodable.ofEquiv ℕ formulaEquiv

end BvasReach.M5
