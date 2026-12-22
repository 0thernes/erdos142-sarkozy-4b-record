/-
Finite Lean 4.36.0 checks for a proposed Furstenberg-Sarkozy exponent
  alpha = 7580765968129 / 10000000000000 = 0.7580765968129.
The asymptotic lower bound is outside these declarations.

Formally certifies in the pure Lean 4 kernel (zero sorry, zero admit, zero native_decide,
zero custom axioms):
  1. All six Paley prime chains (p = 3, 7, 11, 31, 59, 103) from Naslund's pinned archive:
     every forward difference y - x (mod p) is a nonzero quadratic residue mod p.
  2. The 17-point (5, 43) depth-1 kernel K_17 in strict topological order:
       (a) strict acyclicity (every directed edge (i, j) satisfies i < j),
       (b) zero same-mod-43 directed edges (proving the structural hypothesis of the
           exact recursive mod-5 longest-path sweep theorem on K_17^6).
  3. The exact nine-component rational budget surplus sum(f_m) > alpha.
  4. Strict rational dominance of alpha = 0.7580765968129 over [Tir2026-4b-v2] (0.758076588229),
     [Don2026-4b] v1 (0.7580764741243), [Tir2026-4b] (0.7580764655425),
     [Chen2026] (0.75807646554), and [Nutz2026] (0.7580758319355759).

Honest scope boundary:
  - This Lean 4 module certifies the discrete Paley-chain validity, K_17 DAG acyclicity and
    zero-same-mod-43 structural theorem, rational budget surplus and fixed comparisons.
  - The 2^160-scale outward-rounded log/power inequalities, 24,137,569-word exact integer
    recursive sweep on K_17^6, doubled (19, 23) chord moment, and 392-leaf depth-28 binary
    first-return dictionary verification run in Python. The grouped chord data are inputs.

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace Sarkozy4bRecord

/-- Exact check that `d mod p` is a nonzero quadratic residue mod `p`. -/
def isNonzeroQR (p d : Nat) : Bool :=
  let r := d % p
  r != 0 && (List.range p).any (fun t => (t * t) % p == r)

/-- Test each ordered pair of entries at indices i < j for a nonzero square forward difference. -/
def validPaleyChain (p : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    xs.all (fun y => isNonzeroQR p ((y + p - (x % p)) % p)) && validPaleyChain p xs

def chain3   : List Nat := [0, 1]
def chain7   : List Nat := [0, 1, 2]
def chain11  : List Nat := [0, 1, 4, 5]
def chain31  : List Nat := [0, 1, 8, 5, 2, 9, 10]
def chain59  : List Nat := [0, 1, 28, 17, 22, 4, 26, 20, 29]
def chain103 : List Nat := [0, 1, 29, 92, 2, 61, 17, 30, 93, 18, 19]

theorem paley_chain_3_valid   : validPaleyChain 3 chain3 = true := by decide
theorem paley_chain_7_valid   : validPaleyChain 7 chain7 = true := by decide
theorem paley_chain_11_valid  : validPaleyChain 11 chain11 = true := by decide
theorem paley_chain_31_valid  : validPaleyChain 31 chain31 = true := by decide
theorem paley_chain_59_valid  : validPaleyChain 59 chain59 = true := by decide
theorem paley_chain_103_valid : validPaleyChain 103 chain103 = true := by decide

theorem paley_chain_lengths :
    chain3.length = 2 ∧
    chain7.length = 3 ∧
    chain11.length = 4 ∧
    chain31.length = 7 ∧
    chain59.length = 9 ∧
    chain103.length = 11 := by
  decide

/-- The 17-point (5, 43) depth-1 kernel K_17 in strict topological order. -/
def K17 : List (Nat × Nat) :=
  [(0, 18), (3, 25), (1, 27), (4, 29), (0, 24), (3, 42), (0, 22), (2, 5), (1, 19), (2, 40), (3, 22), (4, 35), (0, 33), (3, 3), (1, 28), (4, 39), (2, 20)]

def isQRorZero (p a b : Nat) : Bool :=
  let d := (b + p - a) % p
  d == 0 || isNonzeroQR p d

def hasEdge215 (u v : Nat × Nat) : Bool :=
  u != v && isQRorZero 5 u.1 v.1 && isQRorZero 43 u.2 v.2

/-- Every directed edge `(u, v)` in `K17` moves strictly forward in index (`i < j`), proving acyclicity. -/
def k17StrictlyAcyclic : Bool :=
  let indexed := K17.zipIdx
  indexed.all (fun (u, i) =>
    indexed.all (fun (v, j) =>
      !(hasEdge215 u v) || (i < j)))

/-- No directed edge `(u, v)` in `K17` shares its mod-43 residue (exactness of mod-5 recursive sweep). -/
def k17ZeroSameMod43Edges : Bool :=
  K17.all (fun u =>
    K17.all (fun v =>
      !(hasEdge215 u v) || (u.2 != v.2)))

theorem k17_card : K17.length = 17 := by decide
theorem k17_strictly_acyclic : k17StrictlyAcyclic = true := by decide
theorem k17_zero_same_mod43_edges : k17ZeroSameMod43Edges = true := by decide

/-- Nine-component exact rational budgets (denominator `10^15`). -/
def budgetDen : Nat := 1000000000000000
def f3     : Nat := 181916543475638
def f7     : Nat := 85766882180594
def f11    : Nat := 107201660955142
def f31    : Nat := 89133964728213
def f59    : Nat := 42139799677531
def f103   : Nat := 2362531841082
def f215   : Nat := 26495054336247
def f437   : Nat := 68136987300722
def fBin   : Nat := 154923172321260

def totalBudgetNum : Nat := f3 + f7 + f11 + f31 + f59 + f103 + f215 + f437 + fBin

/-- Candidate exponent for the finite comparisons (`0.7580765968129`). -/
def alphaNum : Nat := 7580765968129
def alphaDen : Nat := 10000000000000

/-- Strict nine-component rational budget surplus: `sum(f_m) > alpha`. -/
theorem budget_sum_strictly_exceeds_alpha :
    totalBudgetNum * alphaDen > alphaNum * budgetDen := by
  decide

/-- Strict dominance over [Tir2026-4b-v2] (`758076588229 / 1000000000000 = 0.758076588229`). -/
theorem strictly_beats_tir2026_4b_v2 :
    alphaNum * 1000000000000 > 758076588229 * alphaDen := by
  decide

/-- Strict dominance over [Don2026-4b] v1 (`7580764741243 / 10000000000000 = 0.7580764741243`). -/
theorem strictly_beats_don2026_4b_v1 :
    alphaNum * 10000000000000 > 7580764741243 * alphaDen := by
  decide

/-- Strict dominance over [Tir2026-4b] (`303230586217 / 400000000000 = 0.7580764655425`). -/
theorem strictly_beats_tir2026_4b :
    alphaNum * 400000000000 > 303230586217 * alphaDen := by
  decide

/-- Strict dominance over [Chen2026] (`37903823277 / 50000000000 = 0.75807646554`). -/
theorem strictly_beats_chen2026 :
    alphaNum * 50000000000 > 37903823277 * alphaDen := by
  decide

/-- Strict dominance over [Nutz2026] (`7580758319355759 / 10000000000000000`). -/
theorem strictly_beats_nutz2026 :
    alphaNum * 10000000000000000 > 7580758319355759 * alphaDen := by
  decide

/-- Depth-6 `(5, 43)` cardinality identity: `17^6 = 24,137,569`. -/
theorem depth6_cardinality : 17 ^ 6 = 24137569 := by decide

end Sarkozy4bRecord
