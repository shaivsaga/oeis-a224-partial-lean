/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# OEIS A000224. Finiteness statements (Challenge)

Self-contained statement-only module reproducing `OeisA224.a` from
`FormalConjectures/OEIS/224.lean` and the bounded-support finiteness statements
matching `Solution.lean`. All proofs live in `Solution.lean` and its helper
modules.
-/

@[expose] public section

open Filter

namespace OeisA224

/-- The number of squares modulo $n$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    Finset.card ((Finset.range n).image (fun k : ℕ => k ^ 2 % n))

/-- The bounded-support statement from Formal Conjectures pull request 8773.
The congruence itself excludes even numbers. -/
theorem conjecture.variants.finite_composite_solutions (k : ℕ) :
    {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ n.primeFactors.card ≤ k ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite := by
  sorry

/-- At any fixed count of distinct prime factors, the composite exceptions
among odd numbers form a finite set. -/
theorem finite_fixed_count (d : ℕ) :
    {n : ℕ | 1 < n ∧ Odd n ∧ ¬ n.Prime ∧ n.primeFactors.card = d ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite := by
  sorry

/-- With prime solutions included, the exact finiteness criterion is that the
count differ from one. This also allows the unit when the count is zero. -/
theorem finite_fixed_count_iff (d : ℕ) :
    {n : ℕ | Odd n ∧ n.primeFactors.card = d ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite ↔ d ≠ 1 := by
  sorry

/-- If all prime divisors lie in a given finite set, even the prime
solutions can be included. The support may be a proper subset of `s`. -/
theorem finite_fixed_support (s : Finset ℕ) :
    {n : ℕ | Odd n ∧ n.primeFactors ⊆ s ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite := by
  sorry

end OeisA224
