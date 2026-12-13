/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Ordowski's conjecture for at most two distinct prime factors (Challenge)

Self-contained statement-only module reproducing `OeisA224.a` from
`FormalConjectures/OEIS/224.lean` together with `OeisA224.omega_two` and
`OeisA224.conjecture.variants.at_most_two_prime_factors`. All proofs live in
`OmegaTwoSolution.lean` and its helper modules.
-/

@[expose] public section

namespace OeisA224

/-- The number of squares modulo $n$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    Finset.card ((Finset.range n).image (fun k : ℕ => k ^ 2 % n))

/-- No product of powers of two distinct odd primes satisfies the congruence. -/
theorem omega_two (p q e f : ℕ) (hp : p.Prime) (hq : q.Prime) (hpOdd : Odd p)
    (hqOdd : Odd q) (hpq : p < q) (he : 1 ≤ e) (hf : 1 ≤ f) :
    ¬ ((p ^ e * q ^ f) ^ 2 ≡ 1 [MOD a (p ^ e * q ^ f) * (a (p ^ e * q ^ f) - 1)]) := by
  sorry

/-- This also covers even moduli and positive powers of a single odd prime. -/
theorem conjecture.variants.at_most_two_prime_factors (n : ℕ) (hn : 1 < n)
    (hfactors : n.primeFactors.card ≤ 2) :
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] := by
  sorry

end OeisA224
