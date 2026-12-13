/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PrimeCases

/-! # Ordowski's conjecture for at most two distinct prime factors -/

public section

namespace OeisA224

/-- This also covers even moduli and positive powers of a single odd prime. -/
theorem conjecture.variants.at_most_two_prime_factors (n : ℕ) (hn : 1 < n)
    (hfactors : n.primeFactors.card ≤ 2) :
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] := by
  rw [square_modEq_one_iff_odd_and_dvd n hn]
  constructor
  · rintro ⟨hp, hne⟩
    have ho := hp.odd_of_ne_two hne
    refine ⟨ho, ?_⟩
    simpa only [pow_one] using (odd_prime_power_dvd_iff n 1 hp ho le_rfl).mpr rfl
  · rintro ⟨ho, hd⟩
    have hn2 : n ≠ 2 := by have := Nat.odd_iff.mp ho; omega
    have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
    rcases (show n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 by omega) with h1 | h2
    · exact ⟨prime_of_single_factor n hn ho h1 hd, hn2⟩
    · exact (no_congruence_of_two_factors n hn ho h2
        ((square_modEq_one_iff_odd_and_dvd n hn).mpr ⟨ho, hd⟩)).elim

end OeisA224
