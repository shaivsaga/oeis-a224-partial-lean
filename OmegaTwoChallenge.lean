/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PrimeCases

/-! # The at-most-two-prime-factors statement in Formal Conjectures pull request 8773 -/

public section

namespace OeisA224

theorem conjecture.variants.at_most_two_prime_factors (n : ℕ) (hn : 1 < n)
    (hfactors : n.primeFactors.card ≤ 2) :
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] := by
  constructor
  · rintro ⟨hp, hn2⟩
    have ho := hp.odd_of_ne_two hn2
    apply (square_modEq_one_iff_odd_and_dvd n hn).mpr
    refine ⟨ho, ?_⟩
    simpa only [pow_one] using (odd_prime_power_dvd_iff n 1 hp ho le_rfl).mpr rfl
  · intro h
    obtain ⟨ho, hd⟩ := (square_modEq_one_iff_odd_and_dvd n hn).mp h
    have hp : 0 < n.primeFactors.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
    have hne : n.primeFactors.card ≠ 2 :=
      fun he => no_congruence_of_two_factors n hn ho he h
    have hn2 : n ≠ 2 := by have := Nat.odd_iff.mp ho; omega
    exact ⟨prime_of_single_factor n hn ho (by omega) hd, hn2⟩

end OeisA224
