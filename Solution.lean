/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RatioLimits

/-!
# Finiteness for a bounded number of distinct prime factors

If the exceptional set were infinite, the inclusion of its subtype would
tend to infinity along a free ultrafilter. The rational limit obstruction
in `RatioLimits` rules this out. The number of factors may vary up to the
fixed bound. There is no claim of a uniform bound or of emptiness.
-/

public section

open Filter

namespace OeisA224

/-- The bounded-support statement from Formal Conjectures pull request 8773.
The congruence itself excludes even numbers. -/
theorem conjecture.variants.finite_composite_solutions (k : ℕ) :
    {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ n.primeFactors.card ≤ k ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite := by
  let S := {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ n.primeFactors.card ≤ k ∧
    n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}
  change S.Finite
  by_contra hS
  haveI : Infinite S := Set.Infinite.to_subtype hS
  have hinj : Function.Injective (fun x : S => x.val) := Subtype.val_injective
  have ht : Tendsto (fun x : S => x.val) (hyperfilter S) atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hinj.tendsto_cofinite.mono_left hyperfilter_le_cofinite
  exact no_unbounded_family (hyperfilter S) (fun x : S => x.val) k ht
    (fun x => x.property.1) (fun x => x.property.2.1)
    (fun x => x.property.2.2.1) (fun x => x.property.2.2.2)

/-- At any fixed count of distinct prime factors, the composite exceptions
among odd numbers form a finite set. -/
theorem finite_fixed_count (d : ℕ) :
    {n : ℕ | 1 < n ∧ Odd n ∧ ¬ n.Prime ∧ n.primeFactors.card = d ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite := by
  refine (conjecture.variants.finite_composite_solutions d).subset ?_
  rintro n ⟨hn, _, hc, hcard, hcong⟩
  exact ⟨hn, hc, hcard.le, hcong⟩

/-- With prime solutions included, the exact finiteness criterion is that the
count differ from one. This also allows the unit when the count is zero. -/
theorem finite_fixed_count_iff (d : ℕ) :
    {n : ℕ | Odd n ∧ n.primeFactors.card = d ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite ↔ d ≠ 1 := by
  constructor
  · intro hf he
    subst d
    exact infinite_fixed_count_one hf
  · intro hd
    refine ((Set.finite_le_nat 1).union
      (conjecture.variants.finite_composite_solutions d)).subset ?_
    rintro n ⟨_, hcard, hcong⟩
    by_cases hn : 1 < n
    · refine Or.inr ⟨hn, ?_, hcard.le, hcong⟩
      intro hp
      rw [hp.primeFactors, Finset.card_singleton] at hcard
      exact hd hcard.symm
    · exact Or.inl (le_of_not_gt hn)

/-- If all prime divisors lie in a given finite set, even the prime
solutions can be included. The support may be a proper subset of `s`. -/
theorem finite_fixed_support (s : Finset ℕ) :
    {n : ℕ | Odd n ∧ n.primeFactors ⊆ s ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite := by
  refine ((conjecture.variants.finite_composite_solutions s.card).union
    (s.finite_toSet.union (Set.finite_le_nat 1))).subset ?_
  rintro n ⟨_, hsub, hcong⟩
  by_cases hp : n.Prime
  · exact Or.inr (Or.inl (hsub hp.mem_primeFactors_self))
  by_cases hn : 1 < n
  · exact Or.inl ⟨hn, hp, Finset.card_le_card hsub, hcong⟩
  · exact Or.inr (Or.inr (le_of_not_gt hn))

end OeisA224
