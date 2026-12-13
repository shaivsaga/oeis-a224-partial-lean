/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RatioLimits

/-!
# OEIS A000224. Finiteness statements

The first statement is the bounded-support variant in Formal Conjectures
pull request 8773. The remaining statements isolate a fixed count and a
fixed set of allowed primes. The definition of `a` is in `SquareCounts`.

The challenge has proofs of its own. Its first proof enumerates an infinite
subset by an embedding of ℕ and applies the common limit obstruction.
-/

public section

open Filter

namespace OeisA224

theorem conjecture.variants.finite_composite_solutions (k : ℕ) :
    {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ n.primeFactors.card ≤ k ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite := by
  let S := {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ n.primeFactors.card ≤ k ∧
    n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}
  change S.Finite
  by_contra hs
  let E := Set.Infinite.natEmbedding S hs
  let f : ℕ → ℕ := fun i => (E i).val
  have hf : Function.Injective f := fun _ _ h => E.injective (Subtype.ext h)
  exact no_unbounded_family (hyperfilter ℕ) f k
    (hf.nat_tendsto_atTop.mono_left Nat.hyperfilter_le_atTop)
    (fun i => (E i).property.1) (fun i => (E i).property.2.1)
    (fun i => (E i).property.2.2.1) (fun i => (E i).property.2.2.2)

theorem finite_fixed_count (d : ℕ) :
    {n : ℕ | 1 < n ∧ Odd n ∧ ¬ n.Prime ∧ n.primeFactors.card = d ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite := by
  apply (conjecture.variants.finite_composite_solutions d).subset
  rintro n ⟨hn, _, hc, hd, h⟩
  exact ⟨hn, hc, hd.le, h⟩

theorem finite_fixed_count_iff (d : ℕ) :
    {n : ℕ | Odd n ∧ n.primeFactors.card = d ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite ↔ d ≠ 1 := by
  constructor
  · intro hf he
    subst d
    exact infinite_fixed_count_one hf
  · intro hd
    apply ((Set.finite_le_nat 1).union (finite_fixed_count d)).subset
    rintro n ⟨ho, hf, h⟩
    rcases le_or_gt n 1 with hn | hn
    · exact Or.inl hn
    · refine Or.inr ⟨hn, ho, ?_, hf, h⟩
      intro hp
      exact hd (by rw [← hf, hp.primeFactors, Finset.card_singleton])

theorem finite_fixed_support (s : Finset ℕ) :
    {n : ℕ | Odd n ∧ n.primeFactors ⊆ s ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Finite := by
  apply (((Set.finite_le_nat 1).union s.finite_toSet).union
    (conjecture.variants.finite_composite_solutions s.card)).subset
  rintro n ⟨_, hs, h⟩
  rcases le_or_gt n 1 with hn | hn
  · exact Or.inl (Or.inl hn)
  by_cases hp : n.Prime
  · exact Or.inl (Or.inr (hs hp.mem_primeFactors_self))
  · exact Or.inr ⟨hn, hp, Finset.card_le_card hs, h⟩

end OeisA224
