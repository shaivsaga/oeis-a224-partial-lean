/-
Copyright 2026 Markus Pattung.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SquareCounts

/-!
# Rational limits of square densities

An ultrafilter fixes the choices that a subsequence argument would have to make
one after another. A natural-valued coordinate is constant on a large set or
tends to infinity. Applying this to a prime power and its base shows that the
limiting square density is a positive rational. Multiplicativity extends this
to an arbitrary fixed bound on the number of prime factors.

All limits are taken in ℚ. The normalized quotient must therefore tend to a
rational square. An integer-valued quotient with such a limit is constant on
a large set, contradicting the elementary gap between consecutive squares.
-/

@[expose] public section

open Filter Topology

namespace OeisA224

/-- Proportion of residue classes that are squares, used at positive moduli. -/
def density (n : ℕ) : ℚ := (a n : ℚ) / n

lemma density_pos (n : ℕ) (hn : 0 < n) : 0 < density n :=
  div_pos (Nat.cast_pos.mpr (a_pos n hn)) (Nat.cast_pos.mpr hn)

private lemma density_mul (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v) :
    density (u * v) = density u * density v := by
  unfold density
  rw [a_mul_of_coprime u v hu hv hc, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

private def mainTerm (p : ℕ) : ℚ := (p : ℚ) / (2 * ((p : ℚ) + 1))

private lemma squeeze_algebra (P X A D : ℚ) (hp : 0 < P) (hx : 0 < X)
    (hd : 0 ≤ D) (hd' : D ≤ 2 * (P + 1)) (he : 2 * (P + 1) * A = X * P + D) :
    P / (2 * (P + 1)) ≤ A / X ∧ A / X ≤ P / (2 * (P + 1)) + X⁻¹ := by
  constructor
  · field_simp
    linarith only [he, hd]
  · field_simp
    linarith only [he, hd']

/-- The error in the prime-power density is between zero and the reciprocal
of the whole modulus, uniformly in the prime and exponent. -/
private lemma density_power_bounds (p e : ℕ) (hp : p.Prime) (ho : Odd p) (he : 1 ≤ e) :
    mainTerm p ≤ density (p ^ e) ∧
    density (p ^ e) ≤ mainTerm p + ((p ^ e : ℕ) : ℚ)⁻¹ := by
  let d := if e % 2 = 0 then p + 2 else 2 * p + 1
  have hd : d ≤ 2 * (p + 1) := by dsimp [d]; split <;> omega
  have hcount : 2 * (p + 1) * a (p ^ e) = p ^ e * p + d := by
    rw [odd_prime_power_count p e hp ho he, pow_succ]
  unfold mainTerm density
  apply squeeze_algebra (p : ℚ) ((p ^ e : ℕ) : ℚ) (a (p ^ e)) (d : ℚ)
  · exact Nat.cast_pos.mpr hp.pos
  · exact Nat.cast_pos.mpr (pow_pos hp.pos e)
  · exact Nat.cast_nonneg _
  · exact_mod_cast hd
  · exact_mod_cast hcount

variable {ι : Type*}

/-- The dichotomy follows by pushing the ultrafilter forward to the naturals,
where the cofinite and order filters agree. -/
private lemma unbounded_or_constant (U : Ultrafilter ι) (x : ι → ℕ) :
    Tendsto x U atTop ∨ ∃ c : ℕ, ∀ᶠ i in U, x i = c := by
  rcases (U.map x).le_cofinite_or_eq_pure with h | ⟨c, h⟩
  · exact Or.inl (h.trans_eq Nat.cofinite_eq_atTop)
  · refine Or.inr ⟨c, ?_⟩
    change {k : ℕ | k = c} ∈ U.map x
    rw [h]
    exact Ultrafilter.mem_pure.mpr rfl

private lemma reciprocal_limit (U : Ultrafilter ι) (x : ι → ℕ) (hx : Tendsto x U atTop) :
    Tendsto (fun i => (x i : ℚ)⁻¹) U (𝓝 0) := by
  have h : Tendsto (fun i => (x i : ℚ)) U atTop := tendsto_natCast_atTop_iff.mpr hx
  exact h.inv_tendsto_atTop

private lemma mainTerm_limit (U : Ultrafilter ι) (p : ι → ℕ)
    (hp : ∀ᶠ i in U, (p i).Prime) :
    ∃ r : ℚ, 0 < r ∧ Tendsto (fun i => mainTerm (p i)) U (𝓝 r) := by
  rcases unbounded_or_constant U p with h | ⟨c, h⟩
  · refine ⟨1 / 2, by norm_num, ?_⟩
    have hcast : Tendsto (fun i => (p i : ℚ)) U atTop := tendsto_natCast_atTop_iff.mpr h
    have hplus : Tendsto (fun i => (p i : ℚ) + 1) U atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hcast
    have hi : Tendsto (fun i => ((p i : ℚ) + 1)⁻¹) U (𝓝 0) := hplus.inv_tendsto_atTop
    have hlim := ((tendsto_const_nhds (x := (1 : ℚ))).sub hi).div_const 2
    rw [sub_zero] at hlim
    refine hlim.congr fun i => ?_
    change (1 - ((p i : ℚ) + 1)⁻¹) / 2 = (p i : ℚ) / (2 * ((p i : ℚ) + 1))
    field_simp <;> ring
  · obtain ⟨i, hi, hci⟩ := (hp.and h).exists
    have hc : 0 < c := hci ▸ hi.pos
    refine ⟨mainTerm c, ?_, tendsto_nhds_of_eventually_eq ?_⟩
    · unfold mainTerm
      positivity
    · exact h.mono fun _ he => congrArg mainTerm he

/-- Prime powers either stabilize, or the uniform error tends to zero. -/
private lemma density_power_limit (U : Ultrafilter ι) (p e : ι → ℕ)
    (h : ∀ᶠ i in U, (p i).Prime ∧ Odd (p i) ∧ 1 ≤ e i) :
    ∃ r : ℚ, 0 < r ∧ Tendsto (fun i => density (p i ^ e i)) U (𝓝 r) := by
  rcases unbounded_or_constant U (fun i => p i ^ e i) with hpow | ⟨c, hpow⟩
  · obtain ⟨r, hr, ht⟩ := mainTerm_limit U p (h.mono fun _ hi => hi.1)
    have hi := reciprocal_limit U (fun i => p i ^ e i) hpow
    have hu := ht.add hi
    rw [add_zero] at hu
    have hb := h.mono fun i hi => density_power_bounds (p i) (e i) hi.1 hi.2.1 hi.2.2
    exact ⟨r, hr, ht.squeeze' hu (hb.mono fun _ hi => hi.1) (hb.mono fun _ hi => hi.2)⟩
  · obtain ⟨i, hi, he⟩ := (h.and hpow).exists
    have hc : 0 < c := he ▸ pow_pos hi.1.pos (e i)
    refine ⟨density c, density_pos c hc, tendsto_nhds_of_eventually_eq ?_⟩
    exact hpow.mono fun _ hi => congrArg density hi

/-- Removing the complete `p`-part strictly reduces the support bound. -/
private lemma split_factor (n p k : ℕ) (hn : 1 < n) (ho : Odd n)
    (hcard : n.primeFactors.card ≤ k + 1) (hp : p.Prime) (hd : p ∣ n) :
    (p.Prime ∧ Odd p ∧ 1 ≤ n.factorization p) ∧
    (Odd (n / p ^ n.factorization p) ∧ (n / p ^ n.factorization p).primeFactors.card ≤ k) ∧
    density n = density (p ^ n.factorization p) * density (n / p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  let m := n / p ^ n.factorization p
  have hd' : m ∣ n := Nat.ordCompl_dvd n p
  have hs : m.primeFactors ⊆ n.primeFactors.erase p := by
    intro q hq
    refine Finset.mem_erase.mpr ⟨?_, Nat.primeFactors_mono hd' hn0 hq⟩
    intro he
    subst q
    exact Nat.not_dvd_ordCompl hp hn0 (Nat.dvd_of_mem_primeFactors hq)
  have hle := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem (hp.mem_primeFactors hd hn0)] at hle
  have hm : m.primeFactors.card ≤ k := by omega
  refine ⟨⟨hp, odd_of_dvd ho hd, (hp.dvd_iff_one_le_factorization hn0).mp hd⟩,
    ⟨odd_of_dvd ho hd', hm⟩, ?_⟩
  have hcop := (Nat.coprime_ordCompl hp hn0).pow_left (n.factorization p)
  exact (congrArg density (Nat.ordProj_mul_ordCompl_eq_self n p)).symm.trans
    (density_mul _ _ (Nat.ordProj_pos n p) (Nat.ordCompl_pos p hn0) hcop)

private lemma density_one_limit (U : Ultrafilter ι) (n : ι → ℕ)
    (h : ∀ᶠ i in U, n i = 1) :
    ∃ r : ℚ, 0 < r ∧ Tendsto (fun i => density (n i)) U (𝓝 r) :=
  ⟨density 1, density_pos 1 Nat.zero_lt_one,
    tendsto_nhds_of_eventually_eq (h.mono fun _ hi => congrArg density hi)⟩

/-- Every ultralimit of the density at odd moduli of bounded support is a
positive rational. Neither the primes nor their exponents need be bounded. -/
theorem density_limit (U : Ultrafilter ι) (k : ℕ) (n : ι → ℕ)
    (h : ∀ᶠ i in U, Odd (n i) ∧ (n i).primeFactors.card ≤ k) :
    ∃ r : ℚ, 0 < r ∧ Tendsto (fun i => density (n i)) U (𝓝 r) := by
  induction k generalizing n with
  | zero =>
    apply density_one_limit
    filter_upwards [h] with i hi
    have hcard := Nat.eq_zero_of_le_zero hi.2
    have he := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hcard)
    have ho := Nat.odd_iff.mp hi.1
    omega
  | succ k ih =>
    rcases U.em (fun i => n i = 1) with h1 | h1
    · exact density_one_limit U n h1
    let p := fun i => (n i).minFac
    let e := fun i => (n i).factorization (p i)
    let m := fun i => n i / (p i ^ e i)
    have hs : ∀ᶠ i in U,
        ((p i).Prime ∧ Odd (p i) ∧ 1 ≤ e i) ∧
        (Odd (m i) ∧ (m i).primeFactors.card ≤ k) ∧
        density (n i) = density (p i ^ e i) * density (m i) := by
      filter_upwards [h, h1] with i hi hi1
      have ho := Nat.odd_iff.mp hi.1
      exact split_factor (n i) (p i) k (by omega) hi.1 hi.2 (Nat.minFac_prime hi1)
        (Nat.minFac_dvd _)
    obtain ⟨r, hr, ht⟩ := density_power_limit U p e (hs.mono fun _ hi => hi.1)
    obtain ⟨s, hs', ht'⟩ := ih m (hs.mono fun _ hi => hi.2.1)
    refine ⟨r * s, mul_pos hr hs', (ht.mul ht').congr' ?_⟩
    exact hs.mono fun _ hi => hi.2.2.symm

/-- The exact equation after division by `n²`, with natural subtraction
converted only after proving that the count is positive. -/
private lemma normalized_equation (n k : ℕ) (hn : 1 < n)
    (hk : n ^ 2 = k * (a n * (a n - 1)) + 1) :
    (k : ℚ) * (density n * (density n - (n : ℚ)⁻¹)) = 1 - ((n : ℚ)⁻¹) ^ 2 := by
  have hn' : 0 < n := by omega
  have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn'
  have ha : 1 ≤ a n := a_pos n hn'
  have hcast := congrArg (Nat.cast : ℕ → ℚ) hk
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_one] at hcast
  unfold density
  field_simp
  linarith only [hcast]

/-- An integral quantity converging to the reciprocal square of a rational
must itself be a square on a large set. -/
private lemma eventually_square (U : Ultrafilter ι) (K : ι → ℕ) (r : ℚ)
    (ht : Tendsto (fun i => (K i : ℚ)) U (𝓝 (1 / (r * r)))) :
    ∀ᶠ i in U, IsSquare (K i) := by
  rcases unbounded_or_constant U K with h | ⟨k, h⟩
  · exact (not_tendsto_atTop_of_tendsto_nhds ht (tendsto_natCast_atTop_iff.mpr h)).elim
  have hk : Tendsto (fun i => (K i : ℚ)) U (𝓝 (k : ℚ)) :=
    tendsto_nhds_of_eventually_eq (h.mono fun _ hi => congrArg (Nat.cast : ℕ → ℚ) hi)
  have he : (k : ℚ) = 1 / (r * r) := tendsto_nhds_unique hk ht
  have hs : IsSquare k := by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨r⁻¹, ?_⟩
    rw [he, one_div, mul_inv_rev]
  exact h.mono fun _ hi => hi.symm ▸ hs

/-- An unbounded family of composite solutions cannot have boundedly many
distinct prime divisors. This is the contradiction used by both presentations. -/
theorem no_unbounded_family (U : Ultrafilter ι) (n : ι → ℕ) (k : ℕ)
    (ht : Tendsto n U atTop) (hn : ∀ i, 1 < n i) (hc : ∀ i, ¬ (n i).Prime)
    (hs : ∀ i, (n i).primeFactors.card ≤ k)
    (h : ∀ i, n i ^ 2 ≡ 1 [MOD a (n i) * (a (n i) - 1)]) : False := by
  have ho (i : ι) : Odd (n i) :=
    ((square_modEq_one_iff_odd_and_dvd (n i) (hn i)).mp (h i)).1
  choose K hK using fun i => quotient_exists (n i) (hn i) (h i)
  obtain ⟨r, hr, hr'⟩ := density_limit U k n
    (Eventually.of_forall fun i => ⟨ho i, hs i⟩)
  have hi := reciprocal_limit U n ht
  have hd : Tendsto (fun i => density (n i) * (density (n i) - (n i : ℚ)⁻¹))
      U (𝓝 (r * r)) := by
    simpa only [sub_zero] using hr'.mul (hr'.sub hi)
  have hb : Tendsto (fun i => 1 - ((n i : ℚ)⁻¹) ^ 2) U (𝓝 (1 : ℚ)) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using
      (tendsto_const_nhds (x := (1 : ℚ))).sub (hi.pow 2)
  have hd0 := (mul_pos hr hr).ne'
  have hlim : Tendsto (fun i => (K i : ℚ)) U (𝓝 (1 / (r * r))) := by
    refine (hb.div hd hd0).congr' ?_
    filter_upwards [hd.eventually_ne hd0] with i hi'
    exact (div_eq_iff hi').mpr (normalized_equation (n i) (K i) (hn i) (hK i)).symm
  obtain ⟨i, m, hm⟩ := (eventually_square U K r hlim).exists
  exact quotient_not_square (n i) (K i) (hn i) (ho i) (hc i) (hK i) m
    (hm.trans (pow_two m).symm)

/-- The only count for which primes themselves prevent finiteness is one.
Adding back the sole even prime would otherwise give a finite set of all primes. -/
theorem infinite_fixed_count_one :
    {n : ℕ | Odd n ∧ n.primeFactors.card = 1 ∧
      n ^ 2 ≡ 1 [MOD a n * (a n - 1)]}.Infinite := by
  intro hf
  refine Nat.infinite_setOfPred_prime ((hf.insert 2).subset ?_)
  intro p hp
  change p.Prime at hp
  by_cases h2 : p = 2
  · exact Set.mem_insert_iff.mpr (Or.inl h2)
  · have ho := hp.odd_of_ne_two h2
    refine Set.mem_insert_iff.mpr (Or.inr ⟨ho, ?_, ?_⟩)
    · rw [hp.primeFactors, Finset.card_singleton]
    · exact (square_modEq_one_iff_odd_and_dvd p hp.one_lt).mpr
        ⟨ho, odd_prime_product_dvd p hp ho⟩

end OeisA224
