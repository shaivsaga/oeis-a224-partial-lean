/-
Copyright 2026 Markus Pattung.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaTwo

/-!
# From prime powers and two distinct primes to a support bound of two

For a single prime power, the residue formula forces the exponent to be one.
When the support has two elements, unique factorization puts it in the form
handled by `omega_two`. These reductions are separate from the finiteness build.
-/

public section

namespace OeisA224

set_option maxHeartbeats 600000 in
/-- An odd prime power passes the product divisibility test precisely at exponent one. -/
lemma odd_prime_power_dvd_iff (p e : ℕ) (hp : p.Prime) (ho : Odd p)
    (he : 1 ≤ e) :
    (a (p ^ e) * (a (p ^ e) - 1) ∣
      (p ^ e - 1) * (p ^ e + 1)) ↔ e = 1 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k, hk⟩ := ho
    omega
  have hct := odd_prime_power_count p e hp ho he
  have hpn : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have hdec (x y : ℕ) (hy : 1 ≤ y) : x * (y - 1) + x = x * y := by
    calc
      _ = x * (y - 1 + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hy]
  constructor
  · intro hd
    have hm : a (p ^ e) - 1 ∣ (p ^ e - 1) * (p ^ e + 1) :=
      dvd_trans (dvd_mul_left _ _) hd
    have ha : 1 ≤ a (p ^ e) := by
      by_contra h
      have hz : a (p ^ e) = 0 := by omega
      rw [hz, mul_zero] at hct
      split at hct <;> omega
    have hsub : 2 * (p + 1) * (a (p ^ e) - 1) + 2 * (p + 1) =
        p ^ (e + 1) + (if e % 2 = 0 then p + 2 else 2 * p + 1) := by
      rw [hdec _ _ ha, hct]
    by_cases hev : e % 2 = 0
    · exfalso
      rw [if_pos hev, pow_succ] at hsub
      have hpa : p ∣ 2 * (p + 1) * (a (p ^ e) - 1) := by
        refine ⟨p ^ e - 1, ?_⟩
        have hmul : p * (p ^ e - 1) + p = p ^ e * p := by
          rw [hdec p (p ^ e) hpn.le, Nat.mul_comm]
        omega
      have hnot : ¬ p ∣ 1 := by
        intro h
        have := Nat.le_of_dvd Nat.one_pos h
        omega
      have hsucc (m : ℕ) (h : p ∣ m) : ¬ p ∣ m + 1 := by
        intro h'
        apply hnot
        simpa using Nat.dvd_sub h' h
      have hpa' : p ∣ a (p ^ e) - 1 := by
        rcases hp.dvd_mul.mp hpa with h | h
        · rcases hp.dvd_mul.mp h with h | h
          · have := Nat.le_of_dvd (by decide : 0 < 2) h
            omega
          · exact (hsucc p (dvd_refl p) h).elim
        · exact h
      have hpe : p ∣ p ^ e := dvd_pow_self _ (by omega)
      rcases hp.dvd_mul.mp (dvd_trans hpa' hm) with h | h
      · apply hsucc (p ^ e - 1) h
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ p ^ e)]
      · exact hsucc _ hpe h
    · rw [if_neg hev] at hsub
      by_contra hne
      have he2 : 2 ≤ e := by omega
      have hrel : 2 * (p + 1) * (a (p ^ e) - 1) + 1 = p ^ (e + 1) := by
        omega
      have hpow : p ^ (e - 1) * p ^ (e + 1) = p ^ e * p ^ e := by
        rw [← pow_add, ← pow_add, show e - 1 + (e + 1) = e + e by omega]
      have hdiff (k : ℕ) (hk : 1 ≤ k) : (k - 1) * (k + 1) + 1 = k * k := by
        cases k with
        | zero => omega
        | succ k =>
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
          ring
      have hx : (p ^ e - 1) * (p ^ e + 1) + 1 =
          (a (p ^ e) - 1) * (2 * (p + 1) * p ^ (e - 1)) + p ^ (e - 1) := by
        rw [hdiff (p ^ e) hpn.le, ← hpow, ← hrel]
        ring
      have hsmall : a (p ^ e) - 1 ∣ p ^ (e - 1) - 1 := by
        have ht := Nat.dvd_sub hm (dvd_mul_right (a (p ^ e) - 1)
          (2 * (p + 1) * p ^ (e - 1)))
        rw [show (p ^ e - 1) * (p ^ e + 1) -
            (a (p ^ e) - 1) * (2 * (p + 1) * p ^ (e - 1)) =
            p ^ (e - 1) - 1 by omega] at ht
        exact ht
      have hx1 : 1 < p ^ (e - 1) := one_lt_pow₀ hp.one_lt (by omega)
      have hle := Nat.le_of_dvd (by omega : 0 < p ^ (e - 1) - 1) hsmall
      have hbound : 2 * (p + 1) ≤ p ^ 2 := by nlinarith
      have hh := Nat.mul_le_mul_left (2 * (p + 1)) hle
      have hb := Nat.mul_le_mul_right (p ^ (e - 1)) hbound
      rw [← pow_add, show 2 + (e - 1) = e + 1 by omega] at hb
      have hprod := hdec (2 * (p + 1)) (p ^ (e - 1)) (by omega)
      omega
  · intro he1
    subst e
    simpa only [pow_one] using odd_prime_product_dvd p hp ho

/-- Recover the prime base when the support is a singleton. -/
lemma prime_of_single_factor (n : ℕ) (hn : 1 < n) (ho : Odd n)
    (hf : n.primeFactors.card = 1) (hd : a n * (a n - 1) ∣ (n - 1) * (n + 1)) :
    n.Prime := by
  obtain ⟨p, hs⟩ := Finset.card_eq_one.mp hf
  have hp : p ∈ n.primeFactors := by rw [hs]; simp
  have hn0 : n ≠ 0 := by omega
  obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
  have he := (hpp.dvd_iff_one_le_factorization hn0).mp hpn
  have hprod := Nat.prod_primeFactors_pow_factorization hn0
  rw [hs, Finset.prod_singleton] at hprod
  have hd' : a (p ^ n.factorization p) * (a (p ^ n.factorization p) - 1) ∣
      (p ^ n.factorization p - 1) * (p ^ n.factorization p + 1) := by
    rw [← hprod]
    exact hd
  have he1 := (odd_prime_power_dvd_iff p _ hpp (odd_of_dvd ho hpn) he).mp hd'
  rw [he1, pow_one] at hprod
  exact hprod.symm ▸ hpp

/-- The order of the primes in the factorization does not matter. -/
lemma no_congruence_of_two_factors (n : ℕ) (hn : 1 < n) (ho : Odd n)
    (hf : n.primeFactors.card = 2) :
    ¬ (n ^ 2 ≡ 1 [MOD a n * (a n - 1)]) := by
  obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp hf
  have hp : p ∈ n.primeFactors := by rw [hs]; simp
  have hq : q ∈ n.primeFactors := by rw [hs]; simp
  have hn0 : n ≠ 0 := by omega
  obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hqq, hqn, _⟩ := Nat.mem_primeFactors.mp hq
  have he := (hpp.dvd_iff_one_le_factorization hn0).mp hpn
  have hf' := (hqq.dvd_iff_one_le_factorization hn0).mp hqn
  have hop := odd_of_dvd ho hpn
  have hoq := odd_of_dvd ho hqn
  have hprod := Nat.prod_primeFactors_pow_factorization hn0
  rw [hs, Finset.prod_pair hpq] at hprod
  rw [hprod]
  rcases lt_or_gt_of_ne hpq with h | h
  · exact omega_two p q _ _ hpp hqq hop hoq h he hf'
  · rw [Nat.mul_comm (p ^ n.factorization p) (q ^ n.factorization q)]
    exact omega_two q p _ _ hqq hpp hoq hop h hf' he

end OeisA224
