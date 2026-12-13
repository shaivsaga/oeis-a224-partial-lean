/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Counting squares modulo an odd number

The definition of `a` is that of Formal Conjectures, OEIS/224. The prime-power
recurrence counts unit and nonunit squares separately. The Chinese remainder theorem
then lets us remove one complete prime power at a time.
-/

@[expose] public section

namespace OeisA224

/-- The number of squares modulo $n$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    Finset.card ((Finset.range n).image (fun k : ℕ => k ^ 2 % n))

/-- The congruence forces oddness and gives an integral quotient. -/
lemma square_modEq_one_iff_odd_and_dvd (n : ℕ) (hn : 1 < n) :
    (n ^ 2 ≡ 1 [MOD a n * (a n - 1)]) ↔
      Odd n ∧ a n * (a n - 1) ∣ (n - 1) * (n + 1) := by
  have hsq : n ^ 2 = (n - 1) * (n + 1) + 1 := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      ring
  have hd : (1 ≡ n ^ 2 [MOD a n * (a n - 1)]) ↔
      a n * (a n - 1) ∣ (n - 1) * (n + 1) := by
    have hpos : 1 ≤ n ^ 2 := pow_pos (by omega : 0 < n) 2
    rw [Nat.modEq_iff_dvd' hpos, hsq, Nat.add_sub_cancel]
  constructor
  · intro h
    have hm := hd.mp h.symm
    refine ⟨⟨n / 2, ?_⟩, hm⟩
    have he : 2 ∣ a n * (a n - 1) := by
      by_cases ha : 2 ∣ a n
      · exact dvd_mul_of_dvd_left ha _
      · exact dvd_mul_of_dvd_right (show 2 ∣ a n - 1 by omega) _
    rcases Nat.prime_two.dvd_mul.mp (dvd_trans he hm) with h₁ | h₂ <;> omega
  · rintro ⟨_, h⟩
    exact (hd.mpr h).symm

/-- Express the congruence as an equality in the natural numbers. -/
lemma quotient_exists (n : ℕ) (hn : 1 < n)
    (h : n ^ 2 ≡ 1 [MOD a n * (a n - 1)]) :
    ∃ k : ℕ, n ^ 2 = k * (a n * (a n - 1)) + 1 := by
  have hs : 1 ≤ n ^ 2 := pow_pos (show 0 < n by omega) 2
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hs).mp h.symm
  refine ⟨k, ?_⟩
  calc
    n ^ 2 = n ^ 2 - 1 + 1 := (Nat.sub_add_cancel hs).symm
    _ = k * (a n * (a n - 1)) + 1 := by rw [hk, Nat.mul_comm k]

set_option maxHeartbeats 1200000 in
/-- Closed formula for an odd prime power, with the parity correction. -/
lemma odd_prime_power_count (p e : ℕ) (hp : p.Prime) (ho : Odd p)
    (_he : 1 ≤ e) :
    2 * (p + 1) * a (p ^ e) =
      p ^ (e + 1) + (if e % 2 = 0 then p + 2 else 2 * p + 1) := by
  classical
  let f (m x : ℕ) := x * x % m
  let R (m : ℕ) := (Finset.range m).image (f m)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := ho
    omega
  have hall (m x : ℕ) (hm : 0 < m) : f m x ∈ R m := by
    refine Finset.mem_image.mpr ⟨x % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
    exact (Nat.mul_mod x x m).symm
  -- Squaring a multiple of p removes two powers of p from the modulus.
  have hscale (k : ℕ) :
      (((Finset.range (p ^ k)).image (fun t => p * t)).image
        (f (p ^ (k + 1)))).card = (R (p ^ (k - 1))).card := by
    cases k with
    | zero => simp [R, Finset.range_one]
    | succ j =>
      let g : ℕ → ℕ := fun t => p ^ 2 * t
      have hg : Function.Injective g := by
        intro x y h
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) h
      have hmul (x : ℕ) : f (p ^ (j + 1 + 1)) (p * x) = g (f (p ^ j) x) := by
        dsimp [f, g]
        rw [show p ^ (j + 1 + 1) = p ^ 2 * p ^ j by
              rw [pow_succ, pow_succ]; ring,
            show p * x * (p * x) = p ^ 2 * (x * x) by ring,
            Nat.mul_mod_mul_left]
      have hmono : p ^ j ≤ p ^ (j + 1) := by
        rw [pow_succ]
        simpa using Nat.mul_le_mul_left (p ^ j) hp.one_lt.le
      have himg : ((Finset.range (p ^ (j + 1))).image (fun t => p * t)).image
          (f (p ^ (j + 1 + 1))) = (R (p ^ j)).image g := by
        ext z
        constructor
        · intro hz
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_image.mpr
            ⟨f (p ^ j) x, hall _ _ (pow_pos hp.pos _), (hmul x).symm⟩
        · intro hz
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
          refine Finset.mem_image.mpr ⟨p * x, ?_, hmul x⟩
          exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hx) hmono), rfl⟩
      rw [himg, Finset.card_image_of_injective _ hg] <;> rfl
  -- The units have exactly two square roots per square, related by reflection.
  have hrec (k : ℕ) : 2 * (R (p ^ (k + 1))).card + p ^ k =
      p ^ (k + 1) + 2 * (R (p ^ (k - 1))).card := by
    let N := p ^ (k + 1)
    let D := (Finset.range (p ^ k)).image (fun t => p * t)
    let U := (Finset.range N).filter (fun x => ¬ p ∣ x)
    let L := U.filter (fun x => x < N - x)
    let W := L.image (fun x => N - x)
    have hN : N = p * p ^ k := by
      dsimp [N]
      rw [pow_succ, Nat.mul_comm]
    have hpN : p ∣ N := by
      rw [hN]
      exact dvd_mul_right _ _
    have hp2 : ¬ p ∣ 2 := by
      intro hd
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    have mD (x : ℕ) : x ∈ D ↔ x < N ∧ p ∣ x := by
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        rw [hN]
        exact ⟨(Nat.mul_lt_mul_left hp.pos).mpr (Finset.mem_range.mp hy),
          dvd_mul_right _ _⟩
      · rintro ⟨hx, y, rfl⟩
        rw [hN] at hx
        exact Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr
          ((Nat.mul_lt_mul_left hp.pos).mp hx), rfl⟩
    have mU (x : ℕ) : x ∈ U ↔ x < N ∧ ¬ p ∣ x := by
      simp only [U, Finset.mem_filter, Finset.mem_range]
    have mL (x : ℕ) : x ∈ L ↔ x ∈ U ∧ x < N - x := by
      simp only [L, Finset.mem_filter]
    have hDU : D ∪ U = Finset.range N := by
      ext x
      rw [Finset.mem_union, mD, mU, Finset.mem_range]
      tauto
    have hdDU : Disjoint D U := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      exact ((mU x).mp hy).2 ((mD x).mp hx).2
    have hmirror (x : ℕ) (hx : x ∈ U) : N - x ∈ U ∧ N - x ≠ x := by
      obtain ⟨hxN, hxp⟩ := (mU x).mp hx
      have hx0 : 0 < x := by
        by_contra h
        have hz : x = 0 := by omega
        exact hxp (by rw [hz]; exact dvd_zero _)
      constructor
      · refine (mU _).mpr ⟨by omega, ?_⟩
        intro hd
        have hh := Nat.dvd_sub hpN hd
        rw [show N - (N - x) = x by omega] at hh
        exact hxp hh
      · intro heq
        have hd : p ∣ 2 * x := by
          rw [show 2 * x = N by omega]
          exact hpN
        exact (hp.dvd_mul.mp hd).elim hp2 hxp
    have hLW : L ∪ W = U := by
      ext x
      rw [Finset.mem_union]
      constructor
      · rintro (hx | hx)
        · exact ((mL x).mp hx).1
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact (hmirror y ((mL y).mp hy).1).1
      · intro hx
        by_cases h : x < N - x
        · exact Or.inl ((mL x).mpr ⟨hx, h⟩)
        · have hxN := ((mU x).mp hx).1
          obtain ⟨hm, hne⟩ := hmirror x hx
          exact Or.inr (Finset.mem_image.mpr
            ⟨N - x, (mL _).mpr ⟨hm, by omega⟩, by omega⟩)
    have hdLW : Disjoint L W := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      have h₁ := ((mL _).mp hx).2
      have h₂ := ((mL _).mp hy).2
      omega
    have hcD : D.card = p ^ k := by
      have hinj : Function.Injective (fun t : ℕ => p * t) := by
        intro x y h
        exact Nat.eq_of_mul_eq_mul_left hp.pos h
      exact (Finset.card_image_of_injective (Finset.range (p ^ k)) hinj).trans
        (Finset.card_range _)
    have hcW : W.card = L.card := by
      change (L.image (fun x => N - x)).card = L.card
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      have hxN := ((mU x).mp ((mL x).mp hx).1).1
      have hyN := ((mU y).mp ((mL y).mp hy).1).1
      change N - x = N - y at hxy
      omega
    have hc : N = p ^ k + (L.card + L.card) := by
      have hh := Finset.card_union_of_disjoint hdDU
      rw [hDU, Finset.card_range, hcD, ← hLW,
        Finset.card_union_of_disjoint hdLW, hcW] at hh
      exact hh
    have hsym (x : ℕ) (hx : x < N) : f N (N - x) = f N x := by
      have hid : (N - x) * (N - x) + 2 * x * N = x * x + N * N := by
        generalize ht : N - x = t
        have hNt : N = t + x := by omega
        rw [hNt]
        ring
      have hrem (a b : ℕ) : (a + b * N) % N = a % N := by
        rw [Nat.add_mod]
        simp
      change (N - x) * (N - x) % N = x * x % N
      rw [← hrem ((N - x) * (N - x)) (2 * x), hid, hrem]
    have him : U.image (f N) = L.image (f N) := by
      ext t
      constructor
      · intro ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        rw [← hLW, Finset.mem_union] at hx
        rcases hx with hx | hx
        · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          have hyN := ((mU y).mp ((mL y).mp hy).1).1
          exact Finset.mem_image.mpr ⟨y, hy, (hsym y hyN).symm⟩
      · intro ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_image.mpr ⟨x, ((mL x).mp hx).1, rfl⟩
    have hpf (x : ℕ) : p ∣ f N x ↔ p ∣ x := by
      have hm : f N x + N * (x * x / N) = x * x := Nat.mod_add_div _ _
      have hd : p ∣ N * (x * x / N) := dvd_mul_of_dvd_left hpN _
      constructor
      · intro hh
        have hsq := dvd_add hh hd
        rw [hm] at hsq
        exact (hp.dvd_mul.mp hsq).elim id id
      · intro hh
        have hs : p ∣ x * x := dvd_mul_of_dvd_left hh _
        have hsub := Nat.dvd_sub hs hd
        rwa [show x * x - N * (x * x / N) = f N x by omega] at hsub
    have hdimg : Disjoint (D.image (f N)) (L.image (f N)) := by
      refine Finset.disjoint_left.mpr ?_
      intro t ht hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hu
      have hdx := (hpf x).mpr ((mD x).mp hx).2
      rw [← heq] at hdx
      exact ((mU y).mp ((mL y).mp hy).1).2 ((hpf y).mp hdx)
    have hcancel (b c : ℕ) (hb : ¬ p ∣ b) (hbc : N ∣ b * c) : N ∣ c := by
      have hco : Nat.Coprime N b :=
        (hp.coprime_iff_not_dvd.mpr hb).pow_left (k + 1)
      exact hco.dvd_of_dvd_mul_left hbc
    have hno (x y : ℕ) (hx : x ∈ L) (hlt : y < x)
        (heq : f N x = f N y) : False := by
      obtain ⟨hxU, hxL⟩ := (mL x).mp hx
      obtain ⟨hxN, hxp⟩ := (mU x).mp hxU
      have hle : y * y ≤ x * x := Nat.mul_le_mul hlt.le hlt.le
      have hmod : y * y ≡ x * x [MOD N] := heq.symm
      have hd := (Nat.modEq_iff_dvd' hle).mp hmod
      have hprod : (x - y) * (x + y) + y * y = x * x := by
        generalize hz : x - y = z
        have hxz : x = z + y := by omega
        rw [hxz]
        ring
      rw [show x * x - y * y = (x - y) * (x + y) by omega] at hd
      by_cases hpd : p ∣ x - y
      · have hps : ¬ p ∣ x + y := by
          intro h
          have hh := dvd_add hpd h
          rw [show x - y + (x + y) = 2 * x by omega] at hh
          exact (hp.dvd_mul.mp hh).elim hp2 hxp
        rw [Nat.mul_comm] at hd
        have hh := Nat.le_of_dvd (show 0 < x - y by omega)
          (hcancel _ _ hps hd)
        omega
      · have hh := Nat.le_of_dvd (show 0 < x + y by omega)
          (hcancel _ _ hpd hd)
        omega
    have hcL : (L.image (f N)).card = L.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy heq
      rcases lt_trichotomy x y with hlt | he | hlt
      · exact (hno y x hy hlt heq.symm).elim
      · exact he
      · exact (hno x y hx hlt heq).elim
    have hR : R N = D.image (f N) ∪ L.image (f N) := by
      change (Finset.range N).image (f N) = _
      rw [← hDU, Finset.image_union, him]
    have hDs : (D.image (f N)).card = (R (p ^ (k - 1))).card := hscale k
    change 2 * (R N).card + p ^ k = N + 2 * (R (p ^ (k - 1))).card
    rw [hR, Finset.card_union_of_disjoint hdimg, hDs, hcL]
    omega
  -- Solve the two-step recurrence, retaining the parity of the exponent.
  have hformula (j : ℕ) : 2 * (p + 1) * (R (p ^ j)).card =
      p ^ (j + 1) + (if j % 2 = 0 then p + 2 else 2 * p + 1) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp [R, Finset.range_one] <;> ring
      | succ k =>
        have hs := congrArg (fun t : ℕ => (p + 1) * t) (hrec k)
        have hr := ih (k - 1) (by omega)
        cases k with
        | zero =>
          norm_num at hs hr ⊢
          nlinarith only [hs, hr]
        | succ i =>
          have hi : (i + 1 + 1) % 2 = i % 2 := by omega
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, hi, pow_succ] at hs hr ⊢
          nlinarith only [hs, hr]
  simpa only [a, if_neg (pow_ne_zero e hp.ne_zero), R, f, pow_two] using hformula e

/-- The exponent-one case has quotient four. -/
lemma odd_prime_product_dvd (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    a p * (a p - 1) ∣ (p - 1) * (p + 1) := by
  have hct := odd_prime_power_count p 1 hp ho le_rfl
  norm_num at hct
  have hid : 2 * a p = p + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p + 1 by omega)
    nlinarith only [hct]
  have haa : 2 * (a p - 1) = p - 1 := by omega
  refine ⟨4, ?_⟩
  calc
    (p - 1) * (p + 1) = 2 * (a p - 1) * (2 * a p) := by rw [haa, hid]
    _ = _ := by ring

/-- The Chinese remainder equivalence preserves the predicate of being a square. -/
lemma a_mul_of_coprime (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hc : Nat.Coprime u v) :
    a (u * v) = a u * a v := by
  classical
  letI : NeZero u := ⟨hu.ne'⟩
  letI : NeZero v := ⟨hv.ne'⟩
  let E := ZMod.chineseRemainder hc
  let S (n : ℕ) := {x : ZMod n // IsSquare x}
  have hcount (n : ℕ) (hn : 0 < n) : a n = Nat.card (S n) := by
    letI : NeZero n := ⟨hn.ne'⟩
    let f (m x : ℕ) := x * x % m
    let R (m : ℕ) := (Finset.range m).image (f m)
    have hval (t : ℕ) (ht : t ∈ R n) : (t : ZMod n).val = t := by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show f n x < n from Nat.mod_lt _ hn)]
    have hmem (z : ZMod n) : z.val ∈ R n ↔ IsSquare z := by
      constructor
      · intro hz
        obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hz
        refine ⟨(x : ZMod n), ?_⟩
        apply ZMod.val_injective n
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
        exact heq.symm
      · rintro ⟨y, rfl⟩
        refine Finset.mem_image.mpr ⟨y.val, Finset.mem_range.mpr y.val_lt, ?_⟩
        exact (ZMod.val_mul y y).symm
    let e₀ : {z : ZMod n // IsSquare z} ≃ ↥(R n) :=
      { toFun := fun z => ⟨z.val.val, (hmem z.val).mpr z.property⟩
        invFun := fun t => ⟨(t.val : ZMod n), (hmem _).mp (by
          rw [hval _ t.property]
          exact t.property)⟩
        left_inv := fun z => Subtype.ext (ZMod.natCast_zmod_val z.val)
        right_inv := fun t => Subtype.ext (hval _ t.property) }
    have hc₀ : Nat.card {z : ZMod n // IsSquare z} = (R n).card := by
      rw [Nat.card_congr e₀, Nat.card_eq_fintype_card, Fintype.card_coe]
    change a n = Nat.card {z : ZMod n // IsSquare z}
    rw [hc₀]
    simp [a, R, f, pow_two, hn.ne']
  have hs (x : ZMod (u * v)) :
      IsSquare x ↔ IsSquare (E x).1 ∧ IsSquare (E x).2 := by
    constructor
    · rintro ⟨y, rfl⟩
      rw [map_mul]
      exact ⟨⟨(E y).1, rfl⟩, ⟨(E y).2, rfl⟩⟩
    · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
      refine ⟨E.symm (y, z), E.injective ?_⟩
      rw [map_mul, E.apply_symm_apply]
      exact Prod.ext hy hz
  let e : S (u * v) ≃ S u × S v :=
    { toFun := fun x =>
        (⟨(E x.1).1, ((hs x.1).mp x.2).1⟩,
         ⟨(E x.1).2, ((hs x.1).mp x.2).2⟩)
      invFun := fun z =>
        ⟨E.symm (z.1.1, z.2.1), (hs _).mpr (by
          rw [E.apply_symm_apply]
          exact ⟨z.1.2, z.2.2⟩)⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x.1)
      right_inv := fun z => Prod.ext
        (Subtype.ext (congrArg Prod.fst (E.apply_symm_apply (z.1.1, z.2.1))))
        (Subtype.ext (congrArg Prod.snd (E.apply_symm_apply (z.1.1, z.2.1)))) }
  rw [hcount _ (Nat.mul_pos hu hv), hcount u hu, hcount v hv,
    Nat.card_congr e, Nat.card_prod]

/-! ## The integral quotient cannot be a square -/

lemma a_pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  rw [a, if_neg hn.ne']
  exact Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr hn, by simp⟩⟩

/-- If `a n` were smaller than the square root, the first `a n + 1` squares
would already give more than `a n` distinct residues. -/
lemma le_a_sq (n : ℕ) (hn : 1 < n) : n ≤ a n ^ 2 := by
  by_contra! h
  let f := fun x : ℕ => x ^ 2 % n
  have hcard : ((Finset.range n).image f).card = a n := by
    rw [a, if_neg (by omega : n ≠ 0)]
  have hsmall : a n + 1 ≤ n :=
    (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (a n)).trans_lt h
  have hf (x : ℕ) (hx : x ∈ Finset.range (a n + 1)) : f x = x ^ 2 := by
    have hx' : x ≤ a n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    exact Nat.mod_eq_of_lt ((Nat.pow_le_pow_left hx' 2).trans_lt h)
  have hinj : Set.InjOn f ↑(Finset.range (a n + 1)) := by
    intro x hx y hy hxy
    rw [hf x hx, hf y hy] at hxy
    exact Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) hxy
  have hle := Finset.card_le_card
    (Finset.image_subset_image (f := f) (Finset.range_mono hsmall))
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcard] at hle
  omega

lemma odd_of_dvd {d n : ℕ} (ho : Odd n) (hd : d ∣ n) : Odd d :=
  Nat.not_even_iff_odd.mp fun he => ho.not_two_dvd_nat (he.two_dvd.trans hd)

/-- A proper factorization produces a collision even after quotienting by
reflection. For `n = u * v`, take the half-difference and half-sum. -/
private lemma half_collision (n : ℕ) (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) :
    ∃ x y : ℕ, x < y ∧ y ≤ n / 2 ∧ y ^ 2 = x ^ 2 + n := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hc
  have ha1 : 1 < a := by
    by_contra! h
    have hh := Nat.mul_le_mul_right b h
    rw [hab, one_mul] at hh
    exact (not_le.mpr hb) hh
  have hb1 : 1 < b := by
    by_contra! h
    have hh := Nat.mul_le_mul_left a h
    rw [hab, mul_one] at hh
    exact (not_le.mpr ha) hh
  have ha2 := Nat.odd_iff.mp (odd_of_dvd ho (show a ∣ n from ⟨b, hab.symm⟩))
  have hb2 := Nat.odd_iff.mp (odd_of_dvd ho
    (show b ∣ n from ⟨a, hab.symm.trans (Nat.mul_comm a b)⟩))
  obtain ⟨u, v, hu, huv, hv, hu2, hv2, hprod⟩ :
      ∃ u v : ℕ, 3 ≤ u ∧ u ≤ v ∧ 3 ≤ v ∧ u % 2 = 1 ∧ v % 2 = 1 ∧ u * v = n := by
    rcases le_total a b with h | h
    · exact ⟨a, b, by omega, h, by omega, ha2, hb2, hab⟩
    · exact ⟨b, a, by omega, h, by omega, hb2, ha2, (Nat.mul_comm b a).trans hab⟩
  have hadd : u + v ≤ n := by
    nlinarith only [Nat.mul_le_mul_left u hv, Nat.mul_le_mul_right v hu, hprod,
      Nat.zero_le u, Nat.zero_le v]
  let x := (v - u) / 2
  let y := (u + v) / 2
  have hvx : v = 2 * x + u := by dsimp [x]; omega
  have hyx : y = x + u := by dsimp [x, y]; omega
  refine ⟨x, y, by omega, by dsimp [y]; omega, ?_⟩
  rw [hyx, ← hprod, hvx]
  ring

/-- At an odd composite modulus the half-interval of representatives
contains a repeated square. -/
lemma two_mul_a_le (n : ℕ) (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) :
    2 * a n ≤ n := by
  let f := fun x : ℕ => x ^ 2 % n
  let H := Finset.range (n / 2 + 1)
  have hsym (x : ℕ) (hx : x < n) : f (n - x) = f x := by
    have hid : (n - x) ^ 2 + 2 * x * n = x ^ 2 + n * n := by
      generalize ht : n - x = t
      have hnt : n = t + x := by omega
      rw [hnt]
      ring
    have hrem (u v : ℕ) : (u + v * n) % n = u % n := by
      rw [Nat.add_mod]
      simp
    change (n - x) ^ 2 % n = x ^ 2 % n
    rw [← hrem ((n - x) ^ 2) (2 * x), hid, hrem]
  have hsub : (Finset.range n).image f ⊆ H.image f := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hx' := Finset.mem_range.mp hx
    by_cases h : x ≤ n / 2
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), rfl⟩
    · exact Finset.mem_image.mpr ⟨n - x, Finset.mem_range.mpr (by omega), hsym _ hx'⟩
  have hstrict : (H.image f).card < H.card := by
    refine lt_of_le_of_ne Finset.card_image_le ?_
    intro he
    obtain ⟨x, y, hxy, hy, hs⟩ := half_collision n hn ho hc
    have hxH : x ∈ H := Finset.mem_range.mpr (by omega)
    have hyH : y ∈ H := Finset.mem_range.mpr (by omega)
    have hEq : f x = f y := by simp [f, hs]
    exact hxy.ne ((Finset.card_image_iff.mp he) hxH hyH hEq)
  have hlt := (Finset.card_le_card hsub).trans_lt hstrict
  have hcard : H.card = n / 2 + 1 := Finset.card_range _
  have ha : ((Finset.range n).image f).card = a n := by
    rw [a, if_neg (by omega : n ≠ 0)]
  rw [hcard, ha] at hlt
  omega

/-- Write the count as `t + 1`. The bounds give `4 < k < 2n`. If `k = m²`,
the squares of `m(2t+1)` and `2n` would differ by just `k - 4`. -/
private lemma quotient_gap (n t k : ℕ) (hn : 1 < n) (hl : n ≤ (t + 1) ^ 2)
    (hu : 2 * (t + 1) ≤ n) (hk : n ^ 2 = k * ((t + 1) * t) + 1) :
    ∀ m : ℕ, k ≠ m ^ 2 := by
  have ht : 1 ≤ t := by
    by_contra! h
    have ht0 : t = 0 := by omega
    rw [ht0] at hl
    norm_num at hl
    omega
  have hk₁ : 4 < k := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right ((t + 1) * t) h
    nlinarith only [hmul, Nat.mul_le_mul hu hu, hk, ht]
  have hden : n ≤ 2 * ((t + 1) * t) := by
    nlinarith only [hl, Nat.mul_le_mul_left (t + 1) ht]
  have hk₂ : k < 2 * n := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right ((t + 1) * t) h
    nlinarith only [hmul, Nat.mul_le_mul_left n hden, hk]
  intro m hm
  subst k
  have hsq : (m * (2 * t + 1)) ^ 2 + 4 = (2 * n) ^ 2 + m ^ 2 := by
    nlinarith only [hk]
  have hlt : 2 * n < m * (2 * t + 1) := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul h h, hk₁, hsq]
  have hle : 2 * n + 1 ≤ m * (2 * t + 1) := hlt
  nlinarith only [Nat.mul_le_mul hle hle, hk₂, hsq, hn]

lemma quotient_not_square (n k : ℕ) (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime)
    (hk : n ^ 2 = k * (a n * (a n - 1)) + 1) :
    ∀ m : ℕ, k ≠ m ^ 2 := by
  have ha := a_pos n (by omega)
  have he : a n - 1 + 1 = a n := Nat.sub_add_cancel ha
  apply quotient_gap n (a n - 1) k hn
  · rw [he]
    exact le_a_sq n hn
  · rw [he]
    exact two_mul_a_le n hn ho hc
  · rw [he]
    exact hk

end OeisA224
