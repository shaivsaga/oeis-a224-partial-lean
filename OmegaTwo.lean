/-
Copyright 2026 Markus Pattung.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SquareCounts

/-!
# The two-prime case of the square-residue congruence

Let `n = p ^ e * q ^ f` with distinct odd primes and positive exponents.
Write `A = a n`. If the congruence holds, the integer quotient
`k = (n² - 1) / (A (A - 1))` is not a square. Bounds on the two local ratios
`a (p ^ e) / p ^ e` give an interval for `k`. The interval test below uses
natural numbers throughout, with independent denominators for the two ends.

For `67 ≤ p < q` the only integer in the interval is 16, a square.
For each smaller odd prime `p`, a finite certificate handles every exponent
and every larger prime. It bisects ranges of odd values of `q`, splitting
off `f = 1` since the local ratio is then above one half. Only unresolved
singletons need further tests. The certificate also checks the exponent
tails and the unbounded range of `q`.
-/

@[expose] public section

namespace OeisA224
namespace OmegaTwo

/-- Lower and upper bounds `l / d` and `u / v`, and a lower bound `N` on the modulus. -/
structure Box where
  l : ℕ
  d : ℕ
  u : ℕ
  v : ℕ
  N : ℕ

/-- The box bounds the modulus `x` and the ratio `y / x`. -/
structure Covers (b : Box) (x y : ℕ) : Prop where
  dp : 0 < b.d
  vp : 0 < b.v
  np : 0 < b.N
  size : b.N ≤ x
  lo : b.l * x ≤ b.d * y
  hi : b.v * y ≤ b.u * x

def pair (b c : Box) : Box :=
  ⟨b.l * c.l, b.d * c.d, b.u * c.u, b.v * c.v, b.N * c.N⟩

lemma Covers.pair {b c : Box} {x y z w : ℕ} (hb : Covers b x y) (hc : Covers c z w) :
    Covers (OmegaTwo.pair b c) (x * z) (y * w) := by
  refine ⟨Nat.mul_pos hb.dp hc.dp, Nat.mul_pos hb.vp hc.vp, Nat.mul_pos hb.np hc.np,
    Nat.mul_le_mul hb.size hc.size, ?_, ?_⟩
  · change b.l * c.l * (x * z) ≤ b.d * c.d * (y * w)
    rw [mul_mul_mul_comm b.l, mul_mul_mul_comm b.d]
    exact Nat.mul_le_mul hb.lo hc.lo
  · change b.v * c.v * (y * w) ≤ b.u * c.u * (x * z)
    rw [mul_mul_mul_comm b.v, mul_mul_mul_comm b.u]
    exact Nat.mul_le_mul hb.hi hc.hi

/-- The only properties of a hypothetical solution used by the certificate. -/
structure Candidate (n A : ℕ) : Prop where
  gt : 1 < n
  congr : n ^ 2 ≡ 1 [MOD A * (A - 1)]
  quotient : ∃ k : ℕ, n ^ 2 = k * (A * (A - 1)) + 1 ∧ ∀ m : ℕ, k ≠ m ^ 2

/-- We only need to skip these four squares. Skipping fewer would still be sound. -/
def skipSquare (t : ℕ) : ℕ :=
  if t = 9 ∨ t = 16 ∨ t = 25 ∨ t = 36 then t + 1 else t

lemma skip_le {t k : ℕ} (ht : t ≤ k) (hk : ∀ m : ℕ, k ≠ m ^ 2) : skipSquare t ≤ k := by
  have h₃ : k ≠ 9 := hk 3
  have h₄ : k ≠ 16 := hk 4
  have h₅ : k ≠ 25 := hk 5
  have h₆ : k ≠ 36 := hk 6
  unfold skipSquare
  split <;> omega

/-- For a box with `N l > d` the open interval for the quotient is
`(v² / u², N d² / (l (N l - d)))`. Start at the first integer above the
lower endpoint, skip a known square if necessary, and test against the
upper endpoint. If `N l ≤ d`, truncated subtraction makes the test fail. -/
def discard (b : Box) : Bool :=
  decide (b.N * b.d ^ 2 ≤ skipSquare (b.v ^ 2 / b.u ^ 2 + 1) * b.l * (b.N * b.l - b.d))

/-- From `k A (A - 1) = n² - 1` one gets `k A² > n²` and
`k A (A - 1) < n²`. Clearing denominators gives both strict tests. -/
lemma discard_sound {b : Box} {n A : ℕ} (hb : Covers b n A)
    (h : discard b = true) (hc : Candidate n A) : False := by
  obtain ⟨k, heq, hns⟩ := hc.quotient
  have hn : 1 < n ^ 2 := by
    rw [sq]
    exact hc.gt.trans_le (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hc.gt))
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at heq
    omega
  have ha : 1 < A := by
    by_contra hz
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt hz), mul_zero, mul_zero] at heq
    omega
  have hka : 1 < k * A := ha.trans_le (Nat.le_mul_of_pos_left A hk)
  have hsq : n ^ 2 < k * A ^ 2 := by
    calc
      n ^ 2 = k * (A * (A - 1)) + 1 := heq
      _ < k * (A * (A - 1)) + k * A := Nat.add_lt_add_left hka _
      _ = k * (A * ((A - 1) + 1)) := by ring
      _ = k * A ^ 2 := by
        rw [Nat.sub_add_cancel ha.le, sq]
  have hlow : b.v ^ 2 < k * b.u ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := n ^ 2)
    calc
      b.v ^ 2 * n ^ 2 < b.v ^ 2 * (k * A ^ 2) :=
        Nat.mul_lt_mul_of_pos_left hsq (pow_pos hb.vp 2)
      _ = k * ((b.v * A) * (b.v * A)) := by ring
      _ ≤ k * ((b.u * n) * (b.u * n)) := Nat.mul_le_mul_left k (Nat.mul_le_mul hb.hi hb.hi)
      _ = k * b.u ^ 2 * n ^ 2 := by ring
  have hu : 0 < b.u ^ 2 := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hlow
    exact Nat.not_lt_zero _ hlow
  have hdiv : b.v ^ 2 / b.u ^ 2 < k := (Nat.div_lt_iff_lt_mul hu).2 hlow
  have ht := skip_le (Nat.succ_le_of_lt hdiv) hns
  have hcut : (b.N * b.l - b.d) * n ≤ b.N * b.d * (A - 1) := by
    rw [Nat.sub_mul, Nat.mul_sub, mul_one]
    have h₁ : b.N * b.l * n ≤ b.N * b.d * A := by
      rw [mul_assoc, mul_assoc]
      exact Nat.mul_le_mul_left _ hb.lo
    have h₂ : b.N * b.d ≤ b.d * n := by
      rw [mul_comm b.N]
      exact Nat.mul_le_mul_left _ hb.size
    exact (Nat.sub_le_sub_right h₁ _).trans (Nat.sub_le_sub_left h₂ _)
  have hhigh : k * b.l * (b.N * b.l - b.d) < b.N * b.d ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := n ^ 2)
    calc
      k * b.l * (b.N * b.l - b.d) * n ^ 2 =
          k * ((b.l * n) * ((b.N * b.l - b.d) * n)) := by ring
      _ ≤ k * ((b.d * A) * (b.N * b.d * (A - 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hb.lo hcut)
      _ = b.N * b.d ^ 2 * (k * (A * (A - 1))) := by ring
      _ < b.N * b.d ^ 2 * n ^ 2 :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hb.np (pow_pos hb.dp 2))
  unfold discard at h
  exact hhigh.not_ge ((of_decide_eq_true h).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)))

/-! ## Bounds for a single prime power -/

structure Factor (p e : ℕ) : Prop where
  prime : p.Prime
  odd : Odd p
  exp : 1 ≤ e

def correction (p e : ℕ) : ℕ :=
  if e % 2 = 0 then p + 2 else 2 * p + 1

def count (p e : ℕ) : ℕ :=
  (p * p ^ e + correction p e) / (2 * (p + 1))

def fixed (p e : ℕ) : Box :=
  ⟨count p e, p ^ e, count p e, p ^ e, p ^ e⟩

def tail (p i : ℕ) : Box :=
  ⟨p, 2 * (p + 1), p * p ^ i + 2 * p + 1, 2 * (p + 1) * p ^ i, p ^ i⟩

def unbounded (L : ℕ) : Box :=
  ⟨L, 2 * (L + 1), L + 1, 2 * L, L⟩

def linear (L H : ℕ) : Box :=
  ⟨H + 1, 2 * H, L + 1, 2 * L, L⟩

def higher (L H : ℕ) : Box :=
  ⟨L, 2 * (L + 1), H * L ^ 2 + 2 * (H + 1), 2 * (H + 1) * L ^ 2, L ^ 2⟩

/-- Transitivity of a ratio bound, without division. -/
lemma rescale {a b c d x y : ℕ} (hc : 0 < c) (hab : a * c ≤ b * d)
    (hxy : d * x ≤ c * y) : a * x ≤ b * y := by
  refine Nat.le_of_mul_le_mul_right ?_ hc
  calc
    a * x * c = a * c * x := by ring
    _ ≤ b * d * x := Nat.mul_le_mul_right _ hab
    _ = b * (d * x) := by ring
    _ ≤ b * (c * y) := Nat.mul_le_mul_left _ hxy
    _ = b * y * c := by ring

namespace Factor

variable {p e : ℕ}

lemma pos (h : Factor p e) : 0 < p ^ e := pow_pos h.prime.pos _

lemma base (h : Factor p e) : p ≤ p ^ e := by
  simpa only [pow_one] using Nat.pow_le_pow_right h.prime.pos h.exp

lemma formula (h : Factor p e) :
    2 * (p + 1) * a (p ^ e) = p * p ^ e + correction p e := by
  unfold correction
  rw [odd_prime_power_count p e h.prime h.odd h.exp, pow_succ, mul_comm (p ^ e) p]

lemma count_eq (h : Factor p e) : count p e = a (p ^ e) := by
  have hd : 0 < 2 * (p + 1) := by omega
  unfold count
  rw [← h.formula, Nat.mul_div_cancel_left _ hd]

lemma covers_fixed (h : Factor p e) : Covers (fixed p e) (p ^ e) (a (p ^ e)) := by
  unfold fixed
  rw [h.count_eq]
  exact ⟨h.pos, h.pos, h.pos, le_rfl, (mul_comm _ _).le, (mul_comm _ _).le⟩

lemma lower (h : Factor p e) {L : ℕ} (hL : L ≤ p) :
    L * p ^ e ≤ 2 * (L + 1) * a (p ^ e) := by
  have h₁ : p * p ^ e ≤ 2 * (p + 1) * a (p ^ e) := by
    rw [h.formula]
    exact Nat.le_add_right _ _
  refine rescale ?_ ?_ h₁
  · omega
  · nlinarith only [hL]

lemma upper (h : Factor p e) {r : ℕ} (hr : r ≤ p ^ e) :
    2 * (p + 1) * r * a (p ^ e) ≤ (p * r + 2 * p + 1) * p ^ e := by
  have hc : correction p e ≤ 2 * p + 1 := by
    have := h.prime.two_le
    unfold correction
    split <;> omega
  calc
    2 * (p + 1) * r * a (p ^ e) = r * (2 * (p + 1) * a (p ^ e)) := by ring
    _ = r * (p * p ^ e + correction p e) := by rw [h.formula]
    _ ≤ (p * r + 2 * p + 1) * p ^ e := by
      nlinarith only [Nat.mul_le_mul hr hc]

lemma covers_tail (h : Factor p e) {i : ℕ} (hi : i ≤ e) :
    Covers (tail p i) (p ^ e) (a (p ^ e)) := by
  have hpow := Nat.pow_le_pow_right h.prime.pos hi
  have hp : 0 < p ^ i := pow_pos h.prime.pos _
  have hd : 0 < 2 * (p + 1) := by omega
  exact ⟨hd, Nat.mul_pos hd hp, hp, hpow, h.lower le_rfl, h.upper hpow⟩

lemma covers_unbounded (h : Factor p e) {L : ℕ} (hL : 0 < L) (hl : L ≤ p) :
    Covers (unbounded L) (p ^ e) (a (p ^ e)) := by
  refine ⟨?_, ?_, hL, hl.trans h.base, h.lower hl, ?_⟩
  · change 0 < 2 * (L + 1)
    omega
  · change 0 < 2 * L
    omega
  · change 2 * L * a (p ^ e) ≤ (L + 1) * p ^ e
    refine rescale ?_ ?_ (h.upper h.base)
    · omega
    · nlinarith only [Nat.mul_le_mul_right (2 * (p + 1)) hl]

lemma covers_linear (h : Factor p 1) {L H : ℕ} (hL : 0 < L) (hl : L ≤ p) (hh : p ≤ H) :
    Covers (linear L H) (p ^ 1) (a (p ^ 1)) := by
  have h₁ : 2 * a (p ^ 1) = p + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p + 1 by omega)
    have hf := h.formula
    norm_num [correction] at hf ⊢
    nlinarith only [hf]
  refine ⟨?_, ?_, hL, hl.trans h.base, ?_, (h.covers_unbounded hL hl).hi⟩
  · change 0 < 2 * H
    omega
  · change 0 < 2 * L
    omega
  · change (H + 1) * p ^ 1 ≤ 2 * H * a (p ^ 1)
    rw [mul_comm 2 H, mul_assoc, h₁, pow_one]
    nlinarith only [hh]

/-- For `e ≥ 2` use `p / (2(p+1)) + 1 / L²` as an upper bound, then replace
`p` by `H` in the first term. -/
lemma covers_higher (h : Factor p e) (he : 2 ≤ e) {L H : ℕ}
    (hL : 0 < L) (hl : L ≤ p) (hh : p ≤ H) :
    Covers (higher L H) (p ^ e) (a (p ^ e)) := by
  have hpow := (Nat.pow_le_pow_left hl 2).trans (Nat.pow_le_pow_right h.prime.pos he)
  refine ⟨?_, ?_, pow_pos hL 2, hpow, h.lower hl, ?_⟩
  · change 0 < 2 * (L + 1)
    omega
  · change 0 < 2 * (H + 1) * L ^ 2
    positivity
  · change 2 * (H + 1) * L ^ 2 * a (p ^ e) ≤ (H * L ^ 2 + 2 * (H + 1)) * p ^ e
    refine rescale ?_ ?_ (h.upper hpow)
    · omega
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hh
      rw [ht]
      refine le_trans (Nat.le_add_right _ (2 * L ^ 4 * t + 2 * L ^ 2 * (p + t + 1)))
        (le_of_eq ?_)
      ring

end Factor

/-! ## The certificate checker -/

/-- A row fixes a box for the first prime power. When `single` is true we
also know the exact modulus and count, so a remainder test is available. -/
structure Row where
  box : Box
  single : Bool

structure Models (r : Row) (x y : ℕ) : Prop where
  bounds : Covers r.box x y
  point : r.single = true → x = r.box.N ∧ y = r.box.l

def pointTest (r : Row) (q j : ℕ) : Bool :=
  if r.single then
    let A := r.box.l * count q j
    decide (¬ ((r.box.N * q ^ j) ^ 2 ≡ 1 [MOD A * (A - 1)]))
  else
    discard (pair r.box (fixed q j))

lemma pointTest_sound {r : Row} {x y q f : ℕ} (hr : Models r x y) (hq : Factor q f)
    (hc : Candidate (x * q ^ f) (y * a (q ^ f))) (ok : pointTest r q f = true) : False := by
  unfold pointTest at ok
  split at ok
  · rename_i hs
    obtain ⟨hx, hy⟩ := hr.point hs
    have hm := hc.congr
    rw [hx, hy, ← hq.count_eq] at hm
    exact (of_decide_eq_true ok) hm
  · exact discard_sound (hr.bounds.pair hq.covers_fixed) ok hc

/-- Try the entire tail `j ≤ f` first. A failed test peels off `f = j`.
At depth zero the tail itself must pass. -/
def checkTail (r : Row) (q : ℕ) : ℕ → ℕ → Bool
  | 0, j => discard (pair r.box (tail q j))
  | k + 1, j => discard (pair r.box (tail q j)) ||
      (pointTest r q j && checkTail r q k (j + 1))

lemma checkTail_sound {r : Row} {x y q f k j : ℕ} (hr : Models r x y) (hq : Factor q f)
    (hc : Candidate (x * q ^ f) (y * a (q ^ f))) (hj : j ≤ f)
    (ok : checkTail r q k j = true) : False := by
  induction k generalizing j with
  | zero =>
    rw [checkTail] at ok
    exact discard_sound (hr.bounds.pair (hq.covers_tail hj)) ok hc
  | succ k ih =>
    rw [checkTail, Bool.or_eq_true_iff, Bool.and_eq_true_iff] at ok
    rcases ok with ht | ⟨h₁, h₂⟩
    · exact discard_sound (hr.bounds.pair (hq.covers_tail hj)) ht hc
    · by_cases he : j = f
      · subst j
        exact pointTest_sound hr hq hc h₁
      · exact ih (j := j + 1) (by omega) h₂

/-- Test `L, L+2, …, L+2(2^d - 1)`. The left and right halves are visited
only when the interval test does not already exclude the entire range. -/
def bisect (b : Box) (bounds : ℕ → ℕ → Box) (leaf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, L => discard (pair b (bounds L L)) || leaf L
  | d + 1, L => discard (pair b (bounds L (L + 2 * 2 ^ (d + 1) - 2))) ||
      (bisect b bounds leaf d L && bisect b bounds leaf d (L + 2 * 2 ^ d))

lemma bisect_sound {b : Box} {bounds : ℕ → ℕ → Box} {leaf : ℕ → Bool}
    {x y z w q d L j : ℕ} (hb : Covers b x y) (hc : Candidate (x * z) (y * w))
    (hbox : ∀ l u : ℕ, 0 < l → l ≤ q → q ≤ u → Covers (bounds l u) z w)
    (hleaf : leaf q = true → False)
    (hL : 0 < L) (hs : q = L + 2 * j) (hj : j < 2 ^ d)
    (ok : bisect b bounds leaf d L = true) : False := by
  induction d generalizing L j with
  | zero =>
    rw [pow_zero] at hj
    have he : L = q := by omega
    subst L
    rw [bisect, Bool.or_eq_true_iff] at ok
    rcases ok with ht | ht
    · exact discard_sound (hb.pair (hbox q q hL le_rfl le_rfl)) ht hc
    · exact hleaf ht
  | succ d ih =>
    rw [bisect, Bool.or_eq_true_iff, Bool.and_eq_true_iff] at ok
    rcases ok with ht | ⟨h₁, h₂⟩
    · have hu : q ≤ L + 2 * 2 ^ (d + 1) - 2 := by
        rw [pow_succ] at hj ⊢
        omega
      exact discard_sound (hb.pair (hbox L _ hL (by omega) hu)) ht hc
    · rw [pow_succ] at hj
      by_cases hm : j < 2 ^ d
      · exact ih (L := L) (j := j) hL hs hm h₁
      · exact ih (L := L + 2 * 2 ^ d) (j := j - 2 ^ d)
          (by omega) (by omega) (by omega) h₂

/-- The first test handles all larger bases. On the finite part use separate
bounds for `f = 1` and `2 ≤ f`, with the last exponent tail starting at five. -/
def testRow (r : Row) (L d : ℕ) : Bool :=
  discard (pair r.box (unbounded (L + 2 * 2 ^ d))) &&
    (bisect r.box linear (fun q => pointTest r q 1) d L &&
     bisect r.box higher (fun q => checkTail r q 3 2) d L)

lemma testRow_sound {r : Row} {x y q f L d j : ℕ} (hr : Models r x y) (hq : Factor q f)
    (hc : Candidate (x * q ^ f) (y * a (q ^ f))) (hL : 0 < L)
    (hs : q = L + 2 * j) (ok : testRow r L d = true) : False := by
  rw [testRow, Bool.and_eq_true_iff, Bool.and_eq_true_iff] at ok
  obtain ⟨ht, h₁, h₂⟩ := ok
  by_cases hj : j < 2 ^ d
  · by_cases hf : f = 1
    · subst f
      exact bisect_sound (bounds := linear) (leaf := fun t => pointTest r t 1)
        hr.bounds hc (fun _ _ hl h₃ h₄ => hq.covers_linear hl h₃ h₄)
        (pointTest_sound hr hq hc) hL hs hj h₁
    · have hf₂ : 2 ≤ f := by
        have := hq.exp
        omega
      exact bisect_sound (bounds := higher) (leaf := fun t => checkTail r t 3 2)
        hr.bounds hc (fun _ _ hl h₃ h₄ => hq.covers_higher hf₂ hl h₃ h₄)
        (checkTail_sound (k := 3) hr hq hc hf₂) hL hs hj h₂
  · have hu : L + 2 * 2 ^ d ≤ q := by omega
    exact discard_sound (hr.bounds.pair (hq.covers_unbounded (by omega) hu)) ht hc

/-- Check `k` exact exponents starting at `i`, followed by one infinite tail. -/
def testP (p d : ℕ) : ℕ → ℕ → Bool
  | 0, i => testRow ⟨tail p i, false⟩ (p + 2) d
  | k + 1, i => testRow ⟨fixed p i, true⟩ (p + 2) d && testP p d k (i + 1)

lemma testP_sound {p q e f d k i : ℕ} (hp : Factor p e) (hq : Factor q f)
    (hpq : p < q) (hc : Candidate (p ^ e * q ^ f) (a (p ^ e) * a (q ^ f)))
    (hi : i ≤ e) (ok : testP p d k i = true) : False := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, q = p + 2 + 2 * j := by
    obtain ⟨s, hs⟩ := hp.odd
    obtain ⟨t, ht⟩ := hq.odd
    exact ⟨t - s - 1, by omega⟩
  induction k generalizing i with
  | zero =>
    rw [testP] at ok
    have hr : Models ⟨tail p i, false⟩ (p ^ e) (a (p ^ e)) :=
      ⟨hp.covers_tail hi, by simp⟩
    exact testRow_sound hr hq hc (by omega) hj ok
  | succ k ih =>
    rw [testP, Bool.and_eq_true_iff] at ok
    by_cases he : i = e
    · subst i
      have hr : Models ⟨fixed p e, true⟩ (p ^ e) (a (p ^ e)) :=
        ⟨hp.covers_fixed, fun _ => ⟨rfl, hp.count_eq.symm⟩⟩
      exact testRow_sound hr hq hc (by omega) hj ok.1
    · exact ih (i := i + 1) (by omega) ok.2

/-- The two parameters are the number of exact `p` exponents and the
bisection depth. These are search hints. Correctness of any choice follows
from `testP_sound` if its Boolean test succeeds. -/
def searchParams : ℕ → ℕ × ℕ
  | 3 => (11, 9)
  | 5 => (9, 12)
  | 7 => (7, 8)
  | 11 => (6, 11)
  | 13 => (4, 7)
  | 17 => (4, 9)
  | 19 => (4, 7)
  | 23 => (3, 6)
  | 29 => (3, 9)
  | 31 => (3, 11)
  | 37 => (3, 7)
  | 41 => (3, 6)
  | 43 => (3, 6)
  | 47 => (2, 5)
  | 53 => (2, 4)
  | 59 => (2, 3)
  | 61 => (2, 3)
  | _ => (0, 0)

def certificate (p : ℕ) : Bool :=
  testP p (searchParams p).2 (searchParams p).1 1

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
lemma small_certificates (p : ℕ) (hl : 3 ≤ p) (hu : p < 67) :
    p.Prime → certificate p = true := by
  interval_cases p using hl, hu <;> decide +kernel

lemma exclude_candidate {p q e f : ℕ} (hp : Factor p e) (hq : Factor q f) (hpq : p < q)
    (hc : Candidate (p ^ e * q ^ f) (a (p ^ e) * a (q ^ f))) : False := by
  by_cases h : 67 ≤ p
  · have h₆₇ : 0 < (67 : ℕ) := by decide
    have hb := (hp.covers_unbounded h₆₇ h).pair (hq.covers_unbounded h₆₇ (h.trans hpq.le))
    exact discard_sound hb (by decide +kernel) hc
  · have ok := small_certificates p (hp.prime.odd_iff.mp hp.odd) (by omega) hp.prime
    unfold certificate at ok
    exact testP_sound hp hq hpq hc hp.exp ok

end OmegaTwo

/-- No product of powers of two distinct odd primes satisfies the congruence. -/
theorem omega_two (p q e f : ℕ) (hp : p.Prime) (hq : q.Prime) (hpOdd : Odd p)
    (hqOdd : Odd q) (hpq : p < q) (he : 1 ≤ e) (hf : 1 ≤ f) :
    ¬ ((p ^ e * q ^ f) ^ 2 ≡ 1 [MOD a (p ^ e * q ^ f) * (a (p ^ e * q ^ f) - 1)]) := by
  intro h
  have hP : OmegaTwo.Factor p e := ⟨hp, hpOdd, he⟩
  have hQ : OmegaTwo.Factor q f := ⟨hq, hqOdd, hf⟩
  have hu : 1 < p ^ e := hp.one_lt.trans_le hP.base
  have hv : 1 < q ^ f := hq.one_lt.trans_le hQ.base
  have hn : 1 < p ^ e * q ^ f := hu.trans_le (Nat.le_mul_of_pos_right _ hQ.pos)
  have ho : Odd (p ^ e * q ^ f) := Odd.mul hpOdd.pow hqOdd.pow
  have hnp := Nat.not_prime_mul hu.ne' hv.ne'
  have ha := a_mul_of_coprime _ _ hP.pos hQ.pos (Nat.coprime_pow_primes e f hp hq hpq.ne)
  obtain ⟨k, heq⟩ := quotient_exists _ hn h
  have hns := quotient_not_square _ k hn ho hnp heq
  apply OmegaTwo.exclude_candidate hP hQ hpq
  rw [← ha]
  exact ⟨hn, h, k, heq, hns⟩

end OeisA224
