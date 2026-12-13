# Square residues and Ordowski’s congruence

**Verified with Lean 4.35.0, con-ron and nanoda on December 13, 2026.**
For every fixed bound on the number of distinct prime divisors, there are
only finitely many composite exceptions. For at most two distinct prime
divisors there are none. The unrestricted conjecture remains open.

Let $a(n)$ be the number of distinct squares modulo $n$, counting zero.
Thomas Ordowski conjectured that for $n>1$,

$$n^2 \equiv 1 \pmod{a(n)(a(n)-1)}$$

holds exactly when $n$ is an odd prime. The definition comes from
[OEIS A000224](https://oeis.org/A000224) via
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/339eb89fa3ccad70e71e864ec31b33ec5810345e/FormalConjectures/OEIS/224.lean).
The two main statements follow the proposed variants in
[pull request 8773](https://github.com/google-deepmind/formal-conjectures/pull/8773).

## Scope

* **Bounded support.** For each $k$, only finitely many composite solutions
  have at most $k$ distinct prime factors. The bound applies to the number of
  primes, with no restrictions on their sizes or exponents.
* **Fixed count.** For any $d$, the odd composite solutions with exactly $d$
  distinct prime factors form a finite set. When $d \ne 1$ the composite
  restriction can be dropped. At $d=1$ every odd prime is a solution.
* **Fixed set.** If all prime factors belong to a given finite set, the odd
  solutions form a finite set, including any prime solutions.
* **Two-prime case.** The congruence fails for every $p^e q^f$
  with distinct odd primes $p,q$ and positive exponents. Together with the
  even and prime-power cases, this gives the full equivalence for at most
  two distinct prime factors.

Finiteness alone gives neither a uniform bound across all $k$ nor emptiness
for a given $k$.

## Argument

For odd primes, separating unit squares from multiples of $p^2$ gives

$$2(p+1)a(p^e)=p^{e+1}+
  \begin{cases}p+2 & e\text{ even},\\ 2p+1 & e\text{ odd}.\end{cases}$$

The Chinese remainder theorem makes $a$ multiplicative on coprime factors.
For an odd composite, reflection gives a repeated square in the lower half of
the residues. The first few small squares are distinct, so $2a(n)\le n\le
a(n)^2$. Consequently the integral quotient
$K=(n^2-1)/(a(n)(a(n)-1))$ satisfies $4<K<2n$. If $K=m^2$, then
$[m(2a(n)-1)]^2-(2n)^2=K-4$, too small a positive gap between squares.

Along an ultrafilter each natural-valued coordinate stabilizes or tends to
infinity. The prime-power formula gives a positive rational limit for
$a(p^e)/p^e$ in either case. Induction on the number of prime factors does
the same for $a(n)/n$. An unbounded family of composite solutions would
force the integer quotient to converge to a rational square, hence to
stabilize at an integer square. This contradicts the gap argument.

For the two-prime target, each interval stores bounds $l/d\le a(n)/n\le u/v$
and $n\ge N$. When $Nl>d$ the quotient lies strictly between
$v^2/u^2$ and $Nd^2/(l(Nl-d))$. A Boolean checker prunes intervals with
no admissible integer, bisects the remaining odd bases, and handles unbounded
exponents by tail estimates. The Lean source includes a soundness argument
for each pruning step. Independent exact arithmetic replays of the parameter
table visited 4,658 bisection nodes and needed 494 direct remainder tests.
Lean checks the finite part by kernel reduction. The soundness lemmas
cover the omitted intervals, exponent tails and unbounded prime ranges.

## Verification

The two paths have separate build targets and Comparator configurations.
All declarations below are in the `OeisA224` namespace.

| Module | Declaration |
| --- | --- |
| Solution | `conjecture.variants.finite_composite_solutions` |
| Solution | `finite_fixed_count` |
| Solution | `finite_fixed_count_iff` |
| Solution | `finite_fixed_support` |
| OmegaTwo | `omega_two` |
| OmegaTwoSolution | `conjecture.variants.at_most_two_prime_factors` |

`Challenge.lean` and `Solution.lean` verify the finiteness targets:
`Challenge.lean` is a self-contained statement-only module (importing only
`Mathlib`) defining `a` verbatim and stating the four finiteness theorems, while
`Solution.lean` supplies the full zero-`sorry` proofs using the arithmetic in
`SquareCounts.lean` and the limit obstruction in `RatioLimits.lean`.

The optional path adds `OmegaTwo.lean` and `PrimeCases.lean`.
`OmegaTwoChallenge.lean` is a self-contained statement-only module (importing
only `Mathlib`) defining `a` verbatim and stating `OeisA224.omega_two` and
`OeisA224.conjecture.variants.at_most_two_prime_factors`, while
`OmegaTwoSolution.lean` (built atop `OmegaTwo.lean` and `PrimeCases.lean`)
provides the complete zero-`sorry` proof. Comparator checks all theorems and
the shared `OeisA224.a` definition by name. The two paths share only
`SquareCounts.lean`, so either can be built independently.

Both `comparator.json` and `comparator-omega-two.json` use the five standard
Comparator schema fields (`challenge_module`, `solution_module`,
`theorem_names`, `definition_names`, `permitted_axioms`). Local verification via
`./verify.sh` injects `external_kernels` (`con-ron`, `nanoda`) only into a
temporary config under `.lake/verification/`.

| Configuration | Lean kernel | con-ron | nanoda |
| --- | --- | --- | --- |
| `comparator.json` | Accepted | Accepted, 19,785 declarations | Accepted |
| `comparator-omega-two.json` | Accepted | Accepted, 10,169 declarations | Accepted |

On a Linux verification host with elan, Bash, Python 3 and Bubblewrap,
fetch the pinned cache once. Run the two checks separately.

```bash
lake exe cache get
./verify.sh finiteness
./verify.sh omega-two
```

Each invocation validates the Comparator schema and Challenge imports, builds
the named targets with zero warnings on the solution, compares the statements
using `pp.all`, audits `#print axioms`, and invokes `lake comparator` with
Lean’s default kernel, con-ron and nanoda via a temporary runtime config. The
only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
Receipts go under `.lake/verification/` or to a directory supplied as the second
argument.

The Lean code is licensed under Apache-2.0. See [NOTICE](NOTICE) for the
OEIS and Formal Conjectures attributions.
