# The best constant for the Riesz projections onto positive and negative frequencies

A Lean 4 proof of an explicit two-phase formula for the best constant in

    ‖ (|P₊ f|^s + |P₋ f|^s)^(1/s) ‖_p  ≤  C ‖f‖_p        for all f in L^p of the circle,

for every `1 < p < 2` and every `0 < s < ∞`. Here `P₊` is the projection onto the frequencies `n ≥ 0`, and `P₋` the
projection onto the frequencies `n < 0`.

## Result

For `0 ≤ r ≤ 1` and `0 ≤ t ≤ π` let

- `N(r) = (1 + r^s)^(p/s)`,
- `D(r, t) = (1 + r^2 + 2 r cos t)^(p/2)`,
- `B(r, t) = r^(p/2) cos(p t / 2)`.

Let `K(p, s)` be the larger of the following two suprema.

- **One state:** `N(r) / D(r, t)` over all `(r, t)` with `B(r, t) = 0`.
- **Two states:** `(-B_b N_a + B_a N_b) / (-B_b D_a + B_a D_b)` over all `0 < r_a, r_b ≤ 1` and `0 ≤ a < π/p < b ≤ π`,
  where the index `a` means the value at `(r_a, a)` and the index `b` the value at `(r_b, b)`.

The theorems below are in the namespace `RieszTwoPhase`.

- `isLeast_constant`. For `1 < p < 2` and `0 < s`, the number `K(p, s)^(1/p)` is the least `C ≥ 0` for which the
  inequality holds for all `f` in `L^p`.
- `exists_isSplit`, `isSplit_unique`. For `1 < p < 2`, every `f` in `L^p` is `g + h` with `g`, `h` in `L^p`, where `g` has
  only frequencies `n ≥ 0` and `h` only frequencies `n < 0`; and `g`, `h` are unique almost everywhere. So `P₊ f = g` and
  `P₋ f = h` are well defined.
- `K_wellDefined`. Both sets of quotients are nonempty and bounded above.
- `oneSet_isGreatest`. The one-state supremum is attained.

No sharp inequality from the literature is assumed. In particular the boundedness of the two projections on `L^p`,
`1 < p < 2`, is proved here and not assumed.

## Relation to earlier work

- The problem goes back to B. Hollenbeck, I. E. Verbitsky,
  [Best Constant Inequalities Involving the Analytic and Co-Analytic Projection](https://doi.org/10.1007/978-3-0346-0158-0_15)
  (2010), who conjectured the value of the constant. P. Melentijević
  ([arXiv:2203.14364](https://arxiv.org/abs/2203.14364)) and V. Jaguzović
  ([doi:10.4213/im9742](https://doi.org/10.4213/im9742)) proved the conjecture in ranges of the parameters.
- That the conjecture fails for some parameters is **not** a result of this repository. It is due to D. Goel,
  [The Hollenbeck–Verbitsky (2010) conjecture is false](https://doi.org/10.5281/zenodo.25551574), and L. Eriksson,
  [The Hollenbeck and Verbitsky conjecture on analytic and co-analytic projections fails for every 4/3 < p < 2](https://airr.science/papers/ARR-2026-7FGQDZ6MHR9EYVZA/versions/v1/).
- Goel reduces the constant, in a range of `s`, to an obstacle problem, and lists the value of the constant beyond the
  conjectured range as open (Section 8 of version 8, 23 December 2026).
- The upper bound by means of a subharmonic function built from a cosine is a known method; see B. Hollenbeck, N. J. Kalton,
  I. E. Verbitsky ([doi:10.4064/sm157-3-2](https://doi.org/10.4064/sm157-3-2)).

A limited search in December 2026 found no earlier proof of the two-phase formula and no earlier Lean formalization of it.
MathSciNet and zbMATH were not searched. This does not establish priority.

## Statements in Lean

| Lean | Meaning |
|---|---|
| `N p s r`, `D p r t`, `B p r t` | the three state functions |
| `oneSet p s`, `twoSet p s` | the sets of one-state and two-state quotients |
| `K p s` | the maximum of the two suprema |
| `IsSplit f g h` | `f = g + h` almost everywhere, the Fourier coefficients of `g` vanish for `n < 0`, those of `h` for `n ≥ 0` |

The circle is `UnitAddCircle = ℝ/ℤ` with its Haar probability measure. The inequality is stated with Mathlib's `eLpNorm`.

## Method

- **Separation.** Compactness and the definition of `K` give one number `κ > 0` with `N ≤ K D - κ B` at all states.
  (`States.lean`)
- **Upper bound for trigonometric polynomials.** By homogeneity the separation gives
  `(|z|^s + |w|^s)^(p/s) ≤ K |z + conj w|^p - κ u(z w)` with `u(ζ) = |ζ|^(p/2) cos(p arg ζ / 2)`. The function `u` has
  nonnegative mean over the circle when `z w` is a polynomial that vanishes at `0`. This is proved by writing `u` as a mixture of functions
  `log |1 + ζ/t|` and using Jensen's formula. (`LogMix.lean`, `Jensen.lean`, `Pointwise.lean`, `PolyBound.lean`)
- **All of `L^p`.** Density of trigonometric polynomials and uniqueness of Fourier coefficients. (`Circle.lean`, `Extend.lean`)
- **Lower bound.** Products of complex powers of `w`, `w + i`, `w - i` in the right half-plane have boundary values that take
  the two prescribed states on `|y| < 1` and on `|y| > 1`. They are moved to the disk, regularized there, and the mean value
  property gives the ratio of the two masses. (`Weight.lean`, `Transfer.lean`, `HalfPlane.lean`, `Boundary.lean`, `Lower.lean`)

## What is not formalized

The informal note contains further claims. **These are not verified here:**

- that no nonzero function on the circle attains equality;
- that equality is attained on the real line when the two-state supremum is the larger one;
- the reduction of the supremum to finitely many candidate values, and the numerical examples.

The formula for `K` is an explicit maximization over at most four real variables. It is not a closed form, and this repository
does not compare it with the conjectured value of Hollenbeck and Verbitsky.

## Files

- `Challenge.lean`: the definitions and the statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `RieszTwoPhase/`: the development, using only Mathlib. `Main.lean` contains the theorems.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is
not used.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The theorems and an informal proof were generated with the AI system Astra 6.3. Claude Opus 5.6
(Anthropic) completed the argument, wrote the Lean statements and proofs, and prepared this
repository. No human expert has reviewed the work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
