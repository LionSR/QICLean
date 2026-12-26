# Search: positivity, moment problems and Haar integrals (two candidates)

## 1. The Ising bootstrap with reflection positivity alone

* **Source:** Cho, Gabai, Lin, Rodriguez, Sandor, Yin, arXiv:2206.12538, `Isingbootstrapv2.tex`,
  line 777.
  > *Conjecture:* the spin-flip equations (\ref{loopeqnab}) together with the reflection positivity
  > condition (\ref{reflpos}) with (\ref{rxdef}), (\ref{twodrefl}) on a finite domain $\cD$ of the
  > lattice lead to two-sided bounds on every spin correlator $\vv{\un{s}_A}$ that converge to the
  > exact value as the size of $\cD$ increases to infinity when there is a single phase.
* **Status.** Cho and Sun, arXiv:2309.01016, prove convergence after *adding probability bounds*.
  At line 379 they write: "reflection positivity alone does not imply probability bound within the
  domain. In d=1, the combination of reflection positivity and spin-flip equations still does not
  imply probability bound. In contrast in d=2, it was empirically observed ... that the same
  combination implies square positivity". So the reflection-positivity-alone part is open.
* **Finite-dimensional core.** The chessboard argument of `ReflectionBound.norm_le_one` gives
  `|ω(s_A)| ≤ 1` from site-reflection positivity on a torus of even period in `d ≥ 2`. It fails in
  `d = 1`, which matches the observation of Cho–Sun. The remaining step on the infinite lattice is
  that bounded *signed* solutions of the spin-flip (DLR) equations are unique in a single phase,
  for example in the Dobrushin regime. One also needs a chessboard argument for finite domains of
  `ℤ^d` rather than a torus.
* **First numerical test (to do).** Bootstrap SDP with spin-flip equations plus reflection
  positivity only, on the 13-site diamond in `d = 2`: check `|⟨s_A⟩| ≤ 1` and the probability
  bounds. In `d = 1`, reproduce the failure.

## 2. The permanent moment growth conjecture

* **Source:** arXiv:2104.06423, `general.tex`, lines 1341–1350 (Conjecture "Permanent moment
  growth conjecture").
  > If $3 \leq t,k\in \mathbb N$, then $\EE_{M \sim \Gauss k} |\Perm(M)|^{2t} \leq C \frac{k!^{2t}
  > t!^{2k}}{(kt)!}$. The numerics suggest that $C\leq 2$.

  Here `M` is a `k × k` complex Gaussian matrix with `E|M_ij|² = 1`.
* **Finite-dimensional core.** By Wick's theorem,
  `E|Perm M|^{2t} = Σ_A N(A)² Π a_ij!`. The sum is over `k × k` nonnegative integer matrices `A`
  with row and column sums `t`, and `N(A)` is the number of ordered `t`-tuples of permutations whose
  permutation matrices sum to `A`. Everything is an exact rational.
* **First numerical test** (`docs/conjectures/permanent_moments.py`, exact). The ratio
  `R(k,t) = E / (k!^{2t} t!^{2k}/(kt)!)` is symmetric in `k ↔ t`; `R(3,4) = R(4,3)` checks the
  code.

  | k | t: ratio |
  |---|---|
  | 3 | 3: 1.4643, 6: 1.8401, 9: 1.9691, 11: 1.99233, **12: 1.99451**, 13: 1.99287, 16: 1.97594, 20: 1.94603, 26: 1.90861 |
  | 4 | 3: 1.6297, 5: 1.8533, 6: 1.88029, **7: 1.88282**, 8: 1.87376 |

  * The conjecture with `C = 2` holds on every computed case.
  * The bound is nearly attained at `(3, 12)`, with `R = 1.99451`.
  * Along `k = 3` the ratio rises to a maximum and then decreases. So `C_3 = lim_t R(3,t) < 2`,
    and the conjectured monotone approach to the constant `C_k` is false as stated: the
    convergence is not from below.
* **A provable piece.** `k = 3` for all `t`. This needs the asymptotics of the explicit sum, which
  runs over 3 × 3 matrices with given margins.
