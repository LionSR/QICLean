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
* **First numerical test** (`docs/conjectures/ising_rp_boot.py`, `ising_rp_runsq.py`,
  `ising_rp_run1d.py`; SCS).
  * Setup: variables `x_A` for `A` in a domain `D`, identified under translations and the point
    group, as in the source. The spin-flip equations at every site of `D` whose neighbours lie in
    `D` are imposed exactly through the Walsh expansion of
    `exp(-2J s_z Σ_nn s - 2h s_z)`. Reflection positivity `⟨O O^R⟩ ≥ 0` is imposed for the site
    (`c = 0`), link (`c = 1/2`) and diagonal reflections of (`twodrefl`), with matrices up to
    64 × 64. No probability bounds and no Griffiths inequalities are imposed.
  * Encoding check: the exact infinite-chain correlators (transfer matrix) satisfy all equations to
    `1e-15`, and all reflection-positivity matrices are PSD.
  * `d = 1`, chain of 8 sites, `J = 0.5`, `h = 0.3`, site and link reflections: `⟨s_0 s_1⟩` up to
    1.998 and `⟨s_0 s_2⟩` up to 4.676. Both exceed 1, so the probability bounds fail, as Cho–Sun
    state.
  * `d = 2`, 3 × 3 domain, `J = 0.3`, `h = 0.1`. Lower and upper bounds:

    | constraints | `⟨s_0⟩` | `⟨s_0 s_{e1}⟩` | `⟨s_{-e1} s_{e1}⟩` | `P(+,-,-)` on `{0, e1, e2}` |
    |---|---|---|---|---|
    | spin-flip only | (-∞, ∞) | (-∞, ∞) | (-∞, ∞) | (-∞, ∞) |
    | + all three reflections | [0.5339, 0.5373] | [0.4874, 0.4887] | [0.3505, 0.3535] | [0.0271, 0.0274] |
    | + site reflections only | [0.1181, 0.5570] | [0.4631, 0.6989] | [0.3503, **1.0000**] | [0.0086, 0.0491] |
    | + diagonal reflections only | [0.3557, 0.5423] | [0.4837, 0.5693] | [0.3330, 0.5210] | [0.0254, 0.0427] |
    | + link reflections only | [-10.7, 17.2] | [0.0009, 518.7] | [-819, 1317] | [-675, 0.18] |

  * Reading: reflections whose plane contains sites (site and diagonal) give bounded,
    probability-consistent bounds in `d = 2`. Link reflections, whose plane contains no sites, do
    not. This is exactly the mechanism of the chessboard argument: plane factors cancel, since
    `s_x² = 1`. With site reflections alone, the upper bound of `⟨s_{-e1} s_{e1}⟩` is exactly 1.
    That is the hyperplane bound below: a set in one site plane has `|x_A| ≤ 1`.
* **(a) Monomial bound: what is proved.**
  * On a torus of even period in `d ≥ 2`: `|x_A| ≤ 1` from site reflection positivity alone. This
    is `ReflectionBound.norm_le_one`; for spins the row identity is `s_x² = 1`.
  * On `ℤ^d`, two elementary facts.
    1. If `A` lies in one site plane, the Gram matrix of `O = s_A` and `O' = 1` gives
       `|x_A| ≤ 1`, since `s_A s_{R(A)} = 1`. This needs `d ≥ 2`; in `d = 1` the planes are single
       sites.
    2. Reflecting at the lowest occupied plane gives `|x_A|² ≤ |x_{A' ∪ R(A')}|`. Iterating, if
       `|x_A| ≤ exp(o(diam A))`, then `|x_A| ≤ 1`.
  * At a finite box `D` of side `L` (correlators identified up to translation): the **box
    lemma**, proved on paper. Let `M` be the maximum of `|x_A|` over the sets fitting in `D`.
    Either `M = 1`, or `M` is attained at a set whose extent is at least `L - 2` in every direction.
    *Proof.*
    1. Take a maximizer with the fewest occupied planes, summed over directions. Among those,
       take one with the least total extent.
    2. A site reflection at a plane `p` of the window `[b - (L-1)/2, a + (L-1)/2]` keeps both
       reflected halves in `D`. For spins the plane factors cancel exactly, so
       `|x_A|² ≤ x_{m₁} x_{m₂}` with `m₁, m₂` in the class. Hence both halves are maximizers.
    3. Their occupied planes satisfy `Φ(m₁) + Φ(m₂) ≤ 2Φ(A) - 2·[p occupied]`. So no plane in the
       window is occupied.
    4. A reflection at a window plane off the midpoint shortens the extent in that direction.
    5. Hence the window contains no integer plane but the midpoint, which forces every extent to
       be at least `L - 2`.
  * Numerics on the 3 × 3 domain (`J = 0.3`, `h = 0.1`), maximum of `|x_A|` over all 85 sets
    (`docs/conjectures/ising_rp_maxall.py`):
    * all three reflections: every set is bounded. The maximum is 0.5373, for the single site.
    * site reflections only: the unbounded correlators are exactly spanning sets of extent 2 in
      both directions, for example the four corners. The others are bounded. This is what the box
      lemma predicts.
  * So the remaining step is a growth question, not a boundary effect. Compactness needs, for
    each fixed `A`, a bound uniform in `D`. The extreme-plane doubling inside `D` gives
    `|x_A| ≤ M_{2^k e}^{2^{-k}}`, where `M_f` is the maximum over sets of extent at most `f`.
    A bound `M_L ≤ exp(o(L))` on the nearly spanning sets of the box would close it: in the limit
    `|x_A| ≤ exp(o(diam A))`, which self-improves to 1, and then (b) gives the Gibbs state.
    Without the spin-flip equations no such bound can hold, since spanning sets are unbounded
    under reflection positivity alone at a fixed domain. It has to come from combining them with
    reflection positivity. Open.
  * Domains of 5 × 5 and larger are beyond the brute-force SDP (`2^25` subsets). Testing the growth
    numerically needs a truncation of the variables, which I have not set up.
* **(b) Uniqueness of bounded signed solutions: proved (paper).**
  * The spin-flip equations at `z`, for all `A`, are equivalent to the single-site relations
    `x_A = ⟨s_{A∖z} tanh(h + J S_z)⟩` for `z ∈ A`, with `S_z` the sum of the neighbours. Proof:
    write `e^{-2 s_z u} = cosh 2u - s_z sinh 2u` and divide by `cosh u > 0`.
  * Write `tanh(h + J S_z) = Σ_C c_C s_C` (Walsh). For two solutions with `sup_A |x_A| < ∞`, the
    difference `δ` satisfies `δ_∅ = 0` and `|δ_A| ≤ q sup|δ|` with `q = Σ_C |c_C|`.
  * So for `q < 1` the bounded solution is unique and equals the Gibbs state. No positivity and
    no translation invariance are needed.
  * Region: `d = 2`: `J < 0.2747` (`h = 0`), `J < 0.2362` (`h = 0.1`); `d = 3`: `J < 0.1642`
    (`h = 0`). Compare `J_c(2D) = 0.4407`.
  * Consequence: in that regime the conjecture with reflection positivity alone follows from (a)
    at finite domains. By compactness, limit points of the SDP feasible points are bounded
    solutions of all spin-flip equations, hence equal the Gibbs state. Without (a) the reduction
    is still exact: (a) is the only missing step.
  * Large fields are not covered by this crude `q`, since `c_∅ ≈ tanh h`. A Lee–Yang argument would
    need a signed version, which I have not checked.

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
  * Along `k = 3` the ratio is not monotone: it rises to its maximum at `t = 12` and then
    decreases. The limit `C_3 = lim_t R(3,t)` in the conjecture is therefore below the maximum.
* **Literature check.**
  * Already in the source: the symmetry `k ↔ t` (arXiv:2104.06423, Theorem `thm:comb` and
    Corollary "Moment-size duality", lines 214–228, in the form
    `Σ_{r_i ∈ R, c_i ∈ C} δ(r_1 c_1 r_2 c_2, e)`), and exact values for `t = 3, k ≤ 100` and
    `t = 4, k ≤ 10` (line 174). So the proof below and the exact `k = 3` values up to 100 are not
    new.
  * Not found anywhere: the values of `C_k`. The source only conjectures `C_k ≤ 2` and
    `C_k → C_∞`.
  * arXiv:2607.22088 (weak anticoncentration) and arXiv:2607.20329 (anticoncentration through a
    Laplace-order comparison with the Study determinant) prove anticoncentration statements and
    give no upper bounds on the high moments. The moment papers they cite (Nezami 2021;
    Lundow–Markström 2022; Koehler–Leung 2026) do not settle the conjecture either.
* **Symmetry `k ↔ t` (proof).** Let `n = kt`, and let `R` and `C` be the row and column groups of
  the `k × t` rectangle inside `S_n`.
  1. Wick's theorem counts triples (permutations `π_1..π_t`, permutations `τ_1..τ_t`, matching
     `β`) with `β` pairing equal factors.
  2. Write the array `L(i,s) = π_s(i)` as `L_0 ∘ γ` with `γ ∈ C`, where `L_0(i,s) = i`. Matchings
     permute cells within rows, `β ∈ R`.
  3. The condition that the matched array again has permutation columns is `γβ ∈ RC`, because
     the stabilizer of `L_0` is `R`.
  4. Since `R ∩ C = 1`,
     `E|Perm M|^{2t} = #{(c,r,r',c') ∈ C×R×R×C : cr = r'c'} = |CR ∩ RC|`.
  5. This is symmetric under `R ↔ C`, that is under `k ↔ t`. The reference value is
     `k!^{2t} t!^{2k}/(kt)! = |CR|·|RC|/n!`, so `R(k,t) = |CR ∩ RC| · n!/|CR|²`.
* **χ² form.** `R(k,t) = Σ_A P_N(A)²/P_H(A) = 1 + χ²(P_N ‖ P_H)`. Here `P_N` is the law of
  `Σ_{s≤t} P_{π_s}` for independent uniform permutations, and `P_H(A) = t!^{2k}/((kt)! Π a_ij!)` is
  the hypergeometric law of `k × k` tables with all margins `t`.
* **The constants `C_k`.**
  * Both laws have mean `t/k` in every entry.
  * Exact covariances, for entries in the same cell / the same row / disjoint rows and columns:
    `Σ_N = t·((k-1)/k², -1/k², 1/(k²(k-1)))` and
    `Σ_H = t²/(k²(kt-1))·((k-1)², -(k-1), 1)`. So `Σ_N = (k/(k-1))·Σ_H·(1 + O(1/t))`.
  * On the `(k-1)²`-dimensional lattice of tables with margins `t`, the Gaussian approximation
    gives `∫ φ_{cΣ}²/φ_Σ = (c(2-c))^{-d/2}` with `c = k/(k-1)`, `d = (k-1)²`:
    **`C_k = (1 - 1/(k-1)²)^{-(k-1)²/2}`**.
  * Values: `C_3 = 16/9`, `C_4 = (8/9)^{-9/2} ≈ 1.699`, `C_∞ = √e ≈ 1.6487`. For `k = 2`,
    `c = 2` and the integral diverges, consistent with the hypothesis `k ≥ 3`.
* **`k = 3`: exact values to `t = 130`** (`docs/conjectures/permanent_moments_k3.c`,
  `O(t⁵)` per `t`, long double; it agrees with the Python script and with the coordinating
  session's independent code to all printed digits).
  * The maximum is `R(3,12) = 1.994510`. `R(3,t)` decreases for `t ≥ 13`, with `R(3,40) = 1.8608`,
    `R(3,80) = 1.8182` and `R(3,95) = 1.8117`.
  * A free fit on `t ≥ 40` gives `C_3 = 1.77779`, against the prediction `16/9 = 1.777778`.
  * The fitted expansion is `R(3,t) = 16/9 + 3.163/t + 4.68/t² + 64/t³`, with residual `3·10⁻⁶`.
* **Status of the `k = 3` (equivalently `t = 3`) case.**
  * `R(3,t) ≤ 2` is checked exactly for `t ≤ 130`.
  * For `t > 130`, the margin to 2 is above 0.18. A proof needs a rigorous local-limit bound
    `R(3,t) ≤ 16/9 + K/t` with explicit `K < 28`. That is analysis with explicit Stirling and
    lattice-sum error terms, not done here (time-boxed).
  * The general conjecture, with the sharp constant 2 nearly attained at `(3,12)`, stays open.
  * `C_3 = 16/9` is **not** proved: the Gaussian approximation is a heuristic. Making it rigorous
    needs local limit theorems, with tail control, for both `P_N` and `P_H` on the 4-dimensional
    lattice. The numerical agreement is to `10⁻⁵`.
