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

## 3. Twist-reflection positivity in lattice gauge theory

**Source.** arXiv:2502.14421 (SU(3) positivity bootstrap), Sec. "Twist RP", lines 1030–1135 of
`BootstrapSU3_JHEP_v2.tex`. The twist reflection is `R_t(x,y,z) = (-x,-y,z)`, with
`Θ_t[U(x,y,z)] = U†(-x,-y,z)`. The source proves positivity of `⟨P Θ_t[P]⟩` in two dimensions
(eq. `2DRPequation`), from the gauge condition `U_{0+} = U_{0-} = 1` on the line `x = 0`, which it calls
"easy to achieve as a sub-condition of gauge choices such as maximal-tree or temporal gauge" (line 1078).
It names no boundary condition. It compares its 2D bounds with the infinite-volume analytic values. It
states (line 1121) that in three or more dimensions the condition "is no longer true", because no such
gauge exists there, and that imposing it in the 3D and 4D bootstrap "yields inconsistency". It gives no
explicit violating expectation values.

**Exact definitions** (source lines 1086–1110; the macros are defined at lines 67, 171, 178, 348, 353
and 419 of the tex file).

- Paths. `\WPa` (line 348) is the empty path at the origin, the identity matrix `1`. `\WPb{midarrow}`
  (line 353) is the open path `0 → (1,0) → (1,1) → (0,1) → 0`; call its holonomy `U1`, the
  counterclockwise plaquette of the quadrant `(+,+)` based at the origin. `\WPb{midreversearrow}` is the
  same path reversed, `U1⁻¹`. So the source's set is `𝒪₊ = {1, U1, U1⁻¹}`.
- Twist. `Θ_t[U(x,y,z)] = U†(−x,−y,z)` (line 1090) rotates the path by π about the `z` axis and reverses
  it. With `U2` the counterclockwise plaquette of the quadrant `(−,−)` based at the origin,
  `0 → (−1,0) → (−1,−1) → (0,−1) → 0`, this gives `Θ_t[U1] = U2⁻¹` and `Θ_t[U1⁻¹] = U2`. The source's
  `\WPj{midarrow}` (line 419) is drawn as the square `[0,1]²` with endpoints at its corner `(1,1)`,
  traversed `(1,1) → (1,0) → (0,0) → (0,1) → (1,1)`. Moved so that this corner is the origin, it is
  `0 → (0,−1) → (−1,−1) → (−1,0) → 0`, which is `U2⁻¹`. So `𝒪₊^{R_t} = {1, U2⁻¹, U2}`.
- Matrix. `M_{ij} = ⟨½ tr Θ_t[O_i] O_j⟩`, with `O = (1, U1, U1⁻¹)`. This gives:
  - the entries `\WLa` (one plaquette): `w = ⟨½tr U1⟩ = ⟨½tr U1⁻¹⟩`;
  - the diagonal `\WLl` (line 171, figure eight with the two lobes traversed oppositely):
    `⟨½tr U2⁻¹U1⟩ = X`;
  - the off-diagonal `\WLm` (line 178, both lobes traversed the same way): `⟨½tr U2⁻¹U1⁻¹⟩ = Y`.
- Positivity form. Because `Θ_t` is antilinear, for `F = Σ v_j O_j`,
  `Σ v̄_i v_j M_{ij} = ⟨½ tr Θ_t[F] F⟩`. The witness `v = (0,1,−1)` is `F = U1 − U1⁻¹ = 2i a·σ` and
  `Θ_t[F] = U2⁻¹ − U2 = −2i b·σ`, so `½ tr Θ_t[F] F = 4 a·b` and `v†Mv = 2(X − Y) = 4⟨a·b⟩`.

**The 3×3 matrix** (the display after line 1097). For SU(2), let `U1` be the counterclockwise plaquette in
the quadrant `(+,+)` of the `xy` plane and `U2` the counterclockwise plaquette in the quadrant `(-,-)`, both
based at the origin. Write

- `w = ⟨½ tr U1⟩`;
- `X = ⟨½ tr U1 U2⁻¹⟩` (diagonal entry, opposite lobes);
- `Y = ⟨½ tr U1 U2⟩` (off-diagonal entry).

Since `χ(U) = χ(U⁻¹)` for SU(2), the matrix is `M = [[1,w,w],[w,X,Y],[w,Y,X]]`. The vector `(0,1,-1)` is an
eigenvector of `M` with eigenvalue `X − Y`, and `M ⪰ 0` iff `X ≥ Y` and `X + Y ≥ 2w²`. From
`tr A tr B = tr AB + tr AB⁻¹`, with `C = ⟨½tr U1 · ½tr U2⟩`:

- `X + Y = 2C`;
- `X − Y = 2(C − Y) = 2⟨a·b⟩`, where `U1 = a₀ + i a·σ` and `U2 = b₀ + i b·σ`.

On the infinite plane the plaquette variables are independent, so `X = Y = w²` and `M` has rank one; the
source's 2D theorem holds there.

### 3.1 Periodic 2D lattice: the condition fails (exact)

On the `L × L` torus the line `x = 0` is a circle, which carries a holonomy, so the gauge condition of the
source cannot be imposed. The joint density of `(U1, U2)` is
`∝ f(U1) f(U2) Σ_j (f̂_j/d_j)^{L²-2} χ_j(U1U2)/d_j`, with `f̂_j/d_j = 2 I_{2j+1}(β)/β`. Quadrature
(`twist_torus2d.py`) gives the least eigenvalue `X − Y`:

| L | β = 0.5 | β = 1 | β = 2 | β = 4 |
|---|---|---|---|---|
| 2 | −5.62e−3 | −1.99e−2 | −5.22e−2 | −7.06e−2 |
| 3 | | | | −8.54e−3 |
| 4 | | | | −4.63e−4 |

At `L = 2, β = 4` the values are `w = 0.678662`, `X = 0.427681`, `Y = 0.498288`. Metropolis on the same
lattice (`twist_mc2x2.py`) gives `X − Y = −0.076 ± 0.017`.

The strong-coupling count of §3.3 gives `X − Y = −(3/8) t^{L²−2} (1 + O(β))`, with `t = I₂(β)/I₁(β)`. The
exact values of `(X − Y)/t^{L²−2}` at `L = 3, 4` are −0.373 at β = 0.25, −0.367 at 0.5 and −0.346 at 1.
The covariance coefficient `(X + Y − 2w²)/t^{L²−2}` tends to the predicted 1/8 (0.123 at β = 0.25)
(`twist_torus_check.py`).

So the source's condition is false on every periodic 2D lattice tested (`L = 2, 3, 4`), at every β tested,
with witness `(0,1,−1)`. It holds on the infinite plane and on open lattices, where a tree gauge on the line
`x = 0` exists. A bootstrap or Monte Carlo study on a torus must not impose it.

### 3.2 Three dimensions: Monte Carlo

Setup (`twist_mc3d.py`): SU(2) Wilson action, periodic `L³`, checkerboard Metropolis. Measurements average
over all planes and sites, with the twist acting as rotation by π in the plane of `U1`. Errors are from
10 blocks.

| L | β | sweeps | X − Y | X + Y − 2w² |
|---|---|---|---|---|
| 6 | 3.0 | 30000 (seed 11) | −0.00295 ± 0.00026 | 0.00004 ± 0.00005 |
| 6 | 3.0 | 30000 (seed 12) | −0.00310 ± 0.00034 | 0.00001 ± 0.00011 |
| 8 | 3.0 | 20000 | −0.00302 ± 0.00023 | 0.00001 ± 0.00008 |
| 6 | 4.0 | 30000 | −0.00750 ± 0.00022 | 0.00006 ± 0.00004 |
| 6 | 2.0 | 2300 | 0.0005 ± 0.0015 | −0.0003 ± 0.0007 |

The values at `L = 6` and `L = 8` agree, so the violation at β = 3 is not a wrap-around effect (at `L = 2`
it is: `X − Y = −0.071 ± 0.007` at β = 4). The source's own 3×3 matrix therefore has a negative eigenvalue,
with eigenvector `(0,1,−1)`, in the 3D theory at β = 3 and β = 4.

### 3.3 Three dimensions: strong coupling, on paper

Expand `e^{(β/2) tr U} ∝ 1 + 2t χ_{1/2}(U) + …`, with `t = I₂(β)/I₁(β) = β/4 + O(β³)`. Consider a
configuration of fundamental plaquettes `S` with `S + P1 + P2` a closed surface, every link in exactly two
faces. Integrating the links gives:

- for `⟨tr …⟩`, the value `(2t)^n (1/2)^E 2^V`, where `E` counts glued links and `V` counts index loops,
  that is, vertices of the glued surface;
- for `C`, the observable consists of the two faces `P1`, `P2`;
- for `Y`, it is one figure-eight face.

The two cases differ only at the origin, where the figure-eight swaps the corner pairings of the two lobes.
If the corners at the origin of the two lobes lie on different corner cycles, then `V_Y = V_C − 1` and
`Y_S = C_S`. If they lie on the same cycle (the surface *links* the lobes at the origin), then
`V_Y = V_C + 1` and `Y_S = 4 C_S`. Hence every linking configuration contributes `2(C_S − Y_S) = −6 C_S < 0`
to `X − Y`, and the others contribute nothing.

- **2D torus.** The only linking surface is the complement of `P1, P2`. It has `C_S = t^{L²−2}/16`, giving
  the coefficient −3/8 above, which matches the exact values.
- **3D, minimal configurations.** An exhaustive search over cube sets of up to four cubes in `[−2,2)³`
  (`twist_minlink.py`, `twist_weights.py`) finds the minimal linking surfaces. They have 12 plaquettes:
  the boundary of an L-shaped tube of three cubes around the vertical link at the origin, minus the
  bottoms of `P1` and `P2`. There are four (up or down, through the quadrant `(+,−)` or `(−,+)`). Each has
  `V_C = 16`, `E = 28`, so `C_S = t¹²/4` and `Y_S = t¹²`. The next linking orders are 14 (two surfaces, the
  2×2×1 boxes) and 16 (44 surfaces).
- **Result.**

  `X − Y = −6 t¹² + O(t¹³)`, with `t = I₂(β)/I₁(β)`,

  on the infinite 3D lattice and on `L³` tori with `L` large.

  The strong-coupling expansion converges for small β (Osterwalder–Seiler), so for all sufficiently
  small β > 0 the twist-RP matrix of the source has the negative eigenvalue `X − Y`, with eigenvector
  `(0,1,−1)`. This gives an explicit witness for line 1121 of the source.

**Machine check of the order** (`twist_order12.py`, `twist_cumulants.py`).

Write `⟨a·b⟩_β = Σ_k (β^k/k!) Σ_{p_1…p_k} κ(a·b, cos θ_{p_1}, …, cos θ_{p_k})`, a sum of joint cumulants
under the product Haar measure. This covers every representation and every branched configuration,
since powers of `cos θ_p` are allowed. Proved on paper, by elementary Haar arguments, a cumulant
vanishes unless its support `S` satisfies:

- (i) every link of a plaquette of `S` lies in another plaquette of `S` or in the observable; otherwise
  that holonomy is Haar and independent of the rest;
- (ii) every link of the lobe `P1` lies in a plaquette other than `P1` itself, and likewise for `P2`;
  otherwise `U1` is Haar and independent of everything except class functions of itself, and
  `E[a f(tr U1)] = 0`;
- (iii) the corners at the origin link the two lobes; otherwise conjugating the links of one corner
  component at the origin rotates `a` alone;
- (iv) every link has even total multiplicity (center symmetry `U_ℓ → −U_ℓ`).

The procedure:

1. Integer programming, with exact no-good cuts in the box `[−3,3)³`, lists all supports of size at
   most 12 satisfying (i)–(iii): 12 supports, of sizes 10 (the two pairs of caps above or below `P1`
   and `P2`, which share the vertical link at the origin), 11 and 12.
2. Ten of them admit multiplicities of total at most 12 satisfying (iv).
3. For each of these, with every admissible multiplicity pattern, `κ` is computed exactly. Each link
   carries the Haar projector onto the invariants of `(ℂ²)^{⊗m}`, and the network is contracted. All
   moments `E[a·b · X_B]` over sub-multisets `B` are evaluated.

Results:

- **Pairs of caps.** At order 10, and at order 12 with one plaquette taken three times, every moment
  containing `a·b` vanishes, so `κ = 0`.
- **Size-11 supports.** At order 12, `κ = 0`.
- **The four tubes.** Only the full moment is nonzero:
  `κ = E[a·b ∏ cos θ_p] = −(3/4)·4⁻¹²` for each tube.

Hence, exactly,

  `X − Y = −6 (β/4)¹² + O(β¹³)`,

the β¹² coefficient computed as `−3.5762786865234364e−7` against `−6/4¹² = −3.5762786865234375e−7`. This
agrees with `−6t¹²`, since `t = β/4 + O(β³)`.

**What is not checked.**

- **Proof status.** The vanishing rules (i)–(iv) are proved on paper, not in Lean. The search is
  confined to the box `[−3,3)³`, which contains every connected support of at most 12 plaquettes
  touching the two lobes.
- **Comparison with Monte Carlo.** At β = 3 the leading term −6t¹² = −0.0068 has the right sign but is
  about twice the measured −0.0030. The expansion is not converged there: the 44 surfaces of order 16
  weigh about as much as the four of order 12. The leading-order prediction `X + Y − 2w² ≈ 2t¹² = 0.0023`
  is not seen at β = 3, where Monte Carlo gives zero within 1e−4. The quantitative checks of the
  expansion are the exact 2D torus and the exact cumulants above. In 3D only the sign is checked against
  Monte Carlo.

**Status.**

- **Lean:** nothing.
- **On paper:** the source's 2D proof needs a tree gauge on the line `x = 0`; it holds on the plane and on
  open lattices and fails on the torus. The strong-coupling rule `Y_S = 4C_S` for linking surfaces, and
  the cumulant vanishing rules (i)–(iv).
- **Exact computation:** `X − Y = −6(β/4)¹² + O(β¹³)` in 3D, from the exact Haar cumulants of all
  candidates up to order 12.
- **Exact numerics:** the 2D torus, `L = 2, 3, 4`, and the coefficient −3/8.
- **Monte Carlo:** 3D at β = 3, 4, with `L = 6, 8`.
