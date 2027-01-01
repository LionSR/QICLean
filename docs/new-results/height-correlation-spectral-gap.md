# Height correlation exponent and the spectral gap of confining integer-height Hamiltonians

For any nonempty finite set of sites $\iota$ with integer height configurations
$x : \iota \to \mathbb{Z}$, positive symmetric nearest-height jump rates
$r_i > 0$, and a nonnegative, even, submodular confining potential
$V : (\iota \to \mathbb{Z}) \to [0,\infty)$ with finite sublevel sets, the
Hamiltonian $H = V - B$ (with $B = \sum_i r_i (U_i + U_i^{-1})$) admits a
discrete eigenbasis, a unique strictly positive $\mathrm{MTP}_2$ vacuum $w$,
finite joint exponential height moments in every eigenvector, nonnegative
two-time height correlations at every time $t \ge 0$, and an exact
identification of the spectral gap $\Delta > 0$ with the logarithmic decay rate
of the total height autocorrelation — without assuming simplicity of the first
excited eigenspace or any specific lattice geometry.

This formalizes and generalizes the general height-model core of Theorem 2 of
[the compact QED gap problem](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md)
(PRs `#1764`–`#1777`, all 27 new Lean modules and 35 headline theorems verified
against `[propext, Classical.choice, Quot.sound]` only).

## What is proved in Lean

1. **Rank-covariance domination and decay detection for $\mathrm{MTP}_2$ laws**
   ([`RankCovariance.lean`](../../QICLean/Probability/RankCovariance.lean),
   [`RankDecay.lean`](../../QICLean/Probability/RankDecay.lean),
   [`HilbertKernel.lean`](../../QICLean/Probability/HilbertKernel.lean),
   [`StationaryAmplitude.lean`](../../QICLean/Probability/StationaryAmplitude.lean),
   [`PositiveKernel.lean`](../../QICLean/Probability/PositiveKernel.lean)):
   On a product of distributive lattices with finite order intervals, a single
   rank covariance bounds the covariance of arbitrary $[0,1]$-valued observables
   and point masses uniformly (`ProbabilityTheory.IsMTP2.abs_cov_le_rank`,
   `ProbabilityTheory.IsMTP2.abs_sub_prod_le_rank`,
   `ProbabilityTheory.IsMTP2.abs_cond_sub_le_rank`), and vanishing rank
   covariance forces factorization (`ProbabilityTheory.IsMTP2.eq_prod_of_rank`).
   For a symmetric contraction semigroup $S_t$ fixing a unit vector $w$,
   log-supermodularity of the two-time kernels (closed under infinite-basis
   composition in `ProbabilityTheory.IsMTP2.comp_of_hasSum`) implies that
   $\|S_t y\| \le e^{-mt}\|y\|$ for all $y \perp w$ is equivalent to a single
   rank-correlation decay bound $\langle u, S_t u \rangle - \langle w, u \rangle^2 \le C e^{-mt}$
   with any finite prefactor $C$ (`ProbabilityTheory.norm_le_iff_rank_decay_semigroup`,
   `ProbabilityTheory.norm_le_iff_rank_decay_of_kernels`). When the time-one
   kernel is strictly positive, the stationary amplitudes are automatically
   strictly positive and $\mathrm{MTP}_2$ (`ProbabilityTheory.IsMTP2.stationary`,
   `ProbabilityTheory.IsMTP2.stationary_of_pos`,
   `ProbabilityTheory.norm_le_iff_rank_decay_of_pos_semigroup`).

2. **Unbounded-killing coordinate ODE invariance and $\mathrm{MTP}_2$ integer-height kernels**
   ([`CoordinateBarrier.lean`](../../QICLean/Analysis/Calculus/CoordinateBarrier.lean),
   [`JumpEvolution.lean`](../../QICLean/Analysis/Calculus/JumpEvolution.lean),
   [`MTP2Jump.lean`](../../QICLean/Probability/MTP2Jump.lean),
   [`HeightKernel.lean`](../../QICLean/Probability/HeightKernel.lean),
   [`HeightCorrelation.lean`](../../QICLean/Probability/HeightCorrelation.lean)):
   A growing-weight comparison principle (`IsCompact.mem_of_coordinate_ode`)
   establishes invariance, uniqueness, and positivity propagation for coordinate
   heat equations with unbounded nonnegative killing $V$ and finitely many
   jumps (`JumpEvolution.mem_of_generator`, `JumpEvolution.eq_of_initial`).
   For submodular $V \ge 0$, every integer-height kernel is unique, takes values
   in $[0,1]$, is jointly $\mathrm{MTP}_2$ in its two endpoints, and is strictly
   positive at every $t > 0$ (`ProbabilityTheory.IsMTP2.of_generator`,
   `ProbabilityTheory.IsHeightKernel.eq`,
   `ProbabilityTheory.IsHeightKernel.isMTP2`,
   `ProbabilityTheory.IsHeightKernel.pos`). Under an even potential with equal
   upward and downward rates, the stationary amplitudes are even, strictly
   positive, and $\mathrm{MTP}_2$ (`ProbabilityTheory.IsHeightEvolution.invariant`,
   `ProbabilityTheory.IsHeightEvolution.amplitude_neg`), all two-time height
   correlations are nonnegative, and their sum detects the exact orthogonal
   semigroup decay rate (`ProbabilityTheory.IsHeightEvolution.correlations`).

3. **Discrete spectrum, heat semigroup, unique vacuum, and exponential height moments**
   ([`Confining.lean` (resolvent)](../../QICLean/Analysis/Resolvent/Confining.lean),
   [`CompactHilbertBasis.lean`](../../QICLean/Spectral/Eigenvalue/CompactHilbertBasis.lean),
   [`Confining.lean` (spectrum)](../../QICLean/Spectral/Eigenvalue/Confining.lean),
   [`HeatSemigroup.lean`](../../QICLean/Analysis/Exponential/HeatSemigroup.lean),
   [`HeatEquation.lean`](../../QICLean/Spectral/Eigenvalue/HeatEquation.lean),
   [`HeightHopping.lean`](../../QICLean/Probability/HeightHopping.lean),
   [`HeightVacuum.lean`](../../QICLean/Probability/HeightVacuum.lean),
   [`HeightMoments.lean`](../../QICLean/Probability/HeightMoments.lean)):
   Any nonnegative confining diagonal $V$ minus a bounded symmetric operator $B$
   admits a compact injective symmetric shifted resolvent
   (`HilbertBasis.exists_confining_resolvent`), an orthonormal eigenbasis with
   finite energy sublevel sets (`IsCompactOperator.exists_injective_eigenbasis`,
   `HilbertBasis.exists_confining_spectrum`), and a strongly continuous heat
   semigroup solving the coordinate heat equation for all initial vectors
   (`HilbertBasis.exists_heatSemigroup`,
   `HilbertBasis.IsConfiningSpectrum.coordinate_heat`,
   `ProbabilityTheory.isHeightKernel_of_spectrum`). For the integer height
   Hamiltonian this constructs a unique nonnegative unit vacuum $w$ with simple
   ground energy $e_o < e_j$ for all $j \ne o$
   (`ProbabilityTheory.exists_height_spectrum`,
   `ProbabilityTheory.IsHeightSpectrum.unique`,
   `ProbabilityTheory.IsHeightSpectrum.strict`). Every eigenvector admits
   square-summable multiplication by any weight with bounded jump ratios — in
   particular arbitrary joint exponentials $\exp(\sum_i t_i |x_i|)$ and all
   site heights in the vacuum (`ProbabilityTheory.exists_weighted_height`,
   `ProbabilityTheory.exists_exp_height`,
   `ProbabilityTheory.exists_exp_sum_heights`,
   `ProbabilityTheory.IsHeightSpectrum.exists_heights`).

4. **Exact gap identification and two-sided finite-time bounds**
   ([`HeatRate.lean`](../../QICLean/Spectral/Eigenvalue/HeatRate.lean),
   [`HeightGap.lean`](../../QICLean/Probability/HeightGap.lean)):
   For any realization (`ProbabilityTheory.HeightSystem.nonempty`), every
   two-time height correlation $\langle u_i, S_t u_j \rangle$ is nonnegative for
   $t \ge 0$ (`ProbabilityTheory.HeightSystem.nonneg`), and an upper bound
   $F(t) = \sum_{i,j} \langle u_i, S_t u_j \rangle \le C e^{-mt}$ holds for some
   finite $C$ if and only if every excitation energy satisfies $e_j - e_o \ge m$
   (`ProbabilityTheory.IsHeightSpectrum.rate_iff`). Because the total height
   $q = \sum_i u_i$ is orthogonal to $w$ and strictly positive at the all-ones
   configuration, the leading rate theorem
   (`HilbertBasis.IsHeatSemigroup.exists_leading_rate`) forces the first
   excitation energy $\Delta = e_k - e_o > 0$ to appear in the support of $q$
   with a strictly positive leading coefficient $c > 0$ satisfying
   $$c e^{-\Delta t} \le F(t) \le \|q\|^2 e^{-\Delta t}\quad (t \ge 0), \qquad
     e^{\Delta t} F(t) \to c, \qquad
     -\frac{\log F(t)}{t} \to \Delta$$
   (`ProbabilityTheory.IsHeightSpectrum.gap`).
