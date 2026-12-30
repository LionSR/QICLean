# Weak-link speed limits, anisotropic lattice signalling, and query simulation of local dynamics

This note summarizes the formalized dynamical speed limits, random-bond
propagation criteria, anisotropic transmission-time theorems, and adaptive
query-complexity bounds for simulating local binary-controlled quantum dynamics.
All statements are formalized in QICLean without axioms beyond standard Lean
foundations (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Reciprocal-sum speed limits, optimal qubit sweeps, and critical disorder

Consider a time-dependent local evolution $U(t)$ on a finite system partitioned
into columns with intervening cut strengths $J_i \ge 0$.

- **Reciprocal-sum and product speed limits.** For arbitrary weights $w_i \ge 0$
  with $J_i w_i \le 1$, any observable $A$ supported on columns up to $a+1$ and
  any $B$ supported beyond column $b-1$ satisfy
  $$
    \|[A_t, B]\| \sum_{a < i < b} w_i \le 2\|A\|\|B\|\,16e\,t, \qquad
    \|[A_t, B]\| \prod_{a < i < b} \left(1 + \frac{\lambda w_i}{16e}\right)
      \le 2\|A\|\|B\|\,e^{\lambda t} \quad (\lambda > 0).
  $$
  When $J_i > 0$, taking $w_i = 1/J_i$ matches exact one-site swap transfer in
  time $T_{\mathrm{swap}}(a,b) = \frac{\pi}{2}\sum_{a<i\le b} 1/J_i$ up to a
  universal constant, regardless of site dimensions or columns sizes.
- **Universal dominating qubit experiment.** For every time $t \ge 0$, a single
  directed qubit sweep of duration $s \le 4\pi e\,t$ with unit-norm Hermitian
  endpoint observables $A, B$ satisfies
  $\mathcal{S}(a, b+1; t, \|[A_s, B]\|/2)$, dominating every normalized
  commutator attainable at time $t$ by any admissible control and arbitrary site
  dimensions.
- **Exact criteria for random weak bonds and disordered ladders.** For positive
  i.i.d. bond strengths $J_i$, ballistic propagation along a subsequence holds
  almost surely if and only if $\mathbb{E}(1/J_0) < \infty$; when
  $\mathbb{E}(1/J_0) = \infty$, every linear time scale suffers exponential
  suppression, and a linear lower tail forces logarithmic slowdown at time scale
  $\tau m \log m$. For any subadditive cost $g$, finite-cost propagation to all
  large distances holds almost surely iff $\mathbb{E} g(1/J_0) < \infty$. On
  disordered ladders with independent weak rungs (failure probability $p < 1$),
  the same integrability criteria govern both crossing routes and arbitrary
  controls with unrestricted intra-column dynamics.

## 2. Cooperative signalling, moving-window light cones, and anisotropic boxes

When each individual edge carries its own strength budget rather than only a
total cut budget, transverse width yields cooperative speedups whose exact
scale is captured by moving-window light cones.

- **Cooperative protocols and strip speedup.** Covering each intervening cut by
  local forest rounds simulates pulses at the total cut strength, realizes
  coherent copying, simultaneous broadcasts, remote two-qubit gates, and full
  endpoint swaps restoring all intermediate registers. On a strip of uniform
  horizontal strength $h$ and vertical strength $r$, cooperative transmission
  outperforms every strategy restricted to a bounded aggregate cut strength.
- **Optimal anisotropic transmission scales.** Moving-window light cones bound
  commutators independently of total height on rectangular grids and regular
  cylinders, matching the coherent broadcast time up to geometric constants:
  the optimal speed scale on an anisotropic rectangle is $v \asymp \sqrt{hr}$
  (capped by the available width), and on $D$-dimensional anisotropic boxes the
  upper and lower transmission bounds match within a quadratic factor
  $O(q^2)$ in the transverse dimension $q$.
- **Simulation volume and parity echoes.** Any binary-controlled local program
  of duration $T$ on an anisotropic box can be truncated to a region $R_*$ of
  size at most $C(q, s)\,V(T)$ at uniform operator-norm error $e^{-s}\|B\|$,
  where $V(T) = \min(n+1, 1+uT)\prod_{i=1}^q \min(d_i+1, 1+rT)$ is the clipped
  light-box volume. Conversely, a fixed product input and single-site echo read
  out the parity of $\Omega_q(V(T))$ bits, matching the truncation volume.
- **Operator weight growth.** On embedded squares of side $L = 2^k d$ and on
  graphs with uniform volume lower bounds, a corner observable spreads to full
  operator weight on $n$ sites with explicit time and amplitude budgets.

## 3. Adaptive query complexity, catalyst-free block encodings, and short-time precision

- **Branchwise parity cancellation.** In an adaptive quantum query circuit with
  degree-one bit oracles, each branch Kraus operator has polynomial degree at
  most its branch query count $q_p$, yielding worst-case and expected query
  lower bounds $2Q \ge N$ and $2\mathbb{E}[q] \ge N$ for $N$-bit parity.
- **Catalyst-free block encodings and local simulation at arbitrary load.** A
  positive phase-query witness of cost $C$ compiles to a transducer and, using
  two public copies without a catalyst, to an $N$-query XOR bit-oracle circuit
  achieving block-encoding error $2C/(N+C)$ and expectation-value error
  $4C/(N+C)$. For local programs on anisotropic boxes at load $m$, this yields
  matching upper and lower query complexity bounds across arbitrary record
  densities.
- **Short-time Walsh precision bounds and window compression.** Under maximum
  incident strength $J$ and $16 J z^2 T \le 1$, weighted Walsh mass grows by at
  most $(1 - 8Jz^2T)^{-k}$ for $k$-site observables. Coherent Walsh selection
  with a single-step amplification bound whose factor $2$ is optimal compiles
  short-time evolutions to $(3n, 4/z^{n+1})$ block encodings, giving matching
  joint precision, time, and system-size query bounds on squares and graphs with
  uniform volume lower bounds. Overlapping reuse windows compress into a single
  query pass with factor-2 norm control.

## Verified statements

From the repository root run `lake build QICLean.Circuit.Simulation.PrecisionQueries QICLean.ManyBody.Dynamics.RandomLadder QICLean.Circuit.Core.QueryFilter`.
The public import `QICLean` exposes all declarations below.

| Subject | Declarations |
|---|---|
| Reciprocal-sum & product speed limits | [`comm_mul_sum_inv_le`, `comm_mul_prod_le`](../../QICLean/ManyBody/Dynamics/WeakLink.lean) |
| Exact transfer & dominating qubit sweep | [`exists_state_transfer`, `compare_swapTime`](../../QICLean/ManyBody/Dynamics/StateTransfer.lean), [`exists_dominating_signal`](../../QICLean/ManyBody/Dynamics/OptimalSignal.lean) |
| Random weak bonds & disordered ladders | [`ae_ballistic_iff_integrable`, `ae_logarithmic`, `ae_no_ballistic`, `ae_signal_iff_integrable_cost`](../../QICLean/ManyBody/Dynamics/CriticalDisorder.lean), [`ae_crossing_iff_integrable_cost`, `ae_linear_crossing`, `ae_crossing_iff_integrable`](../../QICLean/ManyBody/Dynamics/RandomLadder.lean) |
| Cooperative broadcast, transfer & speedup | [`simulate_sweep`, `broadcast_profile`, `exists_dominating_broadcast`](../../QICLean/ManyBody/Dynamics/CooperativeSignal.lean), [`implements_remote_swap`](../../QICLean/ManyBody/Dynamics/CoherentTransfer.lean), [`signal_speedup`](../../QICLean/ManyBody/Dynamics/SignalGrid.lean) |
| Moving-window light cones & anisotropic boxes | [`comm_le_speed`, `optimal_transmission_time`](../../QICLean/ManyBody/Dynamics/GridVelocity.lean), [`comm_le_speed`, `optimal_transmission_time`](../../QICLean/ManyBody/Dynamics/Cylinder.lean), [`cube_transmission_time`](../../QICLean/ManyBody/Dynamics/BoxVelocity.lean) |
| Simulation volume, parity echo & weight growth | [`parity_program`](../../QICLean/ManyBody/Dynamics/BoxSimulation.lean), [`spreads`](../../QICLean/ManyBody/Dynamics/OperatorWeight.lean), [`spreads`](../../QICLean/ManyBody/Dynamics/OperatorGrowth.lean) |
| Adaptive parity & catalyst-free block encodings | [`parity_le_queryCount`, `parity_le_expectedQueries`](../../QICLean/Circuit/Core/BitQueries.lean), [`reuse`](../../QICLean/Circuit/Core/QueryReuse.lean), [`block_encoding`](../../QICLean/Circuit/Core/PhaseOracle.lean) |
| Local query saturation, short-time precision & reuse compression | [`simulationCost_box`](../../QICLean/Circuit/Simulation/LocalQueries.lean), [`mass_program`, `program_query_short`](../../QICLean/Circuit/Simulation/LocalExpansion.lean), [`amplify_error`, `walsh_query`](../../QICLean/Circuit/Core/WalshQuery.lean), [`simulationCost_precision`, `simulationCost_growth`, `simulationCost_cube`](../../QICLean/Circuit/Simulation/PrecisionQueries.lean), [`filter_block`, `filter_query`](../../QICLean/Circuit/Core/QueryFilter.lean) |
