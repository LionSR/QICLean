# Matrix energy–entropy balance across Hilbert spaces and singular pairs

In finite dimension, the matrix energy–entropy inequality of Fawzi, Fawzi and
Scalet ([arXiv:2311.18706](https://arxiv.org/abs/2311.18706), Theorem 3.4)
controls forward and backward correlation matrices of a Gibbs state through
operator relative entropy. The six modules formalized here extend the
cone-theoretic, variational, and equality structure to singular positive
semidefinite pairs, positive (not necessarily completely positive) linear maps,
noncommuting Hermitian potentials, and rectangular transition operators between
two distinct Gibbs states with different partition functions.

## What is proved in Lean

1. **Operator relative entropy on the support and transformer inequality**
   ([`OperatorRelativeEntropy.lean`](../../QICLean/Channel/Convexity/OperatorRelativeEntropy.lean)):
   For $A, B \ge 0$ with $\ker B \subseteq \ker A$,
   `Matrix.operatorRelativeEntropy` satisfies the perspective identity
   $D_{\mathrm{op}}(A \Vert B) = B^{1/2}(X \log X)B^{1/2}$ with
   $X = B^{-1/2} A B^{-1/2}$ (`operatorRelativeEntropy_eq_sqrt_mul`),
   monotonicity $D_{\mathrm{op}}(T A \Vert T B) \le T(D_{\mathrm{op}}(A \Vert B))$
   under every positive linear map (`IsPositiveMap.operatorRelativeEntropy_map`),
   the rectangular transformer inequality
   $D_{\mathrm{op}}(V^\dagger A V \Vert V^\dagger B V) \le V^\dagger D_{\mathrm{op}}(A \Vert B) V$
   (`operatorRelativeEntropy_conjTranspose_mul_mul_le`), and joint subadditivity
   (`operatorRelativeEntropy_sum_le`), all allowing singular matrices.

2. **Cone of matrix energy–entropy triples and correlation bounds**
   ([`EnergyEntropyBalance.lean`](../../QICLean/Channel/Convexity/EnergyEntropyBalance.lean)):
   Feasible triples `Matrix.EnergyEntropyBound β A B C`
   ($A, B \ge 0$, $C = C^\dagger$, $\ker B \subseteq \ker A$,
   $D_{\mathrm{op}}(A \Vert B) \le \beta C$) are closed under positive linear
   maps, nonnegative scaling, and finite sums (`EnergyEntropyBound.map`,
   `smul`, `sum`). Supporting affine bounds for $x \log x$
   (`affine_le_operatorRelativeEntropy`) give the operator comparison
   $A \le e^t B + E$ whenever $\beta C \le t A + E$
   (`EnergyEntropyBound.le_exp_smul_add`) and, for every positive test matrix
   $P \ge 0$, the exponential and scalar logarithmic bounds
   (`EnergyEntropyBound.trace_mul_le_exp_mul`, `trace_mul_log_le`).

3. **Umegaki vs. Belavkin–Staszewski entropy with equality**
   ([`MaximalRelativeEntropy.lean`](../../QICLean/Entropy/Relative/MaximalRelativeEntropy.lean)):
   On the finite-relative-entropy domain ($\ker B \subseteq \ker A$, singular
   pairs included), the Umegaki relative entropy is bounded above by the trace
   of the operator relative entropy, with equality if and only if $A$ and $B$
   commute (`Matrix.quantumRelativeEntropy_le_trace_operatorRelativeEntropy_and_eq_iff`,
   following Hiai and Mosonyi, [arXiv:1604.03089v4](https://arxiv.org/abs/1604.03089),
   Example 4.4). Any feasible `EnergyEntropyBound` triple inherits the Umegaki
   bound and exact commutation equality test
   (`EnergyEntropyBound.quantumRelativeEntropy_le`, `quantumRelativeEntropy_eq_iff`).

4. **Variational bounds with noncommuting potentials and Pinsker stability**
   ([`EnergyEntropyVariational.lean`](../../QICLean/Entropy/Relative/EnergyEntropyVariational.lean)):
   For any upper bound $B \le D$ (`EnergyEntropyBound.mono_right`) and any
   Hermitian potential $V$ (not required to commute with $D$),
   $\beta \operatorname{Tr} C + \operatorname{Tr}(AV) \le t \operatorname{Tr} A + e$
   implies $\operatorname{Tr} A \le e^t \operatorname{Tr}\exp(\log D - V) + e$
   (`EnergyEntropyBound.trace_le_exp_mul_add`), backed by the exact
   relative-entropy decomposition (`quantumRelativeEntropy_add_trace_mul_eq`)
   and trace-norm stability (`EnergyEntropyBound.traceNorm_sq_le`).

5. **Rectangular Gibbs and KMS transitions with partition-function ratios**
   ([`MatrixEnergyEntropy.lean`](../../QICLean/ManyBody/Thermal/MatrixEnergyEntropy.lean),
   [`TransitionPartition.lean`](../../QICLean/ManyBody/Thermal/TransitionPartition.lean)):
   For finite Hamiltonians $H$ on $\alpha$ and $K$ on $\delta$ and an arbitrary
   (possibly linearly dependent) family of rectangular operators
   $a : \iota \to \operatorname{Matrix} \delta \alpha \mathbb{C}$, the forward,
   backward, and energy-change matrices (`ManyBody.forwardCorrelation`,
   `backwardCorrelation`, `energyChange`) satisfy the matrix energy–entropy
   inequality for Gibbs and KMS states (`energyEntropyBound_exp`,
   `energyEntropyBound_gibbsState`, `energyEntropyBound_of_kms`). With separate
   Gibbs normalizations, the log partition-function ratio enters explicitly:
   `ManyBody.energyEntropyBound_between_gibbsStates`,
   `quantumRelativeEntropy_le_log_gibbsPartition_ratio`, and
   `trace_mul_le_gibbsPartition_ratio`, reducing to the exact matrix identity
   `forwardCorrelation_eq_of_energy_transfer` when $K a_i - a_i H = u a_i$.

6. **Matrix-order tangent error bounds and exact equality characterization**
   ([`TransitionError.lean`](../../QICLean/ManyBody/Thermal/TransitionError.lean),
   [`TransitionEquality.lean`](../../QICLean/ManyBody/Thermal/TransitionEquality.lean)):
   The energy-transfer residual and thermal amplitude difference satisfy the
   two-sided matrix-order tangent inequality
   $G(U) \le \beta C(a) - (1+t)A(a) + e^t B(a) \le \tfrac{1}{3}A(W) + \tfrac{1}{6}e^t B(W)$
   (`ManyBody.energyChange_tangent_bounds`). For separately normalized Gibbs
   states with $c = e^t Z_K / Z_H$, $P \ge 0$, and $\beta\operatorname{Tr}(PC) \le t\operatorname{Tr}(PA)$,
   equality $\operatorname{Tr}(PA) = c\operatorname{Tr}(PB)$ holds if and only
   if $\beta(Kb_i - b_i H) = t b_i$ for all $i$ where $b = aP$, with no kernel
   restriction on $P$ (`ManyBody.trace_mul_eq_gibbsPartition_ratio_iff`).

7. **Spectral filtering, real-time phase errors, and sharp exterior window bounds**
   ([`Phase.lean`](../../QICLean/Analysis/Exponential/Phase.lean),
   [`TransitionFilter.lean`](../../QICLean/ManyBody/Thermal/TransitionFilter.lean),
   [`TransitionWindow.lean`](../../QICLean/ManyBody/Thermal/TransitionWindow.lean)):
   Static Gibbs tangent deficits control arbitrary spectrally filtered
   transitions (`ManyBody.gibbsTransitionDeficit_filter_bounds`) and real-time
   Heisenberg evolution errors $b_i = e^{iu\beta K}a_i e^{-iu\beta H} - e^{iut}a_i$
   with explicit constants $2u^2 + 2|u|$ and $2u^2 + 4|u| + 4$
   (`ManyBody.gibbsTransitionDeficit_evolution_bounds`,
   `ManyBody.trace_mul_gibbs_evolution_error_le`), whose order is matched by
   scalar lower bounds (`Real.phase_tangent_constants_gt`,
   `Real.two_mul_sq_le_phase_tangent_constant`). For transitions retaining
   energy transfers outside $[l, h]$, the sharp endpoint constants
   $\min(F(l-t), F(h-t))$ and $\min(G(l-t), G(h-t))$ hold in matrix order
   (`ManyBody.gibbsTransitionDeficit_outside_bounds`,
   `ManyBody.trace_mul_outsideEnergyWindow_le`).

8. **Optimal exterior mass comparison and joint stability**
   ([`OptimalWindow.lean`](../../QICLean/ManyBody/Thermal/OptimalWindow.lean),
   [`WindowConcentration.lean`](../../QICLean/Probability/Concentration/WindowConcentration.lean),
   [`WindowError.lean`](../../QICLean/ManyBody/Thermal/WindowError.lean)):
   Whenever $\beta\operatorname{Tr}(PC(a)) \le t\operatorname{Tr}(PA(a))$ and
   the exterior weight outside $(t-r, t+r)$ is at least $p\operatorname{Tr}(PA(a))$,
   the optimal comparison $\Phi_r(p)\operatorname{Tr}(PA(a)) \le c\operatorname{Tr}(PB(a))$
   holds and is attained sharply for every $(t, r, p)$
   (`ManyBody.expWindowBound_mul_trace_le_gibbsPartition_ratio`,
   `ManyBody.expWindowBound_le_iff_exists`). For real random variables with
   $\mathbb{E}Y \le 0$ and $\mathbb{P}(|Y| \ge r) \ge p$, the exponential moment
   satisfies $\mathbb{E}e^{-Y} \ge \Phi_r(p) + \mathbb{E}R(Y)$ with exact
   equality characterization (`ProbabilityTheory.expWindowBound_add_error_le_integral`,
   `ProbabilityTheory.integral_exp_neg_eq_expWindowBound_iff`), lifting to
   joint matrix-order stability and an equality range test for Gibbs transitions
   (`ManyBody.gibbs_energyWindow_stability`,
   `ManyBody.trace_mul_gibbs_energyWindow_stability`,
   `ManyBody.filterTransition_eq_zero_of_expWindowBound_eq`).

## Scope and limitations

- All operators are finite-dimensional matrices; infinite-volume KMS states
  treated in arXiv:2311.18706 are not formalized here.
- No priority claim is made over Fawzi–Fawzi–Scalet (arXiv:2311.18706) or
  Hiai–Mosonyi (arXiv:1604.03089v4); the additions here are the unified
  singular-support formulation, positive-map closure, noncommuting variational
  stability, rectangular two-Hamiltonian partition-function comparisons, and
  sharp static/real-time energy-window stability bounds.
