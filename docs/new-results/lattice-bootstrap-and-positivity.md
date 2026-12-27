# Lattice gauge bootstrap convergence, nonlocal stabilizer entropy, orthogonal row supports, and fragmented chains

This note summarizes the formal results introduced on the `nonlocal-magic-cb`
branch across four areas: convergence and positivity constraints for lattice
gauge bootstraps, computational-basis optimality of the nonlocal stabilizer
Rényi entropy, row-support bounds for orthogonal matrices with sparse column
sums, and top-energy eigenstates of a fragmented spin chain. Every theorem cited
below is formalized in Lean 4 without `sorry`, `admit`, or custom axioms.

---

## 1. Lattice gauge bootstrap convergence and positivity

### 1.1 Finite-lattice $\mathrm{U}(N)$ and $\mathrm{SU}(N)$ bootstraps under reflection positivity alone

Let $G$ be a compact group with a faithful continuous unitary matrix
representation $\rho$, generated topologically by one-parameter subgroups
$\gamma_i(t)$ with associated derivations $D_i$ on the algebra of polynomial
functions in the matrix entries of $\rho$ and their conjugates. For a polynomial
action $S$ and a sequence of linear functionals $\omega_k$ normalized by
$\omega_k(1) = 1$, satisfying the Schwinger–Dyson equations
$\omega_k(D_i g + g D_i S) = 0$ for every $g$ of degree at most $k$ and every
generator $i$, the general compactness/telescoping theorem
[`SchwingerDyson.tendsto_gibbs`](../../QICLean/Analysis/Norm/SchwingerDysonLimit.lean#L177)
shows that $\int e^S \ne 0$ and $\omega_k(f) \to \int f e^S / \int e^S$ for
every polynomial function $f$, provided every monomial $m$ satisfies
$|\omega_k(m)| \le 1$ eventually in $k$. The underlying fixed-functional
uniqueness theorem is
[`SchwingerDyson.eq_gibbs`](../../QICLean/Analysis/Norm/SchwingerDysonGibbs.lean#L111)
(and its subalgebra / conditional-expectation form
[`SchwingerDyson.eq_gibbs_of_conditionalExpectation`](../../QICLean/Analysis/Norm/SchwingerDysonGibbs.lean#L198)).

Two positivity families discharge the eventual monomial bound $|\omega_k(m)| \le 1$:

1. **Hermitian-conjugation positivity** ($\omega_k(\bar p p) \ge 0$ for $\deg p \le k$):
   general convergence is
   [`SchwingerDyson.tendsto_gibbs_of_nonneg`](../../QICLean/Analysis/Norm/SchwingerDysonPositivity.lean#L229)
   and its conditional-expectation version
   [`SchwingerDyson.tendsto_gibbs_of_nonneg_of_projection`](../../QICLean/Analysis/Norm/SchwingerDysonPositivity.lean#L252).
   Instantiated to $\mathrm{U}(N)$ and $\mathrm{SU}(N)$ link configurations on
   any finite edge set $E$, these yield
   [`SchwingerDyson.tendsto_gibbs_unitaryLattice`](../../QICLean/Probability/Haar/SchwingerDysonLattice.lean#L373)
   and
   [`SchwingerDyson.tendsto_gibbs_specialUnitaryLattice`](../../QICLean/Probability/Haar/SchwingerDysonLattice.lean#L396),
   together with their gauge-invariant versions on the subalgebra of
   gauge-invariant polynomial functions (using the Haar gauge-averaging
   conditional expectation $P$):
   [`SchwingerDyson.tendsto_gibbs_unitaryLattice_gaugeInvariant`](../../QICLean/Probability/Haar/SchwingerDysonLattice.lean#L428)
   and
   [`SchwingerDyson.tendsto_gibbs_specialUnitaryLattice_gaugeInvariant`](../../QICLean/Probability/Haar/SchwingerDysonLattice.lean#L460).

2. **Site-reflection positivity alone on an even torus** $(\mathbb{Z}_{2h})^D$
   with $D \ge 2$ and $h \ge 1$, **without** Hermitian-conjugation positivity:
   an abstract chessboard / hyperplane-reflection argument
   ([`ReflectionBound.norm_le_one`](../../QICLean/Analysis/Norm/ReflectionPositivityBound.lean#L496))
   proves $|\omega(m)| \le 1$ for every monomial of per-link degree at most $d$
   from site-reflection positivity across all site-reflection planes and the
   unitary row identity. Specializing to site reflections on the torus gives
   [`ReflectionTorus.norm_monomial_le_one`](../../QICLean/Analysis/Norm/ReflectionPositivityMonomial.lean#L159)
   and
   [`ReflectionTorus.eventually_norm_le_one`](../../QICLean/Analysis/Norm/ReflectionPositivityMonomial.lean#L275).
   Combining this with the Schwinger–Dyson limit theorem proves convergence
   under site-reflection positivity alone for both:
   - $\mathrm{U}(N)$ link functionals on all polynomial functions:
     [`SchwingerDyson.tendsto_gibbs_torus_of_reflection`](../../QICLean/Probability/Haar/SchwingerDysonLattice.lean#L514);
   - **gauge-invariant $\mathrm{SU}(N)$ functionals** (with gauge-averaged
     Schwinger–Dyson equations and gauge-averaged site-reflection positivity
     $\omega_k(P(\Theta F \cdot F)) \ge 0$):
     [`SchwingerDyson.tendsto_gibbs_torus_of_reflection_gaugeInvariant`](../../QICLean/Probability/Haar/SchwingerDysonLattice.lean#L565).

**Hypotheses and scope.** All theorems above hold on a *finite* lattice (or a
finite even torus $(\mathbb{Z}_{2h})^D$ with $D \ge 2$ for site-reflection
positivity). They establish convergence of the hierarchy levels as $k \to \infty$
at fixed volume, without a quantitative convergence rate uniform in volume and
without passing to the infinite-volume limit. In the gauge-invariant theorems,
the constraints are formulated via the gauge-averaged Schwinger–Dyson equations
and gauge-averaged positivity; the algebraic identification of the averaged
equations with Makeenko–Migdal loop equations is recorded analytically in
[`docs/conjectures/lattice_bootstrap.md`](../conjectures/lattice_bootstrap.md)
rather than formalized.

**Relation to earlier work.** Kazakov and Zheng
([arXiv:2404.16925](https://arxiv.org/abs/2404.16925), Section 2) note that
convergence of the bootstrap under Hermitian-conjugation positivity is generally
expected and that convergence under reflection positivity alone is
non-conclusive, without stating a convergence theorem. The finite-lattice and
even-torus theorems above prove convergence at fixed volume for both positivity
classes, including the gauge-invariant $\mathrm{SU}(N)$ torus bootstrap with
site-reflection positivity alone.

### 1.2 Multi-trace positivity counterexample for the $\mathrm{SU}(3)$ one-matrix bootstrap

In the $\mathrm{SU}(3)$ one-matrix model at truncation $\Lambda = 1$ and
coupling $\lambda = 1$ (the setting of `eq:toypossu3` in
[arXiv:2404.16925](https://arxiv.org/abs/2404.16925)), an explicit rational
point satisfies the loop equations and has a positive semidefinite $5 \times 5$
two-trace Gram matrix
([`BootstrapTrace.twoTraceGram_posSemidef`](../../QICLean/Analysis/Order/BootstrapTraceCounterexample.lean#L59))
while its $7 \times 7$ three-trace Gram matrix is indefinite, with quadratic
form value $-4/5$ on $(-1,-1,-1,0,1,1,1)$
([`BootstrapTrace.not_threeTraceGram_posSemidef`](../../QICLean/Analysis/Order/BootstrapTraceCounterexample.lean#L79)).

**Scope.** Only the positivity of `twoTraceGram` and indefiniteness of
`threeTraceGram` are checked in Lean; the derivation of their entries from the
$\mathrm{SU}(3)$ loop equations is carried out in
[`docs/conjectures/lattice_bootstrap_traces.py`](../conjectures/lattice_bootstrap_traces.py).
This refutes at fixed truncation the remark in
[arXiv:2404.16925](https://arxiv.org/abs/2404.16925) (line 581) that
$N$-trace positivity adds no constraint beyond $(N-1)$-trace positivity.

### 1.3 Two-dimensional $\mathrm{U}(1)$ Wilson-loop bootstrap

In the two-dimensional $\mathrm{U}(1)$ bootstrap of Li and Zhou
([arXiv:2404.17071](https://arxiv.org/abs/2404.17071), Section 4.2), a point
$w : \mathbb{N} \to \mathbb{R}$ is feasible at coupling $\lambda > 0$ and cutoff
$n$ (`U1PlaneBootstrap.IsFeasible`) if $w_0 = 1$, the recursion
$w_m - w_{m-2} + (m - 1)\lambda w_{m-1} = 0$ holds for $2 \le m \le n$, and the
Toeplitz matrix $[w_{|i-j|}]_{i,j \le n}$ is positive semidefinite. Defining
the exact moments $w^*_m(\lambda) = \int_0^{2\pi} e^{(2/\lambda)\cos\theta}\cos(m\theta)\,d\theta / \int_0^{2\pi} e^{(2/\lambda)\cos\theta}\,d\theta$:

- [`U1PlaneBootstrap.isFeasible_wstar`](../../QICLean/Probability/Gibbs/U1PlaneBootstrap.lean#L310):
  $w^*(\lambda)$ is feasible at every cutoff $n$ (for $\lambda \ne 0$).
- [`U1PlaneBootstrap.abs_sub_le`](../../QICLean/Probability/Gibbs/U1PlaneBootstrap.lean#L161)
  and
  [`U1PlaneBootstrap.abs_sub_wstar_le`](../../QICLean/Probability/Gibbs/U1PlaneBootstrap.lean#L316):
  for every $\lambda > 0$, $n \ge 1$, and feasible $w, v$,
  $|w_1 - v_1| \le 2 / ((n - 1)!\,\lambda^{n-1})$ and
  $|w_1 - w^*_1(\lambda)| \le 2 / ((n - 1)!\,\lambda^{n-1})$.

**Hypotheses, scope, and source misprint.** The reduction of the infinite 2D
square-lattice $\mathrm{U}(1)$ gauge theory to the one-plaquette law via
temporal gauge fixing is taken as the definition of $w^*$ and is not formalized.
In [arXiv:2404.17071](https://arxiv.org/abs/2404.17071), printed equation
`factorize` (line 715) writes an exponent $|m_i|$ on each factor
$I_{m_i}/I_0$, contradicting line 719 and equation `wlthetap`; the moments carry
no exponent. The bound converges superexponentially in $n$ for every fixed
$\lambda > 0$, but is **not uniform in $\lambda$**: at weak coupling
($\lambda = 0.1$, $n = 15$, corresponding to $L_{\max} = 60$) the bound exceeds
$1$, so it proves fixed-$\lambda$ convergence without explaining the weak-coupling
precision or $\lambda$-uniform exponential decay observed numerically in the
source.

### 1.4 Two-dimensional $\mathbb{Z}_2$ Wilson-loop bootstrap: volume-uniform bound and finite-torus exactness

For the $\mathbb{Z}_2$ lattice gauge theory on the torus $(\mathbb{Z}/L)^D$
with coupling $J \in \mathbb{R}$, the Wilson-loop bootstrap at cutoff $m$
(`Z2Gauge.IsBootstrapFeasible`) imposes normalization, the link-flip equations
(with parity crossing factor) whenever both sides lie in the span of Wilson
loops of length at most $m$, and square positivity of Wilson-line matrices.

- **2D volume-uniform bound.** On $(\mathbb{Z}/L)^2$, consider a strip of
  $1 \le n < L$ adjacent plaquettes. By restricting a feasible functional at
  cutoff $m \ge 12n$ to the $n$-plaquette strip and applying the flip-equation
  chain bound
  [`PlaquetteChain.abs_sub_tanh_pow_le`](../../QICLean/Probability/Gibbs/PlaquetteChain.lean#L263),
  [`Z2Gauge.abs_bootstrap_strip_sub_le`](../../QICLean/Probability/Gibbs/Z2GaugeStrip.lean#L354)
  proves that for every subset $A$ of the $n$ strip plaquettes,
  $$\bigl|\omega\bigl(\textstyle\prod_{k \in A} \sigma_{P_k}\bigr) - (\tanh J)^{|A|}\bigr| \le \frac{|\tanh J|^{n - |A|}}{1 - |\tanh J|^n}.$$
  In particular, for a single plaquette,
  $|\omega(\sigma_P) - \tanh J| \le |\tanh J|^{n-1} / (1 - |\tanh J|^n)$.
  The bound is **independent of $L$** (for all $L > n$) and derives
  $\langle \sigma_P \rangle \to \tanh J$ purely from link-flip equations and
  square positivity without assuming plaquette factorization.
- **Finite-torus exactness in arbitrary dimension $D$.** On $(\mathbb{Z}/L)^D$
  with $L \ge 2$, the Gibbs state is feasible at every cutoff
  ([`Z2Gauge.isBootstrapFeasible_gibbs`](../../QICLean/Probability/Gibbs/Z2GaugeBootstrap.lean#L175)),
  and once $n \ge |E|(2DL + 1) = DL^D(2DL + 1)$, Wilson loops of length at most
  $n$ span all gauge-invariant functions, so every normalized solution of the
  link-flip equations coincides with the Gibbs state without using positivity:
  [`Z2Gauge.eq_gibbs_of_isLoopSolution`](../../QICLean/Probability/Gibbs/Z2GaugeBootstrap.lean#L241)
  and [`Z2Gauge.bootstrap_exact`](../../QICLean/Probability/Gibbs/Z2GaugeBootstrap.lean#L319).

**Scope and relation to earlier work.** The finite-torus exactness scope
(cutoff growing with volume, no reflection positivity in the constraint set) is
recorded in
[`docs/paper-gaps/lz24_z2_bootstrap_finite_torus.tex`](../paper-gaps/lz24_z2_bootstrap_finite_torus.tex).
The 2D strip theorem is stated on finite tori $(\mathbb{Z}/L)^2$ uniformly in
$L > n$ (the infinite plane is not formalized); as noted in the module header,
[arXiv:2404.17071](https://arxiv.org/abs/2404.17071) does not bootstrap 2D
$\mathbb{Z}_2$ numerically, and the bound is vacuous at $m = 12, 16$ (becoming
nontrivial at $m \ge 24$). The printed flip equation (line 381 of the source)
includes both $1/Z_J$ and $\langle \cdots \rangle$; the formalization uses a
single normalization.

---

## 2. Nonlocal stabilizer Rényi entropy and cube-weight bounds

For a pure state $\psi$ of $n_A + n_B$ qubits, the stabilizer purity is
$P(\psi) = 2^{-(n_A + n_B)} \sum_Q \langle \psi | Q | \psi \rangle^4$ and the
order-2 stabilizer Rényi entropy is $M_2(\psi) = -\log_2 P(\psi)$. Its infimum
over local unitaries $U_A \otimes U_B$ is the nonlocal stabilizer Rényi entropy
$M_{\mathrm{NL}}(\psi)$ (`StabilizerEntropy.nonlocalEntropy`).

### Main theorems

1. **Binary rearrangement inequality for $\mathbb{F}_2$-linear forms.**
   [`BinaryRearrangement.linearFormSum_le_of_isBinaryDecreasing`](../../QICLean/Algebra/Combinatorics/BinaryRearrangement.lean#L374):
   for linear forms $L_1, \dots, L_r$ over $\mathbb{F}_2$ and nonnegative
   functions $f_1, \dots, f_r$ on $\mathbb{F}_2^n$, the sum
   $\sum_x \prod_j f_j(L_j(x))$ is maximized when each $f_j$ is replaced by its
   rearrangement decreasing in the binary integer order.
2. **Gowers $U^3$ cube formula and rearrangement optimality.**
   [`StabilizerEntropy.stabilizerPurity_eq_gowersCubeSum`](../../QICLean/Entropy/Stabilizer/StabilizerPurity.lean#L205)
   rewrites $P(\psi)$ as the sum over 3-cubes
   $c_j = x + j_0 u_1 + j_1 u_2 + j_2 u_3$ in $\mathbb{F}_2^N$ of
   $\prod_{j \in \{0,1\}^3} C^{j_0+j_1+j_2}\psi(c_j)$. Applying binary
   rearrangement yields
   [`StabilizerEntropy.stabilizerPurity_le_of_rearrangement`](../../QICLean/Entropy/Stabilizer/StabilizerPurity.lean#L249)
   and, for bipartite Schmidt coefficients $\mu_0 \ge \mu_1 \ge \cdots \ge 0$,
   [`StabilizerEntropy.stabilizerPurity_le_schmidtState_of_norm_eq`](../../QICLean/Entropy/Stabilizer/NonlocalEntropy.lean#L203)
   (optimality of $\sum_k \mu_k |k\rangle|k\rangle$ among all states with the
   same amplitude moduli up to permutation).
3. **Unitary cube-weight marginals and box-weight bounds.**
   For eight unitaries $U_j$ on $\mathbb{F}_2^n$ and label tuples
   $l = (l_j)_{j \in \{0,1\}^3}$, let
   $F(l) = \bigl|\sum_{c} \prod_j U_j(c_j, l_j)\bigr|^2$ summed over cubes $c$.
   [`StabilizerEntropy.boxWeight_frame`](../../QICLean/Entropy/Stabilizer/CubeWeight.lean#L468)
   and
   [`StabilizerEntropy.boxWeight_plane_add_vertex`](../../QICLean/Entropy/Stabilizer/CubeWeight.lean#L565)
   establish exact marginals over four non-coplanar vertices and over a plane
   plus one vertex. For any increasing chain $A_0 \subseteq A_1 \subseteq \cdots$
   of subsets of $\mathbb{F}_2^n$ closed under 3-sums ($x + y + z \in A_k$):
   - [`StabilizerEntropy.boxWeight_le_one`](../../QICLean/Entropy/Stabilizer/BoxWeightBound.lean#L135):
     the box weight of $\prod_j A_{k_j}$ is maximized by identity matrices.
   - [`StabilizerEntropy.boxWeight_compl_le_one`](../../QICLean/Entropy/Stabilizer/BoxWeightBound.lean#L732):
     if $4|A_{k_j}| \le 2^n$ for all $j$, the box weight of the complements
     $\prod_j A_{k_j}^c$ is also maximized by identity matrices (proved via
     inclusion–exclusion and a finite 30-ordering certificate verified in the
     Lean kernel in
     [`CubeCertificate.lean`](../../QICLean/Entropy/Stabilizer/CubeCertificate.lean)).
4. **Computational-basis (CB) optimality for two classes of Schmidt spectra.**
   - **Dyadic staircases** (steps only at powers of two, arbitrary $n_A, n_B$):
     [`StabilizerEntropy.nonlocalEntropy_eq_of_dyadic`](../../QICLean/Entropy/Stabilizer/NonlocalEntropy.lean#L607).
   - **Co-dyadic staircases** (balanced cut $n_A = n_B = n$, steps for
     $0 < r < 2^n$ only at $r = 2^n - 2^i$ with $i + 2 \le n$):
     [`StabilizerEntropy.nonlocalEntropy_eq_of_codyadic`](../../QICLean/Entropy/Stabilizer/NonlocalEntropy.lean#L713).

**Relation to earlier work.** Sierant
([arXiv:2609.13106](https://arxiv.org/abs/2609.13106)) conjectures CB optimality
(`conj:cb`) for all Schmidt spectra and proves it for dyadic staircases
(`thm:resDyadic`) and Schmidt rank at most six (`thm:resRank6`). The formalization
gives a different cube-weight proof of the dyadic theorem and resolves `conj:cb`
on balanced cuts for the co-dyadic class, which for $n \ge 3$ covers spectra
outside both previously proved classes (for instance, flat spectra of rank $7$
for $n = 3$ and ranks $12, 14, 15$ for $n = 4$). The general conjecture remains
open.

---

## 3. Row supports of orthogonal matrices against column sums

Let $W \in \mathbb{R}^{\iota \times \kappa}$ satisfy $W W^\top = I$, let
$\varphi_i = \#\{j : W_{ij} \ne 0\}$ be the support size of row $i$, and let
$K = \#\{j : \sum_i W_{ij} \ne 0\}$ be the number of nonzero entries of the
column-sum vector $c = W^\top \mathbf{1}$. Counting sign vectors
$s \in \{\pm 1\}^\kappa$ on which rows have matching signs proves:

- [`OrthogonalRowSupport.sum_two_pow_sub_le`](../../QICLean/Algebra/Matrix/OrthogonalRowSupport.lean#L206):
  $\sum_{i \in \iota} 2^{|\kappa| - \varphi_i} \le K \cdot 2^{|\kappa| - 1}$
  (equivalently $\sum_i 2^{-\varphi_i} \le K/2$).
- [`OrthogonalRowSupport.card_le_mul_two_pow`](../../QICLean/Algebra/Matrix/OrthogonalRowSupport.lean#L233):
  if $1 \le \varphi_i \le \varphi \le |\kappa|$ for all $i$, then
  $|\iota| \le K \cdot 2^{\varphi - 1}$.
- [`OrthogonalRowSupport.clog_add_one_le_of_numColSum_eq_one`](../../QICLean/Algebra/Matrix/OrthogonalRowSupport.lean#L254):
  for $K = 1$ (one nonzero column sum), $\varphi \ge \lceil \log_2 |\iota| \rceil + 1$.
- [`OrthogonalRowSupport.card_le_max_mul_two_pow`](../../QICLean/Algebra/Matrix/OrthogonalRowSupport.lean#L266):
  with $D = \max(\varphi, K)$, $|\iota| \le D \cdot 2^{D - 1}$.

**Scope and relation to earlier work.** Grabowska, Kane, Nachman, and Bauer
([arXiv:2208.03333v2](https://arxiv.org/abs/2208.03333)) construct an orthogonal
change of operators with $K = N_S$ blocks and row supports of size at most
$\lceil \log_2 d \rceil + 1$, without a matching lower bound. The bounds above
show that their construction is optimal for $K = 1$ at every $N$, and that the
maximal degree of coupling $D = \max(\varphi, K)$ satisfies $N \le D \cdot 2^{D-1}$.
This lower bound applies only to orthogonal operator rotations, not to arbitrary
quantum circuits. For $K = 1$, the minimum *total* number of nonzero entries of
an orthogonal matrix with a zero-free column was determined by Cheon and Shader
(Discrete Appl. Math. 101, 2000), which bounds the sum of row supports rather
than the maximum row support directly.

---

## 4. Non-bubble top-energy eigenstates of the fragmented chain $H_3$

For the constrained spin chain $H_3$ of Mukherjee, Banerjee, Sengupta, and Sen
([arXiv:2106.14897](https://arxiv.org/abs/2106.14897), Eq. `H3def`) on a ring of
$L$ spins, bubble Fock states consist of separated $\uparrow\downarrow\uparrow$
or $\downarrow\uparrow\downarrow$ units at cyclic center distance at least $5$.
The paper conjectures (Section `sec:bubblestates`) that for every $L$, all
eigenstates at energy $n_0 = \lfloor L/5 \rfloor$ lie in the span of bubble Fock
states.

- [`FragmentedChain.hamiltonian_mulVec_cycleVector`](../../QICLean/ManyBody/Hamiltonian/Fragmented/BubbleEigenstates.lean#L299):
  under the finite cycle conditions `CycleFacts L` (verified by translation
  reduction and kernel evaluation for $L = 10, 12, 14$), the indicator vector of
  the $2L$ configurations with $\uparrow$-sites $\{i, i+3\}$ or
  $\{i, i+2, i+4\}$ is an eigenvector of $H_3$ with eigenvalue $2$.
- [`FragmentedChain.cycleVector_orthogonal_bubble`](../../QICLean/ManyBody/Hamiltonian/Fragmented/BubbleEigenstates.lean#L332):
  this cycle eigenvector is orthogonal to every vector supported on bubble Fock
  states.
- [`FragmentedChain.not_bubble_spans_top_energy`](../../QICLean/ManyBody/Hamiltonian/Fragmented/BubbleEigenstates.lean#L346):
  for $L \in \{10, 12, 14\}$, $\lfloor L/5 \rfloor = 2$, so the conjecture fails.

**Scope.** The Lean proof verifies the conjecture's refutation for
$L = 10, 12, 14$ (where $n_0 = 2$). The analytic verification that the cycle
vector remains an eigenvalue-$2$ eigenvector for all $L \ge 8$ is recorded in
[`docs/conjectures/fragmented_chain_bubbles.md`](../conjectures/fragmented_chain_bubbles.md).
