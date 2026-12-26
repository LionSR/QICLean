# Stabilizer multi-entropy, quantum rotor bounds, Schmidt-rank margins, stabilizer entropy gap, doubled Fibonacci mutual information, GHZ Wigner distance, and area-law zero modes

This note summarizes the formal results introduced on the `area-law-zero-modes`
branch across seven topics in quantum information and many-body physics. Every
theorem cited below is formalized in Lean 4 without `sorry`, `admit`, or custom
axioms, and is paired with blueprint chapters `ch04` (Schmidt-rank bounds) and
`ch24`–`ch29`.

---

## 1. Local Clifford equivalence and Rényi-2 / Rényi-3 multi-entropy of stabilizer states

### 1.1 Every qubit stabilizer state is local-Clifford equivalent to a graph state

Using binary symplectic normal form on isotropic Lagrangian subgroups of
$\mathbb{F}_2^{2N}$
([`StabilizerGraph.exists_twist_bijective`](../../QICLean/Representation/StabilizerGraph/SymplecticNormalForm.lean#L153)),
[`StabilizerGraph.exists_localUnitary_graphState`](../../QICLean/Representation/StabilizerGraph/GraphReduction.lean#L73)
proves that every pure qubit stabilizer state is, up to global phase, a tensor
product of single-qubit Clifford unitaries (Hadamard, phase, and Pauli-$Z$
gates) applied to a graph state (Van den Nest, Dehaene, and De Moor, *Phys.
Rev. A* 69, 022316, 2004, Theorem 1). Combined with invariance of the replica
contraction $Z_n^{(q)}$ under single-site unitaries and phases
([`MultiEntropy.replicaContraction_piKronecker_mulVec`](../../QICLean/Entropy/MultiEntropy/LocalUnitary.lean#L68),
[`MultiEntropy.replicaContraction_smul`](../../QICLean/Entropy/MultiEntropy/LocalUnitary.lean#L37)),
every multi-entropy identity proved for qubit graph states extends verbatim to
all qubit stabilizer states (closing the scope restriction documented in
[`docs/paper-gaps/multi_entropy_graph_states.tex`](../paper-gaps/multi_entropy_graph_states.tex)).

### 1.2 Rényi-2 multi-entropy: bipartition factorization and rank formula

For any qubit graph state partitioned into $q$ parties, Möbius inversion on the
$2^{q-1}$ replicas and evaluation of the binary quadratic Gauss sum yield:

- [`MultiEntropy.RenyiTwo.replicaContraction_two_eq_prod`](../../QICLean/Entropy/MultiEntropy/RenyiTwo.lean#L171)
  and
  [`MultiEntropy.RenyiTwo.multiEntropy_two_eq_sum`](../../QICLean/Entropy/MultiEntropy/RenyiTwo.lean#L189):
  $Z_2^{(q)} = \prod_{(R,\hat R)} \operatorname{tr}\rho_R^2$ and
  $S_2^{(q)} = 2^{2-q} \sum_{(R,\hat R)} S_2(R)$, summed over unordered
  bipartitions $(R, \hat R)$ of the $q$ parties.
- [`MultiEntropy.RenyiTwo.replicaContraction_two_graphState_eq_rank`](../../QICLean/Entropy/MultiEntropy/RenyiTwoRank.lean#L191):
  $Z_2^{(q)} = 2^{-r/2}$, where $r$ is the $\mathbb{F}_2$-rank of the
  copy-qubit polar adjacency matrix (`MultiEntropy.RenyiTwo.bigGraph`).
- Extension to all qubit stabilizer states:
  [`StabilizerGraph.replicaContraction_two_eq_prod_of_isStabilizerState`](../../QICLean/Representation/StabilizerGraph/MultiEntropyStabilizer.lean#L73)
  and
  [`StabilizerGraph.multiEntropy_two_eq_sum_of_isStabilizerState`](../../QICLean/Representation/StabilizerGraph/MultiEntropyStabilizer.lean#L82).

### 1.3 Rényi-3 multi-entropy: cut-rank formula, coarsening reduction, and 4-/5-party genuine multi-entropy

For any qubit graph state on $q$ parties, Fourier block-diagonalization of the
circulant radical over $\mathbb{F}_4$ proves:

- [`MultiEntropy.replicaContraction_three_graphState`](../../QICLean/Entropy/MultiEntropy/ReplicaPositive.lean#L72)
  and
  [`MultiEntropy.multiEntropy_three_graphState`](../../QICLean/Entropy/MultiEntropy/RenyiThree.lean#L280):
  $Z_3^{(q)} = 2^{-r/2}$ and
  $S_3^{(q)} = \frac{\log 2}{4 \cdot 3^{q-2}} \sum_{k \in \mathbb{Z}_3^{q-1}} \operatorname{rank}_{\mathbb{F}_2} A_k$.
- **Reduction to three-party coarsenings:**
  [`MultiEntropy.multiEntropy_three_eq_coarsenings`](../../QICLean/Entropy/MultiEntropy/CoarseningReduction.lean#L144)
  and
  [`MultiEntropy.sum_multiEntropy_three_coarsenings_eq`](../../QICLean/Entropy/MultiEntropy/CoarseningReduction.lean#L255)
  express $S_3^{(q)}$ (and every linear combination of coarsened Rényi-3
  multi-entropies) as a state-independent linear combination of two- and
  three-party Rényi-3 multi-entropies.
- **Four- and five-party genuine multi-entropy:**
  $\mathrm{GM}_3^{(4)}(a) = (\tfrac{1}{9} - a) I_{3,3}$
  ([`MultiEntropy.genuineMultiEntropy_three_graphState`](../../QICLean/Entropy/MultiEntropy/GenuineMultiEntropy.lean#L86))
  and $\mathrm{GM}_3^{(5)}(b) = (b + \tfrac{1}{9})\partial_b \mathrm{GM}_3^{(5)}$
  ([`MultiEntropy.genuineMultiEntropyFive_three_graphState`](../../QICLean/Entropy/MultiEntropy/GenuineMultiEntropyFive.lean#L164)).
- Extension to all qubit stabilizer states:
  [`StabilizerGraph.genuineMultiEntropy_three_of_isStabilizerState`](../../QICLean/Representation/StabilizerGraph/MultiEntropyStabilizer.lean#L93),
  [`StabilizerGraph.genuineMultiEntropyFive_three_of_isStabilizerState`](../../QICLean/Representation/StabilizerGraph/MultiEntropyStabilizer.lean#L102),
  [`StabilizerGraph.sum_multiEntropy_three_coarsenings_eq_of_isStabilizerState`](../../QICLean/Representation/StabilizerGraph/MultiEntropyStabilizer.lean#L112),
  and
  [`StabilizerGraph.replicaContraction_three_pos_of_isStabilizerState`](../../QICLean/Representation/StabilizerGraph/MultiEntropyStabilizer.lean#L125).

**Scope and relation to earlier work.** These theorems prove for all qubit
stabilizer states and all party numbers $q$: the Rényi-2 bipartition
factorization conjectured by Akella, Gadde, and Pandey
([arXiv:2601.16258](https://arxiv.org/abs/2601.16258), proved there for
$q = 2, 3$), the Rényi-2 rank formula stated numerically by Akella and Gadde
([arXiv:2610.27080](https://arxiv.org/abs/2610.27080), proved there for odd
$n$), the four-party $\mathrm{GM}_3^{(4)}$ identity observed numerically by
Akella, Iizuka, and Miyata
([arXiv:2607.06050](https://arxiv.org/abs/2607.06050)), and the five-party
$\mathrm{GM}_3^{(5)}$ identity of Camargo, Iizuka, and Nishida
([arXiv:2612.15680](https://arxiv.org/abs/2612.15680), proved there for
Gaussian states). The results are specific to qubits ($d = 2$): as noted in
[`docs/paper-gaps/multi_entropy_graph_states.tex`](../paper-gaps/multi_entropy_graph_states.tex),
the Rényi-3 identity fails for qutrit stabilizer states.

---

## 2. Diamagnetic inequality and quantum rotor networks with link phases

### 2.1 Matrix diamagnetic bounds and equality rigidity

Let $H_0$ be a Hermitian matrix with real nonpositive off-diagonal entries, and
let $H$ be Hermitian with the same diagonal and $|H_{ij}| \le |(H_0)_{ij}|$:

- [`Matrix.minEigenvalue_le_minEigenvalue_of_norm_le`](../../QICLean/Spectral/Eigenvalue/Diamagnetic.lean#L127):
  $\lambda_{\min}(H_0) \le \lambda_{\min}(H)$.
- [`Matrix.exists_phase_of_minEigenvalue_eq`](../../QICLean/Spectral/Eigenvalue/Diamagnetic.lean#L171)
  and
  [`Matrix.minEigenvalue_eq_of_phase`](../../QICLean/Spectral/Eigenvalue/Diamagnetic.lean#L344):
  if $H_0$ is irreducible (every nonempty proper index subset has a nonzero
  off-diagonal entry leaving it), then $\lambda_{\min}(H) = \lambda_{\min}(H_0)$
  if and only if $H_{ij} = d_i (H_0)_{ij} \overline{d_j}$ for unit-modulus
  phases $d_i$.
- [`Matrix.re_trace_exp_neg_smul_le`](../../QICLean/Analysis/Exponential/DiamagneticTrace.lean#L100):
  $\operatorname{Re}\operatorname{tr}(e^{-\beta H}) \le \operatorname{tr}(e^{-\beta H_0})$
  for all $\beta \ge 0$.

### 2.2 Quantum rotor networks

For a truncated quantum rotor network (`RotorNetwork`) on a finite directed
graph with couplings $E_e \ge 0$, link phases $\theta_e$, and charge cutoff $N$:

- [`RotorNetwork.re_trace_exp_le`](../../QICLean/ManyBody/Hamiltonian/RotorNetwork.lean#L172)
  and
  [`RotorNetwork.minEigenvalue_le`](../../QICLean/ManyBody/Hamiltonian/RotorNetwork.lean#L182):
  for all $\theta$ and $\beta \ge 0$, $\operatorname{Re} Z(\theta) \le Z(0)$
  (average sign $\le 1$) and $E_0(\theta) \ge E_0(0)$.
- [`RotorNetwork.minEigenvalue_eq_of_gradient`](../../QICLean/ManyBody/Hamiltonian/RotorNetwork.lean#L271):
  gradient phases ($\theta_e = \alpha_{\operatorname{tgt} e} - \alpha_{\operatorname{src} e} \pmod{2\pi}$)
  preserve $E_0$.
- [`RotorNetwork.exists_phase_of_minEigenvalue_eq`](../../QICLean/ManyBody/Hamiltonian/RotorNetwork.lean#L370)
  and
  [`RotorNetwork.exists_int_flux_eq_of_minEigenvalue_eq`](../../QICLean/ManyBody/Hamiltonian/RotorNetwork.lean#L408):
  on a simple graph with all $E_e > 0$ and a charge sector $Q$ connected by
  single-pair hopping moves, $E_0^{(Q)}(\theta) = E_0^{(Q)}(0)$ implies every
  loop traversable within the sector has flux in $2\pi\mathbb{Z}$.

**Scope and relation to earlier work.** Acharya
([arXiv:2609.18969](https://arxiv.org/abs/2609.18969)) proves sign-problem-free
gauge equivalence for zero loop flux and notes numerically that $Z(\theta)/Z(0) \le 1$
and $E_0(\theta) > E_0(0)$ away from zero flux. The theorems above prove both
bounds (the strict ground-energy inequality within any move-connected charge
sector of a simple graph with positive couplings). As remarked in
[`ch29_rotor_sign.tex`](../../blueprint/src/chapter/ch29_rotor_sign.tex) and
[`docs/conjectures/rotor_sign_rule.md`](../conjectures/rotor_sign_rule.md),
the source's claim that two-loop frustration maximizes at $(\pi, \pi)$ is not
universal numerically (not formalized).

---

## 3. Expectation bounds on vectors of bounded Schmidt rank

- **Supermultiplicativity for separable operators:**
  [`QuantumInfo.le_quadForm_tensor_of_isSeparable`](../../QICLean/Channel/Entanglement/SchmidtRankSupermultiplicative.lean#L128)
  and
  [`QuantumInfo.pow_le_quadForm_bipartiteCopies`](../../QICLean/Channel/Entanglement/SchmidtRankSupermultiplicative.lean#L248):
  if $\sigma$ is separable and $\operatorname{Re}\langle \varphi | \sigma | \varphi \rangle \ge a \|\varphi\|^2$
  for all $\varphi$ of Schmidt rank at most $r$ ($a \ge 0$), then
  $\operatorname{Re}\langle \psi | \sigma^{\otimes n} | \psi \rangle \ge a^n \|\psi\|^2$
  for all $\psi$ of Schmidt rank at most $r$ across the $n$-copy bipartition.
  In particular, since $1 - \Omega_d$ is separable,
  [`QuantumInfo.one_sub_div_pow_mul_le_quadForm_bipartiteCopies`](../../QICLean/Channel/Entanglement/SchmidtRankSupermultiplicative.lean#L399)
  gives $\langle \psi | (1 - \Omega_d)^{\otimes n} | \psi \rangle \ge (1 - r/d)^n \|\psi\|^2$.
- **Sharp Schmidt-rank-two minimum:**
  using three $2 \times 2$ Gram-block inequalities
  ([`Matrix.two_mul_sqrt_det_mul_det_le_trace_mul`](../../QICLean/Analysis/Order/GramBlockTwo.lean#L96),
  [`Matrix.detPolar_gram_add_nonneg`](../../QICLean/Analysis/Order/GramBlockTwo.lean#L149),
  [`Matrix.re_trace_mul_conjTranspose_add_le`](../../QICLean/Analysis/Order/GramBlockTwo.lean#L171)),
  [`QuantumInfo.margin_mul_le_quadForm_bipartiteCopies`](../../QICLean/Channel/Entanglement/SchmidtRankTwoMargin.lean#L507)
  and
  [`QuantumInfo.isLeast_quadForm_bipartiteCopies`](../../QICLean/Channel/Entanglement/SchmidtRankTwoMargin.lean#L537)
  prove that for $d \ge 2$ and $n \ge 1$, the exact minimum of
  $\langle \psi | (1 - \Omega_d)^{\otimes n} | \psi \rangle$ over unit vectors
  of Schmidt rank at most $2$ is
  $$m_n(d) = \left(1 - \frac{2}{d}\right)\left(1 - \frac{1}{d}\right)^{n-1}.$$

**Relation to earlier work.** For $d \ge 3$, the exact Schmidt-rank-two value
$m_n(d)$ was conjectured by Das, Bäuml, and Horodecki
([arXiv:2612.02372](https://arxiv.org/abs/2612.02372)).

---

## 4. Stabilizer entropy gap of gauge-invariant subspaces

Let $G$ be a finite group and $\Gamma$ a finite connected directed graph.

- **Fourth-moment and odd-dimension purity ceiling:**
  [`StabilizerEntropy.integral_norm_quadForm_pow_four`](../../QICLean/Representation/StabilizerEntropy/FourthMoment.lean#L420),
  [`StabilizerEntropy.fourthMomentTrace_compression_le`](../../QICLean/Representation/StabilizerEntropy/CompressionBound.lean#L66),
  [`StabilizerEntropy.meanStabilizerPurity_le`](../../QICLean/Representation/StabilizerEntropy/WeylAverage.lean#L264),
  and
  [`StabilizerEntropy.norm_trace_eq_zero_or_of_meanStabilizerPurity_eq`](../../QICLean/Representation/StabilizerEntropy/WeylAverage.lean#L279):
  for odd ambient dimension $d = |X|$, any rank-$D$ projection satisfies
  $\mu(\Pi) \le 3/(D+2)$, with equality only for stabilizer codes.
- **Characterization of gauge-invariant stabilizer codes (arbitrary finite $G$):**
  [`StabilizerEntropy.GaugeGraph.exists_isStabilizerCode_iff`](../../QICLean/Representation/StabilizerEntropy/GaugeInvariant.lean#L564):
  the gauge-invariant subspace of $\mathbb{C}^{G^E}$ is a stabilizer code under
  some abelian labelling of $G^E$ if and only if $G$ is abelian or $\Gamma$ is
  a tree.
- **Odd-order gauge groups:**
  [`StabilizerEntropy.GaugeGraph.stabilizerEntropyGap_nonneg`](../../QICLean/Representation/StabilizerEntropy/GaugeInvariant.lean#L463),
  [`StabilizerEntropy.GaugeGraph.stabilizerEntropyGap_pos`](../../QICLean/Representation/StabilizerEntropy/GaugeInvariant.lean#L490),
  and
  [`StabilizerEntropy.GaugeGraph.exists_stabilizerEntropyGap_eq_zero_iff`](../../QICLean/Representation/StabilizerEntropy/GaugeInvariant.lean#L599):
  for odd $|G|$, the stabilizer entropy gap is always nonnegative, and can be
  zero if and only if $G$ is abelian or $\Gamma$ is a tree.
- **Even-order nonabelian counterexamples with negative gap:**
  for the extraspecial $2$-group $G_n$ of order $2^{2n+1}$ on a single loop
  ($M = 4^n$, $D = M + 1$),
  [`StabilizerEntropy.meanStabilizerPurity_centralPair`](../../QICLean/Representation/StabilizerEntropy/CentralPair.lean#L511),
  [`StabilizerEntropy.stabilizerEntropyGap_loop_eq`](../../QICLean/Representation/StabilizerEntropy/ExtraspecialGap.lean#L242),
  and
  [`StabilizerEntropy.stabilizerEntropyGap_loop_neg`](../../QICLean/Representation/StabilizerEntropy/ExtraspecialGap.lean#L273)
  compute the gap explicitly as
  $-\frac{M(M-2)(M-7)}{(M+1)(M+2)(M+3)(M+4)}$, which is strictly negative for
  every $n \ge 2$ (smallest group order $32$).

**Relation to earlier work.** Esposito, Cepollaro, Cappiello, and Hamma
([arXiv:2601.15842](https://arxiv.org/abs/2601.15842)) prove zero gap for
discrete abelian gauge groups and expect nonabelianity to raise non-stabilizer
resource. The theorems above prove that expectation for odd-order groups (and
characterize stabilizer-code structure for all finite groups), while showing
that for even-order groups the stabilizer entropy gap can become strictly
negative due to the mismatch between qubit-space ($4/(D+3)$) and odd-dimension
($3/(D+2)$) reference purities.

---

## 5. Quantized mutual information in the doubled Fibonacci model

On the 4-dimensional torus ground space of the doubled Fibonacci string-net
model with modular matrices $S, T$, a unit vector $\psi \in \mathbb{C}^4$ has
quantized mutual information (`StringNet.HasQuantizedMutualInformation`) if
$H(|M\psi|^2) \in \mathbb{Z}$ (in bits) for every word $M$ in $S$ and $T$.

- **Complete classification up to modular action:**
  [`StringNet.HasQuantizedMutualInformation.classification`](../../QICLean/Entropy/StringNet/NoOrthogonalPair.lean#L194)
  and
  [`StringNet.HasQuantizedMutualInformation.norm_outer_sum`](../../QICLean/Entropy/StringNet/NoOrthogonalPair.lean#L216):
  either $\psi$ is proportional to $(1, 0, 0, 1)$ ($|\psi_0 + \psi_3|^2 = 2$),
  or some word $M$ sends $\psi$ to $(x, 0, 0, y)$ with $|x|^2 = |y|^2 = 1/2$
  and $|x + y|^2 = 3/4$.
- **No orthogonal pair and no orthonormal basis:**
  [`StringNet.not_orthogonal`](../../QICLean/Entropy/StringNet/NoOrthogonalPair.lean#L230)
  and
  [`StringNet.not_exists_orthonormalBasis`](../../QICLean/Entropy/StringNet/NoOrthogonalPair.lean#L281):
  no two orthogonal unit vectors both have quantized mutual information; hence
  no orthonormal basis of such states exists.

**Relation to earlier work.** Resolves (and strengthens from orthonormal bases
to pairs of orthogonal states) the conjecture of Korbany, Ellison, Stephen, and
Piroli ([arXiv:2605.22424](https://arxiv.org/abs/2605.22424)).

---

## 6. Exact Wigner distance and stabilizer robustness of GHZ phase states

For $n \ge 2$ qubits and $\Phi_\phi = (|0\cdots 0\rangle + e^{i\phi}|1\cdots 1\rangle)/\sqrt{2}$:

- [`StabilizerPolytope.isLeast_wignerDistances_ghzPhaseState`](../../QICLean/Representation/StabilizerPolytope/GHZWignerDistance.lean#L143)
  and
  [`StabilizerPolytope.wignerDistance_ghzPhaseState`](../../QICLean/Representation/StabilizerPolytope/GHZWignerDistance.lean#L211):
  $C(\Phi_\phi) = 2^{\lfloor n/2 \rfloor - 1}(|\sin\phi| + |\cos\phi| - 1)$.
- [`StabilizerPolytope.isLeast_stabilizerWeights_ghzPhaseState`](../../QICLean/Representation/StabilizerPolytope/GHZWignerDistance.lean#L221)
  and
  [`StabilizerPolytope.tightnessRatio_ghzPhaseState`](../../QICLean/Representation/StabilizerPolytope/GHZWignerDistance.lean#L274):
  $\Gamma(\Phi_\phi) = |\sin\phi| + |\cos\phi|$ and, when $\Phi_\phi$ is not a
  stabilizer state, $(\Gamma(\Phi_\phi) - 1)/C(\Phi_\phi) = 2^{1 - \lfloor n/2 \rfloor}$.

**Relation to earlier work.** Proves Conjecture `conj:ghz_parity` of Dutta and
Tushar ([arXiv:2603.20792](https://arxiv.org/abs/2603.20792)) for all $n \ge 2$.

---

## 7. Nullspaces without area-law zero modes (area-weighted Motzkin models)

Using the area-weighted 2-colour Motzkin chain
([`Motzkin.wordHamiltonian_mulVec_eq_zero_iff`](../../QICLean/ManyBody/Hamiltonian/Motzkin/Chain.lean#L292),
[`Motzkin.two_pow_mul_blockMass_le`](../../QICLean/ManyBody/Hamiltonian/Motzkin/Words.lean#L547))
and a general block-diagonal cut-entropy lower bound
([`ManyBody.neg_log_le_regionEntropy_of_label`](../../QICLean/ManyBody/Sites/BlockedCutEntropy.lean#L91),
[`ManyBody.neg_log_le_regionEntropy_of_pieces`](../../QICLean/ManyBody/Sites/BlockedCutEntropy.lean#L153)),
four progressively stronger forms of the area-law zero-mode conjecture of
Karle, Serbyn, and Michailidis
([arXiv:2102.13633](https://arxiv.org/abs/2102.13633)) are refuted:

1. **Open nearest-neighbour chain with uniformly bounded terms** (local
   dimension $10$, $\dim\ker H_N \ge 2^N$, every unit zero mode at $N = 2n$ has
   half-chain entropy $\ge n\log 2$):
   [`Motzkin.exists_extensive_zeroModes`](../../QICLean/ManyBody/Hamiltonian/Motzkin/ZeroModes.lean#L150),
   [`ManyBody.not_areaLawZeroModeConjecture`](../../QICLean/ManyBody/Hamiltonian/Motzkin/ZeroModes.lean#L173).
2. **Inversion-symmetric and chirally antisymmetric open chain** (local
   dimension $40$, $\dim\ker H_{2n} \ge 2^{2n}$, every unit zero mode has
   half-chain entropy $\ge n\log 2$):
   [`Motzkin.exists_symmetricChain`](../../QICLean/ManyBody/Hamiltonian/Motzkin/ChiralZeroModes.lean#L263),
   [`ManyBody.not_symmetricAreaLawZeroModeConjecture`](../../QICLean/ManyBody/Hamiltonian/Motzkin/ChiralZeroModes.lean#L303).
3. **Translation-invariant odd-length ring** ($N = 6p + 1$, uniform chiral
   operator $\pi^{\otimes N}$ and inversion symmetry, $\dim\ker H \ge 2^N$,
   every unit zero mode has entropy $\ge (k - 8)\log 2$ on the first $3p$ sites
   for $2k + 1 \le p$):
   [`Motzkin.exists_ringChain`](../../QICLean/ManyBody/Hamiltonian/Motzkin/RingCounterexample.lean#L403),
   [`ManyBody.not_ringAreaLawZeroModeConjecture`](../../QICLean/ManyBody/Hamiltonian/Motzkin/RingCounterexample.lean#L431).
4. **Generic coupling parameter in a continuous symmetric ring family** (holds
   for all but countably many $t \in [0, 1]$, and in an open neighbourhood of
   each such Hamiltonian by continuity of regional entropy):
   [`Motzkin.exists_countable_ringChain`](../../QICLean/ManyBody/Hamiltonian/Motzkin/RingGeneric.lean#L92),
   [`ManyBody.not_genericCouplingAreaLawZeroModeConjecture`](../../QICLean/ManyBody/Hamiltonian/Motzkin/RingGeneric.lean#L130),
   [`ManyBody.eventually_forall_zeroMode_lt_regionEntropy`](../../QICLean/ManyBody/Hamiltonian/ZeroModeStability.lean#L62).

**Scope.** These counterexamples refute the conjecture for all local
Hamiltonians, for symmetric open chains and odd-length translation-invariant
rings, and for generic parameter values in a 1-parameter symmetric family. As
noted in [`ch24_entangled_nullspaces.tex`](../../blueprint/src/chapter/ch24_entangled_nullspaces.tex),
the conjecture for almost all Hamiltonians of a given interaction range in a
symmetry class whose symmetries force the exponential nullspace (such as even
rings with $\pi^{\otimes L}$) remains open.
