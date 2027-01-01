# Sharp thresholds in quantum channels and spin systems

The links below lead to Lean statements. Each sharpness claim has a converse
or a family of examples. Throughout, trace distance is the **full** trace
norm of the difference, logarithms are natural, and all systems are finite.

## How many channel uses suffice?

**Word length.** For a normal family of complex $3\times 3$ matrices, words
of exactly $n$ letters always span the matrix algebra iff $n\ge 7$.
[The qutrit proof](../../QICLean/Kraus/Wielandt/Inequality/Qutrit.lean)
allows arbitrary index types. The [general singular and rank-one bounds](exact-word-length.md)
leave a two-dimensional span containing a unit and no rank-one matrix.
In this case any two nonzero elements have nonzero product. This forces
[four independent quadratic products](../../QICLean/Kraus/Wielandt/Inequality/BinaryGrowth.lean).
Starting at length two with dimension four leaves at most five steps.

In dimension $D\ge 2$ a [two-amplitude reset](../../QICLean/Kraus/Wielandt/Inequality/ShiftReset.lean)
attains $D^2-D+1$ for both indices whenever both amplitudes are nonzero
and their squared moduli sum to one. `Kraus.ShiftReset.finrank_wordSpan`
counts the independent products at each length $n\ge D$. [TNLean's general upper bound](../audits/2027-01-01_normal_mps_injectivity.md)
shows that this injectivity length is maximal in every dimension. The sharp
primitivity index in all dimensions is proved in
[StrictPositivity](../../QICLean/Kraus/Wielandt/ExactLength/StrictPositivity.lean).

**Entanglement breaking with resets.** Fix a reset state $\rho$ on $d\ge2$
levels. At use $j$, transmit through an arbitrary channel with probability
$p_j$ and otherwise replace the input by $\rho$. Put $P=\prod_j p_j$ and
let $u$ be the geometric mean of the two smallest eigenvalues of $\rho$,
with multiplicities. [Every such sequence breaks entanglement](../../QICLean/Channel/Entanglement/SharpNoiseThreshold.lean)
iff $P\le(1-P)u$. Identity transmissions attain the threshold. This also
explains why a singular reset cannot give a finite uniform time when all
$p_j>0$. The [unique maximizer of $u$](../../QICLean/Channel/Entanglement/UniformReset.lean)
is the maximally mixed state, for which $u=1/d$. At fixed $0<p<1$ the
[best uniform number of uses](../../QICLean/Channel/Entanglement/NoiseLifetime.lean)
is $\lceil\log(d+1)/(-\log p)\rceil$.

**PPT squared.** The [formal refutation](../../QICLean/Channel/Entanglement/PPTSquaredRefutation.lean)
uses the integer data of [OpenAI's construction](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a).
Two finite-field certificates and a determinant identity suffice for
nineteen product probes. The [kernel criterion](../../QICLean/Channel/Entanglement/ProductKernel.lean)
rules out a nonzero separable Choi matrix. The proof yields two PPT
channels of sizes $10\to6\to10$ whose composition preserves entanglement
on some input. It also refutes the single-map conjecture. A separate
[certificate](../../QICLean/Channel/Entanglement/LineIntersection.lean)
uses sixteen conjugate and three rational directions from
[Correia's construction](https://doi.org/10.5281/zenodo.25091375).

**One channel on ten levels.** [Correia's dimension-ten construction](https://doi.org/10.5281/zenodo.25113569)
uses the same six intermediate coordinates twice. The [three-block proof](../../QICLean/Channel/Entanglement/BlockWeights.lean)
checks 81 choices of block labels for arbitrary block sizes admitting
the reflection. It reduces the remaining arithmetic to two symmetric
blocks and a zero block of size three. In every dimension $d\ge10$,
[`QuantumInfo.exists_iptChannel_index_three`](../../QICLean/Channel/Entanglement/TenDimensional.lean)
gives a trace-preserving channel whose Choi matrix is positive definite
and fixed by both partial transposes. After two uses, some input
remains entangled with a reference system. After three uses the output
is separable from the reference for every input. The proof uses
continuity over complex matrices and makes no claim of rational entries.
The [smallest possible dimension](../open_problems.md) remains open.

**Selecting the breaking time.** If a PPT map preserves entanglement
through use $k$, a [channel of exact index $k+1$](../../QICLean/Channel/Entanglement/IPTChannel.lean)
exists in the same dimension and every larger one. The same holds under
both partial-transpose symmetries. After normalization, let $\rho$ be a
faithful stationary state and $u$ the [greatest transmission probability](../../QICLean/Channel/Entanglement/TimeSelection.lean)
that makes the $k$th power entanglement breaking when mixed with a reset to
$\rho$. [Reset independently at each use](../../QICLean/Channel/Entanglement/ExactPower.lean)
with probability $1-p$ for any $p$ satisfying $p^{k+1}\le u<p^k$.
The choice $p=u^{1/(k+1)}$ always works.

## How much information can a perturbation create?

- [Optimal Pinsker curve](../../QICLean/Entropy/Relative/OptimalPinsker.lean).
  At distance $0\le d<2$, the optimal universal lower bound on relative
  entropy is `Real.vajda d`. The same infimum holds for [mutual information](../../QICLean/ManyBody/Thermal/SharpMarginalInformation.lean)
  when the reference is constrained to be the product of the state's own
  marginals. The sharpness construction approximates the infimum with
  diagonal states while keeping the prescribed distance exact.
- [Gibbs perturbations](../../QICLean/ManyBody/Thermal/OptimalStability.lean).
  If $\|\gamma K-\beta H\|\le R$, the smallest uniform upper bounds on
  trace distance and relative entropy are $2\tanh(R/2)$ and
  $L(2R)$ respectively. Here $L(w)=\log s+1/s-1$ with
  $s=(e^w-1)/w$ and $s(0)=1$.
- [Golden–Thompson gap](../../QICLean/Entropy/Relative/GoldenThompsonGap.lean).
  For Hermitian $A,B$ of size $d$, put
  $G(A,B)=\log\operatorname{tr}(e^A e^B)-\log\operatorname{tr}e^{A+B}$.
  If the spectrum of $A$ fits in an interval of width $w$, then
  $G(A,B)\le\log(1+(2+3e^w)\|[A,B]\|^2/120)$.
  Moreover $G(tA,tB)/t^4\to\|[A,B]\|_{\mathrm{HS}}^2/(24d)$ as $t\to0$.
- [Thermal area law](../../QICLean/ManyBody/Thermal/OptimalAreaLaw.lean).
  On integer boxes with interaction diameter at most $r\ge1$ and incident
  bond strength at most one, the optimal uniform coefficient of
  $\beta^2|\partial A|$ is $r/2$ for commuting terms. It is also optimal
  for the leading quadratic term without commutativity. At fixed $\beta$
  the [exact commuting bound](../../QICLean/ManyBody/Thermal/SharpSpectralAreaLaw.lean)
  is $rL(2|\beta|)|\partial A|$. The boundary counts lattice edges.
  On-site fields are excluded from the bond budget. The [conditional
  information estimates](../../QICLean/ManyBody/Entropy/GibbsMarkov/FieldDecay.lean)
  also separate those fields from the interaction strength.

## How fast can a signal or charge move?

**Local simulation.** [Factorial propagation](../../QICLean/ManyBody/Dynamics/FactorialPropagation.lean)
stops the commutator expansion at the first possible contact. The time
simplex supplies $1/m!$ at separation $m$ in interaction steps. Combine
this with the [Strang bound](../../QICLean/Analysis/Exponential/ProductFormula.lean)
and [observable estimates](../../QICLean/ManyBody/Dynamics/ObservableError/UniformSweep.lean)
to control local errors independently of the ambient number of sites.
[Regional simulation](../../QICLean/Circuit/Simulation/RegionalProductFormula.lean)
charges the size of the simulated region.

**Rotation chains.** Uniformity here means all lengths and all static
couplings satisfying `HasBudget w 1` in the spin rotation model. At decay
rate $a>0$ the [exponential velocities](../../QICLean/ManyBody/Dynamics/SpinTransfer/SharpCone.lean)
are exactly $v\ge2\sinh(a)/a$. For stretched exponent $0<\alpha<1$,
[the admissible velocities](../../QICLean/ManyBody/Dynamics/SpinTransfer/SharpFront.lean)
are exactly $v>2$. At speed two the front has a correction of order
$t^{1/(3-2\alpha)}$ with a proved infimum for its coefficient. For
$\alpha>2/3$ a [second correction](../../QICLean/ManyBody/Dynamics/SpinTransfer/QuinticWidth.lean)
is necessary. The [edge observable](../../QICLean/ManyBody/Dynamics/SpinTransfer/EdgeWidth.lean)
admits the leading critical coefficient precisely when $\alpha\le2/3$.

**Response on pair graphs.** For qubits with conserved occupation and a
common site budget $B$, the [largest norm of the order-$k$ response](../../QICLean/ManyBody/ChargeTransport/PairResponse.lean)
for Hermitian interactions is $B$ times a maximum matching with edge
weights $|f_x-f_y|^k$, for every $k\ge1$. Positive semidefinite terms give
half that value. Summing local response norms before optimizing instead
gives the fractional matching problem. The possible relative excesses
fill [a closed interval](../../QICLean/ManyBody/ChargeTransport/ResponseSpectrum.lean).
Writing $G_k$ for its upper endpoint over all finite graphs, and $c>0$
for the solution of $c e^{1+c}=1$, Lean proves the [uniform error bound](../../QICLean/ManyBody/ChargeTransport/ResponseExpansion.lean)

$$
\left|G_k-\frac{c}{k}-\frac{(1+c)c}{2k^2}\right|\le\frac{3c}{k^3}
\qquad(k\ge16).
$$

**Gapped systems.** [Exponential charge corrections](../../QICLean/ManyBody/ChargeTransport/UniformCollar.lean)
need only global conservation, the locality bounds, a gap and the stated
boundary cover. Their error is proportional to cut capacity and decays
exponentially with collar width. The estimate controls the whole ground
space without a factor for its dimension. [Box and periodic estimates](../../QICLean/ManyBody/ChargeTransport/LatticeCollar.lean)
give geometric versions. For averaged tails, see the [counterexample
and the missing uniformity assumption](../paper-gaps/bbdf_averaged_tail.tex).

## Checking the statements

Run `lake build` at the repository root. For a smaller check, any linked
Lean file can be built using its dotted module name, for example

```sh
lake build QICLean.Kraus.Wielandt.Inequality.Qutrit \
  QICLean.Channel.Entanglement.PPTSquaredRefutation \
  QICLean.Channel.Entanglement.TenDimensional \
  QICLean.ManyBody.Thermal.SharpSpectralAreaLaw \
  QICLean.ManyBody.Dynamics.SpinTransfer.SharpFront \
  QICLean.ManyBody.ChargeTransport.ResponseExpansion
```

The blueprint contains the proofs and `\lean` links. The
[declaration checker](../../scripts/blueprint_decls.py) compares those
links to the Lean sources.
