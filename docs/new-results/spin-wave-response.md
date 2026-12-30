# Spectrum and bond response at the spin-wave threshold

Take a finite-dimensional complex Hilbert space and positive contractions $h_i$,
$i\in\mathbb Z/N$, commuting at cyclic distance at least two. Let
$H=\sum_i h_i$, $A_{s,k}=\sum_{i=0}^{k-1}h_{s+i}$ and
$g=1-\cos(\pi/(k+1))$. A gap $\gamma$ above zero means $A^2\ge\gamma A$.
For a nontrivial kernel this bounds the excitation energy above the ground space.

The [sharp interval criterion](sharp-interval-gap.md) already gives
$H^2\ge(\gamma-g)H/2$ among other bounds, for $1\le k<N$ when every
$A_{s,k}$ has gap $\gamma$. At $\gamma=g$ the lower bound vanishes.
The question here is what a low positive energy then forces at **other**
energies. The hypotheses below allow inhomogeneous bonds. They require
neither a tensor product nor a common zero.

## Finite-volume statements

Assume $2\le k$, $2k\le N$ and that

$$
0<\mu\le\eta\le g/8,\qquad
\mu\in\operatorname{spec}H,\qquad
A_{s,k}^2\ge(g-\eta)A_{s,k}\quad\text{for every }s.
$$

Set $r=\eta/g$, $\varepsilon=256\sqrt r$, $q_j=2\pi j/N$ and
$\nu_j=1-\cos q_j$. Then

$$
\operatorname{dist}(\nu_j,\operatorname{spec}H)<6400\sqrt r,\qquad
\sup_{u\in[0,2]}\operatorname{dist}(u,\operatorname{spec}H)
<6400\sqrt r+\pi/N .
$$

The second estimate follows by rounding the angle in the first. The packaged
continuum theorem takes the readily testable hypothesis that $H^2\ge\eta H$
fails, which gives a positive eigenvalue strictly below $\eta$.
The accuracy is uniform in $k$, so the band fills as $N\to\infty$ and
$r\to0$ even for growing windows. The inclusion is one-sided. It assigns
no crystal momentum, multiplicities or density of states.

For **any** eigenvector $H\psi=\mu\psi$ normalized by
$\langle H\psi,\psi\rangle=1$ and orthonormal eigenbasis
$He_\alpha=\lambda_\alpha e_\alpha$, put $E_\alpha=\lambda_\alpha-\mu$.
The response describes the energy transfer after applying a bond.
For $a_{ji}=\cos(q_j i)+\sin(q_j i)$ define

$$
S_{j\alpha}=\frac1N\sum_s\left|\left\langle e_\alpha,
\sum_i a_{ji}h_{s+i}\psi\right\rangle\right|^2,\qquad
W_\alpha=\sum_i|\langle e_\alpha,h_i\psi\rangle|^2
=\frac1N\sum_j S_{j\alpha}.
$$

Averaging the origin makes these real modes applicable without translation
symmetry. The following two bounds control the total intensity and its spread
at every frequency.

$$
\left|\sum_\alpha S_{j\alpha}-\nu_j\right|\le5\varepsilon^2,\qquad
\sum_\alpha(E_\alpha-\nu_j)^2S_{j\alpha}\le520\varepsilon^2\nu_j .
$$

For a globally $L$-Lipschitz $f:\mathbb R\to\mathbb C$ with $|f|\le B$
on $[0,2]$,

$$
\left|\sum_\alpha W_\alpha f(E_\alpha)
-\frac1N\sum_j\nu_j f(\nu_j)\right|
\le23\varepsilon L+5\varepsilon^2B .
$$

For the bond autocorrelation $f(u)=e^{itu}$ the error is at most
$23\varepsilon |t|+5\varepsilon^2$. This is a sum over all bonds in
the specified state. The corresponding continuum prediction for a fixed
probe has density $\pi^{-1}\sqrt{u/(2-u)}$ on $(0,2)$ by a change of
variables in the limiting Riemann integral. The formal results are the
finite estimates.

## Why the dispersion is forced

Take a direct sum over origins. Subtract the projections onto the excited
spaces of successive centered windows, growing by two bonds at a time.
The increments are orthogonal. Retaining a positive error term in the
sine-weighted trial-vector estimate forces two successive increments to be
close to rescaled local excitations. Testing at an endpoint gives
$h_i h_{i\pm1}\psi\approx-h_i\psi/2$ in the sum over origins.

Consequently $[H,h_i]\psi$ acts like the normalized cycle Laplacian on
the bond vectors. The errors enter a mode through differences of neighboring
coefficients. This supplies the factor $\nu_j$ in the spread estimate and
avoids a loss growing with the volume. The [proof note](spin-wave-response.tex)
gives the inequalities, constants, examples and references.

## Sharpness and scope

The constants are conservative. The **orders** for spectral inclusion are
necessary in the stated operator class.

* For each odd $k\ge3$ and $0<r\le1/8$, alternating rank-one projectors on
  arbitrarily long rings with $4\mid N$ give local gaps at least $(1-r)g$,
  arbitrarily small positive global energy and a hole of radius $\sqrt{r/2}$
  at $1$. Adding private orthogonal components gives a second family with
  local gaps at least $g$, global positive gap $rg/2$ and hole at least
  $\sqrt r/4$. Both families have a common zero on one-particle spaces.
* On a magnetic cycle of length $N=2L\ge2k$ with $L$ odd, the gap of every
  window is at least $g$ and a positive energy can tend to zero at fixed $N$
  while every eigenvalue stays at least $1/N$ away from $1$. This example
  does not require a common zero.

## Reproduction

Run `lake build` at the repository root. In a separate Lean file use
`import QICLean` and `open ProjectionGeometry.SpinWave`. The declarations
below can be checked with `#check` or `#print axioms` and `lake env lean file.lean`.

| Statement | Public declaration |
| --- | --- |
| Strict remainder | `CenteredEstimate.trial_remainder` |
| Endpoint and propagation | `Moments.endpoint`, `ApproximateMode.current_bound`, `ApproximateMode.wave_residual` |
| Band | `Chain.cycle_spectrum`, `Chain.spectral_band`, `spectral_band_of_critical_windows` |
| Response | `Chain.structure_factor`, `Chain.bond_response`, `Chain.bond_autocorrelation` |
| Obstructions | `AlternatingCycle.relative_obstruction`, `LiftedCycle.critical_obstruction`, `MagneticCycle.rate_obstruction` |

To render the proof note run `latexmk -pdf spin-wave-response.tex` in
`docs/new-results` with the LaTeX packages used by the paper notes.
