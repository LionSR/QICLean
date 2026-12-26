# Loop fluxes and the ground energy of rotor networks

Source: S. Acharya, *A Gauge Sign Rule for Quantum Rotor Networks*, arXiv:2609.18969.

The model (eq. `eq:rotor`, lines 72--75) is
`H = Σ_v 4E_C(n_v − n_{g,v})² − Σ_{ij} E_ij cos(φ_i − φ_j − θ_ij)`,
written in the basis of charges with each charge truncated to `|n_v| ≤ 2` (lines 172--173).
The source proves the sign rule, lines 105--153: the charge basis can be made free of signs by a
phase rotation exactly when every loop flux vanishes modulo `2π`. Its further statements on the
average sign and the frustration rate come from exact diagonalization and DMRG.

| Claim | Source | Status |
|---|---|---|
| `⟨s⟩ = Z(W)/Z(0)` "never exceeds" one | line 177, numerics | **Proved** for every finite graph, truncation, gate charge and `β ≥ 0`, with `E_e ≥ 0`: `RotorNetwork.re_trace_exp_le`, from `Matrix.re_trace_exp_neg_smul_le` |
| `Δ₀(W) = E₀(W) − E₀(0) ≥ 0` | lines 177, 195--197 | **Proved**: `RotorNetwork.minEigenvalue_le`, from `Matrix.minEigenvalue_le_minEigenvalue_of_norm_le` |
| `Δ₀` vanishes when the fluxes vanish | lines 145--151, 195 | **Proved** with the fluxes given as a gradient modulo `2π`: `RotorNetwork.minEigenvalue_eq_of_gradient` |
| `Δ₀` "vanishes only on the trivial locus" | lines 195--197, 243, numerics | **Proved within a charge sector**: for a simple network with `E_e > 0` and a sector whose configurations are connected by single-pair moves, `Δ₀ = 0` gives phases solving `eq:cocycle`, and every loop that a pair (or a hole) can circulate inside the sector carries flux in `2πℤ`: `RotorNetwork.exists_phase_of_minEigenvalue_eq`, `RotorNetwork.exists_int_flux_eq_of_minEigenvalue_eq`. The connectivity of the sector and the circulating walk are hypotheses. |
| On a two-loop lattice `Δ₀(W₁, W₂)` "rises monotonically to its maximum at `(π, π)`" | lines 194--197, numerics | **Not a property of the model** (numerics only, see below) |

## Hypotheses that matter

* In the truncated model, a sector in which no pair can move (for instance all `n_v = N`) has an
  energy independent of the link phases. If such a sector holds the ground state, which happens
  for gate charges outside the window, `Δ₀ = 0` at nonzero flux. With `n_g = 0` the sector `Q = 0`
  has lower charging energy than every saturated sector, so this does not occur there.
* The step from vanishing loop fluxes to a gradient is the discrete Poincaré lemma (line 147 of the
  source); it is not formalized, so the converse direction takes the link phases in gradient form.

## The maximum at `(π, π)`

Two triangles sharing an edge (sites 0--3, edges 01, 12, 20, 13, 30, fluxes `W₁` on 12 and `W₂` on
13), `E_e = 1`, `n_g = 0`, exact diagonalization:

| truncation | `E_C` | `Δ₀(3π/4, 5π/4)` | `Δ₀(π, π)` |
|---|---|---|---|
| `|n| ≤ 2` | 0.1 | 1.39757 | 1.27822 |
| `|n| ≤ 3` | 0.1 | 1.42819 | 1.30793 |
| `|n| ≤ 4` | 0.1 | 1.42912 | 1.30886 |

At the smaller truncation `|n| ≤ 1` (81 configurations), same lattice and couplings,
`E₀(3π/4, 5π/4) − E₀(π, π)` (the `E₀(0)` cancels) on a `16 × 16` flux grid:

| `E_C` | `E₀(3π/4,5π/4) − E₀(π,π)` | maximum of `Δ₀` at |
|---|---|---|
| 0.01 | +0.17096 | `(3π/4, 11π/8)` |
| 0.03 | +0.17058 | `(3π/4, 11π/8)` |
| 0.05 | +0.15653 | `(3π/4, 5π/4)` |
| 0.1 | +0.09403 | `(3π/4, 5π/4)` |
| 0.2 | +0.00885 | `(7π/8, 9π/8)` |

An exact certificate of the counterexample is not attempted: at `|n| ≤ 1` it would concern another
truncation than the source's `|n| ≤ 2`.

The square ladder with two plaquettes (the `L = 2` end of a ladder the source uses) at `|n| ≤ 2`:
the maximum lies at `(5π/4, 3π/4)` for `E_C = 0.03` (1.35373 against 1.32382 at `(π, π)`) and
`E_C = 0.1` (1.12473 against 1.12212), and at `(π, π)` for `E_C = 0.3` and `1.0`. The source does
not name its two-loop lattices or `E_C`, so this shows only that the stated feature is not a
property of the model.

*Remark (classical limit).* As `E_C → 0` the frustration energy of the two triangles,
`min_φ −Σ cos(φ_i − φ_j − θ_ij) + 5`, is `2` at `(π, π)`, where the outer loop carries flux
`2π ≡ 0`, and `3 − 1/√2 ≈ 2.2929` at `(3π/4, 5π/4)` (numerical minimization), the largest value
on the line `W₁ + W₂ = 2π`; this explains the displacement of the maximum at small `E_C`.

Scripts: `rotor.py`, `scan2.py`, `scan3.py`, `ladder.py`, `small.py` (session scratch, not in the
repository).
