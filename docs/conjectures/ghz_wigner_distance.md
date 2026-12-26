# The Wigner distance of GHZ phase states

**Status.** The conjecture is proved in Lean, without `sorry`, for every number `n ≥ 2` of qubits.

## The source

arXiv:2603.20792 (S. Dutta, Tushar), version 5. For a state `ρ` of `n` qubits, `C(ρ)` is the least `ℓ¹`
distance of its Wigner function to the Wigner functions of mixtures of stabilizer states, `Γ(ρ)` is the
robustness, and `κ = (Γ - 1)/C`. For `Φ_φ = (|0…0⟩ + e^{iφ}|1…1⟩)/√2` the source proves
`Γ = |sin φ| + |cos φ|` and

    C(Φ_φ) ≥ 2^{⌊n/2⌋-1} (|sin φ| + |cos φ| - 1),

with equality for `n = 2`, and by linear programming at sampled angles for `n = 3, 4`. Then
(`conj:ghz_parity`):

> Equality holds in (…) for every `n ≥ 2`, i.e. `C(Φ_φ^{(n)}) = 2^{⌊n/2⌋-1}(|sin φ| + |cos φ| - 1)` and
> `κ(Φ_φ^{(n)}) = 2^{1-⌊n/2⌋}`.

The list of open problems repeats it: "exhibit for every `n` a free state" that attains the bound.

## The result

In `QICLean/Representation/StabilizerPolytope/`, namespace `StabilizerPolytope`.

| Statement | Declaration |
|---|---|
| The formula for `C`, `n ≥ 2` | `wignerDistance_ghzPhaseState` |
| The minimum is attained; the same formula for every `n ≥ 1`, with the factor `2^{⌊n/2⌋}/2` | `isLeast_wignerDistances_ghzPhaseState` |
| `Γ = \|sin φ\| + \|cos φ\|` | `isLeast_stabilizerWeights_ghzPhaseState` |
| `κ = 2^{1-⌊n/2⌋}` if `Φ_φ` is not a stabilizer state | `tightnessRatio_ghzPhaseState` |

The Wigner function has the sign convention of the source. A pure stabilizer state is defined as a unit
vector that is an eigenvector of `2^n` Pauli strings. The lower bounds are proved as well; nothing is
taken from the source without proof. When `Φ_φ` is a stabilizer state, `κ` is `0/0`, and the source
excludes this case.

## The proof

Put `δ = |sin φ| + |cos φ| - 1`. The free state is the mixture of the two GHZ states with relative
phases `sign(cos φ)` and `i sign(sin φ)` and with weights `(1 + |cos φ| - |sin φ|)/2` and
`(1 + |sin φ| - |cos φ|)/2`. It differs from `Φ_φ` only in the entry at `(1…1, 0…0)`, where both
coordinates change by `δ/4`, and in the conjugate entry. The Wigner function of the difference is
proportional to the source's own witness, so the distance is an explicit sum over phase space. For even
`n` all points contribute the same modulus; for odd `n` half of the points contribute.

Before the proof the mixture was checked numerically for `n ≤ 7` and three angles.
