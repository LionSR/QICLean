# Candidate claims on constrained and fragmented models

A search on 2026-12-25 of about twenty papers on Hilbert-space fragmentation, scars, zero modes and
symmetry-resolved entanglement. The TeX sources were read where a quotation is given. The list is not
complete. Claims held by other sessions are left out.

## Chosen

| Claim | Source | Reason |
|---|---|---|
| The Fibonacci lower bounds on the number of zero modes of the PXP chain are attained for every length: "These bounds are found to be tight up to system sizes accessible by numerical exact diagonalization, and can be expected to be tight in general." | W. Buijsman, arXiv:2203.09264, abstract; the bounds are from arXiv:1711.03528 and arXiv:1806.10933 | One statement on the nullity of an explicit 0-1 matrix; checked in the source up to `L = 22` |
| The least value of `(1 - Ω)^{⊗n}` on unit vectors of Schmidt rank at most two is `(1 - 2/d)(1 - 1/d)^{n-1}` for `d ≥ 3` | arXiv:2612.02372, Supplemental Material | **Proved**, for `d ≥ 2`, in Lean; see [`schmidt_rank_two_margins.md`](schmidt_rank_two_margins.md) |
| The stabilizer entropy gap of a gauge-invariant subspace is nonzero for nonabelian gauge groups: "We expect non-abelianity of the gauge group directly affects the computational cost in terms of non-stabilizer resource" | arXiv:2601.15842, conclusions | An expectation; a precise form is **proved in Lean** for groups of odd order and **refuted in Lean** for even order, see [`gauge_stabilizer_gap.md`](gauge_stabilizer_gap.md) |
| The ground space of the doubled Fibonacci string-net model on the torus has no orthogonal basis of states with quantized mutual information | arXiv:2605.22424, section on the Fibonacci string-net model | **Proved** in Lean, in the stronger form that no two such states are orthogonal; see [`fibonacci_mutual_information.md`](fibonacci_mutual_information.md) |
| The Wigner distance of an `n`-qubit GHZ phase state to the stabilizer polytope is `2^{⌊n/2⌋-1}(|sin φ| + |cos φ| - 1)` for every `n ≥ 2` | arXiv:2603.20792, `conj:ghz_parity` | **Proved** in Lean, see [`ghz_wigner_distance.md`](ghz_wigner_distance.md) |
| For stabilizer states, `GM_3^{(4)}(a) = (1/9 - a) I_3`; "Whether there is a similar counting argument for n = 3 case is an open question" | arXiv:2607.06050 (open for qubits also in arXiv:2612.15680) | **Proved** in Lean for all stabilizer states of qubits; see [`multi_entropy_stabilizer.md`](multi_entropy_stabilizer.md) |
| For `q`-partite stabilizer states the Rényi-2 multi-invariant factorizes over bipartitions, `Z_cox² = ∏_R |G_R||G_{R̂}|/|G|`; proved there for `q = 2, 3` only | arXiv:2601.16258, `eq:bipartitions` (lines 562–589); open for general `q` per arXiv:2612.15680 | **Proved** in Lean for all stabilizer states of qubits and every `q`; see [`renyi_two_multi_entropy.md`](renyi_two_multi_entropy.md) |
| Even `n`: `Z_n^{(q)} = 2^{-r_G(n)/2}` for qubit graph states, with the Gauss sum positive: "For even n, we do not have a proof, although numerical checks support the same result" | Akella, Gadde, arXiv:2610.27080, line 136 (odd `n` proved there) | **Proved** in Lean at `n = 2` (`replicaContraction_two_graphState_eq_rank`); open for even `n ≥ 4` |
| Toric code, Kitaev–Preskill partitions: `GM_4^{(4)}(1/3) = 3/16 log 2` or `11/48 log 2` | arXiv:2607.06050, `eq:KPn4q4relation`, lines 388–398 | **Confirmed numerically** on `L = 4, 5, 6, 8, 11`; see [`toric_code_gm_n4.md`](toric_code_gm_n4.md) |

## Considered

| Claim | Source | Remark |
|---|---|---|
| The sectors of a generic model of quantum fragmentation are labelled by products of dimers and frozen segments: "We conjecture that for a generic QF model …" | arXiv:2604.06461 | "Generic" is not defined |
| Long-time spin correlations of the `t`-`J_z` chain at infinite temperature are given by the conserved pattern alone | arXiv:1910.06341 | Precise, but needs a limit of long times and of large size in a nonintegrable model |
| The largest Krylov sector of a dipole-conserving chain is exponentially small in the localized phase, and its complement in the thermal phase | arXiv:2210.02469, "Scaling conjecture" | Asymptotic; the critical filling is derived from it |
| Inverse scars and the phase diagram of dipole-conserving chains | arXiv:2408.10321 | Numerical and not one statement |
| Every multi-qubit state of purity at most `1/(d - 1/2)` is a mixture of stabilizer states; equivalently `tr A² ≤ 2 (tr A)²` if `tr(Aσ) ≥ 0` for all stabilizer states `σ` | arXiv:2512.16777, `conj:minimal_purity`; arXiv:2602.22336, `Conjecture:LambdaOutradius` | Open. Known for one and two qubits; arXiv:2609.03944 has the constant `2.182` instead of `2` for every number of qubits. Our 400 random searches for three qubits gave no value above `2`. Reduced to an inequality with constant coefficients in [`stabilizer_purity.md`](stabilizer_purity.md) |
| A free string of length at least 3 generates a sector close to the size of the symmetry sector | arXiv:2506.10806 | "Close to" is not made precise |

Read without finding a precise unproved claim of this kind: arXiv:2108.10324, 2109.00548, 2604.23659,
2604.12907, 2604.15820, 2603.02338, 2510.06333, 2403.05515, 2606.15605, 2412.13951, 2605.18119,
2011.08218, 2602.10205, 2411.03309.
