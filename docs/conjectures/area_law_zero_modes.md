# Area-law zero modes in exponentially degenerate nullspaces

Source: V. Karle, M. Serbyn, A. A. Michailidis, *Area-law entangled eigenstates from nullspaces of
local Hamiltonians*, arXiv:2102.13633 (Phys. Rev. Lett. 127, 060602).

## The claim

* Introduction: "Thus, we conjecture that all local Hamiltonians with an exponentially degenerate
  nullspace feature a zero mode with area-law scaling of entanglement entropy, establishing a
  generic route to QMBS and weak ergodicity breaking."
* Discussion: "We conjecture the existence of LEZM with area-law entanglement for generic local
  Hamiltonians with exponentially degenerate nullspace." (LEZM: least entangled zero mode.)

The entropy of the source is the half-chain entropy. Its mechanism for the nullspace is inversion
symmetry together with a product operator `Π = ∏ Zᵢ` that anticommutes with the Hamiltonian.

## Status

| Form | Status |
|---|---|
| All local Hamiltonians (introduction) | **False**, proved in Lean |
| All local Hamiltonians with reversal symmetry and a chiral operator that is a product of one-site involutions, possibly different at different sites | **False**, proved in Lean |
| The same with one chiral operator for all sites, as in the source | Open |
| Generic local Hamiltonians (discussion) | Open; the counterexamples are special Hamiltonians |

## Proved in Lean

Modules under `QICLean/ManyBody/Hamiltonian/Motzkin/`, and `QICLean/ManyBody/Sites/BlockedCutEntropy.lean`.
Blueprint chapter: "Nullspaces without weakly entangled states". No `sorry`; the axioms are
`propext`, `Classical.choice` and `Quot.sound`.

* `ManyBody.AreaLawZeroModeConjecture` states the first form for nearest-neighbour Hamiltonians on
  open chains, a special case of the source's claim; `ManyBody.not_areaLawZeroModeConjecture`
  refutes it.
* `Motzkin.exists_extensive_zeroModes`: the area-weighted two-coloured Motzkin chain with a free
  qubit at every site (10 basis states per site) has nearest-neighbour Hermitian terms bounded
  uniformly in the length and the bond, a nullspace of dimension at least `2 ^ N` on `N` sites, and
  on `2 n` sites, `n ≥ 1`, every normalized zero mode has half-chain entropy at least `n log 2`.
* `ManyBody.SymmetricAreaLawZeroModeConjecture`, `ManyBody.not_symmetricAreaLawZeroModeConjecture`
  and `Motzkin.exists_symmetricChain`: the same conclusions for chains of `2 n` sites with 40 basis
  states per site, whose Hamiltonian also commutes with the reversal of the sites and anticommutes
  with a product of involutive basis permutations of the sites.

Main steps:

* `Motzkin.IsZeroMode.eq_amp`, `Motzkin.wordHamiltonian_mulVec_eq_zero_iff`: the zero mode of the
  Motzkin chain is unique. All brackets are moved to the left in turn.
* `Motzkin.two_pow_mul_blockMass_le`: each stack of open brackets at the middle carries at most the
  fraction `2⁻ⁿ` of the norm. The weight depends only on the height and increases with it, and
  there are `2ⁿ` stacks of the largest height `n`.
* `ManyBody.neg_log_le_regionEntropy_of_label`: the entropy is at least minus the logarithm of the
  largest weight of a block. It holds for any state of the free qubits.
* `Motzkin.exists_signedChain_zeroMode`: a sign at each site makes the spectrum symmetric about
  zero. Diagonal couplings, odd under the flip of the signs, shift each sector with unequal labels
  by a nonconstant polynomial in a parameter `t`; for all but finitely many `t` these sectors have
  no zero mode.

The ground state and its extensive entropy for `t > 1` are due to Z. Zhang, A. Ahmadain and I. Klich,
arXiv:1606.07795, after S. Bravyi et al., arXiv:1203.5801, and R. Movassagh and P. W. Shor,
arXiv:1408.1657. New here are the use against this conjecture, the short entropy bound with the
constant `log 2` for `t = 2`, and the symmetric construction.

## On paper only

* An open chain is also a ring with one vanishing bond term, so the counterexamples apply to rings
  with couplings that depend on the position.
* In the symmetric example the product of the reversal and the chiral operator has trace zero for
  `n ≥ 1`. The counting argument of the source then gives no lower bound for the nullspace, whose
  dimension comes from the free qubits. For a chiral operator equal to one involution at every site
  of a chain of even length, this trace is the dimension of the half-chain, so zero modes are forced.

## Numerical checks only

Exact diagonalization in floating point: on 2 and 4 sites the Motzkin chain has a one-dimensional
kernel, with min-entropy `1.17 log 2` and `2.35 log 2` (bounds: `1 log 2` and `2 log 2`). On 4 sites
the signed chain at `t = 0.2371`, without the free qubits, has a nullspace of dimension 4, all of it
at equal labels.

## Open

* The generic form. The Motzkin terms and the couplings are chosen, and the large nullspace comes
  from qubits on which the Hamiltonian acts trivially.
* A chiral operator that is the same at every site, translation invariance on a ring, and spin 1/2.
* Whether some class of Hamiltonians with the symmetries of the source always has an area-law zero
  mode, beyond the two-site spin-1/2 terms treated there.

## Literature search

Searched on 2026-12-25 for refutations or proofs of the conjecture, and found none. The closest
paper, arXiv:2610.20846, *Entanglement of superpositions in zero-energy subspace: insights from
stabilizer theory*, proves volume-law lower bounds inside a subspace of the nullspace, not for the
full nullspace, and says that its bounds "therefore do not contradict the conjecture".
