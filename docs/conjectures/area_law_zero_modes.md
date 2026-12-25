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
| All local Hamiltonians (introduction), open chains | **False**, proved in Lean |
| The same with reversal symmetry and a chiral operator that is a product of one-site involutions, which differ between the two halves | **False**, proved in Lean |
| The same on translation-invariant rings of odd length, one chiral involution for all sites, and an inversion combined with one site permutation | **False**, proved in Lean |
| Generic, read as: almost every value of the coupling of a continuous family that has the symmetries and the large nullspace at every value | **False**, proved in Lean |
| Generic, read as: almost every Hamiltonian among all Hamiltonians of a given range in a symmetry class that forces the nullspace | Open; precise statement below |
| Even rings with one chiral involution for all sites; plain reversal together with one chiral involution; spin 1/2 | Open |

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

* `ManyBody.RingAreaLawZeroModeConjecture`, `ManyBody.not_ringAreaLawZeroModeConjecture` and
  `Motzkin.exists_ringChain`: rings of `6 p + 1` sites with 200 basis states per site. The
  Hamiltonian is the sum of the translates of one two-site operator, which depends on the length
  and is bounded uniformly. The chiral operator is one involution applied at every site. The inversion
  is the reversal followed by one involution applied at every site. The nullspace has dimension at least
  `2 ^ (6 p + 1)`, and every normalized zero mode has entropy at least `(k - 8) log 2` on the first
  `3 p` sites when `2 k + 1 ≤ p`.
* `ManyBody.GenericCouplingAreaLawZeroModeConjecture`,
  `ManyBody.not_genericCouplingAreaLawZeroModeConjecture`, `Motzkin.exists_countable_ringChain`: in
  this ring the strength `t` of the field is a free coupling. The symmetries and the nullspace are
  present for all `t`, and for all but countably many `t` the entropy bound holds on all rings.
* `ManyBody.eventually_forall_zeroMode_lt_regionEntropy`, `Motzkin.eventually_ringChain_zeroMode`: a
  lower bound on the entropy of all zero modes persists for all matrices in a neighbourhood. The
  neighbourhood may shrink with the length, and a changed Hamiltonian may have a smaller nullspace.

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

* Ring: each site has two layers of letters, a sign, a type and a disorder bit. The field and the
  energy of the type changes vanish together only if all signs agree and the sites of type `0` form
  one interval of `2 p` sites (`Motzkin.tags_of_ringEnergy_eq_zero`). This uses the odd length. The two
  ends of the interval are the walls at which the two layers are opened.
* `Motzkin.regionEntropy_ring_ge`: a Motzkin state on a ring has little entropy on an interval that is
  centred at its wall. The walls of the two layers are `2 p` sites apart, so for every position one
  layer is cut away from its centre, and at least `k` colours are shared across the cut.

The ground state and its extensive entropy for `t > 1` are due to Z. Zhang, A. Ahmadain and I. Klich,
arXiv:1606.07795, after S. Bravyi et al., arXiv:1203.5801, and R. Movassagh and P. W. Shor,
arXiv:1408.1657. New here are the use against this conjecture, the short entropy bound with the
constant `log 2` for `t = 2`, and the symmetric construction.

## On paper only

* The open-chain examples apply to rings with couplings that depend on the position, since an open
  chain is a ring with one vanishing bond term.
* **Forced zero modes.** Let `Π = ⊗ π` with `π² = 1` anticommute with a Hamiltonian on a ring of even
  length `L` that commutes with the translation `T`. Then `Π T^(L/2)` anticommutes with it and has
  trace `D^(L/2)`, with `D` the dimension of a site, so the nullspace has at least this dimension. The
  plain reversal gives the same bound on chains of even length. The ring example has odd length and a
  traceless `π`, so neither argument applies. Its nullspace comes from the disorder bits.
* **No trivial tensor factor in the ring example.** The disorder bits set the strengths of the bonds, so
  the spectrum depends on them. The one-site operators that commute with the Hamiltonian are diagonal
  in the labels and scalars on the letters: for two labels `e ≠ e'` of a site, choose the labels of its neighbours such that
  either the diagonal energies differ or the strengths of the Motzkin terms do, and compare the
  coefficients of the operators of the neighbours. Commuting one-site operators cannot generate a
  tensor factor.
* **Bounded Schmidt rank in the open reading.** For a fixed length, a fixed linear space of
  Hamiltonians and a fixed `r`, the Hamiltonians with a nonzero zero mode of Schmidt rank at most
  `r` form a closed algebraic subset, because the condition is algebraic in the pair of a Hamiltonian
  and a point of a projective space. One Hamiltonian without such a zero mode therefore excludes them for
  almost all Hamiltonians of the space. This concerns exact Schmidt rank and not entropy.

## Numerical checks only

* Exact diagonalization on 2 and 4 sites: the Motzkin chain has a one-dimensional kernel, with
  min-entropy `1.17 log 2` and `2.35 log 2` (bounds: `1 log 2` and `2 log 2`). On 4 sites the signed
  chain at `t = 0.2371`, without the free qubits, has a nullspace of dimension 4, all of it at equal
  labels.
* The open generic reading: spin-1/2 chains with random three-site terms that anticommute with
  `∏ Zᵢ` and are symmetric under reversal, two samples each. The entries are the smallest half-chain
  entropy found over the nullspace by local minimization with up to 40 random starts, which is an
  upper bound for the minimum.

  | Length | dim ker, ring | smallest entropy | dim ker, open chain with random bonds | smallest entropy |
  |---|---|---|---|---|
  | 4 | 6 | 0.01, 0.06 | 4 | 0.44, 0.62 |
  | 6 | 12 | 0.55, 0.61 | 8 | 0.60, 0.86 |
  | 8 | 26 | 0.89, 0.96 | 16 | 1.21, 1.28 |
  | 10 | 56 | 1.35, 1.37 | 32 | 1.36, 1.89 |

  No saturation is visible, but the lengths are too small, and the minimization too weak, to decide
  between an area law and growth. The source reports data consistent with an area law up to length 18
  for another family.

## Even rings with one chiral involution: neither side settled

Setting: a ring of even length `L = 2 n`, sites of dimension `D`, a translation-invariant Hamiltonian
`H`, and `Π = π^{⊗L}` with `π² = 1` and `ΠH = -HΠ`. The trace argument above forces at least `D^n` zero
modes. The following is on paper, except for the numerical item.

* **The label construction of the ring counterexample fails here.** Suppose that `π` flips a sign
  that `H` conserves at every site, and that a bond with two different signs carries only a diagonal
  energy that depends on conserved labels. Take the labels `e` on the first half and their flip on the
  second half. The diagonal energies of the two halves cancel, and so do those of the two bonds between
  them. The Hamiltonian in this sector is `A ⊗ 1 - 1 ⊗ A`, so `|E⟩ ⊗ |E⟩` is a zero mode for every
  eigenvector `|E⟩` of `A`, and it has no entropy across the cut between the halves. No choice of
  couplings removes this sector. A counterexample must couple the letters across a change of sign.
* **A forced zero mode with extensive entropy.** If the two-site operator is real in a basis in which
  `π` is real, the product over `j` of the maximally entangled states `(1 ⊗ π)Σₐ|aa⟩/√D` of the sites
  `j` and `j + n` is a zero mode for `L ≥ 4`, since the terms at `j` and `j + n` cancel. Its half-ring
  entropy is `n log D`. This is one vector, and says nothing about the others in the nullspace. Zero
  modes of this kind are the subject of arXiv:2610.20846.
* **A spin-1/2 candidate that fails (numerical).** `H = Σ (XⱼYⱼ₊₁ - YⱼXⱼ₊₁) + h Σ Zⱼ` anticommutes with
  `∏ Xⱼ`. For generic `h` its kernel is the kernel of the first sum at zero magnetization. On 4, 6, 8
  and 10 sites this has dimension 4, 8, 18 and 36, and minimization finds a vector with half-ring
  entropy zero to four decimal places.
* The random even rings in the table above are in this class, and their least entropy found grows up
  to length 10. This points to a counterexample, but proves nothing.

Missing for a counterexample: one model whose whole forced nullspace can be described. Missing for a
proof: any construction of a weakly entangled zero mode that does not use special couplings.

## The open generic statement

Fix a dimension `D`, a range `R`, and an involution `π` on `C^D`. Let `S` be the real vector space of
Hermitian operators `h` on `R` sites with `π^{⊗R} h = -h π^{⊗R}` that are invariant under the reversal of
the `R` sites. For even `L ≥ R` let `H_L(h)` be the sum of the `L` translates of `h` on the ring. All
these Hamiltonians have at least `D^(L/2)` zero modes.

> **Claim.** For almost every `h ∈ S`, in Lebesgue measure, there is a constant `C` such that for every
> even `L ≥ R` some normalized `Ψ` with `H_L(h) Ψ = 0` has half-ring entropy at most `C`.

This is neither proved nor refuted here. For fixed `L` and `C`, the set of `h` for which every normalized
zero mode has entropy above `C` is open (`ManyBody.eventually_forall_zeroMode_lt_regionEntropy`). To
refute the claim one needs a set of positive measure of `h` for which the least entropy is unbounded
in `L`. The ring counterexample does not lie in such a class, since its length is odd and its operator
depends on the length.

The columns "ring" of the table above sample this class for `D = 2`, `R = 3`, `π = Z`, with Gaussian
coefficients: the least entropy found is about `0.0, 0.6, 0.9, 1.4` at lengths `4, 6, 8, 10`, against
the maximal values `1.4, 2.1, 2.8, 3.5`. There are two samples and four lengths. An area law with a larger
constant and an unbounded growth both fit these numbers.

## Also open

* A two-site term independent of the length, and spin 1/2.
* Plain reversal together with one chiral involution for all sites.
* Whether some class of Hamiltonians with the symmetries of the source always has an area-law zero
  mode, beyond the two-site spin-1/2 terms treated there.

## Literature search

Searched on 2026-12-25 for refutations or proofs of the conjecture, and found none. The closest
paper, arXiv:2610.20846, *Entanglement of superpositions in zero-energy subspace: insights from
stabilizer theory*, proves volume-law lower bounds inside a subspace of the nullspace, not for the
full nullspace, and says that its bounds "therefore do not contradict the conjecture".
