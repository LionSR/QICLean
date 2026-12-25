# The number of zero modes of the PXP chain

Source: W. Buijsman, *Number of zero-energy eigenstates in the PXP model*, arXiv:2203.09264.

## The claim

The basis states of the open chain are the configurations `c ∈ {0,1}^L` without two adjacent `1`s, and
`H` connects two configurations that differ at one site, up to a factor that does not matter here. In
the source, for `F_1 = F_2 = 1`:

* `dim ker H ≥ F_{l+1}` for `L = 2 l`, and `dim ker H ≥ F_l` for `L = 2 l + 1`;
* similar bounds in the sectors of momentum `0` and `π` of the periodic chain, by inversion parity.

"These bounds are found to be tight up to system sizes accessible by numerical exact diagonalization,
and can be expected to be tight in general." The numerical range there is `L ≤ 22`. A web search on
2026-12-25 found no proof.

## Status: open. Nothing is proved in Lean

### Exact computations

The nullity of an integer matrix modulo a prime is at least its nullity over the rationals. A nullity
modulo `p` equal to the lower bound therefore proves the claim for that length, up to the correctness
of the program.

* Open chain, modulo `3`: the bound is attained for all `L ≤ 20`.
* Open chain, modulo each of `3, 5, 7, 11, 13`: attained for `L ≤ 12`. Modulo `2` it is not, from `L = 9`
  on.
* Periodic chain, modulo one 31-bit prime, by inversion parity: attained at momentum `0` for
  `3 ≤ L ≤ 25` and at momentum `π` for even `L ≤ 26`. This goes beyond the range of the source.

### Reformulation (on paper)

Let `Θ` be the inversion times the parity `(-1)^{number of 1s}`. Then `Θ² = 1`, `ΘH = -HΘ`, and `tr Θ`
is the lower bound above, a sum over the configurations invariant under inversion. Since `H` is
symmetric and exchanges the eigenspaces of `Θ`,

> the bound is attained if and only if `H` is injective on the space `Θ = -1`.

Equivalently, modulo the image of `H`, every configuration equals `(-1)^{number of 1s}` times its
mirror image.

### What a proof has to use (numerical)

* **Couplings.** For even `L ≤ 8` the count does not change when the flips at the sites `i` and
  `L + 1 - i` get the same nonzero coupling `x_i`, for all or for several hundred random choices of
  the `x_i` in the fields with 5, 7 and 11 elements. For odd `L = 7` and `L = 9` some couplings give a
  larger nullspace. So for even `L` one should look for a proof that works for all symmetric couplings,
  in every characteristic except 2.
* **Geometry.** Two copies of a rooted graph joined at their roots have the analogous `Θ`. The count is
  not always `tr Θ`: with unit couplings it is 12 instead of 8 for a star with three leaves rooted at its
  centre, and 11 instead of 9 for a path of five sites rooted in the middle. In the cases tested it is
  `tr Θ` for paths rooted at an end. A proof has to use that the root controls the whole half chain.
* **What fails.** Solving for one unknown at a time does not start for `L ≥ 7`. There is no linear map that
  acts only on the four central or the four outermost sites and sends the nullspace for `L` to that
  for `L - 2`, for `L = 8` and `10`, except maps that vanish on the nullspace. So the recursion of the
  Fibonacci numbers does not come from such a map.
