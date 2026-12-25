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

* Open chain, modulo `3`: the bound is attained for all `L ≤ 21`.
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

### Even length: a split into two lemmas (on paper; the lemmas are open)

Let `L = 2 l`, let `W_l` be the space of the half chain, with the root the site next to the middle, and
`A` its flip operator with nonzero couplings `x_1, …, x_l`. A zero mode `f` becomes the bilinear form
`β(s, t) = (-1)^{|t|} f(s, mirror image of t)` on `W_l`. The zero modes are the forms with

* `β(s, t) = 0` for configurations `s, t` that both occupy the root;
* `β(A s, t) = β(s, A t)` for configurations `s, t` that do not both occupy the root.

The claim for `L = 2 l` says that every such `β` is symmetric. Let `Ω` be the empty configuration. The
claim follows from

* **(a)** `β(Ω, ·) = 0` implies `β = 0`;
* **(b)** `β(Ω, u) = β(u, Ω)` for all `u`.

Indeed `β(s, t) - β(t, s)` satisfies the same relations, and by (b) it vanishes for `s = Ω`. Lemma (a)
says that a zero mode that vanishes whenever the left half is empty is zero. Alone it gives
`dim ker H ≤ F_{l+2}`, against the lower bound `F_{l+1}`.

Both lemmas were checked for `l ≤ 5`, modulo 3 and 10007 with unit couplings and modulo 5, 7 and 10007
with random nonzero couplings; the proposal of the split reports (a) also for `l = 6`. In the same
runs, the values of the zero modes on the configurations with the first `L - r` sites empty have the
largest possible rank `F_{r+2}` for `r ≤ l - 2`. For `r = l - 1` this rank is usually, but not always,
the full `F_{l+1}`: for `l = 3` it is 2 instead of 3.

**What the induction in `l` meets.** For `s, t ∈ W_{l-1}` write `s0` for `s` with an empty root added,
and `s̄01` for the configuration obtained from `s = s̄0` by occupying the new root, with value zero if
`s` occupies its own root. Then `γ(s, t) = β(s0, t̄01) + β(s̄01, t0)` vanishes when `s` and `t` both
occupy the root and satisfies the second relation for `l - 1` when neither does. When only one does, it
has a defect, for instance

    γ(A w0, z01) - γ(w0, A z01) = -β(w00, z0(x_l |10⟩ + x_{l-1} |01⟩)),

which was derived by hand and checked on all zero modes for `3 ≤ l ≤ 5`. An induction would have to
carry this defect along, and no closed family of forms was found.

**Why degrees do not suffice.** Keeping only the flips that add a particle turns the quotient of the
state space by the image of `H` into the quotient of the ring `K[y_1, …, y_L]/(y_i², y_i y_{i+1})` by a
linear form. This does not depend on the couplings, but its dimension is at least the largest number of
configurations with a fixed number of particles, which grows like `φ^L / √L`. The
bound sought grows like `φ^{L/2}`.
