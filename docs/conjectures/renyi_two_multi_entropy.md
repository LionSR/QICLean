# The Rényi-2 multi-entropy of stabilizer states is a sum over bipartitions

**Status.** Proved in Lean for all stabilizer states of qubits and every number of parties, without
`sorry` and with the standard axioms only: `StabilizerGraph.replicaContraction_two_eq_prod_of_isStabilizerState`
and `StabilizerGraph.multiEntropy_two_eq_sum_of_isStabilizerState`, from the graph-state case below
through the formalized local Clifford reduction (`docs/paper-gaps/multi_entropy_graph_states.tex`,
resolved). Numerically checked exactly on 290 random graph
states with up to seven parties.

## In Lean

`QICLean/Entropy/MultiEntropy/`, namespace `MultiEntropy.RenyiTwo`. The contraction is the source's
`Z_2^{(q)}`, `MultiEntropy.replicaContraction 2`.

| Statement | Declaration |
|---|---|
| `Z_2^{(q)} = ∏_{(R, R̂)} tr ρ_R²` (`eq:bipartitions`; `tr ρ_R²` is the contraction of the coarsening into two parties) | `replicaContraction_two_eq_prod` |
| `S_2^{(q)} = 2^{2-q} Σ_{(R, R̂)} S_2(R)` | `multiEntropy_two_eq_sum` |
| `Z_2^{(q)} = ∏_A |L_A| / |Ihat_A|`, positive | `replicaContraction_two_graphState`, `replicaContraction_two_graphState_re_pos` |
| Gauss sum over the orthogonal of an isotropic subgroup | `BinaryGaussSum.sum_sgn_eq_card_perp` (`IsotropicGaussSum`) |
| Möbius inversion over `F_2^m`, the parity count | `ReplicaMobius.sum_cell_mul_mobius`, `ReplicaMobius.sum_cell` |
| The decomposition `x = k + Σ_A D_A(d_A)` and the orthogonal configurations | `RenyiTwo.decompEquiv`, `RenyiTwo.mem_perp_iff`, `RenyiTwo.perpEquiv` |
| `Q` vanishes on the orthogonal configurations (step 6 below) | `RenyiTwo.twoPhase_eq_zero_of_mem_perp` |
| `Z_2^{(q)} = (1/√2)^{r_G(2)}`, `r_G(2)` the rank of the big graph of arXiv:2610.27080 (lines 116–136; the source proves the rank formula for odd `n` and states it for even `n` on numerical evidence) | `RenyiTwo.replicaContraction_two_graphState_eq_rank` |

The Lean proof follows steps 1–7 below, with one change: instead of summing over the fibres of
`x ↦ δx`, it uses that `Q` vanishes on the subgroup `{δk = 0}`, so the Gauss sum equals the number of
configurations orthogonal to it once `Q` is shown to vanish there; that number is
`|{δk = 0}| ∏_A |L_A|`.

## The source

S. Akella, A. Gadde, J. Pandey, *Multi-invariants in stabilizer states*, arXiv:2601.16258 (`main.tex`).

* The multi-invariant `Z_n^{(q)}` (lines 127–147, `eq:multientropy-perms`): `n^{q-1}` copies of `ψ` and
  of `ψ̄` at the points `r ∈ Z_n^{q-1}`. For `a < q` the leg of party `a` of `ψ` at `r` is joined to
  the leg of party `a` of `ψ̄` at `r + e_a`, and the leg of party `q` stays at `r`. The Rényi
  multi-entropy is `log Z_n^{(q)} / (1 - n)` (`eq:Renyi-multis`).
* At `n = 2` this is the Coxeter multi-invariant of the Dynkin diagram with `q` isolated nodes (line 559).
* The conjecture (Section `subsec:conjecture`, lines 562–583): `Z_cox` of every stabilizer state is
  given by the inclusion–exclusion assignment of stabilizer subgroups.
* For the `n = 2` multi-entropy the conjecture takes the form `eq:bipartitions` (lines 586–589):

  > `Z_cox² = ∏_R |G_R| |G_{R̂}| / |G|`. Here `R̂` is the complement of `R`; each pair `(R, R̂)` is
  > counted once. "The higher partite `n = 2` Rényi multi-invariants also can be massaged into this
  > form."

  For a stabilizer state `|G_R| |G_{R̂}| / |G| = (tr ρ_R²)²`, so the claim is
  `Z_2^{(q)} = ∏_{(R, R̂)} tr ρ_R²`, and `S_2^{(q)}` is a sum of bipartite Rényi-2 entropies.
* The source proves it for `q = 2, 3` by counting (Section `counting`, lines 430–529).
* arXiv:2612.15680 (lines 945–958) states that the source "establishes the factorization for
  `q = 2, 3`, but does not prove it for general `q`". It adds that its own Gaussian argument "does not
  directly establish the stabilizer factorization" over `F_2`.
* arXiv:2607.06050 (lines 129, 1072) uses the factorization for the `n = 2` collapse of the genuine
  multi-entropy.

## The theorem

Let `ψ` be a graph state on a finite set `V` of qubits. Its adjacency matrix `Γ` over `F_2` is
symmetric with zero diagonal; `ψ(x) = 2^{-N/2} (-1)^{φ(x)}` with `φ(x) = Σ_{u<v} Γ_{uv} x_u x_v`.
The parties are `p : V → {0, …, m}`, `m = q - 1`. For a nonempty set `R ⊆ {0, …, m-1}` let `rk(R)` be
the rank over `F_2` of the block of `Γ` between the sites with party in `R` and the other sites. Then

`Z_2^{(q)}(ψ) = ∏_{∅ ≠ R ⊆ {0,…,m-1}} 2^{-rk(R)} = ∏_R tr ρ_R²`.

Every bipartition `(R, R̂)` of the `q` parties is counted once, through its side without the last party.
`tr ρ_R² = 2^{-rk(R)}` is the case `q = 2` of the same formula.

## The proof

Write `K = 2^m` and index the copies by `r ∈ F_2^m`. Let `e(v)` be the unit vector of the party of `v`
(`0` for the last party), and `(Tx)_r(v) = x_{r + e(v)}(v)`.

1. **The Gauss sum.** `Z = 2^{-NK} Σ_x (-1)^{Q(x)}`, where `x` runs over `(F_2^V)^{F_2^m}` and
   `Q(x) = Σ_r φ(x_r) + φ((Tx)_r)`.
2. **The difference.** Let `δ = Tx - x`. Since `φ(x + δ) = φ(x) + φ(δ) + x·Γδ`,
   `Q(x) = Σ_r φ(δ_r) + x_r · Γ δ_r`.
3. **The fibres of `x ↦ δ`.**
   * The image is `I`, the families with `u_{r+e(v)}(v) = u_r(v)` that vanish on the last party.
   * The kernel `N` is the families with `x_{r+e(v)}(v) = x_r(v)`.
   * A section is `σ(u)_r(v) = (r · e(v)) u_r(v)`.

   Hence `Σ_x (-1)^Q = Σ_{u ∈ I} (-1)^{E(u)} Σ_{k ∈ N} (-1)^{Σ_r k_r · Γ u_r}` with
   `E(u) = Σ_r φ(u_r) + Σ_r σ(u)_r · Γ u_r`.

   The character sum over `N` is `|N|` when `Γu` also satisfies the conditions of `I` (call `S` the
   set of these `u`), and `0` otherwise.
4. **Möbius inversion in the replica index.**
   * Every `f : F_2^m → F_2` is uniquely `f(r) = Σ_{U ⊆ supp r} f̂(U)`.
   * `f(r + e_a) = f(r)` for all `r` if and only if `f̂(U) = 0` for every `U ∋ a`.
   * Writing `u_r = Σ_{U ⊆ supp r} h_U`, `u ∈ S` if and only if, for every `U`, `h_U` and `Γ h_U`
     vanish on the sites whose party lies in `U ∪ {m}`.

   So `|S| = ∏_U 2^{|V_U| - rk(V_U)}`. Here `V_U` is the set of sites whose party is not in
   `U ∪ {m}`, and `rk(V_U)` is the rank of the block of `Γ` between `V_U` and its complement.
5. **The parity count.** `#{r : supp r ⊇ J} = 2^{m - |J|}` is odd only for `J = {0, …, m-1}`.
6. **The sign vanishes on `S`.**
   * **The first term.** Write `φ(y) = yᵀ Γ_< y` with the strictly upper part `Γ_<` of `Γ`. Then
     `Σ_r φ(u_r) = Σ_{U, W} h_Uᵀ Γ_< h_W · #{r ⊇ U ∪ W}`, which leaves the pairs with
     `U ∪ W = {0, …, m-1}`.
     * For such a pair, at every site either `h_U` or `Γ h_W` vanishes, so `h_U · Γ h_W = 0`.
     * The terms of `(U, W)` and `(W, U)` add up to `h_U · Γ h_W = 0`.
     * The diagonal pair `U = W = {0, …, m-1}` has `h_U = 0`.
   * **The second term.** `Σ_r σ(u)_r · Γ u_r = Σ_{U, W} Σ_{p(v) = a} h_U(v) (Γ h_W)(v) · #{r ⊇ U ∪ W ∪ {a}}`.
     This leaves `a ∉ U ∪ W` and `U ∪ W = {0, …, m-1} ∖ {a}`.
     * For such a pair the sum over the sites of party `a` is the whole product `h_U · Γ h_W`,
       since the other sites contribute nothing.
     * The pair `(U, W)`, `(W, U)` contributes twice, hence `0`.
     * The diagonal `h_U · Γ h_U` vanishes because `Γ` is symmetric with zero diagonal.

   Hence `E = 0` on `S`.
7. **The count.** `Σ_x (-1)^Q = |N| |S|`.
   * `|N| = 2^{(K/2) N_{<m} + K N_m}`, where `N_{<m}` and `N_m` count the sites of the first `m`
     parties and of the last one.
   * `Σ_U |V_U| = 2^{m-1} N_{<m}`.

   Hence `Z = ∏_U 2^{-rk(V_U)}`. The term `U = {0, …, m-1}` is `1`; the others are the bipartitions,
   with `R` the parties of `V_U`.

For a general stabilizer state, a product of single-qubit unitaries applied to every copy commutes with
the permutation of the copies, so `Z` is invariant under local unitaries. Every stabilizer state is
local-Clifford equivalent to a graph state (Van den Nest, Dehaene, De Moor, Phys. Rev. A 69, 022316,
2004), and `tr ρ_R²` is invariant as well. Both steps are formalized
(`QICLean/Representation/StabilizerGraph/`).

An independent fact, not needed above: `Z_2^{(q)} > 0` for every state. Splitting the copies along one
party gives `Z = ‖M‖_F²`, and the trace of `M` is the contraction with that party merged into the last.

## Numerics

`scratchpad/cox/gs.py` (not in the repository) evaluates the Gauss sum exactly by elimination over
`F_2`; the evaluator was checked against brute force on 300 random quadratic forms. The identity held
exactly, including the sign, on 290 random graph states with `2 ≤ q ≤ 7` and up to eight qubits. The
sign `E` was checked to vanish on `S` by enumeration for `q ≤ 3`.

## Related work

S. Akella and A. Gadde, arXiv:2610.27080 (October 2026), prove `Z_n^{(q)} = 2^{-r_G(n)/2}` for qubit
graph states at every odd `n` (`eq:rank-partition-function`, lines 128–134). Our Rényi-3 formula
(`multiEntropy_three_graphState`) is the case `n = 3` of their theorem. For even `n` they have no
proof (line 136); the case `n = 2` is `replicaContraction_two_graphState_eq_rank`. The natural
extension of our argument to even `n ≥ 4` fails: for three parties the phase does not vanish on the
configurations orthogonal to the kernel of the difference at `n = 4` (2 of 5 random graphs).
