# Run I · exact products and strict positivity

This is an archive of an unfinished follow-up. It preserves the recovered Lean files
and the original [working argument](injectivity-draft.md) as written. The draft is
uncertified. In particular the unrestricted sharp **injectivity** claim there is open
in this work. The new modules have no umbrella imports or blueprint entries. Use the explicit imports in [archive-check.lean](archive-check.lean).

## What reached main

[PR 1739](https://github.com/LionSR/QICLean/pull/1739) merged at
[b4ce2370](https://github.com/LionSR/QICLean/commit/b4ce237074df6ea39526f97f7b617fda177fad1a).
The [proof note](../../new-results/exact-word-length.md) gives the precise statements,
citations, and the shift/reset construction. The original research head
`aae8eeba840a88d21dfeee2f94766519502c6cb2` and the final PR head `2d369469b808ead2c18cf1e4e197f1ee836c7528`
differ only in the research index. The result files were unchanged on main
at `9faf31745447de8b3f288127f37732d18628c352`. The final head passed
[PR CI](https://github.com/LionSR/QICLean/actions/runs/52519157802).

For a primitive completely positive trace-preserving map on $D\ge2$ complex levels
let $S$ be the Kraus span. Write $W_j=S^j$ for the span of products of exactly $j$
letters. The first $j$ with $W_jv=\mathbb C^D$ for every nonzero $v$ is $q$.
The first $j$ with $W_j=M_D$ is $i$. The latter tests the channel on one half
of a maximally entangled pair and is also the injectivity length of the associated
matrix product tensor. The formal results are

$$
\max q = D^2-D+1,\qquad D^2-D+1\le \max i\le D^2-1.
$$

The old general upper bound $D^2+2D-3$ for $i$ implies the same upper bound on $q$.
The improvement for $i$ applies over any field to every subspace $S$ for which
$W_N=M_D$ at some positive $N$. The smaller bound $D^2-D+1$ for $i$ holds if $S$
is an invertible translate of a unital algebra, and over infinite fields also if
$S$ contains a rank-one matrix or consists entirely of singular matrices.

A coherent reset gives $q=i=D^2-D+1$. The channel which measures the level after
every step has the same populations at all times on all inputs and both indices
$(D-1)^2+1$. The extra $D-1$ steps come from a missing amplitude direction.
The classical jump can use either endpoint separately while the quantum reset
prepares a fixed superposition.

## What the follow-up establishes

The following are conditional lemmas. Here $S\subseteq\operatorname{End}(V)$
contains an invertible letter $A$, $\dim V=D$, and $S^N=\operatorname{End}(V)$ for
some $N>0$. The annihilator $W_j^\perp$ uses the bilinear trace pairing.

* Over an infinite field, any nonscalar subspace invariant under conjugation by
  every invertible letter of $S$ has scalar commutant. Over the complex numbers
  if $A$ has two eigenvalues of unequal moduli, the subspace then contains
  $T\ne0$ satisfying $AT=\beta TA$ with $|\beta|\ne1$.
  See `scalar_of_commute_of_conjInvariant` and `exists_conjugation_weight`.
* Over an algebraically closed field take $j+m\ge D^2-D+1$, $D-1\le m<j$.
  If nonzero $P,Q$ commute with $A$, $2\operatorname{rank}P\le D$,
  $\operatorname{rank}P\le\operatorname{rank}Q$, and
  $P W_j^\perp Q\subseteq W_j^\perp$, then $W_{j+m}=\operatorname{End}(V)$.
  See `pow_eq_top_of_opposite_compression`.
* Over an algebraically closed field suppose $\operatorname{tr}W_k=0$ at
  $k\ge D^2-D+1$ and $A W_j\ne W_j A$ for every $0<j<k$.
  Then $\dim W_s=s+1$ for every $s<D$. See `finrank_pow_eq_succ_of_trace_zero`.

These lemmas leave major steps unverified. The draft still needs an independent
check and a complete derivation of the trace and non-normalization hypotheses,
including the late symmetry and projective spectrum cases. The reduction to two
nilpotent letters, independence and vanishing of the word relations, and the
return graph iteration in sections 3–6 are also unverified. No unrestricted
upper bound $i\le D^2-D+1$ follows from the archived Lean modules.

## Reproducing the checks

From this archive checkout, use a separate worktree for the final PR head so that
the two versions of the proof files never share project build outputs. Provision
the normal Lean dependencies for each worktree as in the repository instructions.

~~~bash
archive="$PWD/docs/research/astra-run-i"
git worktree add --detach ../run-i-pr-1739 2d369469b808ead2c18cf1e4e197f1ee836c7528
(
  set -e
  cd ../run-i-pr-1739
  lake build
  lake env lean "$archive/entry.lean"
  lake env lean --run "$archive/replay.lean"
  python3 docs/conjectures/wielandt_shift_reset.py
)
lake build $(awk '$1 == "import" {print $2}' "$archive/archive-check.lean")
lake env lean "$archive/archive-check.lean"
~~~

The recovered [entry test](entry.lean) imports QICLean and checks the exact maximum,
concrete channel examples, and axioms. The recovered [kernel replay](replay.lean)
checks the 24 merged modules starting from their other dependencies. It does not
replay the unfinished follow-up. The [separate test](archive-check.lean) checks
axioms of the 30 additional public declarations using direct imports.

The [records](records/) include the incremental full build, entry, replay and
integer shift/reset runs on the final PR head. The entry and replay output matched
the earlier research runs byte for byte. The entry check reported only standard
axioms for all 86 declarations. Kernel replay checked all 399 fresh declarations
without adding an axiom. The older changed-files build on the original head is
recorded separately as `sharp-change.txt`. The two `archive-*` files record the
13-module build and the direct checks on this follow-up. All 30 checks used only
standard axioms. No PR or full-library CI run is attached to this archive.
