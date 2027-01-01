# Short-time extrapolation for local quantum queries

**Unfinished research archive.** The [original Lean scratch file](Extrapolation-draft.lean.txt)
is preserved verbatim as plain text, including its four inspection commands.
It contains a private definition and eight private lemmas. It stops at the
adjoint estimate. No extrapolation theorem or new query lower bound was
completed. The last saved editor report contained a private-module warning
and the inspection output. There was no standalone build or axiom audit of
this draft.

The scratch work followed [PR #1743](https://github.com/LionSR/QICLean/pull/1743)
at [51085f86](https://github.com/LionSR/QICLean/commit/51085f8632ac25b88caef17e8b3a67b80eb865a2).
The underlying query model and the parity examples came from
[PR #1742](https://github.com/LionSR/QICLean/pull/1742).

## Question and assumptions

How many individual bit queries are necessary when many records share a
site and a short evolution must be simulated to high precision?

The intended model is [LocalMean and simulationCost](../../../QICLean/Circuit/Simulation/LocalQueries.lean).
Fix a finite graph with finite-dimensional sites, an input string with
$m$ records at each vertex, a known density matrix $\rho$ and a known
single-site Hermitian contraction $B$. A finite pulse schedule has duration
$T>0$. Each Hermitian edge term has norm at most $w_e$ and reads at most two
records at its endpoints per pulse. Durations and the choice of records are
independent of their values. Write $\Lambda$ for the sum of the edge budgets
inside the program region. Only ordinary bit-oracle calls are charged.

For comparison, [program_query_factorial](../../../QICLean/Circuit/Simulation/ContinuousQueries.lean#L736)
already gives mean error at most $12(4\Lambda T)^q/q!$ in $16q+4$ calls
for $q\geq1$ and a nonempty register. The missing direction was a lower
bound as the accuracy requirement grows beyond the one-record-per-site regime.

## Where the saved code stops

Write $\Delta f(i)=f(i+1)-f(i)$. The scratch predicate bounds
$\|\Delta^k f(i)\|\leq c a^k$ for all nonnegative $i,k$.
The product calculation uses

$$
\Delta(fg)(i)=(\Delta f)(i)g(i+1)+f(i)(\Delta g)(i).
$$

The intended product bound multiplies the prefactors and adds the step
bounds without commuting the factors. The scratch file also treats
constants, shifts, adjoints and a single pulse $f(i)=e^{\mathrm i\,s i H}$,
where $s\geq0$, $H=H^\dagger$ and $\|H\|\leq C$. The proposed step bound
for that pulse is $Cs$, using $f(i+1)-f(i)=f(i)(e^{\mathrm i sH}-I)$.

## Unfinished extrapolation argument

The following records the planned argument from the session. All estimates
in this section are targets pending verification.

1. Choose integers $n,R\geq1$ and put $M=nR$. Multiply every pulse duration
   by $i/M$ to form $U_b(i)$, keeping the string $b$ and the schedule fixed.
   For $F_b(i)=\operatorname{tr}(\rho U_b(i)^\dagger B U_b(i))$ the target is
   $\|\Delta^kF_b(i)\|\leq(2\Lambda T/M)^k$. The draft lacks the induction
   over programs and the trace estimate.
2. The samples $0\leq i<n$ fit in time $T/R$ by padding with idle evolution.
   Suppose each sample has a $Q$-query approximation $g_i(b)$ with uniform
   error $\delta$. The plan was to use the
   [branch degree bound](../../../QICLean/Circuit/Core/BitQueries.lean#L352)
   and the Gregory–Newton formula to form a degree-at-most-$2Q$ approximant
   to $F_b(M)$ from those samples,

   $$
   P(b)=\sum_{k=0}^{n-1}\binom{M}{k}\Delta^k g_\bullet(b)(0).
   $$

   This is a proposed polynomial argument. It does not construct a
   $Q$-query implementation of the extrapolated value.
3. The proposed uniform error budget is

   $$
   \sup_b |F_b(M)-P(b)|
   \ \leq\ 2^{-n} e^{4\Lambda T} + (e^2 R)^n\delta .
   $$

   The first term was intended to control the omitted Newton tail.
   The second was intended to cover amplification of sample errors by
   finite differences. Both estimates and the degree argument remain open
   in the draft.
4. For a long-time response $F_b(M)=\alpha\chi_I(b)$ of amplitude
   $\alpha>0$, the intended final step was to require the error budget to
   be strictly below $\alpha$ and apply
   [Degree.parity_le](../../../QICLean/Circuit/Core/BitQueries.lean#L203)
   after division by $\alpha$. This would force $|I|\leq2Q$.
   [local_windows_of_spreads](../../../QICLean/Circuit/Simulation/PrecisionQueries.lean#L310)
   supplies candidate responses given an operator word and sufficiently
   strong incident edges. Relating the window count, amplitude, action and
   short duration to the desired load-dependent bound was unfinished.

A separate idea in the session was to shorten signed field windows directly
and extract the highest parity coefficient of the rotated word. For $k$
windows of duration $\tau$ with fields $\pm(r/2)X_y$ on each $y\in S$,
the tentative factor was $\sin(r\tau)^{k|S|}$. The proposed choice
$4\mid k$ was meant to cancel the residual operator phase. That calculation,
the physical implementation and the conversion from correlation to a
lower bound were never verified. No Lean implementation of this alternative
was recovered.

## Archive identity

The recovered file has 136 lines and 5,174 bytes. Its SHA-256 digest is
`fe256c74345d4a0c49f4b7b4623b24ab5acaa43fc426c12e15a89316557d869a`.
It is excluded from the Lean module tree and from the blueprint.
