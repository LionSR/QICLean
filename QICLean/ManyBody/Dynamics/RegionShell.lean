/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.LocalExpectation
import QICLean.ManyBody.Dynamics.CutPropagatorSupport
import QICLean.Analysis.Metric.ExponentialDistanceProfile
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Quasi-local operators as interactions

Let `E_D` be the localizing expectations of a net of observables on a graph, such as the region
expectations of a spin system. An operator `A` is quasi-local about a region `S` when the
expectations onto the neighbourhoods `N_l(S)` approximate it. It is then the telescoping sum
`A = E_S(A) + ∑_{r ≥ 1} (E_{N_r(S)}(A) - E_{N_{r-1}(S)}(A))`, whose term of radius `r` is supported
on `N_r(S)` and is as small as the localization error at the radius `r - 1`. If the error tends to
zero, the sum is finite: the neighbourhoods do not grow beyond the radius `|V|`.

A finite family of quasi-local operators `A i` about regions `T i` is in this way an interaction
with the supports `N_r(T i)`, indexed by `i` and the radius `r ≤ |V|`.

## Main definitions

* `ManyBody.regionShell` — the difference of the expectations at two consecutive radii.
* `ManyBody.shellInteraction` — the shells of a family of operators, as an interaction.

## Main results

* `ManyBody.regionExpectation_graphNeighborhood_eq_self` — exactness at the radius `|V|`.
* `ManyBody.norm_regionShell_le_of_antitone` — the size of the shells for a general profile.
* `ManyBody.norm_regionShell_le` — stretched-exponential localization errors give shells of
  stretched-exponential norm.
* `ManyBody.hamiltonian_shellInteraction` — the shells sum to the operators.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Section `sec:proof`, the operators
  `Δ^n_Λ`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} {E : Finset V → Matrix n n ℂ → Matrix n n ℂ}

/-- A site outside the neighbourhood of `S` of a radius that is at least the number of sites lies in
another component than every site of `S`. -/
theorem edist_eq_top_of_notMem_graphNeighborhood {G : SimpleGraph V} {S : Finset V} {l : ℕ}
    (hl : Fintype.card V ≤ l) {y : V} (hy : y ∉ graphNeighborhood G S l) {x : V} (hx : x ∈ S) :
    G.edist x y = ⊤ := by
  by_contra hxy
  obtain ⟨q, hq⟩ := (SimpleGraph.reachable_of_edist_ne_top hxy).exists_isPath
  exact hy (mem_graphNeighborhood_iff_exists_walk.mpr ⟨x, hx, q, hq.length_lt.le.trans hl⟩)

/-- The neighbourhoods do not grow beyond the radius `|V|`. -/
theorem graphNeighborhood_eq_of_card_le (G : SimpleGraph V) (S : Finset V) {l m : ℕ}
    (hl : Fintype.card V ≤ l) (hlm : l ≤ m) :
    graphNeighborhood G S m = graphNeighborhood G S l := by
  refine subset_antisymm (fun y hy ↦ ?_) (graphNeighborhood_mono G S hlm)
  by_contra hy'
  obtain ⟨x, hx, hxy⟩ := mem_graphNeighborhood.mp hy
  rw [edist_eq_top_of_notMem_graphNeighborhood hl hy' hx] at hxy
  exact absurd hxy (by simp)

/-! ### Shells -/

/-- **The part of an operator at distance `r` from a region.** It is `E_S(A)` for `r = 0` and
`E_{N_r(S)}(A) - E_{N_{r-1}(S)}(A)` for `r ≥ 1`. -/
noncomputable def regionShell (E : Finset V → Matrix n n ℂ → Matrix n n ℂ)
    (G : SimpleGraph V) (S : Finset V) (A : Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => E (graphNeighborhood G S 0) A
  | r + 1 => E (graphNeighborhood G S (r + 1)) A - E (graphNeighborhood G S r) A

section Shell

variable (G : SimpleGraph V) (S : Finset V) (A : Matrix n n ℂ)

variable {A} in
/-- The shell of radius `r` of an observable is an observable of the neighbourhood of radius `r`.
For a system of sites every operator is an observable. -/
theorem regionShell_mem [IsLocalNet 𝓡] [IsLocalExpectation 𝓡 𝓕 E] (r : ℕ)
    (hA : A ∈ 𝓡 Finset.univ := by simp) :
    regionShell E G S A r ∈ 𝓡 (graphNeighborhood G S r) := by
  cases r with
  | zero => exact IsLocalExpectation.mem _ _ hA
  | succ r =>
    exact sub_mem (IsLocalExpectation.mem _ _ hA) (IsLocalNet.mono (region := 𝓡)
      (graphNeighborhood_mono G S r.le_succ) (IsLocalExpectation.mem _ _ hA))

omit [Fintype n] [DecidableEq n] in
/-- The shells of radius at most `N` sum to the expectation of radius `N`. -/
theorem sum_regionShell (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), regionShell E G S A r =
      E (graphNeighborhood G S N) A := by
  induction N with
  | zero => simp [regionShell]
  | succ N ih => rw [Finset.sum_range_succ, ih, regionShell, add_sub_cancel]

/-- The shells of an operator that commutes with a product of on-site unitaries commute with it. -/
theorem commute_regionShell {A : Matrix (Config X) (Config X) ℂ}
    {w : (v : V) → Matrix (X v) (X v) ℂ}
    (hw : ∀ v, w v ∈ unitaryGroup (X v) ℂ) (hA : Commute (piKronecker w) A) (r : ℕ) :
    Commute (piKronecker w) (regionShell regionExpectation G S A r) := by
  cases r with
  | zero => exact commute_regionExpectation_of_commute_piKronecker hw hA
  | succ r =>
    exact (commute_regionExpectation_of_commute_piKronecker hw hA).sub_right
      (commute_regionExpectation_of_commute_piKronecker hw hA)

section LocalExpectation

variable [IsLocalExpectation 𝓡 𝓕 E]

include 𝓡 𝓕

variable {A} in
/-- The shells of a Hermitian operator are Hermitian. -/
theorem isHermitian_regionShell (hA : A.IsHermitian) (r : ℕ) :
    (regionShell E G S A r).IsHermitian := by
  have h (D : Finset V) : (E D A).IsHermitian := IsLocalExpectation.isHermitian (𝓡 := 𝓡) D hA
  cases r with
  | zero => exact h _
  | succ r => exact (h _).sub (h _)

/-- The shells depend continuously on the operator. -/
theorem continuous_regionShell (r : ℕ) : Continuous fun A ↦ regionShell E G S A r := by
  have h (D : Finset V) : Continuous (E D) :=
    ((IsLocalExpectation.isLinearMap (region := 𝓡) D).mk' _).continuous_of_finiteDimensional
  cases r with
  | zero => exact h _
  | succ r => exact (h _).sub (h _)

end LocalExpectation

variable {G S A}

/-- **Exactness at the radius `|V|`.** If the localization errors are bounded by a function that
tends to zero, then the operator equals its expectation onto the neighbourhood of radius
`|V|`. -/
theorem regionExpectation_graphNeighborhood_eq_self {ε : ℕ → ℝ}
    (hE : Filter.Tendsto ε Filter.atTop (nhds 0))
    (h : ∀ l : ℕ, ‖A - E (graphNeighborhood G S l) A‖ ≤ ε l) {l : ℕ}
    (hl : Fintype.card V ≤ l) : E (graphNeighborhood G S l) A = A := by
  refine (sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto hE ?_))).symm
  filter_upwards [Filter.eventually_ge_atTop l] with m hm
  rw [← graphNeighborhood_eq_of_card_le G S hl hm]
  exact h m

section Norm

variable [IsLocalExpectation 𝓡 𝓕 E]

include 𝓡 𝓕

/-- **Norms of the shells for a general profile.** If `‖A‖ ≤ K` and the localization error at every
radius `l` is at most `K ε l`, with `ε` nonincreasing and `1 ≤ ε 0`, then the shell of radius `r`
has norm at most `2 K ε (r - 1)`. -/
theorem norm_regionShell_le_of_antitone {K : ℝ} {ε : ℕ → ℝ} (hE : Antitone ε) (hE1 : 1 ≤ ε 0)
    (ha : ‖A‖ ≤ K) (h : ∀ l : ℕ, ‖A - E (graphNeighborhood G S l) A‖ ≤ K * ε l)
    (r : ℕ) : ‖regionShell E G S A r‖ ≤ 2 * K * ε (r - 1) := by
  have hK : 0 ≤ K := (norm_nonneg A).trans ha
  cases r with
  | zero =>
    have h1 : ‖regionShell E G S A 0‖ ≤ K := (IsLocalExpectation.norm_le (region := 𝓡) _ _).trans ha
    have h2 : 0 ≤ K * (ε 0 - 1) := mul_nonneg hK (sub_nonneg.mpr hE1)
    rw [Nat.zero_sub]
    linarith
  | succ r =>
    calc ‖regionShell E G S A (r + 1)‖
        ≤ ‖A - E (graphNeighborhood G S r) A‖ +
          ‖A - E (graphNeighborhood G S (r + 1)) A‖ := by
          rw [regionShell, ← sub_sub_sub_cancel_left _ _ A]
          exact norm_sub_le _ _
      _ ≤ K * ε r + K * ε r :=
          add_le_add (h r) ((h (r + 1)).trans (by gcongr; exact hE r.le_succ))
      _ = _ := by rw [Nat.add_sub_cancel]; ring

/-- **Norms of the shells.** If `‖A‖ ≤ a` and the localization error at every radius `l` is at most
`K e^{-c l^α}`, with `0 < α ≤ 1`, then the shell of radius `r` has norm at most
`(a + 2 K e^c) e^{-c r^α}`. -/
theorem norm_regionShell_le {a K c α : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hα : 0 < α) (hα1 : α ≤ 1)
    (ha : ‖A‖ ≤ a) (h : ∀ l : ℕ, ‖A - E (graphNeighborhood G S l) A‖ ≤
      K * Real.exp (-(c * (l : ℝ) ^ α))) (r : ℕ) :
    ‖regionShell E G S A r‖ ≤ (a + 2 * K * Real.exp c) * Real.exp (-(c * (r : ℝ) ^ α)) := by
  have ha0 : 0 ≤ a := (norm_nonneg A).trans ha
  cases r with
  | zero =>
    have h1 : ‖regionShell E G S A 0‖ ≤ a := (IsLocalExpectation.norm_le (region := 𝓡) _ _).trans ha
    simpa [Real.zero_rpow hα.ne'] using h1.trans (le_add_of_nonneg_right (by positivity))
  | succ r =>
    have hdecay : Real.exp (-(c * (r : ℝ) ^ α)) ≤
        Real.exp c * Real.exp (-(c * ((r + 1 : ℕ) : ℝ) ^ α)) := by
      have h1 := Real.exp_neg_mul_rpow_le_of_le_add (a := c) (x := ((r + 1 : ℕ) : ℝ)) (d := 1)
        (z := (r : ℝ)) hc hα.le hα1 (by positivity) zero_le_one (by positivity)
        (by push_cast; linarith)
      simpa [neg_mul] using h1
    have hmono : Real.exp (-(c * ((r + 1 : ℕ) : ℝ) ^ α)) ≤ Real.exp (-(c * (r : ℝ) ^ α)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      gcongr
      linarith
    calc ‖regionShell E G S A (r + 1)‖
        ≤ ‖A - E (graphNeighborhood G S r) A‖ +
          ‖A - E (graphNeighborhood G S (r + 1)) A‖ := by
          rw [regionShell, ← sub_sub_sub_cancel_left _ _ A]
          exact norm_sub_le _ _
      _ ≤ K * Real.exp (-(c * (r : ℝ) ^ α)) + K * Real.exp (-(c * (r : ℝ) ^ α)) :=
          add_le_add (h r) ((h (r + 1)).trans (by gcongr))
      _ = 2 * K * Real.exp (-(c * (r : ℝ) ^ α)) := by ring
      _ ≤ 2 * K * (Real.exp c * Real.exp (-(c * ((r + 1 : ℕ) : ℝ) ^ α))) := by gcongr
      _ = (0 + 2 * K * Real.exp c) * Real.exp (-(c * ((r + 1 : ℕ) : ℝ) ^ α)) := by ring
      _ ≤ (a + 2 * K * Real.exp c) * Real.exp (-(c * ((r + 1 : ℕ) : ℝ) ^ α)) := by gcongr

end Norm

end Shell

/-! ### The interaction of a family of quasi-local operators -/

section Interaction

variable {ι : Type*} (G : SimpleGraph V) (T : ι → Finset V)
  (A : ι → Matrix n n ℂ)

/-- **The shells of a finite family of operators**, as an interaction: the term with index `(i, r)`
is the part of `A i` at distance `r ≤ |V|` from `T i`. The operators are observables; for a system
of sites every operator is. -/
noncomputable def shellInteraction [IsLocalNet 𝓡] [IsLocalExpectation 𝓡 𝓕 E]
    (hA : ∀ i, A i ∈ 𝓡 Finset.univ := by simp) :
    LocalInteraction 𝓡 fun k : ι × Fin (Fintype.card V + 1) ↦
      graphNeighborhood G (T k.1) (k.2 : ℕ) where
  term k := regionShell E G (T k.1) (A k.1) k.2
  mem k := regionShell_mem _ _ _ (hA k.1)

variable [IsLocalNet 𝓡] [IsLocalExpectation 𝓡 𝓕 E]

theorem shellInteraction_term (hA : ∀ i, A i ∈ 𝓡 Finset.univ)
    (k : ι × Fin (Fintype.card V + 1)) : (shellInteraction G T A hA).term k =
      regionShell E G (T k.1) (A k.1) k.2 := rfl

variable {G T A}

/-- The shells sum to the operators, if the localization errors tend to zero. -/
theorem hamiltonian_shellInteraction [Fintype ι] (hA : ∀ i, A i ∈ 𝓡 Finset.univ)
    {K : ι → ℝ} {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (h : ∀ i, ∀ l : ℕ, ‖A i - E (graphNeighborhood G (T i) l) (A i)‖ ≤
      K i * Real.exp (-(c * (l : ℝ) ^ α))) :
    (shellInteraction G T A hA).hamiltonian = ∑ i, A i := by
  rw [LocalInteraction.hamiltonian, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [shellInteraction_term]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ regionShell E G (T i) (A i) r), sum_regionShell]
  refine regionExpectation_graphNeighborhood_eq_self ?_ (h i) le_rfl
  rw [← mul_zero (K i)]
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp (((tendsto_rpow_atTop hα).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc)).const_mul (K i)

end Interaction

end ManyBody
