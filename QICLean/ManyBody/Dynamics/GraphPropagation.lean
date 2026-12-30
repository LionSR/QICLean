/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CommutatorRecursion
public import Mathlib.Combinatorics.SimpleGraph.Metric
import QICLean.ManyBody.Dynamics.WeightedCommutator
import QICLean.Algebra.Combinatorics.GateIncidence
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity.Finset

/-!
# Lieb–Robinson propagation in graph distance

For two local observables on disjoint supports, the estimate in
`norm_heisenberg_commutator_le_graphDistance_min` has the prefactor
`2 min(|S|, |Y|) / v_R` multiplying `exp(-μ n) (exp(2 v_R |b₀| exp(μR) |t|) - 1)`.
This keeps the derivative at zero independent of the largest interaction
size. Only the list of terms needs to be finite. The graph can be infinite.

Let the sites `V` carry a simple graph `G`, with extended path metric
`G.edist`, and let `H = ∑ₖ hₖ` be the Hamiltonian of an interaction with Hermitian
terms. The term `hₖ` is supported on a region `Tₖ` with anchor `aₖ ∈ Tₖ`, every
support has `G`-diameter at most `R` and at most `v_R` sites, and the interaction norms
meeting any site sum to at most `b₀`. Then for an operator `A` supported on
`Tᵢ` and an on-site operator `B_y`,
`‖[τ_t(A), B_y]‖ ≤ 2 e^{μR} ‖A‖ ‖B_y‖ exp(2 v_R b₀ e^{2μR} |t| - μ n)`
whenever `n ≤ d_G(aᵢ, y)` and `μ ≥ 0`. The constants involve only `R`, `v_R`,
`b₀` and `μ`; they do not depend on the number of sites, the local dimension,
or the shape of the graph. When `aᵢ` and `y` lie in different connected
components the commutator vanishes exactly.

This is the estimate `eq:quasilocal-lr` of OpenAI, *A two-dimensional area law
from a global spectral gap*, Lemma 4.1 (`lem:quasilocal-lr`,
`03-quasilocal.tex`, lines 52–116), for a general finite graph and a general
interaction family. The induced-graph specialization, with `b₀ = J μ_R` from
the one-term-per-support convention, is a separate statement. The proof
follows the commutator recursion `eq:quasilocal-lr-recursion` (lines 70–91);
instead of expanding interaction chains (lines 93–112), the iterated recursion
is summed with exponential weights through the
weighted Volterra comparison. The normalized weights in the proof use the
distance between supports and only use the anchor in the last step.
The vanishing at infinite distance (lines 63 and 113–114) is proved algebraically.

Independently formalized from the manuscript; no upstream Lean proof text is
reused. Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

For an arbitrary finite initial support `S`, the same recursion also gives
`‖[τ_t(A), B_y]‖ ≤ C |S| ‖A‖ ‖B_y‖ exp(v |t| - μ n)` when every site in `S`
is at distance at least `n` from `y`. One may take
`C = 2 + 4 |b₀| exp(2μR)` and `v = 2 v_R |b₀| exp(2μR) + 1`.
No diameter bound on `S` is required. This is the propagation estimate in the
TNLean one-dimensional note, Lemma `lem:LR`
(`gapped-2d-notes/one_dimensional_area_law_and_mps/part2a_mps_information.tex`, lines 267–309);
the chain and localization statements are separate specializations.
One may instead take the numerical prefactor `C = 4` and
velocity `v = 4 v_R |b₀| exp(2μR)`. The same constants also hold when the
second observable is supported on any finite set `Y`, provided every site of
`S` is at distance at least `n` from every site of `Y`. There is no `|Y|`
factor. This graph estimate is separate from identifying the chain velocity
and length pair in Hastings arXiv:0705.2024, eq. `lrb`, lines 96–112.

In the form of Hastings–Koma, arXiv:math-ph/0507008, Appendix A, Theorem A.2: let the support
`Tⱼ` have `G`-diameter at most `diamⱼ` and let `∑_{j ∋ x} |Tⱼ| ‖hⱼ‖ e^{μ diamⱼ} ≤ s` at every
site. If `S` and `Y` are disjoint and every site of `S` is at distance at least `n` from every
site of `Y`, then `‖[τ_t(A), B]‖ ≤ 2 |S| ‖A‖ ‖B‖ e^{-μ n} (e^{2s|t|} - 1)`. The bound vanishes
at `t = 0` and its velocity is `2s`. This follows by taking the weight
`|Z| e^{-μ min(n, d(Z, Y))}` on every region `Z`, including the empty set.
For the normalized estimate divide `|Z|` by `v_R`, using at least `1` where
`Z` intersects `Y`.

Moved from TNLean, `TNLean/Circuit/LiebRobinson/GraphPropagation.lean` at commit
`71c1185e9352a3b5237b37a6840640751da6ca2d`. Changes: an interaction `Φ : Interaction X T` on an
arbitrary system of sites in place of a family of terms on `ι → Fin q`; the supports, renamed
`T`, are regions `Finset V`; the time-reversed family is `-Φ`; the closed region for exact
vanishing is the part of the finite active set disconnected from the observed site.

The results hold for every observable net `𝓡` with field operators `𝓕`,
`ManyBody.IsObservableNet 𝓡 𝓕`: "supported on `S`" means `A ∈ 𝓡 S` for the evolved operator and
`B ∈ 𝓕 S` for the other one. An `Interaction X T` on a system of sites is the case
`𝓡 = 𝓕 = supportedOperators X`.

## Main results

* `ManyBody.norm_heisenberg_commutator_le_graphDistance`: the explicit
  graph-distance bound on an interaction support.
* `ManyBody.heisenbergCommutatorNorm_le_graphDistance`: the corresponding
  restricted commutator norm bound.
* `ManyBody.heisenbergCommutatorNorm_le_graphDistance_finset` and
  `ManyBody.norm_heisenberg_commutator_le_graphDistance_finset`: the bounds
  for arbitrary finite initial supports.
* `ManyBody.heisenbergCommutatorNorm_le_graphDistance_finsets_numeric` and
  `ManyBody.norm_heisenberg_commutator_le_graphDistance_finsets_numeric`: numerical-prefactor
  propagation between arbitrary finite supports, without a second-support cardinality factor.
* `ManyBody.heisenbergCommutatorNorm_le_graphDistance_of_disjoint` and
  `ManyBody.norm_heisenberg_commutator_le_graphDistance_of_disjoint`: the Hastings–Koma
  bound between disjoint finite supports.
* `ManyBody.heisenberg_commutator_eq_zero_of_forall_edist_eq_top`: exact
  commutation for an arbitrary initial support separated from the observed site.
* `ManyBody.heisenberg_commutator_eq_zero_of_edist_eq_top`: exact
  vanishing between different connected components.
* `ManyBody.exists_graph_lieb_robinson`: the bound with constants chosen
  before the graph and the interaction.
* `ManyBody.norm_heisenberg_commutator_le_graphDistance_inf`: decay `e^{-δ/2}` in the distance
  `δ` from an arbitrary finite support, zero at infinite distance, for supports with at most
  `R + 1` sites (TNLean one-dimensional note, Lemma `lem:LR`).
-/

@[expose] public section

open NormedSpace Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-! ### Truncated distance -/

private theorem toNat_min_natCast (n k : ℕ) : (min (n : ℕ∞) k).toNat = min n k := by
  rcases le_total n k with h | h
  · rw [min_eq_left (by exact_mod_cast h), min_eq_left h, ENat.toNat_natCast]
  · rw [min_eq_right (by exact_mod_cast h), min_eq_right h, ENat.toNat_natCast]

private theorem toNat_min_le_left (n : ℕ) (a : ℕ∞) : (min (n : ℕ∞) a).toNat ≤ n :=
  ENat.toNat_le_of_le_natCast (min_le_left _ _)

private theorem toNat_min_le_toNat_min_add (n r : ℕ) (a b : ℕ∞) (h : a ≤ b + r) :
    (min (n : ℕ∞) a).toNat ≤ (min (n : ℕ∞) b).toNat + r := by
  induction b using ENat.recTopCoe with
  | top =>
    have := toNat_min_le_left n a
    simp only [min_top_right, ENat.toNat_natCast]
    omega
  | coe m =>
    induction a using ENat.recTopCoe with
    | top => exact absurd h (by simp)
    | coe k =>
      have hk : k ≤ m + r := by exact_mod_cast h
      rw [toNat_min_natCast, toNat_min_natCast]
      omega

private theorem toNat_min_eq_of_le (n : ℕ) (a : ℕ∞) (h : (n : ℕ∞) ≤ a) :
    (min (n : ℕ∞) a).toNat = n := by
  rw [min_eq_left h, ENat.toNat_natCast]

variable {V n : Type*} [DecidableEq V] [Fintype n] [DecidableEq n]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕]

omit [DecidableEq V] in
/-- Distance to a finite set obeys the triangle bound, including the empty set. -/
private theorem edist_finset_inf_le_add (G : SimpleGraph V) (Y : Finset V)
    (x z : V) (r : ℕ) (h : G.edist x z ≤ r) :
    Y.inf (G.edist x) ≤ Y.inf (G.edist z) + r := by
  classical
  by_cases hY : Y.Nonempty
  · obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_inf Y hY (G.edist z)
    calc
      Y.inf (G.edist x) ≤ G.edist x y := Finset.inf_le hy
      _ ≤ G.edist x z + G.edist z y := G.edist_triangle
      _ ≤ r + G.edist z y := add_le_add h le_rfl
      _ = Y.inf (G.edist z) + r := by rw [heq, add_comm]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hY]

/-! ### The Hastings–Koma form -/

omit [DecidableEq V] in
/-- The distance from a set `Z` to `Y` exceeds the distance from a set `W` meeting `Z` by at
most the diameter of `W`. -/
private theorem inf_inf_edist_le_add (G : SimpleGraph V) (Y Z W : Finset V) (r : ℕ)
    (hW : ∀ x ∈ W, ∀ z ∈ W, G.edist x z ≤ r) (hZW : ¬Disjoint Z W) :
    Z.inf (fun z => Y.inf (G.edist z)) ≤ W.inf (fun z => Y.inf (G.edist z)) + r := by
  obtain ⟨z, hzZ, hzW⟩ := Finset.not_disjoint_iff.mp hZW
  obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf W ⟨z, hzW⟩ (fun z => Y.inf (G.edist z))
  rw [heq]
  exact (Finset.inf_le hzZ).trans (edist_finset_inf_le_add G Y z w r (hW z hzW w hw))

/-- **Propagation with arbitrary support weights.** Pay at least one unit
on each region meeting `Y`. Outside `Y` the weights may be zero. The
hypothesis is a sum over overlapping interaction terms, so no vertex degree
bound or finite-volume assumption on the graph is needed. -/
theorem heisenbergCommutatorNorm_le_graphDistance_weight
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (diam : κ → ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ diam k)
    (μ : ℝ) (hμ : 0 ≤ μ) (s : ℝ)
    (B : Matrix n n ℂ) (Y : Finset V) (hB : B ∈ 𝓕 Y)
    (u : Finset V → ℝ) (hu : ∀ Z, 0 ≤ u Z) (huY : ∀ Z, ¬Disjoint Z Y → 1 ≤ u Z)
    (hs : ∀ Z, ∑ j ∈ Finset.univ.filter (fun j ↦ ¬Disjoint (T j) Z),
      u (T j) * ‖Φ.term j‖ * Real.exp (μ * diam j) ≤ s * u Z)
    (S : Finset V) (n : ℕ) (hn : ∀ x ∈ S, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S t ≤
      heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S 0 +
        2 * ‖B‖ * u S * Real.exp (-(μ * n)) * (Real.exp (2 * s * |t|) - 1) := by
  let D (Z : Finset V) := (min (n : ℕ∞) (Z.inf fun z ↦ Y.inf (G.edist z))).toNat
  let w (Z : Finset V) := u Z * Real.exp (-(μ * D Z))
  have hb (Z : Finset V) : heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B Z 0 ≤ 2 * ‖B‖ * w Z := by
    by_cases hdis : Disjoint Z Y
    · rw [heisenbergCommutatorNorm_zero_of_disjoint _ _ _ _ hB hdis]
      exact mul_nonneg (by positivity) (mul_nonneg (hu Z) (Real.exp_pos _).le)
    obtain ⟨y, hyZ, hyY⟩ := Finset.not_disjoint_iff.mp hdis
    have hδ : (Z.inf fun z ↦ Y.inf (G.edist z)) = 0 := le_antisymm
      ((Finset.inf_le hyZ).trans ((Finset.inf_le hyY).trans (by simp))) bot_le
    refine (heisenbergCommutatorNorm_zero_le _ B Z).trans (le_mul_of_one_le_right
      (by positivity) ?_)
    simpa [w, D, hδ] using huY Z hdis
  have hrow (Z : Finset V) :
      ∑ j, (if Disjoint Z (T j) then 0 else ‖Φ.term j‖ * w (T j)) ≤ s * w Z := by
    calc
      _ ≤ (∑ j ∈ Finset.univ.filter (fun j ↦ ¬Disjoint (T j) Z),
          u (T j) * ‖Φ.term j‖ * Real.exp (μ * diam j)) * Real.exp (-(μ * D Z)) := by
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hd : Disjoint Z (T j)
        · rw [ite_eq_left hd, ite_eq_right (not_not.mpr hd.symm), zero_mul]
        rw [ite_eq_right hd, ite_eq_left (fun h ↦ hd h.symm)]
        have hD : D Z ≤ D (T j) + diam j :=
          toNat_min_le_toNat_min_add n (diam j) _ _
            (inf_inf_edist_le_add G Y Z (T j) (diam j) (hDiam j) hd)
        have hD' : (D Z : ℝ) ≤ D (T j) + diam j := by exact_mod_cast hD
        have hExp : Real.exp (-(μ * D (T j))) ≤
            Real.exp (μ * diam j) * Real.exp (-(μ * D Z)) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (hu (T j)))
          (norm_nonneg (Φ.term j))).trans_eq (by ring)
      _ ≤ (s * u Z) * Real.exp (-(μ * D Z)) :=
        mul_le_mul_of_nonneg_right (hs Z) (Real.exp_pos _).le
      _ = _ := mul_assoc _ _ _
  have hDS : D S = n := toNat_min_eq_of_le n _
    (Finset.le_inf fun x hx ↦ Finset.le_inf fun y hy ↦ hn x hx y hy)
  have h := heisenbergCommutatorNorm_le_of_weight Φ hHerm B w (by positivity) hb hrow S t
  simpa only [w, hDS, mul_assoc] using h

/-- Normalize the support weight by the maximum term size `v`. For regions
meeting `Y` the maximum with `1` is needed to cover the initial commutator.
For disjoint regions we keep the full gain `|S| / v`. -/
private theorem bound_normalized
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (v : ℕ) (hCard : ∀ k, (T k).card ≤ v)
    (b : ℝ) (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b)
    (B : Matrix n n ℂ) (Y : Finset V) (hB : B ∈ 𝓕 Y)
    (S : Finset V) (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ)
    (hn : ∀ x ∈ S, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S t ≤
      heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S 0 +
        2 * ‖B‖ * (if Disjoint S Y then (S.card : ℝ) / v else max 1 ((S.card : ℝ) / v)) *
        Real.exp (-(μ * n)) * (Real.exp (2 * v * |b| * Real.exp (μ * R) * |t|) - 1) := by
  let u (Z : Finset V) := if Disjoint Z Y then (Z.card : ℝ) / v else max 1 ((Z.card : ℝ) / v)
  have hu (Z : Finset V) : 0 ≤ u Z := by unfold u; split <;> positivity
  have hbase (Z : Finset V) : Z.card / (v : ℝ) ≤ u Z := by
    unfold u
    split
    · exact le_rfl
    · exact le_max_right _ _
  have huY (Z : Finset V) (h : ¬Disjoint Z Y) : 1 ≤ u Z := by
    rw [show u Z = max 1 ((Z.card : ℝ) / v) by simp [u, h]]
    exact le_max_left _ _
  have hT (j : κ) : u (T j) ≤ (v : ℝ) / v := by
    have h := div_le_div_of_nonneg_right
      (show ((T j).card : ℝ) ≤ v by exact_mod_cast hCard j) (Nat.cast_nonneg (α := ℝ) v)
    unfold u
    split_ifs with hd
    · exact h
    obtain ⟨x, hx, -⟩ := Finset.not_disjoint_iff.mp hd
    have hv : 0 < (v : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).trans_le (hCard j)
    exact max_le (div_self hv.ne').ge h
  have hs (Z : Finset V) : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬Disjoint (T j) Z),
      u (T j) * ‖Φ.term j‖ * Real.exp (μ * R) ≤ (v * |b| * Real.exp (μ * R)) * u Z := by
    rw [← Finset.sum_mul]
    have hsum := Finset.sum_filter_not_disjoint_le T (fun j ↦ norm_nonneg (Φ.term j))
      (fun x ↦ (hBudget x).trans (le_abs_self _)) Z
    calc
      _ ≤ ((v : ℝ) / v * (|b| * Z.card)) * Real.exp (μ * R) := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_
          (mul_le_mul_of_nonneg_left hsum (show 0 ≤ (v : ℝ) / v by positivity))) (Real.exp_pos _).le
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hT j) (norm_nonneg _)
      _ = v * |b| * Real.exp (μ * R) * (Z.card / (v : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbase Z) (by positivity)
  simpa only [u, mul_assoc] using heisenbergCommutatorNorm_le_graphDistance_weight
    G Φ hHerm (fun _ ↦ R) hDiam μ hμ _ B Y hB u hu huY hs S n hn t

/-- **The Lieb–Robinson bound in Hastings–Koma form.** Let the terms `hⱼ` of a Hermitian
interaction be supported on `Tⱼ`, with `G`-diameter at most `diamⱼ`, and let
`∑_{j ∋ x} |Tⱼ| ‖hⱼ‖ e^{μ diamⱼ} ≤ s` at every site `x`. For an observable `B` supported on
`Y`, an initial region `S` disjoint from `Y` at graph distance at least `n`, and `μ ≥ 0`,
the restricted commutator norm is at most `2 ‖B‖ |S| e^{-μ n} (e^{2 s |t|} - 1)`. The bound
vanishes at `t = 0`.

Source: Hastings–Koma, arXiv:math-ph/0507008, Appendix A, Theorem A.2, for a finite graph;
the velocity is `2 s`. -/
theorem heisenbergCommutatorNorm_le_graphDistance_of_disjoint
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (diam : κ → ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ diam k)
    (μ : ℝ) (hμ : 0 ≤ μ) (s : ℝ)
    (hs : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j),
      (T j).card * ‖Φ.term j‖ * Real.exp (μ * diam j) ≤ s)
    (B : Matrix n n ℂ) (Y : Finset V) (hB : B ∈ 𝓕 Y)
    (S : Finset V) (hSY : Disjoint S Y) (n : ℕ)
    (hn : ∀ x ∈ S, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S t ≤
      2 * ‖B‖ * S.card * Real.exp (-(μ * n)) * (Real.exp (2 * s * |t|) - 1) := by
  have h := heisenbergCommutatorNorm_le_graphDistance_weight G Φ hHerm diam hDiam μ hμ s B Y
    hB (fun Z ↦ Z.card) (fun _ ↦ Nat.cast_nonneg _) (fun Z hd ↦ by
      obtain ⟨x, hx, -⟩ := Finset.not_disjoint_iff.mp hd
      exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩)
    (Finset.sum_filter_not_disjoint_le T (fun _ ↦ by positivity) hs) S n hn t
  rwa [heisenbergCommutatorNorm_zero_of_disjoint _ _ _ _ hB hSY, zero_add] at h

/-- **The Lieb–Robinson bound in Hastings–Koma form**, for observables: with the hypotheses
of `heisenbergCommutatorNorm_le_graphDistance_of_disjoint`, an operator `A` supported on `S`
satisfies `‖[τ_t(A), B]‖ ≤ 2 |S| ‖A‖ ‖B‖ e^{-μ n} (e^{2 s |t|} - 1)`.

Source: Hastings–Koma, arXiv:math-ph/0507008, Appendix A, Theorem A.2, for a finite
graph. -/
theorem norm_heisenberg_commutator_le_graphDistance_of_disjoint
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (diam : κ → ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ diam k)
    (μ : ℝ) (hμ : 0 ≤ μ) (s : ℝ)
    (hs : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j),
      (T j).card * ‖Φ.term j‖ * Real.exp (μ * diam j) ≤ s)
    (S : Finset V) {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 S) (Y : Finset V) (hB : B ∈ 𝓕 Y)
    (hSY : Disjoint S Y) (n : ℕ)
    (hn : ∀ x ∈ S, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B -
        B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * S.card * ‖A‖ * ‖B‖ * Real.exp (-(μ * n)) * (Real.exp (2 * s * |t|) - 1) := by
  calc
    _ ≤ heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S t * ‖A‖ :=
      norm_heisenberg_commutator_le_heisenbergCommutatorNorm _ B _ t hA
    _ ≤ (2 * ‖B‖ * S.card * Real.exp (-(μ * n)) * (Real.exp (2 * s * |t|) - 1)) * ‖A‖ :=
      mul_le_mul_of_nonneg_right
        (heisenbergCommutatorNorm_le_graphDistance_of_disjoint G Φ hHerm diam hDiam μ hμ s hs
          B Y hB S hSY n hn t) (norm_nonneg A)
    _ = _ := by ring

/-- **Normalized bound for finite supports.** When the first region is
no larger than an interaction support the prefactor is just `2 ‖B‖`,
independent of the number of sites in either observable. -/
theorem heisenbergCommutatorNorm_le_graphDistance_normalized
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR)
    (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j), ‖Φ.term j‖ ≤ b₀)
    (B : Matrix n n ℂ) (Y : Finset V)
    (hB : B ∈ 𝓕 Y)
    (S : Finset V) (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ)
    (hn : ∀ x ∈ S, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S t ≤
      2 * ‖B‖ * max 1 (S.card / (vR : ℝ)) *
        Real.exp (2 * vR * |b₀| * Real.exp (μ * R) * |t| - μ * n) := by
  have h := bound_normalized G Φ hHerm R hDiam vR hCard b₀ hBudget B Y hB S μ hμ n hn t
  let M := max 1 (S.card / (vR : ℝ))
  have he : heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S 0 ≤
      2 * ‖B‖ * M * Real.exp (-(μ * n)) := by
    by_cases hd : Disjoint S Y
    · rw [heisenbergCommutatorNorm_zero_of_disjoint _ _ _ _ hB hd]
      unfold M
      positivity
    obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.mp hd
    have hn0 : n = 0 := by simpa using hn x hx x hy
    rw [hn0, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact (heisenbergCommutatorNorm_zero_le _ B _).trans
      (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  have hw : (if Disjoint S Y then (S.card : ℝ) / vR else M) ≤ M := by
    split
    · exact le_max_right _ _
    · exact le_rfl
  refine h.trans ((add_le_add he (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity))
      (Real.exp_pos _).le) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))))).trans_eq ?_)
  rw [sub_eq_add_neg (_ * |t|), Real.exp_add]
  dsimp only [M]
  ring

/-- **Small separated observables.** The prefactor improves from `2 |S|`
to `2 |S| / v_R`, at the same velocity. If `v_R = 0` the right hand side
is zero, as all terms have empty support. -/
theorem norm_heisenberg_commutator_le_graphDistance_normalized_of_disjoint
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR)
    (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j), ‖Φ.term j‖ ≤ b₀)
    (S : Finset V) {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 S) (Y : Finset V)
    (hB : B ∈ 𝓕 Y)
    (hSY : Disjoint S Y) (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ)
    (hn : ∀ x ∈ S, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B -
        B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * ‖A‖ * ‖B‖ * (S.card / (vR : ℝ)) * Real.exp (-(μ * n)) *
        (Real.exp (2 * vR * |b₀| * Real.exp (μ * R) * |t|) - 1) := by
  have h := bound_normalized G Φ hHerm R hDiam vR hCard b₀ hBudget B Y hB S μ hμ n hn t
  rw [heisenbergCommutatorNorm_zero_of_disjoint _ _ _ _ hB hSY, zero_add, ite_eq_left hSY] at h
  refine (norm_heisenberg_commutator_le_heisenbergCommutatorNorm _ B _ t hA).trans
    ((mul_le_mul_of_nonneg_right h (norm_nonneg A)).trans_eq ?_)
  ring

omit [IsObservableNet 𝓡 𝓕] in
/-- **Symmetric, normalized Lieb–Robinson estimate.** For two observables
from the same local net, charge the smaller of the two supports. The leading
coefficient of `|t|` is independent of the maximum number of sites in a term. -/
theorem norm_heisenberg_commutator_le_graphDistance_min [IsLocalNet 𝓡]
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (v : ℕ) (hCard : ∀ k, (T k).card ≤ v)
    (b : ℝ) (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b)
    (S : Finset V) {A B : Matrix n n ℂ} (hA : A ∈ 𝓡 S) (Y : Finset V) (hB : B ∈ 𝓡 Y)
    (hSY : Disjoint S Y) (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ)
    (hn : ∀ x ∈ S, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B -
        B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * ‖A‖ * ‖B‖ * ((min S.card Y.card : ℕ) / (v : ℝ)) * Real.exp (-(μ * n)) *
        (Real.exp (2 * v * |b| * Real.exp (μ * R) * |t|) - 1) := by
  let : IsObservableNet 𝓡 𝓡 := { ‹IsLocalNet 𝓡› with
    commute_field := fun _ _ h _ hA _ hB ↦ IsLocalNet.commute_of_disjoint h hA hB }
  rcases le_total S.card Y.card with h | h
  · rw [min_eq_left h]
    exact norm_heisenberg_commutator_le_graphDistance_normalized_of_disjoint
      G Φ hHerm R hDiam v hCard b hBudget S hA Y hB hSY μ hμ n hn t
  rw [min_eq_right h, norm_commutator_heisenbergEvolution_neg
    (LocalInteraction.isHermitian_hamiltonian hHerm), mul_right_comm 2 ‖A‖]
  have hn' (x : V) (hx : x ∈ Y) (y : V) (hy : y ∈ S) : (n : ℕ∞) ≤ G.edist x y := by
    rw [SimpleGraph.edist_comm]
    exact hn y hy x hx
  simpa only [abs_neg] using norm_heisenberg_commutator_le_graphDistance_normalized_of_disjoint
    G Φ hHerm R hDiam v hCard b hBudget Y hB S hA hSY.symm μ hμ n hn' (-t)


/-- The restricted commutator norm on an interaction support satisfies the
graph-distance estimate at every real time. Source: OpenAI, *A two-dimensional
area law from a global spectral gap*, Lemma 4.1, `eq:quasilocal-lr`
(`03-quasilocal.tex`, lines 52–116). -/
theorem heisenbergCommutatorNorm_le_graphDistance
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR)
    (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j), ‖Φ.term j‖ ≤ b₀)
    (B : Matrix n n ℂ) (y : V)
    (hB : B ∈ 𝓕 ({y} : Finset V))
    (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ) {i : κ} {a : V} (ha : a ∈ T i) (hn : (n : ℕ∞) ≤ G.edist a y)
    (t : ℝ) :
    heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B (T i) t ≤
      2 * ‖B‖ * Real.exp (μ * R) * Real.exp (-(μ * n)) *
        Real.exp (2 * vR * b₀ * Real.exp (2 * μ * R) * |t|) := by
  have hb₀ : 0 ≤ b₀ :=
    (Finset.sum_nonneg fun j _ => norm_nonneg (Φ.term j)).trans (hBudget y)
  -- Every site of `T i` is at distance at least `n - R` from `y`.
  have hdist : ∀ x ∈ T i, ∀ z ∈ ({y} : Finset V), ((n - R : ℕ) : ℕ∞) ≤ G.edist x z := by
    intro x hx z hz
    rw [Finset.mem_singleton.mp hz, ENat.natCast_sub]
    exact tsub_le_iff_left.mpr
      (hn.trans (G.edist_triangle.trans (add_le_add_left (hDiam i a ha x hx) _)))
  have hmain : heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B (T i) t ≤
      2 * ‖B‖ * Real.exp (-(μ * (n - R : ℕ))) *
        Real.exp (2 * vR * b₀ * Real.exp (μ * R) * |t|) := by
    have hv : 0 < (vR : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩).trans_le (hCard i)
    have hq : (T i).card / (vR : ℝ) ≤ 1 :=
      (div_le_one hv).mpr (by exact_mod_cast hCard i)
    have h := heisenbergCommutatorNorm_le_graphDistance_normalized G Φ hHerm R hDiam vR hCard
      b₀ hBudget B {y} hB (T i) μ hμ _ hdist t
    rw [abs_of_nonneg hb₀, max_eq_left hq, mul_one, sub_eq_add_neg, Real.exp_add] at h
    exact h.trans_eq (by ring)
  refine hmain.trans ?_
  rw [mul_assoc (2 * ‖B‖) (Real.exp (μ * R)), ← Real.exp_add]
  have hn' : (n : ℝ) ≤ (n - R : ℕ) + R := by exact_mod_cast le_tsub_add
  have hR : μ * R ≤ 2 * μ * R := by nlinarith only [mul_nonneg hμ (Nat.cast_nonneg (α := ℝ) R)]
  gcongr
  nlinarith only [mul_le_mul_of_nonneg_left hn' hμ]

/-- Uniform estimate with a prefactor linear in the first support. -/
private theorem heisenbergCommutatorNorm_le_graphDistance_uniform
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR)
    (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j), ‖Φ.term j‖ ≤ b₀)
    (B : Matrix n n ℂ) (Y : Finset V)
    (hB : B ∈ 𝓕 Y)
    (S : Finset V) (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ)
    (hn : ∀ x ∈ S, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S t ≤
      2 * (S.card : ℝ) * ‖B‖ *
        Real.exp (2 * vR * |b₀| * Real.exp (μ * R) * |t| - μ * n) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h := bound_normalized G Φ hHerm R hDiam vR hCard b₀ hBudget B Y hB ∅ μ hμ n hn t
    rw [heisenbergCommutatorNorm_zero_of_disjoint _ _ _ _ hB (Finset.disjoint_empty_left _)] at h
    simpa using h
  have hq : S.card / (vR : ℝ) ≤ S.card := by
    rcases vR.eq_zero_or_pos with hz | hp
    · simp [hz]
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp)
  have h := heisenbergCommutatorNorm_le_graphDistance_normalized G Φ hHerm R hDiam vR hCard
    b₀ hBudget B Y hB S μ hμ n hn t
  refine h.trans ?_
  rw [mul_right_comm 2 ‖B‖]
  have hm := max_le (show 1 ≤ (S.card : ℝ) by exact_mod_cast Finset.card_pos.mpr hS) hq
  gcongr

/-- Enlarging the prefactor and the exponent enlarges the bound. -/
private theorem two_mul_exp_le {c C x x' : ℝ} (hc : 0 ≤ c) (hC : 2 ≤ C) (hx : x ≤ x') :
    2 * c * Real.exp x ≤ C * c * Real.exp x' :=
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hc) (Real.exp_pos x').le)

/-- Graph-distance propagation from an arbitrary finite support. The prefactor
is linear in its cardinality, with no bound on its diameter. Source: TNLean
one-dimensional note, Lemma `lem:LR` (`part2a_mps_information.tex`, lines 267–309).
It follows from `heisenbergCommutatorNorm_le_graphDistance_of_disjoint`. -/
theorem heisenbergCommutatorNorm_le_graphDistance_finset
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR)
    (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j), ‖Φ.term j‖ ≤ b₀)
    (B : Matrix n n ℂ) (y : V)
    (hB : B ∈ 𝓕 ({y} : Finset V))
    (S : Finset V) (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ)
    (hn : ∀ x ∈ S, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S t ≤
      (2 + 4 * |b₀| * Real.exp (2 * μ * R)) * (S.card : ℝ) * ‖B‖ *
        Real.exp ((2 * vR * |b₀| * Real.exp (2 * μ * R) + 1) * |t| - μ * n) := by
  have hR : Real.exp (μ * R) ≤ Real.exp (2 * μ * R) :=
    Real.exp_le_exp.mpr (by linarith [mul_nonneg hμ (Nat.cast_nonneg R)])
  have hk : 2 * vR * |b₀| * Real.exp (μ * R) * |t| ≤
      2 * vR * |b₀| * Real.exp (2 * μ * R) * |t| := by
    calc
      _ = (2 * vR * |b₀| * |t|) * Real.exp (μ * R) := by ring
      _ ≤ (2 * vR * |b₀| * |t|) * Real.exp (2 * μ * R) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by ring
  refine (heisenbergCommutatorNorm_le_graphDistance_uniform G Φ hHerm R hDiam vR hCard b₀
    hBudget B {y} hB S μ hμ n (by simpa using hn) t).trans ?_
  have := two_mul_exp_le (c := (S.card : ℝ) * ‖B‖) (C := 2 + 4 * |b₀| * Real.exp (2 * μ * R))
    (x := 2 * vR * |b₀| * Real.exp (μ * R) * |t| - μ * n)
    (x' := (2 * vR * |b₀| * Real.exp (2 * μ * R) + 1) * |t| - μ * n) (by positivity)
    (by nlinarith [abs_nonneg b₀, Real.exp_pos (2 * μ * R)])
    (by linarith [hk, abs_nonneg t])
  simpa only [mul_assoc] using this

/-- The graph-distance commutator bound for an observable supported on any
finite set, with a prefactor linear in its cardinality and constants independent
of its diameter. Source: TNLean one-dimensional note, Lemma `lem:LR`
(`part2a_mps_information.tex`, lines 267–309). -/
theorem norm_heisenberg_commutator_le_graphDistance_finset
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR)
    (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j), ‖Φ.term j‖ ≤ b₀)
    (S : Finset V) {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 S) (y : V)
    (hB : B ∈ 𝓕 ({y} : Finset V))
    (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ)
    (hn : ∀ x ∈ S, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B -
        B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      (2 + 4 * |b₀| * Real.exp (2 * μ * R)) * (S.card : ℝ) * ‖A‖ * ‖B‖ *
        Real.exp ((2 * vR * |b₀| * Real.exp (2 * μ * R) + 1) * |t| - μ * n) := by
  calc
    _ ≤ heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S t * ‖A‖ :=
      norm_heisenberg_commutator_le_heisenbergCommutatorNorm _ B _ t hA
    _ ≤ ((2 + 4 * |b₀| * Real.exp (2 * μ * R)) * (S.card : ℝ) * ‖B‖ *
        Real.exp ((2 * vR * |b₀| * Real.exp (2 * μ * R) + 1) * |t| - μ * n)) * ‖A‖ :=
      mul_le_mul_of_nonneg_right
        (heisenbergCommutatorNorm_le_graphDistance_finset G Φ hHerm
          R hDiam vR hCard b₀ hBudget B y hB S μ hμ n hn t) (norm_nonneg A)
    _ = _ := by ring

/-- Propagation between arbitrary finite supports with numerical prefactor `4`.
The distance hypothesis is pairwise between the two supports; no cardinality factor
for the second support is needed. Source: Hastings arXiv:0705.2024v4, eq. `lrb`, lines 96–112;
this is the finite-graph propagation estimate, not the chain source-pair identification.
It follows from `heisenbergCommutatorNorm_le_graphDistance_of_disjoint`. -/
theorem heisenbergCommutatorNorm_le_graphDistance_finsets_numeric
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR)
    (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j), ‖Φ.term j‖ ≤ b₀)
    (B : Matrix n n ℂ) (Y : Finset V)
    (hB : B ∈ 𝓕 Y)
    (S : Finset V) (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ)
    (hn : ∀ x ∈ S, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S t ≤
      4 * (S.card : ℝ) * ‖B‖ *
        Real.exp ((4 * vR * |b₀| * Real.exp (2 * μ * R)) * |t| - μ * n) := by
  have hR : Real.exp (μ * R) ≤ Real.exp (2 * μ * R) :=
    Real.exp_le_exp.mpr (by linarith [mul_nonneg hμ (Nat.cast_nonneg R)])
  have hk : 2 * vR * |b₀| * Real.exp (μ * R) * |t| ≤
      2 * vR * |b₀| * Real.exp (2 * μ * R) * |t| := by
    calc
      _ = (2 * vR * |b₀| * |t|) * Real.exp (μ * R) := by ring
      _ ≤ (2 * vR * |b₀| * |t|) * Real.exp (2 * μ * R) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by ring
  refine (heisenbergCommutatorNorm_le_graphDistance_uniform G Φ hHerm R hDiam vR hCard b₀
    hBudget B Y hB S μ hμ n hn t).trans ?_
  have := two_mul_exp_le (c := (S.card : ℝ) * ‖B‖) (C := 4)
    (x := 2 * vR * |b₀| * Real.exp (μ * R) * |t| - μ * n)
    (x' := (4 * vR * |b₀| * Real.exp (2 * μ * R)) * |t| - μ * n) (by positivity) (by norm_num)
    (by linarith [hk,
      show 0 ≤ 2 * (vR : ℝ) * |b₀| * Real.exp (2 * μ * R) * |t| by positivity])
  simpa only [mul_assoc] using this

/-- The observable form of finite-support propagation with numerical prefactor `4`.
Source: Hastings arXiv:0705.2024v4, eq. `lrb`, lines 96–112. Both supports may be empty;
this graph estimate does not identify the source's chain velocity and length pair. The
single-site bound summed over `Y`,
`ManyBody.norm_commutator_heisenbergEvolution_le_graphDistance_finset`, has the factor `|Y|` and
the smaller rate `2 v_R |b₀| e^{2μR} + 1` in place of `4 v_R |b₀| e^{2μR}`; neither implies the
other. -/
theorem norm_heisenberg_commutator_le_graphDistance_finsets_numeric
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR)
    (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j), ‖Φ.term j‖ ≤ b₀)
    (S : Finset V) {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 S) (Y : Finset V)
    (hB : B ∈ 𝓕 Y)
    (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ)
    (hn : ∀ x ∈ S, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B -
        B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      4 * (S.card : ℝ) * ‖A‖ * ‖B‖ *
        Real.exp ((4 * vR * |b₀| * Real.exp (2 * μ * R)) * |t| - μ * n) := by
  calc
    _ ≤ heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S t * ‖A‖ :=
      norm_heisenberg_commutator_le_heisenbergCommutatorNorm _ B _ t hA
    _ ≤ (4 * (S.card : ℝ) * ‖B‖ *
        Real.exp ((4 * vR * |b₀| * Real.exp (2 * μ * R)) * |t| - μ * n)) * ‖A‖ :=
      mul_le_mul_of_nonneg_right
        (heisenbergCommutatorNorm_le_graphDistance_finsets_numeric G Φ hHerm
          R hDiam vR hCard b₀ hBudget B Y hB S μ hμ n hn t) (norm_nonneg A)
    _ = _ := by ring

/-- **Graph-distance propagation**, explicit form. For an interaction family
on a finite graph with support diameter at most `R`, at most `v_R` sites per
support, and per-site interaction budget `b₀`, an operator `A` acting on the
support `T i` and an on-site operator `B` at `y` satisfy
`‖[τ_t(A), B]‖ ≤ 2 e^{μR} ‖A‖ ‖B‖ exp(2 v_R b₀ e^{2μR} |t| - μ n)` for every
`μ ≥ 0`, every anchor `a ∈ T i` and every `n ≤ d_G(a, y)`.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
Lemma 4.1, `eq:quasilocal-lr` (`03-quasilocal.tex`, lines 52–116), stated for a
general finite graph and a general bounded-range interaction family. -/
theorem norm_heisenberg_commutator_le_graphDistance
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR)
    (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j), ‖Φ.term j‖ ≤ b₀)
    {i : κ} {a : V} (ha : a ∈ T i) {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 (T i)) (y : V)
    (hB : B ∈ 𝓕 ({y} : Finset V))
    (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ) (hn : (n : ℕ∞) ≤ G.edist a y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B -
        B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * Real.exp (μ * R) * ‖A‖ * ‖B‖ *
        Real.exp (2 * vR * b₀ * Real.exp (2 * μ * R) * |t| - μ * n) := by
  have hNorm := heisenbergCommutatorNorm_le_graphDistance G Φ hHerm
    R hDiam vR hCard b₀ hBudget B y hB μ hμ n ha hn t
  calc
    _ ≤ heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B (T i) t * ‖A‖ :=
      norm_heisenberg_commutator_le_heisenbergCommutatorNorm _ B _ t hA
    _ ≤ (2 * ‖B‖ * Real.exp (μ * R) * Real.exp (-(μ * n)) *
        Real.exp (2 * vR * b₀ * Real.exp (2 * μ * R) * |t|)) * ‖A‖ :=
      mul_le_mul_of_nonneg_right hNorm (norm_nonneg A)
    _ = _ := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring

omit [DecidableEq V] in
/-- Exact commutation when every initial site is at infinite graph distance from `y`.
This is the disconnected-domain extension of the TNLean one-dimensional note,
`part2a_mps_information.tex`, Lemma `lem:LR`, lines 267–309; the closed-region argument
is the exact-vanishing step of OpenAI, *A two-dimensional area law from a global
spectral gap*, Lemma 4.1, `03-quasilocal.tex`, lines 63 and 113–114. -/
theorem heisenberg_commutator_eq_zero_of_forall_edist_eq_top
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (S : Finset V) {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 S) (y : V)
    (hB : B ∈ 𝓕 ({y} : Finset V))
    (hy : ∀ x ∈ S, G.edist x y = ⊤) (t : ℝ) :
    heisenbergEvolution Φ.hamiltonian t A * B -
      B * heisenbergEvolution Φ.hamiltonian t A = 0 := by
  classical
  let L := S ∪ Finset.univ.biUnion T
  let C : Finset V := L.filter fun x ↦ ¬G.Reachable x y
  have hReach : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.Reachable x z :=
    fun k x hx z hz ↦ SimpleGraph.reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top R) (hDiam k x hx z hz))
  have hClosed (k : κ) : T k ⊆ C ∨ Disjoint (T k) C :=
    (Classical.em (∃ x ∈ T k, G.Reachable x y)).elim
      (fun ⟨x, hx, hxy⟩ ↦ Or.inr (Finset.disjoint_left.mpr fun z hz hzC ↦
        (Finset.mem_filter.mp hzC).2 ((hReach k z hz x hx).trans hxy)))
      (fun hk ↦ Or.inl fun z hz ↦
        Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hz⟩), fun hzy ↦ hk ⟨z, hz, hzy⟩⟩)
  have hSC : S ⊆ C := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hx, fun hxy ↦
    (SimpleGraph.edist_ne_top_iff_reachable.mpr hxy) (hy x hx)⟩
  have hCy : Disjoint C ({y} : Finset V) :=
    Finset.disjoint_singleton_right.mpr fun hyC ↦
      (Finset.mem_filter.mp hyC).2 (SimpleGraph.Reachable.refl y)
  exact sub_eq_zero.mpr (commute_heisenbergEvolution_of_closed Φ C {y} hClosed hCy
    (IsLocalNet.mono hSC hA) hB t).eq

omit [DecidableEq V] in
/-- **Exact vanishing at infinite graph distance.** If the anchor of the
support of `A` and the site `y` lie in different connected components of the
graph, then `τ_t(A)` commutes with every on-site operator at `y`, for all
times. Only the finiteness of the support diameters is used.

Source: OpenAI area law, Lemma 4.1: "The commutator is zero when
`d_Λ(a_i, y) = ∞`" (`03-quasilocal.tex`, lines 63 and 113–114). -/
theorem heisenberg_commutator_eq_zero_of_edist_eq_top
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    {i : κ} {a : V} (ha : a ∈ T i) {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 (T i)) (y : V)
    (hB : B ∈ 𝓕 ({y} : Finset V))
    (hy : G.edist a y = ⊤) (t : ℝ) :
    heisenbergEvolution Φ.hamiltonian t A * B -
      B * heisenbergEvolution Φ.hamiltonian t A = 0 := by
  have hNo (x : V) (hx : x ∈ T i) : G.edist x y = ⊤ := by
    by_contra hxy
    have hax : G.Reachable a x := SimpleGraph.reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top R) (hDiam i a ha x hx))
    exact (SimpleGraph.edist_ne_top_iff_reachable.mpr
      (hax.trans (SimpleGraph.reachable_of_edist_ne_top hxy))) hy
  exact heisenberg_commutator_eq_zero_of_forall_edist_eq_top
    G Φ R hDiam (T i) hA y hB hNo t

/-- **Graph-distance propagation with constants fixed in advance.** For given
support diameter `R`, support size `v_R` and per-site budget `b₀`, there are
positive constants `C, v, c` such that for every finite graph, every
Hermitian interaction family with these bounds, every support `T i` with
anchor `a ∈ T i`, every `A` acting on `T i`, every site `y`, every on-site `B` at
`y`, and every time `t`: `‖[τ_t(A), B]‖ ≤ C ‖A‖ ‖B‖ e^{v|t| - c n}` for every
`n ≤ d_G(a, y)`, and the commutator vanishes when `d_G(a, y) = ∞`.

Source: OpenAI area law, Lemma 4.1 (`03-quasilocal.tex`, lines 52–64), with the
constants independent of the domain as stated at lines 38–40. -/
theorem exists_graph_lieb_robinson (R vR : ℕ) (b₀ : ℝ) :
    ∃ C v c : ℝ, 0 < C ∧ 0 < v ∧ 0 < c ∧
      ∀ {V n : Type*} [DecidableEq V] [Fintype n] [DecidableEq n]
        {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕]
        {κ : Type*} [Fintype κ] {T : κ → Finset V}
        (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T),
        (∀ k, (Φ.term k).IsHermitian) →
        (∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R) →
        (∀ k, (T k).card ≤ vR) →
        (∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j), ‖Φ.term j‖ ≤ b₀) →
        ∀ (i : κ), ∀ a ∈ T i, ∀ A B : Matrix n n ℂ,
        A ∈ 𝓡 (T i) → ∀ y : V,
        B ∈ 𝓕 ({y} : Finset V) → ∀ t : ℝ,
        (∀ n : ℕ, (n : ℕ∞) ≤ G.edist a y →
          ‖heisenbergEvolution Φ.hamiltonian t A * B -
              B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
            C * ‖A‖ * ‖B‖ * Real.exp (v * |t| - c * n)) ∧
        (G.edist a y = ⊤ →
          heisenbergEvolution Φ.hamiltonian t A * B -
            B * heisenbergEvolution Φ.hamiltonian t A = 0) := by
  refine ⟨2 * Real.exp R, 2 * vR * |b₀| * Real.exp (2 * R) + 1, 1, by positivity,
    by positivity, one_pos, ?_⟩
  intro V n _ _ _ 𝓡 𝓕 _ κ _ T G Φ hHerm hDiam hCard hBudget i a ha A B hA y hB t
  refine ⟨fun n hn => ?_, fun hy =>
    heisenberg_commutator_eq_zero_of_edist_eq_top G Φ R hDiam ha hA y hB hy t⟩
  have hBound := norm_heisenberg_commutator_le_graphDistance G Φ hHerm R
    hDiam vR hCard b₀ hBudget ha hA y hB 1 zero_le_one n hn t
  refine hBound.trans ?_
  have hexp : 2 * vR * b₀ * Real.exp (2 * 1 * R) * |t| - 1 * n ≤
      (2 * vR * |b₀| * Real.exp (2 * R) + 1) * |t| - 1 * n := by
    have h1 : b₀ ≤ |b₀| := le_abs_self b₀
    have h2 : 0 ≤ (vR : ℝ) * Real.exp (2 * R) * |t| := by positivity
    have h3 := abs_nonneg t
    simp only [mul_one]
    nlinarith only [h1, h2, h3]
  simp only [one_mul] at hexp ⊢
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

/-- **Propagation with decay exponent one half.** Let the supports have graph diameter at most
`R` and at most `R + 1` sites. For `A` supported on a finite set `S`, an on-site `B` at `y`, and
`δ = min_{x ∈ S} d_G(x, y)` (with `min ∅ = ∞`),
`‖[τ_t(A), B]‖ ≤ C₀ |S| ‖A‖ ‖B‖ e^{v|t|} e^{-δ/2}` with `e^{-∞/2} = 0`, where
`C₀ = 2 + 4 |b₀| e^{2R}` and `v = 2 (R + 1) |b₀| e^{2R} + 1`. TNLean one-dimensional note,
`part2a_mps_information.tex`, Lemma `lem:LR`, lines 260–273; at infinite distance the commutator
vanishes by the closed-region argument of OpenAI, *A two-dimensional area law from a global
spectral gap*, Lemma 4.1 (`03-quasilocal.tex`, lines 63 and 113–114).

Moved from TNLean, `TNLean/MPS/AreaLaw/LiebRobinson.lean` at commit `414a18fb88`, with the
interaction `Φ` in place of the family of terms `h` and their supports. -/
theorem norm_heisenberg_commutator_le_graphDistance_inf
    {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (hCard : ∀ k, (T k).card ≤ R + 1)
    (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j), ‖Φ.term j‖ ≤ b₀)
    (S : Finset V) {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 S) (y : V)
    (hB : B ∈ 𝓕 ({y} : Finset V)) (t : ℝ) :
    let δ : ℕ∞ := S.inf (fun x ↦ G.edist x y)
    ‖heisenbergEvolution Φ.hamiltonian t A * B -
        B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      (2 + 4 * |b₀| * Real.exp (2 * R)) * (S.card : ℝ) * ‖A‖ * ‖B‖ *
        Real.exp ((2 * (R + 1) * |b₀| * Real.exp (2 * R) + 1) * |t|) *
        (if δ = ⊤ then 0 else Real.exp (-((δ.toNat : ℝ) / 2))) := by
  classical
  dsimp only
  set δ := S.inf (fun x ↦ G.edist x y)
  by_cases hδ : δ = ⊤
  · have hComm := heisenberg_commutator_eq_zero_of_forall_edist_eq_top
      G Φ R hDiam S hA y hB
      (fun x hx ↦ top_unique (hδ ▸ (Finset.inf_le hx : δ ≤ G.edist x y))) t
    simp only [hComm, norm_zero, ite_eq_left hδ, mul_zero, le_refl]
  have hGraph := norm_heisenberg_commutator_le_graphDistance_finset
    G Φ hHerm R hDiam (R + 1) hCard
    b₀ hBudget S hA y hB 1 (by norm_num) δ.toNat
    (fun x hx ↦ (ENat.natCast_toNat_le_self δ).trans (Finset.inf_le hx)) t
  simp only [mul_one, one_mul, Nat.cast_add, Nat.cast_one, ite_eq_right hδ] at hGraph ⊢
  have hDecay :
      Real.exp ((2 * (R + 1) * |b₀| * Real.exp (2 * R) + 1) * |t| - (δ.toNat : ℝ)) ≤
        Real.exp ((2 * (R + 1) * |b₀| * Real.exp (2 * R) + 1) * |t|) *
          Real.exp (-((δ.toNat : ℝ) / 2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) δ.toNat])
  exact hGraph.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hDecay
      (show 0 ≤ (2 + 4 * |b₀| * Real.exp (2 * R)) * (S.card : ℝ) * ‖A‖ * ‖B‖ by
        positivity))

end ManyBody
