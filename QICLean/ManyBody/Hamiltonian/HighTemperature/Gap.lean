/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.GraphGrowth
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import QICLean.ManyBody.Hamiltonian.HighTemperature.Truncation
public import QICLean.ManyBody.Hamiltonian.KernelDimensionGap
public import QICLean.ManyBody.Hamiltonian.SquareGap

/-!
# The gap of the high-temperature parent Hamiltonian

Ge, Molnár and Cirac, arXiv:1508.00570v2, Supplemental Material, Theorem `thm:gap`. Let `P_μ` be
projections on disjoint regions and `h_λ` Hermitian terms of norm at most one, with an overlap
graph of degree at most `Δ`. Below a value of `t = β/2` that depends only on `Δ`, the parent
Hamiltonian `∑_μ e^{tH} P_μ e^{-2tH} P_μ e^{tH}` has the gap `1/2`.

The proof follows the source: `(∑ G_μ)² ≥ (1/2) ∑ G_μ` follows from the gap of each `G_μ`, close
to that of `P_μ`, and from `G_μ G_ν + G_ν G_μ ≥ - c e^{-d(μ,ν)} (G_μ + G_ν)`. For the latter the
source replaces the truncated terms by their absolute values; here they are shifted by the
truncation error, which makes them positive as well.

## Main results

* `ManyBody.HighTemperature.commute_truncatedTerm`
* `ManyBody.HighTemperature.anticommutator_lower_bound` — eq. `eq:gap_GG`.
* `ManyBody.HighTemperature.exists_isGapped_parentHamiltonian` — Theorem `thm:gap`.
-/

@[expose] public section

open Matrix Finset ClusterExpansion SimpleGraph
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody.HighTemperature

/-! ### Two operator inequalities -/

section Algebra

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM, map_one]; exact ContinuousLinearMap.norm_id_le

private theorem posSemidef_add_smul_one {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ‖A‖ ≤ c) : (A + (c : ℂ) • 1).PosSemidef := by
  have h := hA.isSelfAdjoint.neg_algebraMap_norm_le_self
  have h2 : (((c - ‖A‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef :=
    PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr hc)
  have h3 := (Matrix.le_iff.mp h).add h2
  convert h3 using 1
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
  push_cast; module

/-- If `G`, `G'` are close to commuting positive matrices, their anticommutator is nearly
positive. -/
theorem posSemidef_anticommutator_add {G G' Y Y' : Matrix n n ℂ} (hG : G.PosSemidef)
    (hG' : G'.PosSemidef) (hY : Y.PosSemidef) (hY' : Y'.PosSemidef) (hc : Commute Y Y') {η : ℝ}
    (hη : η ≤ 1) (h1 : ‖G - Y‖ ≤ 2 * η) (h1' : ‖G' - Y'‖ ≤ 2 * η) (h2 : ‖G‖ ≤ 2)
    (h2' : ‖G'‖ ≤ 2) : (G * G' + G' * G + ((24 * η : ℝ) : ℂ) • 1).PosSemidef := by
  have hη0 : 0 ≤ η := by linarith [(norm_nonneg _).trans h1]
  have hYn : ∀ {A C : Matrix n n ℂ}, ‖A - C‖ ≤ 2 * η → ‖A‖ ≤ 2 → ‖C‖ ≤ 4 := fun {A C} h h' ↦ by
    have := norm_sub_rev A C ▸ norm_le_norm_add_norm_sub' C A
    linarith
  have hprod : ∀ {A A' C C' : Matrix n n ℂ}, ‖A - C‖ ≤ 2 * η → ‖A' - C'‖ ≤ 2 * η → ‖A‖ ≤ 2 →
      ‖A'‖ ≤ 2 → ‖A * A' - C * C'‖ ≤ 12 * η := by
    intro A A' C C' h h' h3 h3'
    have e : A * A' - C * C' = (A - C) * A' + C * (A' - C') := by noncomm_ring
    rw [e]
    calc _ ≤ ‖A - C‖ * ‖A'‖ + ‖C‖ * ‖A' - C'‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 2 * η * 2 + 4 * (2 * η) := by gcongr; exact hYn h h3
      _ = _ := by ring
  have hE : ‖(G * G' + G' * G) - (Y * Y' + Y' * Y)‖ ≤ 24 * η := by
    have e : (G * G' + G' * G) - (Y * Y' + Y' * Y) = (G * G' - Y * Y') + (G' * G - Y' * Y) := by
      abel
    rw [e]
    linarith [norm_add_le (G * G' - Y * Y') (G' * G - Y' * Y), hprod h1 h1' h2 h2',
      hprod h1' h1 h2' h2]
  have hYY : (Y * Y' + Y' * Y).PosSemidef :=
    (hY.mul_of_commute hY' hc.eq).add (hY'.mul_of_commute hY hc.symm.eq)
  have hherm : ((G * G' + G' * G) - (Y * Y' + Y' * Y)).IsHermitian := by
    refine IsHermitian.sub ?_ hYY.isHermitian
    rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      hG.isHermitian.eq, hG'.isHermitian.eq, add_comm]
  convert hYY.add (posSemidef_add_smul_one hherm hE) using 1
  abel

omit [Fintype n] [DecidableEq n] in
private theorem posSemidef_add_smul_mono {A S : Matrix n n ℂ} (hS : S.PosSemidef) {a b : ℝ}
    (hab : a ≤ b) (h : (A + (a : ℂ) • S).PosSemidef) : (A + (b : ℂ) • S).PosSemidef := by
  convert h.add (hS.smul (by exact_mod_cast sub_nonneg.mpr hab : (0 : ℂ) ≤ ((b - a : ℝ) : ℂ)))
    using 1
  push_cast; module

/-- A lower bound `-c` for a Hermitian matrix vanishing on the kernel of a positive matrix `S` with
the spectral bound `g` above it improves to `-(c/g) S`. -/
theorem posSemidef_add_smul_of_ker_le {R S : Matrix n n ℂ} (hR : R.IsHermitian)
    (hS : S.PosSemidef) {c g : ℝ} (hc : 0 ≤ c) (hg : 0 < g)
    (hker : ∀ x : EuclideanSpace ℂ n, toEuclideanLin S x = 0 → toEuclideanLin R x = 0)
    (hgap : ∀ μ : ℂ, Module.End.HasEigenvalue (toEuclideanLin S) μ → μ = 0 ∨ (g : ℂ) ≤ μ)
    (hlow : (R + (c : ℂ) • 1).PosSemidef) : (R + ((c / g : ℝ) : ℂ) • S).PosSemidef := by
  have hsymmR : (toEuclideanLin R).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hR
  have hsymmS : (toEuclideanLin S).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  have hherm : (R + ((c / g : ℝ) : ℂ) • S).IsHermitian :=
    hR.add (by
      rw [IsHermitian, conjTranspose_smul, hS.isHermitian.eq, Complex.star_def,
        Complex.conj_ofReal])
  rw [← isPositive_toEuclideanLin_iff]
  refine ⟨isSymmetric_toEuclideanLin_iff.mpr hherm, fun x ↦ ?_⟩
  set K := LinearMap.ker (toEuclideanLin S)
  obtain ⟨k, hk, w, hw, rfl⟩ := K.exists_add_mem_mem_orthogonal x
  have hSk : toEuclideanLin S k = 0 := hk
  have hRk : toEuclideanLin R k = 0 := hker k hSk
  have hred : ∀ {A : Matrix n n ℂ}, (toEuclideanLin A).IsSymmetric → toEuclideanLin A k = 0 →
      ⟪k + w, toEuclideanLin A (k + w)⟫_ℂ = ⟪w, toEuclideanLin A w⟫_ℂ := by
    intro A hA hk
    rw [map_add, hk, zero_add, inner_add_left, ← hA k w, hk, inner_zero_left, zero_add]
  have h1 := (forall_hasEigenvalue_iff_re_inner hS).mp hgap w hw
  have h2 : 0 ≤ (⟪w, toEuclideanLin R w⟫_ℂ).re + c * ‖w‖ ^ 2 := by
    have h3 := (isPositive_toEuclideanLin_iff.mpr hlow).re_inner_nonneg_right w
    have h4 : toEuclideanLin (R + (c : ℂ) • 1) w = toEuclideanLin R w + (c : ℂ) • w := by
      rw [map_add, map_smul]; simp
    rw [h4, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at h3
    norm_cast at h3
    refine h3.trans_eq ((map_add _ _ _).trans ?_)
    exact congrArg₂ (· + ·) rfl ((Complex.re_ofReal_mul _ _).trans
      (congrArg (c * ·) (RCLike.ofReal_re (K := ℂ) _)))
  have h5 : 0 ≤ (⟪k + w, toEuclideanLin (R + ((c / g : ℝ) : ℂ) • S) (k + w)⟫_ℂ).re := by
    have h7 : toEuclideanLin (R + ((c / g : ℝ) : ℂ) • S) (k + w) =
        toEuclideanLin R (k + w) + ((c / g : ℝ) : ℂ) • toEuclideanLin S (k + w) := by
      rw [map_add toEuclideanLin, map_smul toEuclideanLin]; rfl
    rw [h7, inner_add_right,
      inner_smul_right, hred hsymmR hRk, hred hsymmS hSk, Complex.add_re, Complex.re_ofReal_mul]
    have h6 : c * ‖w‖ ^ 2 ≤ c / g * (⟪w, toEuclideanLin S w⟫_ℂ).re := by
      calc c * ‖w‖ ^ 2 = c / g * (g * ‖w‖ ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  exact h5.trans_eq (inner_re_symm (𝕜 := ℂ) _ _)

end Algebra

variable {V κ M : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {T : κ → Finset V} {B : M → Finset V}
  [Fintype κ] [DecidableEq κ] [Fintype M] [DecidableEq M]
  (Φ : Interaction X T) (P : Interaction X B)

/-! ### Locality of the truncated terms -/

omit [Fintype V] [Fintype κ] [Fintype M] in
/-- A connected cluster of `m` terms stays within distance `m`. -/
theorem edist_le_of_connected {μ : M} {Ω : Finset κ}
    (h : ((graph T B).induce (cluster μ Ω : Set (κ ⊕ M))).Connected) {v : κ ⊕ M}
    (hv : v ∈ cluster μ Ω) : (graph T B).edist (.inr μ) v ≤ #Ω := by
  obtain ⟨p, hp⟩ := (h.preconnected ⟨.inr μ, mem_insert_self _ _⟩ ⟨v, hv⟩).exists_isPath
  have h1 := hp.length_lt
  have h2 : Fintype.card (cluster μ Ω : Set (κ ⊕ M)) = #Ω + 1 := by
    rw [← card_cluster μ Ω]; simp
  rw [h2] at h1
  have h3 := (p.map (Embedding.induce (cluster μ Ω : Set (κ ⊕ M))).toHom).edist_le
  rw [Walk.length_map] at h3
  exact h3.trans (by exact_mod_cast Nat.lt_succ_iff.mp h1)

omit [Fintype M] [DecidableEq M] in
/-- Truncated terms of distant projections commute. -/
theorem commute_truncatedTerm (t : ℝ) {μ ν : M} {m : ℕ}
    (h : ((2 * m : ℕ) : ℕ∞) ≤ (graph T B).edist (.inr μ) (.inr ν)) :
    Commute (truncatedTerm Φ P t m μ) (truncatedTerm Φ P t m ν) := by
  classical
  refine Commute.sum_left _ _ _ fun Ω hΩ ↦ Commute.sum_right _ _ _ fun Ω' hΩ' ↦ ?_
  by_cases hc : ((graph T B).induce (cluster μ Ω : Set (κ ⊕ M))).Connected
  swap
  · rw [mobius_partialTerm_eq_zero Φ P t μ Ω hc]; exact Commute.zero_left _
  by_cases hc' : ((graph T B).induce (cluster ν Ω' : Set (κ ⊕ M))).Connected
  swap
  · rw [mobius_partialTerm_eq_zero Φ P t ν Ω' hc']; exact Commute.zero_right _
  refine commute_of_mem_supportedOperators_of_disjoint (mobius_partialTerm_mem Φ P t μ Ω)
    (mobius_partialTerm_mem Φ P t ν Ω') ?_
  have hsub : ∀ {μ : M} {Ω : Finset κ} {x : V}, x ∈ B μ ∪ Ω.biUnion T →
      ∃ v ∈ cluster μ Ω, x ∈ Sum.elim T B v := by
    intro μ Ω x hx
    rcases mem_union.mp hx with hx | hx
    · exact ⟨.inr μ, mem_insert_self _ _, hx⟩
    · obtain ⟨k, hk, hx⟩ := mem_biUnion.mp hx
      exact ⟨.inl k, mem_insert_of_mem (mem_map_of_mem _ hk), hx⟩
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨v, hv, hxv⟩ := hsub hx
  obtain ⟨v', hv', hxv'⟩ := hsub hx'
  have h1 := edist_le_of_connected hc hv
  have h2 := edist_le_of_connected hc' hv'
  have h3 : (graph T B).edist v v' ≤ 1 := by
    by_cases he : v = v'
    · subst he; simp
    · exact (Adj.toWalk (show (graph T B).Adj v v' from
        overlapGraph_adj_iff_not_disjoint.mpr ⟨he, fun hd ↦
          Finset.disjoint_left.mp hd hxv hxv'⟩)).edist_le.trans (by simp)
  have h4 : (graph T B).edist (.inr μ) (.inr ν) ≤ (#Ω + 1 + #Ω' : ℕ) := by
    calc _ ≤ (graph T B).edist (.inr μ) v' + (graph T B).edist v' (.inr ν) :=
          SimpleGraph.edist_triangle
      _ ≤ ((graph T B).edist (.inr μ) v + (graph T B).edist v v') +
          (graph T B).edist (.inr ν) v' := by
        rw [edist_comm (u := v')]; gcongr; exact SimpleGraph.edist_triangle
      _ ≤ _ := by push_cast; gcongr
  have h5 : 2 * m ≤ #Ω + 1 + #Ω' := by exact_mod_cast h.trans h4
  have h6 := (mem_filter.mp hΩ).2
  have h7 := (mem_filter.mp hΩ').2
  omega

/-! ### The gap -/

section Gap

variable {Φ P} (hΦ : ∀ k, (Φ.term k).IsHermitian) (hΦ1 : ∀ k, ‖Φ.term k‖ ≤ 1)
  (hP : ∀ μ, IsStarProjection (P.term μ)) (hB : ∀ μ ν, μ ≠ ν → Disjoint (B μ) (B ν))
  {t : ℝ} (ht : 0 ≤ t) {Δ : ℕ} (hΔ : ∀ v, (graph T B).degree v ≤ Δ)
  (hy : (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1) ≤ 1 / 5)

include hB in
omit [Fintype κ] [DecidableEq κ] [Fintype M] [DecidableEq M] in
private theorem commute_projections (μ ν : M) : Commute (P.term μ) (P.term ν) := by
  by_cases h : μ = ν
  · subst h; exact Commute.refl _
  · exact commute_of_mem_supportedOperators_of_disjoint (P.mem μ) (P.mem ν) (hB μ ν h)

private theorem error_le {y : ℝ} (hy : y ≤ 1 / 5) : y ^ 1 / (1 - y) ≤ 1 / 4 := by
  rw [pow_one, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

include hP in
omit [Fintype κ] [DecidableEq κ] [Fintype M] [DecidableEq M] in
private theorem norm_proj_le (μ : M) : ‖P.term μ‖ ≤ 1 := IsStarProjection.norm_le _ (hP μ)

include hΦ1 hP ht hΔ hy in
/-- The parent terms are close to the projections. -/
theorem norm_parentTerm_sub_projection_le (μ : M) :
    ‖parentTerm Φ P t μ - P.term μ‖ ≤ ((Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1)) ^ 1 /
      (1 - (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1)) := by
  have h1 : truncatedTerm Φ P t 1 μ = P.term μ := by
    have h2 : (univ.filter fun Ω : Finset κ ↦ #Ω < 1) = {∅} := by
      ext Ω; simp
    rw [truncatedTerm, h2, sum_singleton, mobius_empty, partialTerm, sandwich, sum_empty,
      smul_zero, smul_zero, NormedSpace.exp_zero, one_mul, mul_one, mul_one,
      (hP μ).isIdempotentElem.eq]
  rw [← h1]
  exact norm_parentTerm_sub_truncatedTerm_le hΦ1 (norm_proj_le hP) ht hΔ (by linarith) μ 1

include hΦ hΦ1 hP hB ht hΔ hy in
/-- The nonzero eigenvalues of a sum of `s` parent terms are at least `1 - |s|/4`. -/
theorem forall_hasEigenvalue_sum_parentTerm (s : Finset M) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (toEuclideanLin (∑ i ∈ s, parentTerm Φ P t i)) μ) :
    μ = 0 ∨ ((1 - #s / 4 : ℝ) : ℂ) ≤ μ := by
  have hPpos : ∀ i, (P.term i).PosSemidef := fun i ↦ nonneg_iff_posSemidef.mp (hP i).nonneg
  refine forall_hasEigenvalue_of_finrank_ker_le
    (H₀ := ∑ i ∈ s, P.term i) (posSemidef_sum _ fun i _ ↦ hPpos i)
    (posSemidef_sum _ fun i _ ↦ partialTerm_posSemidef t hΦ (fun i ↦ (hPpos i).isHermitian) i _)
    (fun ν hν ↦ forall_hasEigenvalue_sum_of_commute hP (commute_projections hB) s hν) ?_
    (finrank_ker_sum_partialTerm t hΦ hPpos univ s).ge hμ
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun i _ ↦ (norm_parentTerm_sub_projection_le hΦ1 hP ht hΔ hy i).trans
    (error_le hy)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]; ring

include hΦ hΦ1 hP hB ht hΔ hy in
/-- **The anticommutator of two parent terms**, arXiv:1508.00570v2, eq. `eq:gap_GG`. -/
theorem anticommutator_lower_bound {μ ν : M} (hμν : μ ≠ ν) {m : ℕ} (hm : 1 ≤ m)
    (h : ((2 * m : ℕ) : ℕ∞) ≤ (graph T B).edist (.inr μ) (.inr ν)) :
    (parentTerm Φ P t μ * parentTerm Φ P t ν + parentTerm Φ P t ν * parentTerm Φ P t μ +
      ((60 * ((Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1)) ^ m : ℝ) : ℂ) •
        (parentTerm Φ P t μ + parentTerm Φ P t ν)).PosSemidef := by
  have hPpos : ∀ i, (P.term i).PosSemidef := fun i ↦ nonneg_iff_posSemidef.mp (hP i).nonneg
  set y := (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1)
  have hy0 : 0 ≤ y := mul_nonneg (by positivity)
    (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  set η := y ^ m / (1 - y) with hη
  have hη0 : 0 ≤ η := div_nonneg (pow_nonneg hy0 _) (by linarith)
  have hηy : η ≤ 5 / 4 * y ^ m := by
    rw [hη, div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hy0 m]
  have hη1 : η ≤ 1 := by
    have : y ^ m ≤ y ^ 1 := pow_le_pow_of_le_one hy0 (by linarith) hm
    rw [pow_one] at this
    linarith
  have hG : ∀ i, (parentTerm Φ P t i).PosSemidef := fun i ↦
    partialTerm_posSemidef t hΦ (fun i ↦ (hPpos i).isHermitian) i _
  have hGn : ∀ i, ‖parentTerm Φ P t i‖ ≤ 2 := fun i ↦ by
    refine (norm_parentTerm_le hΦ1 (norm_proj_le hP) ht hΔ (by linarith) i).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have herr : ∀ i, ‖parentTerm Φ P t i - truncatedTerm Φ P t m i‖ ≤ η := fun i ↦
    norm_parentTerm_sub_truncatedTerm_le hΦ1 (norm_proj_le hP) ht hΔ (by linarith) i m
  have hherm : ∀ i, (truncatedTerm Φ P t m i).IsHermitian := fun i ↦ by
    refine (isSelfAdjoint_sum _ fun Ω _ ↦ isSelfAdjoint_sum _ fun Θ _ ↦ ?_).isHermitian
    have h1 := (partialTerm_posSemidef t hΦ (fun i ↦ (hPpos i).isHermitian) i Θ).isHermitian
    rcases neg_one_pow_eq_or (Matrix (Config X) (Config X) ℂ) #(Ω \ Θ) with h | h
    · rw [h, one_mul]; exact h1.isSelfAdjoint
    · rw [h, neg_one_mul]; exact h1.isSelfAdjoint.neg
  have hYpos : ∀ i, (truncatedTerm Φ P t m i + (η : ℂ) • 1).PosSemidef := fun i ↦ by
    have h1 := (hG i).add (posSemidef_add_smul_one ((hherm i).sub (hG i).isHermitian)
      ((norm_sub_rev _ _).trans_le (herr i)))
    convert h1 using 1; abel
  have hYerr : ∀ i, ‖parentTerm Φ P t i - (truncatedTerm Φ P t m i + (η : ℂ) • 1)‖ ≤ 2 * η := by
    intro i
    rw [← sub_sub]
    refine (norm_sub_le _ _).trans ?_
    have : ‖(η : ℂ) • (1 : Matrix (Config X) (Config X) ℂ)‖ ≤ η := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη0]
      exact mul_le_of_le_one_right hη0 norm_one_le
    linarith [herr i]
  have hcomm : Commute (truncatedTerm Φ P t m μ + (η : ℂ) • 1)
      (truncatedTerm Φ P t m ν + (η : ℂ) • 1) :=
    ((commute_truncatedTerm Φ P t h).add_right ((Commute.one_right _).smul_right _)).add_left
      ((Commute.one_left _).smul_left _)
  have hlow := posSemidef_anticommutator_add (hG μ) (hG ν) (hYpos μ) (hYpos ν) hcomm hη1
    (hYerr μ) (hYerr ν) (hGn μ) (hGn ν)
  have hsum : parentTerm Φ P t μ + parentTerm Φ P t ν = ∑ i ∈ {μ, ν}, parentTerm Φ P t i :=
    (sum_pair hμν).symm
  have hgap : ∀ z : ℂ, Module.End.HasEigenvalue
      (toEuclideanLin (parentTerm Φ P t μ + parentTerm Φ P t ν)) z →
        z = 0 ∨ ((1 / 2 : ℝ) : ℂ) ≤ z := fun z hz ↦ by
    rw [hsum] at hz
    have h1 := forall_hasEigenvalue_sum_parentTerm hΦ hΦ1 hP hB ht hΔ hy {μ, ν} hz
    rw [card_pair hμν] at h1
    convert h1 using 3
    norm_num
  have hR : (parentTerm Φ P t μ * parentTerm Φ P t ν +
      parentTerm Φ P t ν * parentTerm Φ P t μ).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      (hG μ).isHermitian.eq, (hG ν).isHermitian.eq, add_comm]
  have hker : ∀ x : EuclideanSpace ℂ (Config X),
      toEuclideanLin (parentTerm Φ P t μ + parentTerm Φ P t ν) x = 0 →
        toEuclideanLin (parentTerm Φ P t μ * parentTerm Φ P t ν +
          parentTerm Φ P t ν * parentTerm Φ P t μ) x = 0 := by
    intro x hx
    have hx' : (parentTerm Φ P t μ + parentTerm Φ P t ν) *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
    have h3 := (hG μ).dotProduct_mulVec_nonneg x.ofLp
    have h4 := (hG ν).dotProduct_mulVec_nonneg x.ofLp
    have h5 := (add_eq_zero_iff_of_nonneg h3 h4).mp (by
      rw [← dotProduct_add, ← add_mulVec, hx', dotProduct_zero])
    have h6 := (hG μ).dotProduct_mulVec_zero_iff.mp h5.1
    have h7 := (hG ν).dotProduct_mulVec_zero_iff.mp h5.2
    refine congrArg (WithLp.toLp 2) (?_ : _ *ᵥ x.ofLp = 0)
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h6, h7, mulVec_zero, mulVec_zero, add_zero]
  have hfin := posSemidef_add_smul_of_ker_le hR ((hG μ).add (hG ν)) (by positivity)
    (by norm_num : (0 : ℝ) < 1 / 2) hker hgap hlow
  exact posSemidef_add_smul_mono ((hG μ).add (hG ν)) (by linarith) hfin

end Gap

/-- The condition on the temperature. -/
theorem exists_temperature (Δ : ℕ) {c : ℝ} (hc : 0 < c) : ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ t, 0 ≤ t → t ≤ t₀ → (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1) ≤ c := by
  have hD : 0 < (Δ : ℝ) ^ 2 + 1 := by positivity
  refine ⟨Real.log (1 + c / ((Δ : ℝ) ^ 2 + 1)) / 4,
    div_pos (Real.log_pos (by linarith [div_pos hc hD])) (by norm_num), fun t ht0 ht ↦ ?_⟩
  have h1 : Real.exp (4 * t) ≤ 1 + c / ((Δ : ℝ) ^ 2 + 1) := by
    rw [← Real.exp_log (by positivity : 0 < 1 + c / ((Δ : ℝ) ^ 2 + 1))]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1) ≤ ((Δ : ℝ) ^ 2 + 1) * (c / ((Δ : ℝ) ^ 2 + 1)) := by
        have h2 : 1 ≤ Real.exp (4 * t) := Real.one_le_exp (by positivity)
        refine mul_le_mul (by linarith) (by linarith) (by linarith) hD.le
    _ = c := by field_simp

/-- **The high-temperature parent Hamiltonian is gapped**, arXiv:1508.00570v2, Supplemental
Material, Theorem `thm:gap`. For every `Δ` there is `t₀ > 0` such that for `0 ≤ t ≤ t₀` the
parent Hamiltonian `∑_μ e^{tH} P_μ e^{-2tH} P_μ e^{tH}` has the gap `1/2` above its kernel, for
Hermitian terms of norm at most one and projections on disjoint regions with a common zero vector,
when the overlap graph of the supports has degree at most `Δ`. -/
theorem exists_isGapped_parentHamiltonian (Δ : ℕ) : ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ {V κ M : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
      [∀ v, DecidableEq (X v)] {T : κ → Finset V} {B : M → Finset V}
      [Fintype κ] [DecidableEq κ] [Fintype M] [DecidableEq M]
      (Φ : Interaction X T) (P : Interaction X B)
      (_ : ∀ k, (Φ.term k).IsHermitian) (_ : ∀ k, ‖Φ.term k‖ ≤ 1)
      (_ : ∀ μ, IsStarProjection (P.term μ)) (_ : ∀ μ ν, μ ≠ ν → Disjoint (B μ) (B ν))
      (_ : ∀ v, (graph T B).degree v ≤ Δ) (_ : groundSpace P.hamiltonian 0 ≠ ⊥)
      {t : ℝ} (_ : 0 ≤ t) (_ : t ≤ t₀),
      IsGapped (parentHamiltonian Φ P t) 0 (1 / 2) := by
  classical
  set D : ℝ := Δ + 1
  have hD : 1 ≤ D := by simp [D]
  set z : ℝ := (2 * D)⁻¹ ^ 3 with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨t₀, ht₀, hbound⟩ := exists_temperature Δ (c := z / 480) (by positivity)
  refine ⟨t₀, ht₀, ?_⟩
  intro V κ M _ _ X _ _ T B _ _ _ _ Φ P hΦ hΦ1 hP hB hΔ hker t ht htt
  have hyb := hbound t ht htt
  set y := (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1) with hydef
  have hy0 : 0 ≤ y := mul_nonneg (by positivity)
    (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  have hy : y ≤ 1 / 5 := by linarith
  have hPpos : ∀ i, (P.term i).PosSemidef := fun i ↦ nonneg_iff_posSemidef.mp (hP i).nonneg
  have hG : ∀ i, (parentTerm Φ P t i).PosSemidef := fun i ↦
    partialTerm_posSemidef t hΦ (fun i ↦ (hPpos i).isHermitian) i _
  -- the kernel
  have hker' : groundSpace (parentHamiltonian Φ P t) 0 ≠ ⊥ := by
    rw [groundSpace_zero] at hker ⊢
    intro h0
    have h1 := finrank_ker_sum_partialTerm t hΦ hPpos univ (univ : Finset M)
    have h2 : LinearMap.ker (toEuclideanLin (∑ μ, partialTerm Φ P t μ univ)) = ⊥ := h0
    rw [h2, finrank_bot] at h1
    exact hker (Submodule.finrank_eq_zero.mp h1.symm)
  refine isGapped_zero_of_smul_le_mul_self (posSemidef_sum _ fun i _ ↦ hG i) hker' ?_
  -- the coefficients of the pairs
  let c : M → M → ℝ := fun μ ν ↦ if (graph T B).edist (.inr μ) (.inr ν) = ⊤ then 0 else
    Real.exp (-(Real.log (2 * D) * (((graph T B).edist (.inr μ) (.inr ν)).toNat : ℝ))) / 8
  have hcsymm : ∀ μ ν, c μ ν = c ν μ := fun μ ν ↦ by simp only [c, edist_comm]
  have hpair : ∀ μ ν, μ ≠ ν → (parentTerm Φ P t μ * parentTerm Φ P t ν +
      parentTerm Φ P t ν * parentTerm Φ P t μ + ((c μ ν : ℝ) : ℂ) •
        (parentTerm Φ P t μ + parentTerm Φ P t ν)).PosSemidef := by
    intro μ ν hμν
    by_cases htop : (graph T B).edist (.inr μ) (.inr ν) = ⊤
    · have h1 : ∀ i, truncatedTerm Φ P t (Fintype.card κ + 1) i = parentTerm Φ P t i := by
        intro i
        rw [parentTerm, ← sum_mobius_partialTerm, powerset_univ, truncatedTerm,
          filter_true_of_mem fun Ω _ ↦ Nat.lt_succ_of_le (card_le_univ Ω)]
      have h2 := commute_truncatedTerm Φ P t (μ := μ) (ν := ν) (m := Fintype.card κ + 1)
        (by rw [htop]; exact le_top)
      rw [h1, h1] at h2
      have h3 : c μ ν = 0 := by simp only [c, htop, ite_true]
      rw [h3, Complex.ofReal_zero, zero_smul, add_zero]
      exact ((hG μ).mul_of_commute (hG ν) h2.eq).add ((hG ν).mul_of_commute (hG μ) h2.symm.eq)
    · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
      -- the distance is at least two
      have hd2 : 2 ≤ d := by
        by_contra! hlt
        have h1 : (graph T B).edist (.inr μ) (.inr ν) ≤ 1 := by
          rw [← hd]; exact_mod_cast Nat.lt_succ_iff.mp hlt
        rcases edist_le_one_iff_adj_or_eq.mp h1 with h | h
        · exact (overlapGraph_adj_iff_not_disjoint.mp h).2 (hB μ ν hμν)
        · exact hμν (Sum.inr_injective h)
      have hm : 1 ≤ d / 2 := by omega
      have h1 := anticommutator_lower_bound hΦ hΦ1 hP hB ht hΔ hy hμν hm (by
        rw [← hd]; exact_mod_cast Nat.mul_div_le d 2)
      have hcoef : 60 * y ^ (d / 2) ≤ c μ ν := by
        have h3 : c μ ν = Real.exp (-(Real.log (2 * D) * d)) / 8 := by
          simp only [c, ite_eq_right htop, ← hd, ENat.toNat_natCast]
        have h4 : Real.exp (-(Real.log (2 * D) * d)) = (2 * D)⁻¹ ^ d := by
          rw [mul_comm, ← mul_neg, Real.exp_natCast_mul, Real.exp_neg,
            Real.exp_log (by positivity)]
        have h5 : z ^ (d / 2) ≤ (2 * D)⁻¹ ^ d := by
          rw [hz, ← pow_mul]
          exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith))
            (by omega)
        have h6 : y ^ (d / 2) ≤ (1 / 480) * z ^ (d / 2) := by
          calc y ^ (d / 2) ≤ (1 / 480 * z) ^ (d / 2) := by gcongr; linarith
            _ = (1 / 480) ^ (d / 2) * z ^ (d / 2) := mul_pow _ _ _
            _ ≤ (1 / 480) ^ 1 * z ^ (d / 2) := by
                gcongr ?_ * _
                exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
            _ = _ := by rw [pow_one]
        rw [h3, h4]; linarith
      exact posSemidef_add_smul_mono ((hG μ).add (hG ν)) hcoef h1
  have hrow : ∀ μ, ∑ ν, c μ ν ≤ 1 / 4 := by
    intro μ
    have hlog : Real.log ((Δ : ℝ) + 1) < Real.log (2 * D) :=
      Real.log_lt_log (by positivity) (by simp only [D]; linarith [Nat.cast_nonneg (α := ℝ) Δ])
    have h1 := sum_exp_neg_edist_le_degree (graph T B) Δ hΔ (.inr μ) hlog
    have h2 : (1 : ℝ) / (1 - Real.exp (-(Real.log (2 * D) - Real.log ((Δ : ℝ) + 1)))) = 2 := by
      rw [← Real.log_div (by positivity) (by positivity), Real.exp_neg,
        Real.exp_log (by positivity)]
      have : 2 * D / ((Δ : ℝ) + 1) = 2 := by simp only [D]; field_simp
      rw [this]; norm_num
    rw [h2, Fintype.sum_sum_type] at h1
    have h3 : ∑ ν, c μ ν = (∑ ν, if (graph T B).edist (.inr μ) (.inr ν) = ⊤ then 0 else
        Real.exp (-(Real.log (2 * D) *
          (((graph T B).edist (.inr μ) (.inr ν)).toNat : ℝ)))) / 8 := by
      rw [sum_div]
      refine sum_congr rfl fun ν _ ↦ ?_
      simp only [c]; split_ifs <;> simp
    have h4 : 0 ≤ ∑ k : κ, (if (graph T B).edist (.inr μ) (.inl k) = ⊤ then (0 : ℝ) else
        Real.exp (-(Real.log (2 * D) *
          (((graph T B).edist (.inr μ) (.inl k)).toNat : ℝ)))) :=
      sum_nonneg fun k _ ↦ by split_ifs <;> positivity
    rw [h3]; linarith
  -- the sum of the pairs
  let d : M → M → ℝ := fun μ ν ↦ if μ = ν then -(3 / 4) else c μ ν
  have hc0 : ∀ μ ν, 0 ≤ c μ ν := fun μ ν ↦ by simp only [c]; split_ifs <;> positivity
  have hdsymm : ∀ μ ν, d μ ν = d ν μ := fun μ ν ↦ by simp only [d, eq_comm (a := μ), hcsymm μ ν]
  have hdrow : ∀ μ, ∑ ν, d μ ν ≤ -(1 / 2) := by
    intro μ
    have h1 : ∑ ν, d μ ν = -(3 / 4) + ∑ ν ∈ univ.erase μ, c μ ν := by
      rw [← add_sum_erase _ _ (mem_univ μ)]
      refine congrArg₂ _ (by simp [d]) (sum_congr rfl fun ν hν ↦ ?_)
      simp only [d, ite_eq_right (ne_of_mem_erase hν).symm]
    have h2 : ∑ ν ∈ univ.erase μ, c μ ν ≤ ∑ ν, c μ ν :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun ν _ _ ↦ hc0 μ ν
    linarith [hrow μ]
  have hterm : ∀ μ ν, (parentTerm Φ P t μ * parentTerm Φ P t ν +
      parentTerm Φ P t ν * parentTerm Φ P t μ + ((d μ ν : ℝ) : ℂ) •
        (parentTerm Φ P t μ + parentTerm Φ P t ν)).PosSemidef := by
    intro μ ν
    by_cases hμν : μ = ν
    · subst hμν
      have h1 := smul_le_mul_self_of_forall_hasEigenvalue (hG μ) (δ := 3 / 4) fun z hz ↦ by
        have h2 := forall_hasEigenvalue_sum_parentTerm hΦ hΦ1 hP hB ht hΔ hy {μ}
          (by rwa [sum_singleton])
        rw [card_singleton] at h2
        convert h2 using 3
        norm_num
      have h2 := Matrix.le_iff.mp h1
      convert h2.add h2 using 1
      simp only [d, ite_true]
      push_cast; module
    · simpa only [d, ite_eq_right hμν] using hpair μ ν hμν
  have htotal : ∑ μ, ∑ ν, (parentTerm Φ P t μ * parentTerm Φ P t ν +
      parentTerm Φ P t ν * parentTerm Φ P t μ + ((d μ ν : ℝ) : ℂ) •
        (parentTerm Φ P t μ + parentTerm Φ P t ν)) =
      (2 : ℂ) • (parentHamiltonian Φ P t * parentHamiltonian Φ P t) +
        (2 : ℂ) • ∑ μ, ((∑ ν, d μ ν : ℝ) : ℂ) • parentTerm Φ P t μ := by
    have h1 : ∑ μ, ∑ ν, parentTerm Φ P t μ * parentTerm Φ P t ν =
        parentHamiltonian Φ P t * parentHamiltonian Φ P t := by
      rw [parentHamiltonian, sum_mul_sum]
    have h2 : ∑ μ, ∑ ν, parentTerm Φ P t ν * parentTerm Φ P t μ =
        parentHamiltonian Φ P t * parentHamiltonian Φ P t := by rw [sum_comm, h1]
    have h3 : ∑ μ, ∑ ν, ((d μ ν : ℝ) : ℂ) • parentTerm Φ P t μ =
        ∑ μ, ((∑ ν, d μ ν : ℝ) : ℂ) • parentTerm Φ P t μ :=
      sum_congr rfl fun μ _ ↦ by rw [← sum_smul]; push_cast; rfl
    have h4 : ∑ μ, ∑ ν, ((d μ ν : ℝ) : ℂ) • parentTerm Φ P t ν =
        ∑ μ, ((∑ ν, d μ ν : ℝ) : ℂ) • parentTerm Φ P t μ := by
      rw [sum_comm, ← h3]
      exact sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ by rw [hdsymm]
    simp only [smul_add, sum_add_distrib]
    rw [h1, h2, h3, h4, two_smul, two_smul]
  have hall := posSemidef_sum univ fun μ _ ↦ posSemidef_sum univ fun ν _ ↦ hterm μ ν
  rw [htotal] at hall
  have hrest : (∑ μ, ((-(1 / 2) - ∑ ν, d μ ν : ℝ) : ℂ) • parentTerm Φ P t μ).PosSemidef :=
    posSemidef_sum _ fun μ _ ↦ (hG μ).smul (by
      have := hdrow μ
      exact_mod_cast (by linarith : (0 : ℝ) ≤ -(1 / 2) - ∑ ν, d μ ν))
  refine Matrix.le_iff.mpr ?_
  have hfin := (hall.smul (by
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2) : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ))).add hrest
  convert hfin using 1
  have h1 : ∑ μ, ((-(1 / 2) - ∑ ν, d μ ν : ℝ) : ℂ) • parentTerm Φ P t μ =
      -(1 / 2 : ℂ) • parentHamiltonian Φ P t -
        ∑ μ, ((∑ ν, d μ ν : ℝ) : ℂ) • parentTerm Φ P t μ := by
    rw [parentHamiltonian, smul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun μ _ ↦ by rw [← sub_smul]; push_cast; rfl
  rw [h1]
  generalize ∑ μ, ((∑ ν, d μ ν : ℝ) : ℂ) • parentTerm Φ P t μ = Z
  change parentHamiltonian Φ P t * parentHamiltonian Φ P t - _ • parentHamiltonian Φ P t = _
  generalize parentHamiltonian Φ P t = H
  push_cast
  module

end ManyBody.HighTemperature
