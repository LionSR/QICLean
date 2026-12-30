/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.FullDimension
public import QICLean.Channel.Distance.Fidelity

/-!
# Rank-constrained fidelity and ensemble approximation

Uhlmann's theorem identifies one minus the optimal squared fidelity
to Schmidt number k with the minimal total squared error in a pure
ensemble approximated by unnormalized vectors of Schmidt rank k.
We work at the level of feasible bounds, so no compactness argument
or limiting ensemble is required.
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension

open Finset
open scoped Matrix Kronecker ComplexOrder

variable {A I X : Type} [Fintype A] [Fintype I] [Fintype X]

omit [Fintype A] in
private theorem sum_slices (ψ : A × I → ℂ) :
    partialTraceRight (vecMulVec ψ (star ψ)) =
      ∑ i, vecMulVec (fun a ↦ ψ (a, i)) (star fun a ↦ ψ (a, i)) := by
  ext a b
  simp only [partialTraceRight_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]

private theorem sum_lengths (ψ : A × I → ℂ) :
    ∑ i, lengthSq (fun a ↦ ψ (a, i)) = lengthSq ψ := by
  simp only [lengthSq, dotProduct, Pi.star_apply, Complex.re_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

private theorem unit_purification {ρ : Matrix A A ℂ} {ψ : A × I → ℂ}
    (h : partialTraceRight (vecMulVec ψ (star ψ)) = ρ) (ht : trace ρ = 1) :
    lengthSq ψ = 1 := by
  rw [lengthSq_trace, ← trace_partialTraceRight, h, ht, Complex.one_re]

theorem lengthSq_sub (x y : A → ℂ) :
    lengthSq (x - y) = lengthSq x + lengthSq y - 2 * (star y ⬝ᵥ x).re := by
  rw [lengthSq, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    Matrix.star_dotProduct x y, Complex.star_def]
  simp only [lengthSq, Complex.sub_re, Complex.conj_re]
  ring

theorem lengthSq_scale (t : ℝ) (x : A → ℂ) :
    lengthSq ((t : ℂ) • x) = t ^ 2 * lengthSq x := by
  rw [lengthSq, star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, lengthSq]
  ring

omit [Fintype X] in
private theorem rank_scale [Finite X] (z : ℂ) (x : X × X → ℂ) :
    schmidtRank (z • x) ≤ schmidtRank x := by
  classical
  let := Fintype.ofFinite X
  have he : schmidtCoeffMatrix (z • x) = (z • (1 : Matrix X X ℂ)) * schmidtCoeffMatrix x := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    rfl
  rw [schmidtRank, he]
  exact rank_mul_le_right _ _

private theorem overlap_scale (t : ℝ) (x y : A → ℂ) :
    (star ((t : ℂ) • y) ⬝ᵥ x).re = t * (star y ⬝ᵥ x).re := by
  rw [star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal,
    smul_eq_mul, Complex.re_ofReal_mul]

variable [DecidableEq X] {k m : ℕ} {ρ σ : Matrix (X × X) (X × X) ℂ} {ε : ℝ}

/-- Align the true ensemble to a chosen rank-bounded ensemble,
padding the latter by zeros. Rescale the approximating vectors
by the root fidelity. -/
theorem EnsembleErrorLE.of_fidelity (e : Fin m ≃ X) (hp : ρ.PosSemidef)
    (ht : ρ.trace = 1) (hs : σ.trace = 1)
    (hk : HasSchmidtNumberLE k (σ.submatrix (e.prodCongr e) (e.prodCongr e))) :
    EnsembleErrorLE k ρ (1 - rootFidelity ρ σ ^ 2) := by
  obtain ⟨I, _, z, hz, he⟩ := (ensemble_iff e _ _).mp hk
  let φ (p : (X × X) × I) := z p.2 p.1
  have hφ : partialTraceRight (vecMulVec φ (star φ)) = σ := (sum_slices φ).trans he.symm
  obtain ⟨ψ, hψ⟩ := exists_purification (R := X × X) hp le_rfl
  obtain ⟨V, hV, hov⟩ := exists_isIsometry_star_dotProduct_padPurification_eq_rootFidelity hψ hφ
  let J := I ⊕ ((X × X) ⊕ X × X)
  let α := ((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ V) *ᵥ ψ
  let β := padPurification (K := (X × X) ⊕ X × X) φ
  let t := rootFidelity ρ σ
  have hα : partialTraceRight (vecMulVec α (star α)) = ρ :=
    (partialTraceRight_one_kronecker_mulVec hV ψ).trans hψ
  have hβ : partialTraceRight (vecMulVec β (star β)) = σ :=
    (partialTraceRight_vecMulVec_padPurification φ).trans hφ
  have hb (j : J) : schmidtRank (fun a ↦ β (a, j)) ≤ k := by
    cases j with
    | inl j => exact hz j
    | inr _ => exact (schmidtRank_zero (m := X) (n := X)).trans_le (Nat.zero_le _)
  refine ⟨J, inferInstance, fun j a ↦ α (a, j), fun j a ↦ ((t : ℂ) • β) (a, j),
    fun j ↦ (rank_scale _ (fun a ↦ β (a, j))).trans (hb j),
    hα.symm.trans (sum_slices α), ?_⟩
  have hc : (star β ⬝ᵥ α).re = t := by
    change star β ⬝ᵥ α = (t : ℂ) at hov
    rw [hov, Complex.ofReal_re]
  refine (sum_lengths (α - (t : ℂ) • β)).trans_le ?_
  rw [lengthSq_sub, lengthSq_scale, unit_purification hα ht,
    unit_purification hβ hs, overlap_scale, hc]
  change 1 + t ^ 2 * 1 - 2 * (t * t) ≤ 1 - t ^ 2
  exact le_of_eq (by ring)


private theorem trace_purification (φ : A × I → ℂ) :
    trace (partialTraceRight (vecMulVec φ (star φ))) = (lengthSq φ : ℂ) := by
  rw [trace_partialTraceRight, lengthSq_trace]
  rw [trace_vecMulVec, dotProduct]
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum,
    Complex.ofReal_re]

/-- Normalize a nonzero approximating ensemble. If the squared
error is less than one, the squared fidelity loss is no larger
than the error. -/
theorem EnsembleErrorLE.to_fidelity (e : Fin m ≃ X) (ht : ρ.trace = 1) (he : ε < 1)
    (h : EnsembleErrorLE k ρ ε) :
    ∃ σ : Matrix (X × X) (X × X) ℂ, σ.trace = 1 ∧
      HasSchmidtNumberLE k (σ.submatrix (e.prodCongr e) (e.prodCongr e)) ∧
      1 - ε ≤ rootFidelity ρ σ ^ 2 := by
  obtain ⟨I, _, x, y, hy, hx, hd⟩ := h
  let ψ (p : (X × X) × I) := x p.2 p.1
  let φ (p : (X × X) × I) := y p.2 p.1
  have hψ : partialTraceRight (vecMulVec ψ (star ψ)) = ρ := (sum_slices ψ).trans hx.symm
  have hu := unit_purification hψ ht
  have herr : lengthSq (ψ - φ) ≤ ε := (sum_lengths _).symm.trans_le hd
  have hn : 0 < lengthSq φ := by
    by_contra! hn
    have hh := hn.antisymm (lengthSq_nonneg _)
    rw [lengthSq_eq, sq_eq_zero_iff, norm_eq_zero] at hh
    have hz : φ = 0 := congrArg WithLp.ofLp hh
    rw [hz, sub_zero, hu] at herr
    exact he.not_ge herr
  let r := Real.sqrt (lengthSq φ)
  have hr : 0 < r := Real.sqrt_pos.mpr hn
  have hr2 : r ^ 2 = lengthSq φ := Real.sq_sqrt hn.le
  let β := ((r⁻¹ : ℝ) : ℂ) • φ
  let σ := partialTraceRight (vecMulVec β (star β))
  have hb : partialTraceRight (vecMulVec β (star β)) = σ := rfl
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [← hb, trace_purification]
    unfold β
    rw [lengthSq_scale, ← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),
      Complex.ofReal_one]
  · apply (ensemble_iff e _ _).mpr
    exact ⟨I, inferInstance, fun i a ↦ β (a, i), fun i ↦
      (rank_scale _ (y i)).trans (hy i), sum_slices β⟩
  · have ho := (Complex.re_le_norm _).trans (norm_star_dotProduct_le_rootFidelity hψ hb)
    unfold β at ho
    rw [overlap_scale, inv_mul_le_iff₀ hr] at ho
    rw [lengthSq_sub, hu, ← hr2] at herr
    nlinarith [sq_nonneg (r - rootFidelity ρ σ)]

/-- Attainable error formulation of the fidelity to a bounded-Schmidt-number set. -/
theorem error_iff_fidelity (e : Fin m ≃ X) (hp : ρ.PosSemidef)
    (ht : ρ.trace = 1) (he : ε < 1) :
    EnsembleErrorLE k ρ ε ↔
      ∃ σ : Matrix (X × X) (X × X) ℂ, σ.trace = 1 ∧
      HasSchmidtNumberLE k (σ.submatrix (e.prodCongr e) (e.prodCongr e)) ∧
      1 - ε ≤ rootFidelity ρ σ ^ 2 := by
  refine ⟨EnsembleErrorLE.to_fidelity e ht he, ?_⟩
  rintro ⟨σ, hs, hk, ho⟩
  obtain ⟨I, _, x, y, hy, hx, hd⟩ := EnsembleErrorLE.of_fidelity e hp ht hs hk
  exact ⟨I, inferInstance, x, y, hy, hx, hd.trans (by linarith)⟩

/-- The attainable squared fidelities against normalized states of
Schmidt number at most k, in a chosen local basis. -/
def squaredFidelities (e : Fin m ≃ X) (ρ : Matrix (X × X) (X × X) ℂ) (k : ℕ) : Set ℝ :=
  {r | ∃ σ : Matrix (X × X) (X × X) ℂ, σ.trace = 1 ∧
    HasSchmidtNumberLE k (σ.submatrix (e.prodCongr e) (e.prodCongr e)) ∧
    rootFidelity ρ σ ^ 2 = r}

/-- A least feasible error below one certifies the exact maximum
of the squared fidelity, including attainment. -/
theorem isGreatest_of_error (e : Fin m ≃ X) (hp : ρ.PosSemidef)
    (ht : ρ.trace = 1) (he : ε < 1)
    (h : IsLeast {r : ℝ | EnsembleErrorLE k ρ r} ε) :
    IsGreatest (squaredFidelities e ρ k) (1 - ε) := by
  have hb : ∀ r ∈ squaredFidelities e ρ k, r ≤ 1 - ε := by
    rintro _ ⟨σ, hs, hk, rfl⟩
    have hh := h.2 (EnsembleErrorLE.of_fidelity e hp ht hs hk)
    linarith
  obtain ⟨σ, hs, hk, ho⟩ := (error_iff_fidelity e hp ht he).mp h.1
  exact ⟨⟨σ, hs, hk, (hb _ ⟨σ, hs, hk, rfl⟩).antisymm ho⟩, fun _ hx ↦ hb _ hx⟩

end Matrix.FullDimension
