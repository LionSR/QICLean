/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.POVM.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import QICLean.Algebra.Kronecker.MaximallyEntangled
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Channel.Choi.Jamiolkowski

/-!
# No information without disturbance

This file formalizes the proposition *No information without disturbance* of
[M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 2][Wolf2012QChannels],
`Notes/WolfNoteTexSource/ch02_representations.tex`, line 154.

An instrument is a family of completely positive maps `{T α : M_d → M_d}` whose sum is
trace preserving. If the instrument causes no disturbance on average, that is if
`∑ α, T α = id`, then every component is a nonnegative multiple `T α = c α · id` of the
identity, and hence the probability `tr[T α ρ]` of the outcome `α` equals `c α` for every
`ρ` of unit trace: the outcome statistics carry no information about the input. The
theorems below assume complete positivity of the components and `∑ α, T α = id`, which is
Wolf's hypothesis, and nothing more.

The proof is Wolf's. Under the Choi–Jamiolkowski correspondence the hypothesis reads
`|Ω⟩⟨Ω| = ∑ α, τ α`, where `τ α` is the Choi matrix of `T α`. Complete positivity makes
each `τ α` positive semidefinite, so the identity above is a decomposition of the pure
state `|Ω⟩⟨Ω|` into positive parts; each part is dominated by `|Ω⟩⟨Ω|` and a matrix
dominated by a rank-one positive matrix is a nonnegative multiple of it. Injectivity of
the Choi correspondence transports the conclusion back to the maps.

## Main results

* `Channel.exists_nonneg_smul_id_of_isCPMap_of_sum_eq_id` — each component of a
  no-disturbance instrument is a nonnegative multiple of the identity.
* `Channel.exists_nonneg_weights_of_isCPMap_of_sum_eq_id` — the multipliers are
  nonnegative and sum to one.
* `Channel.exists_nonneg_forall_trace_map_eq_of_isCPMap_of_sum_eq_id` — the outcome
  probability `tr[T α ρ]` is a constant, the same for every `ρ` of unit trace.
* `Instrument.exists_nonneg_forall_probability_eq_of_total_eq_id` — the same conclusion
  for the instrument structure of `QICLean.Channel.POVM.Basic`.
* `Matrix.sum_convex_measurement_le` — Wolf Theorem 8.9 (measurements and convex
  functions).

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 2, proposition
  "No information without disturbance"][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Channel

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-! ### Rigidity of the maximally entangled projector -/

/-- A positive semidefinite bipartite matrix dominated by the maximally entangled
projector `|Ω⟩⟨Ω|` is a nonnegative multiple of that projector.

This is the rank-one rigidity step of Wolf's argument, obtained from
`Matrix.PosSemidef.eq_nonneg_smul_vecMulVec_of_le_smul_vecMulVec` by relabelling the
bipartite index set `Fin D × Fin D` as `Fin (D * D)`. -/
theorem exists_nonneg_smul_omegaProj_of_le_omegaProj
    {A : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ} (hA : A.PosSemidef)
    (hle : A ≤ Matrix.omegaProj D) :
    ∃ a : ℂ, 0 ≤ a ∧ A = a • Matrix.omegaProj D := by
  classical
  let e : Fin D × Fin D ≃ Fin (D * D) := finProdFinEquiv
  let ψ : Fin (D * D) → ℂ := Matrix.omegaVec D ∘ e.symm
  have hvec : (Matrix.omegaProj D).submatrix e.symm e.symm = Matrix.vecMulVec ψ (star ψ) := by
    ext i j
    simp [Matrix.omegaProj, Matrix.vecMulVec_apply, ψ]
  have hAsub : (A.submatrix e.symm e.symm).PosSemidef := hA.submatrix _
  have hsub : (Matrix.omegaProj D - A).submatrix e.symm e.symm =
      (Matrix.omegaProj D).submatrix e.symm e.symm - A.submatrix e.symm e.symm := rfl
  have hdom : A.submatrix e.symm e.symm ≤ (1 : ℂ) • Matrix.vecMulVec ψ (star ψ) := by
    rw [Matrix.le_iff, one_smul, ← hvec, ← hsub]
    exact (Matrix.le_iff.mp hle).submatrix _
  obtain ⟨a, ha, haeq⟩ :=
    Matrix.PosSemidef.eq_nonneg_smul_vecMulVec_of_le_smul_vecMulVec hAsub ψ hdom
  rw [← hvec] at haeq
  refine ⟨a, ha, ?_⟩
  ext i j
  simpa using congrArg (fun M => M (e i) (e j)) haeq

/-! ### No information without disturbance -/

/-- **No information without disturbance** (Wolf, Chapter 2, line 154), component form.

If a family of completely positive maps `T α : M_d → M_d` sums to the identity, then
every component is a nonnegative multiple of the identity. -/
theorem exists_nonneg_smul_id_of_isCPMap_of_sum_eq_id
    {T : ι → Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hCP : ∀ α, IsCPMap (T α)) (hsum : ∑ α, T α = LinearMap.id) (α : ι) :
    ∃ c : ℝ, 0 ≤ c ∧ T α = (c : ℂ) • LinearMap.id := by
  classical
  have hpsd : ∀ β, (ChoiRectangular.choiMatrix (T β)).PosSemidef := fun β =>
    (ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef (T β)).mp (hCP β)
  have hchoisum : ∑ β, ChoiRectangular.choiMatrix (T β) = Matrix.omegaProj D := by
    have hmap : ChoiRectangular.choiMatrix (∑ β, T β) =
        ∑ β, ChoiRectangular.choiMatrix (T β) :=
      map_sum (ChoiRectangular.choiMatrixLinearMap (d := D) (d' := D)) T Finset.univ
    rw [← hmap, hsum, ChoiJamiolkowski.choiMatrix_id]
  have hle : ChoiRectangular.choiMatrix (T α) ≤ Matrix.omegaProj D := by
    rw [← hchoisum]
    exact Finset.single_le_sum (fun β _ => (hpsd β).nonneg) (Finset.mem_univ α)
  obtain ⟨a, ha, haeq⟩ := exists_nonneg_smul_omegaProj_of_le_omegaProj (hpsd α) hle
  obtain ⟨hre, him⟩ := Complex.le_def.mp ha
  have hareal : (a.re : ℂ) = a := Complex.ext (by simp) (by simpa using him)
  refine ⟨a.re, by simpa using hre, ChoiRectangular.choiMatrix_injective ?_⟩
  rw [ChoiRectangular.choiMatrix_smul, ChoiJamiolkowski.choiMatrix_id, hareal, haeq]

/-- **No information without disturbance** (Wolf, Chapter 2, line 154), with the
normalization of the multipliers.

The multipliers `c α` of a no-disturbance instrument are nonnegative and sum to one. -/
theorem exists_nonneg_weights_of_isCPMap_of_sum_eq_id [NeZero D]
    {T : ι → Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hCP : ∀ α, IsCPMap (T α)) (hsum : ∑ α, T α = LinearMap.id) :
    ∃ c : ι → ℝ, (∀ α, 0 ≤ c α) ∧ (∀ α, T α = (c α : ℂ) • LinearMap.id) ∧ ∑ α, c α = 1 := by
  classical
  choose c hc0 hcid using exists_nonneg_smul_id_of_isCPMap_of_sum_eq_id hCP hsum
  have hDne : ((D : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  refine ⟨c, hc0, hcid, ?_⟩
  have happ : ∑ α, T α (1 : Matrix (Fin D) (Fin D) ℂ) = (1 : Matrix (Fin D) (Fin D) ℂ) := by
    simpa using congrArg (fun L => L (1 : Matrix (Fin D) (Fin D) ℂ)) hsum
  have htrace : (∑ α, (c α : ℂ)) * (D : ℂ) = (D : ℂ) := by
    have := congrArg Matrix.trace happ
    simpa [hcid, Matrix.trace_sum, Matrix.trace_smul, Finset.sum_mul] using this
  have hone : (∑ α, (c α : ℂ)) = 1 :=
    mul_right_cancel₀ hDne (by rw [one_mul]; exact htrace)
  exact_mod_cast hone

/-- **No information without disturbance** (Wolf, Chapter 2, line 154), probability form.

For a no-disturbance instrument the probability `tr[T α ρ]` of the outcome `α` is a
nonnegative constant, the same for every `ρ` of unit trace: the outcome carries no
information about the input. -/
theorem exists_nonneg_forall_trace_map_eq_of_isCPMap_of_sum_eq_id
    {T : ι → Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hCP : ∀ α, IsCPMap (T α)) (hsum : ∑ α, T α = LinearMap.id) (α : ι) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ ρ : Matrix (Fin D) (Fin D) ℂ, ρ.trace = 1 → (T α ρ).trace = (c : ℂ) := by
  obtain ⟨c, hc0, hcid⟩ := exists_nonneg_smul_id_of_isCPMap_of_sum_eq_id hCP hsum α
  refine ⟨c, hc0, fun ρ hρ => ?_⟩
  rw [hcid]
  simp [Matrix.trace_smul, hρ]

end Channel

/-- **No information without disturbance** for an instrument (Wolf, Chapter 2, line 154).

If the average map of an instrument is the identity, then each outcome probability is a
nonnegative constant, the same for every input of unit trace: the measurement returns no
information about the input. -/
theorem Instrument.exists_nonneg_forall_probability_eq_of_total_eq_id
    {D n : ℕ} (I : Instrument D n) (hI : I.total = LinearMap.id) (i : Fin n) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ ρ : Matrix (Fin D) (Fin D) ℂ, ρ.trace = 1 → I.probability i ρ = (c : ℂ) :=
  Channel.exists_nonneg_forall_trace_map_eq_of_isCPMap_of_sum_eq_id I.cp hI i

/-! ## Measurements and convex functions (Wolf Theorem 8.9) -/

section MeasurementConvexity

open Matrix
open scoped BigOperators ComplexOrder

namespace Matrix

/-- **Wolf, Theorem 8.9 (measurements and convex functions).** Let `{Pᵢ}_{i < m}` be a POVM on
`M_d(ℂ)` with `m ≥ d` and `tr Pᵢ = d/m`, let `ρ` be positive semidefinite, and let `f` be convex
with `f(0) ≤ 0`, or `m = d`. Then `∑ᵢ f(tr(Pᵢ ρ)) ≤ tr f(ρ)`. Wolf, Chapter 8, Equation (8.23);
local source `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 365--394. -/
theorem sum_convex_measurement_le {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i, (P i).PosSemidef) (hsum : ∑ i, P i = 1)
    (htr : ∀ i, (P i).trace = ((d : ℂ) / m)) (hdm : d ≤ m)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hf0 : f 0 ≤ 0 ∨ m = d) :
    ∑ i, f ((P i * ρ).trace.re) ≤ (cfc f ρ).trace.re := by
  have hH := hρ.isHermitian.isSelfAdjoint
  have hfc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have hdm' : (d : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hdm) (Nat.cast_nonneg m)
  have hre (i) : (P i).trace.re = (d : ℝ) / m := by
    rw [htr i, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re]
  -- A supporting line `s t + b` of `f` at `p = tr(Pᵢ ρ)` lies below `f` on the spectrum and at `0`.
  have hJ (i) : f ((P i * ρ).trace.re) ≤ (P i * cfc f ρ).trace.re + (1 - (d : ℝ) / m) * f 0 := by
    set p := (P i * ρ).trace.re
    obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ t, s * t + (f p - s * p) ≤ f t := by
      refine ⟨derivWithin f (Set.Ioi p) p, fun t ↦ ?_⟩
      have hp : p ∈ interior (Set.univ : Set ℝ) := by simp
      rcases lt_trichotomy t p with h | rfl | h
      · have h1 := (hf.slope_le_leftDeriv_of_mem_interior (Set.mem_univ t) hp h).trans
          (hf.leftDeriv_le_rightDeriv_of_mem_interior hp)
        rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
        linarith
      · linarith
      · have h1 := hf.rightDeriv_le_slope_of_mem_interior hp (Set.mem_univ t) h
        rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
        linarith
    have hle : s • ρ + (f p - s * p) • 1 ≤ cfc f ρ := by
      have h : s • ρ + (f p - s * p) • 1 = cfc (fun t ↦ s * t + (f p - s * p)) ρ := by
        rw [cfc_add_const _ _ _, cfc_const_mul_id s ρ, Algebra.algebraMap_eq_smul_one]
      rw [h]
      exact cfc_mono fun t _ ↦ hs t
    have h := (Complex.nonneg_iff.1 ((hP i).trace_mul_nonneg (Matrix.le_iff.1 hle))).1
    have h0 := mul_le_mul_of_nonneg_left (hs 0) (sub_nonneg.2 hdm')
    simp only [Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, Matrix.mul_smul, trace_smul,
      Matrix.mul_one, Complex.sub_re, Complex.add_re, Complex.smul_re, hre, smul_eq_mul] at h
    linear_combination h + h0
  calc _ ≤ ∑ i, ((P i * cfc f ρ).trace.re + (1 - (d : ℝ) / m) * f 0) :=
        Finset.sum_le_sum fun i _ ↦ hJ i
    _ = (cfc f ρ).trace.re + (m - d) * f 0 := by
        rw [Finset.sum_add_distrib, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hsum,
          Matrix.one_mul]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · obtain rfl : d = 0 := by omega
          simp
        · simp; field_simp
    _ ≤ _ := by
        have : (0 : ℝ) ≤ m - d := sub_nonneg.2 (by exact_mod_cast hdm)
        rcases hf0 with h | h
        · linarith [mul_nonpos_of_nonneg_of_nonpos this h]
        · simp [h]

end Matrix

end MeasurementConvexity
