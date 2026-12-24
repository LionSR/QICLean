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
theorem exists_nonneg_smul_id_of_isCPMap_of_sum_eq_id [NeZero D]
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
theorem exists_nonneg_forall_trace_map_eq_of_isCPMap_of_sum_eq_id [NeZero D]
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
    {D n : ℕ} [NeZero D] (I : Instrument D n) (hI : I.total = LinearMap.id) (i : Fin n) :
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
  classical
  have hH := hρ.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  have hUU : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hρU : ρ = U * diagonal (fun k ↦ (lam k : ℂ)) * Uᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [U, lam, Function.comp_def, Matrix.star_eq_conjTranspose] using this
  let a : Fin m → Fin d → ℝ := fun i k ↦ ((Uᴴ * P i * U) k k).re
  have ha0 : ∀ i k, 0 ≤ a i k := fun i k ↦ by
    have hpsd := (hP i).conjTranspose_mul_mul_same U
    exact (Complex.nonneg_iff.mp hpsd.diag_nonneg).1
  have hp : ∀ i, (P i * ρ).trace.re = ∑ k, a i k * lam k := by
    intro i
    have h1 : (P i * ρ).trace = (Uᴴ * P i * U * diagonal (fun k ↦ (lam k : ℂ))).trace := by
      rw [hρU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    simp only [diag_apply, mul_diagonal, Complex.re_sum, a]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Complex.mul_re]
  have hcol : ∀ k, ∑ i, a i k = 1 := by
    intro k
    have h : ∑ i, Uᴴ * P i * U = 1 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, Matrix.mul_one, hUU]
    have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M k k).re) h
    simpa [a, Matrix.sum_apply] using this
  have hrow : ∀ i, ∑ k, a i k = (d : ℝ) / m := by
    intro i
    have h : (Uᴴ * P i * U).trace = (P i).trace := by
      have hUU' : U * Uᴴ = 1 := by
        have := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.prop
        simpa [U, Matrix.star_eq_conjTranspose] using this
      rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul]
    have hre : ((d : ℂ) / m).re = (d : ℝ) / m := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.ofReal_re]
    have := congrArg Complex.re (h.trans (htr i))
    rw [hre] at this
    simpa [a, Matrix.trace] using this
  have hw1 : (0 : ℝ) ≤ 1 - (d : ℝ) / m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    · rw [sub_nonneg, div_le_one (by exact_mod_cast hm)]
      exact_mod_cast hdm
  -- Jensen's inequality in each row, with the remaining weight on `0`.
  have hJ : ∀ i, f ((P i * ρ).trace.re) ≤ ∑ k, a i k * f (lam k) + (1 - (d : ℝ) / m) * f 0 := by
    intro i
    have hw : ∀ j ∈ (Finset.univ : Finset (Option (Fin d))),
        0 ≤ Option.elim j (1 - (d : ℝ) / m) (fun k ↦ a i k) := by
      intro j _; cases j with
      | none => exact hw1
      | some k => exact ha0 i k
    have hsum1 : ∑ j : Option (Fin d), Option.elim j (1 - (d : ℝ) / m) (fun k ↦ a i k) = 1 := by
      simp [Fintype.sum_option, hrow i]
    have hJ := hf.map_sum_le (t := Finset.univ)
      (w := fun j : Option (Fin d) ↦ Option.elim j (1 - (d : ℝ) / m) (fun k ↦ a i k))
      (p := fun j : Option (Fin d) ↦ Option.elim j 0 lam) hw hsum1 (fun _ _ ↦ Set.mem_univ _)
    rw [hp i]
    simpa [Fintype.sum_option, smul_eq_mul, add_comm] using hJ
  have htrf : (cfc f ρ).trace.re = ∑ k, f (lam k) := by
    rw [hH.cfc_eq]
    simpa using hH.trace_cfc_eq_sum_re f
  rw [htrf]
  calc ∑ i, f ((P i * ρ).trace.re)
      ≤ ∑ i, (∑ k, a i k * f (lam k) + (1 - (d : ℝ) / m) * f 0) :=
        Finset.sum_le_sum fun i _ ↦ hJ i
    _ = ∑ k, f (lam k) + (m - d) * f 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        simp only [← Finset.sum_mul, hcol, one_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        congr 1
        rcases Nat.eq_zero_or_pos m with hm | hm
        · have : d = 0 := by omega
          simp [hm, this]
        · field_simp
    _ ≤ ∑ k, f (lam k) := by
        have hmd : (0 : ℝ) ≤ (m : ℝ) - d := by
          have : (d : ℝ) ≤ m := by exact_mod_cast hdm
          linarith
        rcases hf0 with h | h
        · nlinarith only [hmd, h]
        · simp [h]

end Matrix

end MeasurementConvexity
