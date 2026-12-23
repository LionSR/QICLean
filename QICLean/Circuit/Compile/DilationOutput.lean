/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Isometry.IsometricDomainExtension
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
public import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
public import QICLean.Analysis.TraceNorm.TraceDistance
public import QICLean.Channel.Schmidt.MaximalOverlap
public import QICLean.Circuit.Compile.Dilation

/-!
# Pure outputs of a unitary dilation

A unitary circuit on enlarged sites, with its environments prepared in a basis vector `e₀` and
traced out at the end, is a unitary dilation of the map it computes. If that map sends a pure
state `ψ` to within trace distance `ε` of a pure state `φ`, then the unitary of the circuit
sends `ψ ⊗ e₀` to within `√(2ε)` of a product `φ ⊗ η` with a unit vector `η` of the output
environments. The unitary sends the prepared vector to a unit vector `Ω` whose marginal on the
system is the output of the dilated map, so this is the projection estimate
`Matrix.exists_unit_product_approx_of_pure_marginal` read along the regrouping of the local
products `Z s × F s` into `Config Z × Config F`.

## Main results

* `Matrix.exists_unit_product_approx_of_pure_marginal` — a unit bipartite vector whose first
  marginal is within trace-norm error `ε` of a unit pure state is within `√(2ε)` of a product.
* `QuantumCircuit.Circuit.exists_unit_product_approx` — a dilated map sending `ψ` close to the
  pure state `φ` in trace norm has a unitary sending `ψ ⊗ e₀` close to some `φ ⊗ η`.
* `QuantumCircuit.IsUnitaryDilation.exists_unit_product_approx` — the same for every map with a
  unitary dilation, along the dilating circuit.
* `QuantumCircuit.Circuit.exists_unit_product_branches`,
  `QuantumCircuit.IsUnitaryDilation.exists_unit_product_branches` — measuring the output
  environment of an exact pure-output dilation in its product basis yields branch operators `K_f`
  satisfying `Φ(A) = ∑ f, K_f A K_fᴴ` and `K_f ψ = η_f • φ`.
* `QuantumCircuit.Circuit.inner_env_eq_inner_of_pure_output`,
  `QuantumCircuit.Circuit.not_exists_fixed_env_of_pure_outputs` — inner-product preservation on
  the final environment for a common pure output, obstructing universal environment reset.
-/

@[expose] public section

section PureMarginalApproximation

noncomputable section

open scoped Matrix MatrixOrder ComplexOrder

namespace Matrix

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

omit [DecidableEq S] [DecidableEq E] in
private theorem norm_sq_product_vector (φ : EuclideanSpace ℂ S)
    (η : EuclideanSpace ℂ E) :
    ‖(WithLp.toLp 2 (fun p : S × E ↦ φ p.1 * η p.2) :
      EuclideanSpace ℂ (S × E))‖ ^ 2 = ‖φ‖ ^ 2 * ‖η‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, norm_mul, mul_pow]
  exact (Finset.sum_mul_sum _ _ _ _).symm

omit [DecidableEq S] [DecidableEq E] in
private theorem inner_product_vector_eq
    (Ω : EuclideanSpace ℂ (S × E)) (φ : EuclideanSpace ℂ S)
    (η : EuclideanSpace ℂ E) :
    inner ℂ Ω (WithLp.toLp 2 (fun p : S × E ↦ φ p.1 * η p.2)) =
      inner ℂ (WithLp.toLp 2 (star (WithLp.ofLp φ) ᵥ*
        schmidtCoeffMatrix (WithLp.ofLp Ω)) : EuclideanSpace ℂ E) η := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_toLp_toLp]
  rw [dotProduct_comm, star_dotProduct_eq_trace_conjTranspose_mul]
  change ((schmidtCoeffMatrix (WithLp.ofLp Ω))ᴴ *
    vecMulVec (WithLp.ofLp φ) (WithLp.ofLp η)).trace = _
  rw [mul_vecMulVec, trace_vecMulVec, star_vecMul, star_star]
  exact dotProduct_comm _ _

omit [DecidableEq S] [DecidableEq E] in
private theorem norm_sq_environment_row_eq
    (Ω : EuclideanSpace ℂ (S × E)) (φ : EuclideanSpace ℂ S) :
    ‖(WithLp.toLp 2 (star (WithLp.ofLp φ) ᵥ*
      schmidtCoeffMatrix (WithLp.ofLp Ω)) : EuclideanSpace ℂ E)‖ ^ 2 =
      ((vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)) *
        partialTraceRight (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).trace).re := by
  let C := schmidtCoeffMatrix (WithLp.ofLp Ω)
  let a := star (WithLp.ofLp φ) ᵥ* C
  have h : star a ⬝ᵥ a =
      (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)) * (C * Cᴴ)).trace := by
    calc
      star a ⬝ᵥ a = a ⬝ᵥ (Cᴴ *ᵥ WithLp.ofLp φ) := by
        rw [dotProduct_comm, star_vecMul, star_star]
      _ = star (WithLp.ofLp φ) ⬝ᵥ ((C * Cᴴ) *ᵥ WithLp.ofLp φ) := by
        rw [dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
      _ = _ := by
        rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp,
    dotProduct_comm, h, partialTraceRight_vecMulVec_eq]
  rfl

omit [DecidableEq E] in
private theorem one_sub_environment_mass_le
    (Ω : EuclideanSpace ℂ (S × E)) (φ : EuclideanSpace ℂ S)
    (hΩ : ‖Ω‖ = 1) (hφ : ‖φ‖ = 1) {ε : ℝ}
    (herror : traceNorm
      (partialTraceRight (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) -
        vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) ≤ ε) :
    1 - ‖(WithLp.toLp 2 (star (WithLp.ofLp φ) ᵥ*
      schmidtCoeffMatrix (WithLp.ofLp Ω)) : EuclideanSpace ℂ E)‖ ^ 2 ≤ ε := by
  let ρ := partialTraceRight (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))
  let P := vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))
  have hρ : ρ.PosSemidef := (posSemidef_vecMulVec_self_star _).partialTraceRight
  have hP : P.PosSemidef := posSemidef_vecMulVec_self_star _
  have hρtr : ρ.trace = 1 := by
    change (partialTraceRight (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).trace = 1
    rw [partialTraceRight_vecMulVec_eq]
    exact trace_schmidtCoeffMatrix_mul_conjTranspose_of_norm_one Ω hΩ
  have hPtr : P.trace = 1 := by
    rw [trace_vecMulVec]
    change inner ℂ φ φ = 1
    simp [inner_self_eq_norm_sq_to_K, hφ]
  have hφdot : star (WithLp.ofLp φ) ⬝ᵥ WithLp.ofLp φ = 1 := by
    rw [dotProduct_comm]
    exact hPtr
  have hPP : P * P = P := by
    change vecMulVec _ _ * vecMulVec _ _ = _
    rw [vecMulVec_mul_vecMulVec, hφdot, one_smul]
  have hPle : P ≤ 1 := le_iff.mpr
    (one_sub_vecMulVec_posSemidef_of_sum_normSq_le_one _ (by
      rw [← EuclideanSpace.norm_sq_eq φ, hφ]
      norm_num))
  have hpair := re_trace_mul_sub_le_traceDistance hP.isHermitian hρ.isHermitian
    (hPtr.trans hρtr.symm) hP.nonneg hPle
  have hδ : traceDistance P ρ = traceNorm (ρ - P) / 2 := by
    rw [traceDistance_comm, traceDistance]
  have hmass := norm_sq_environment_row_eq Ω φ
  change _ = ((P * ρ).trace).re at hmass
  change traceNorm (ρ - P) ≤ ε at herror
  rw [hPP, hPtr, Complex.one_re, hδ] at hpair
  have hnn := traceNorm_nonneg (ρ - P)
  linarith

omit [DecidableEq E] in
/-- If the actual first marginal of a unit vector is within full trace-norm
error `ε` of a prescribed normalized pure state, then the actual vector is
within Euclidean distance `√(2 * ε)` of that prescribed vector tensored with
a derived unit environment vector. The environment is not enlarged, and the
error need not be strictly smaller than one. This is the elementary projection
estimate associated with Wolf, Section 8.1, and trace-norm pure-state criteria
such as arXiv:2103.13367v3, paragraph "Phases of matter". -/
theorem exists_unit_product_approx_of_pure_marginal
    (Ω : EuclideanSpace ℂ (S × E)) (φ : EuclideanSpace ℂ S)
    (hΩ : ‖Ω‖ = 1) (hφ : ‖φ‖ = 1) {ε : ℝ}
    (herror : traceNorm
      (partialTraceRight (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) -
        vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) ≤ ε) :
    ∃ η : EuclideanSpace ℂ E, ‖η‖ = 1 ∧
      ‖Ω - WithLp.toLp 2 (fun p : S × E ↦ φ p.1 * η p.2)‖ ≤ Real.sqrt (2 * ε) := by
  classical
  let a : EuclideanSpace ℂ E := WithLp.toLp 2
    (star (WithLp.ofLp φ) ᵥ* schmidtCoeffMatrix (WithLp.ofLp Ω))
  have hmass : 1 - ‖a‖ ^ 2 ≤ ε := one_sub_environment_mass_le Ω φ hΩ hφ herror
  have hprod (η : EuclideanSpace ℂ E) (hη : ‖η‖ = 1) :
      ‖(WithLp.toLp 2 (fun p : S × E ↦ φ p.1 * η p.2) :
        EuclideanSpace ℂ (S × E))‖ = 1 := by
    have h := norm_sq_product_vector φ η
    rw [hφ, hη] at h
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : S × E ↦ φ p.1 * η p.2) :
      EuclideanSpace ℂ (S × E))]
  have hoverlap (η : EuclideanSpace ℂ E) :
      inner ℂ Ω (WithLp.toLp 2 (fun p : S × E ↦ φ p.1 * η p.2)) = inner ℂ a η :=
    inner_product_vector_eq Ω φ η
  by_cases ha : a = 0
  · have hE : Nonempty E := by
      by_contra hE
      let : IsEmpty E := not_nonempty_iff.mp hE
      have hzero : Ω = 0 := by ext ⟨s, e⟩; exact isEmptyElim e
      simp [hzero] at hΩ
    let η : EuclideanSpace ℂ E := EuclideanSpace.single (Classical.choice hE) 1
    have hη : ‖η‖ = 1 := by simp [η]
    refine ⟨η, hη, Real.le_sqrt_of_sq_le ?_⟩
    rw [@norm_sub_sq ℂ, hΩ, hprod η hη, hoverlap, ha, inner_zero_left]
    simp only [map_zero]
    simp only [ha, norm_zero, zero_pow two_ne_zero, sub_zero] at hmass
    linarith
  · let η : EuclideanSpace ℂ E := (‖a‖⁻¹ : ℂ) • a
    have hη : ‖η‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) ha
    have hinner : inner ℂ a η = (‖a‖ : ℂ) := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)]
      rfl
    have hle : ‖a‖ ≤ 1 := by
      have h := norm_inner_le_norm (𝕜 := ℂ) Ω
        (WithLp.toLp 2 (fun p : S × E ↦ φ p.1 * η p.2))
      rw [hoverlap, hinner, hΩ, hprod η hη] at h
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a),
        one_mul] using h
    refine ⟨η, hη, Real.le_sqrt_of_sq_le ?_⟩
    rw [@norm_sub_sq ℂ, hΩ, hprod η hη, hoverlap, hinner, RCLike.re_to_complex,
      Complex.ofReal_re]
    nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hle)]

end Matrix

end

end PureMarginalApproximation

open Matrix ManyBody

namespace QuantumCircuit

/-- Reindexing a vector along an equivalence preserves its Euclidean norm. -/
private theorem norm_toLp_comp_equiv {α β : Type} [Fintype α] [Fintype β] (σ : α ≃ β)
    (g : β → ℂ) :
    ‖(WithLp.toLp 2 (g ∘ σ) : EuclideanSpace ℂ α)‖ = ‖(WithLp.toLp 2 g : EuclideanSpace ℂ β)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp σ (fun b ↦ ‖g b‖ ^ 2)

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
  {X Z E F : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]
  [∀ s, Fintype (F s)] [∀ s, DecidableEq (F s)]

omit [∀ s, DecidableEq (X s)] in
/-- The vector `ψ ⊗ e₀` of the enlarged sites has the norm of `ψ`. -/
private theorem norm_prepared (e₀ : ∀ s, E s) (ψ : EuclideanSpace ℂ (Config X)) :
    ‖(WithLp.toLp 2 (fun w : Config (fun s ↦ X s × E s) ↦
        if (fun s ↦ (w s).2) = e₀ then ψ (fun s ↦ (w s).1) else 0) :
          EuclideanSpace ℂ (Config fun s ↦ X s × E s))‖ = ‖ψ‖ := by
  set v : Config (fun s ↦ X s × E s) → ℂ := fun w ↦
    if (fun s ↦ (w s).2) = e₀ then ψ (fun s ↦ (w s).1) else 0
  rw [← norm_toLp_comp_equiv (Equiv.arrowProdEquivProdArrow S X E).symm v,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change ∑ f : Config E, ‖if f = e₀ then ψ x else 0‖ ^ 2 = _
  simp [apply_ite, Finset.sum_ite_eq']

/-- **Pure outputs of a unitary dilation.** Let a unitary circuit `c` on the enlarged sites
`X s × E s → Z s × F s`, with the environments prepared in the basis vector `e₀` and the output
environments traced out, send the pure state `ψ` to within trace distance `ε` of the pure state
`φ`: the full trace norm of the difference of the output and `|φ⟩⟨φ|` is at most `ε`. Then the
unitary of the circuit sends `ψ ⊗ e₀` to within `√(2ε)` of `φ ⊗ η` for some unit vector `η` of
the output environments. At `ε = 0` this is the exact pure case: the unitary sends `ψ ⊗ e₀` to
a product `φ ⊗ η`.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter" (the trace-norm criterion);
the projection estimate is `Matrix.exists_unit_product_approx_of_pure_marginal`. -/
theorem Circuit.exists_unit_product_approx (e₀ : ∀ s, E s)
    (c : Circuit Γ KrausGate (fun s ↦ X s × E s) (fun s ↦ Z s × F s))
    (hc : c.Forall KrausGate.ev KrausFamily.IsUnitary)
    (ψ : EuclideanSpace ℂ (Config X)) (φ : EuclideanSpace ℂ (Config Z))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {ε : ℝ}
    (herror : traceNorm
      (((traceCircuit Γ Z F).map KrausGate.ev ∘ₗ c.map KrausGate.ev ∘ₗ
          (prepareCircuit Γ e₀).map KrausGate.ev)
        (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) -
        vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) ≤ ε)
    (p : c.Index) :
    ∃ η : EuclideanSpace ℂ (Config F), ‖η‖ = 1 ∧
      ‖(WithLp.toLp 2 (c.kraus KrausGate.ev p *ᵥ fun w ↦
          if (fun s ↦ (w s).2) = e₀ then ψ (fun s ↦ (w s).1) else 0) -
        WithLp.toLp 2 (fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)) :
          EuclideanSpace ℂ (Config fun s ↦ Z s × F s))‖ ≤ Real.sqrt (2 * ε) := by
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev (hc.mono fun _ hK ↦ hK.1)
  let _ : Unique (c.krausFamily KrausGate.ev).Index := u
  have hp : p = default := u.uniq p
  subst hp
  set U := c.kraus KrausGate.ev default
  set v : Config (fun s ↦ X s × E s) → ℂ := fun w ↦
    if (fun s ↦ (w s).2) = e₀ then ψ (fun s ↦ (w s).1) else 0 with hv
  have hUU : Uᴴ * U = 1 := by
    have hTP := Circuit.isTP_krausFamily KrausGate.ev c (hc.mono fun _ hK ↦ hK.isTP)
    rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect, Fintype.sum_unique] at hTP
  have hprep : (prepareCircuit Γ e₀).map KrausGate.ev
      (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) = vecMulVec v (star v) := by
    ext w w'
    rw [map_prepareCircuit_apply]
    by_cases hw : (fun s ↦ (w s).2) = e₀ <;> by_cases hw' : (fun s ↦ (w' s).2) = e₀ <;>
      simp [hv, hw, hw', vecMulVec_apply]
  have hcirc : c.map KrausGate.ev (vecMulVec v (star v)) =
      vecMulVec (U *ᵥ v) (star (U *ᵥ v)) := by
    rw [Circuit.map, KrausFamily.map_apply, Fintype.sum_unique, mul_vecMulVec, vecMulVec_mul,
      star_mulVec]
    rfl
  let e := Equiv.arrowProdEquivProdArrow S Z F
  let Ω : EuclideanSpace ℂ (Config Z × Config F) := WithLp.toLp 2 ((U *ᵥ v) ∘ e.symm)
  have htrace : ((traceCircuit Γ Z F).map KrausGate.ev ∘ₗ c.map KrausGate.ev ∘ₗ
      (prepareCircuit Γ e₀).map KrausGate.ev)
        (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) =
      partialTraceRight (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hprep, hcirc]
    ext y y'
    rw [map_traceCircuit_apply]
    rfl
  have hΩ : ‖Ω‖ = 1 := by
    rw [norm_toLp_comp_equiv, Matrix.norm_toLp_mulVec_of_isometry U hUU (WithLp.toLp 2 v),
      hv, norm_prepared, hψ]
  obtain ⟨η, hη, hb⟩ :=
    exists_unit_product_approx_of_pure_marginal Ω φ hΩ hφ (htrace ▸ herror)
  refine ⟨η, hη, le_of_eq_of_le ?_ hb⟩
  rw [← WithLp.toLp_sub, ← norm_toLp_comp_equiv e.symm]
  rfl

/-- **Pure outputs of a dilated map.** If a map `Φ` with a unitary dilation of depth at most `T`,
with environments at the sites of `D` and every basis outside `D` of at most `B` elements, sends
the pure state `ψ` to within trace distance `ε` of the pure state `φ`, then some dilating circuit
of `Φ` has a unitary sending `ψ ⊗ e₀` to within `√(2ε)` of `φ ⊗ η` for a unit vector `η` of the
output environments.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter" (the trace-norm criterion),
and paragraph "State transformations with QC and LOCC" (ancillas prepared in a product state). -/
theorem IsUnitaryDilation.exists_unit_product_approx {D : Finset S} {B T : ℕ}
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsUnitaryDilation Γ D B T Φ) (ψ : EuclideanSpace ℂ (Config X))
    (φ : EuclideanSpace ℂ (Config Z)) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {ε : ℝ}
    (herror : traceNorm
      (Φ (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) -
        vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) ≤ ε) :
    ∃ (E F : S → Type) (_ : ∀ s, Fintype (E s)) (_ : ∀ s, DecidableEq (E s))
      (_ : ∀ s, Fintype (F s)) (_ : ∀ s, DecidableEq (F s)) (e₀ : ∀ s, E s)
      (c : Circuit Γ KrausGate (fun s ↦ X s × E s) (fun s ↦ Z s × F s)),
      (∀ s ∉ D, Subsingleton (E s) ∧ Subsingleton (F s)) ∧ c.IsDimBounded Dᶜ B ∧
      c.Forall KrausGate.ev KrausFamily.IsUnitary ∧ c.IsUnbranched ∧ c.depth ≤ T ∧
      Φ = (traceCircuit Γ Z F).map KrausGate.ev ∘ₗ c.map KrausGate.ev ∘ₗ
        (prepareCircuit Γ e₀).map KrausGate.ev ∧
      ∀ p : c.Index, ∃ η : EuclideanSpace ℂ (Config F), ‖η‖ = 1 ∧
        ‖(WithLp.toLp 2 (c.kraus KrausGate.ev p *ᵥ fun w ↦
            if (fun s ↦ (w s).2) = e₀ then ψ (fun s ↦ (w s).1) else 0) -
          WithLp.toLp 2 (fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)) :
            EuclideanSpace ℂ (Config fun s ↦ Z s × F s))‖ ≤ Real.sqrt (2 * ε) := by
  obtain ⟨E, F, i₁, i₂, i₃, i₄, e₀, c, hD, hB, hu, hb, hd, rfl⟩ := h
  exact ⟨E, F, i₁, i₂, i₃, i₄, e₀, c, hD, hB, hu, hb, hd, rfl,
    c.exists_unit_product_approx e₀ hu ψ φ hψ hφ herror⟩

private theorem sum_filter_snd_eq {S : Type} [Fintype S] [DecidableEq S] {X E : S → Type}
    [∀ s, Fintype (X s)] [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]
    (e₀ : ∀ s, E s) (g : Config (fun s ↦ X s × E s) → ℂ) :
    ∑ w ∈ Finset.univ.filter (fun w : Config (fun s ↦ X s × E s) ↦ (fun s ↦ (w s).2) = e₀), g w =
      ∑ x : Config X, g (fun s ↦ (x s, e₀ s)) := by
  refine Finset.sum_bij (fun w _ ↦ fun s ↦ (w s).1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro w₁ hw₁ w₂ hw₂ h
    have h₁ := (Finset.mem_filter.mp hw₁).2
    have h₂ := (Finset.mem_filter.mp hw₂).2
    funext s
    exact Prod.ext (congrFun h s) ((congrFun h₁ s).trans (congrFun h₂ s).symm)
  · intro x _
    exact ⟨fun s ↦ (x s, e₀ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro w hw
    have h₁ := (Finset.mem_filter.mp hw).2
    have hweq : w = fun s ↦ ((w s).1, e₀ s) := funext fun s ↦ Prod.ext rfl (congrFun h₁ s)
    conv_lhs => rw [hweq]

/-- **Environment measurement branches of an exact pure output.** For a unitary dilation `c` with
initialized environment `e₀` whose dilated map sends `|ψ⟩⟨ψ|` exactly to `|φ⟩⟨φ|`, projecting the
output environment onto each product basis configuration `f : Config F` gives Kraus branch
operators `K f` satisfying `Φ(A) = ∑ f, K f * A * (K f)ᴴ` for every operator `A` and
`K f *ᵥ ψ = η f • φ` for a unit vector `η` of the output environments.

Source: arXiv:2103.13367, main text, paragraph "State transformations with QC and LOCC" (measuring
ancillas in a product basis after a unitary dilation of a pure-state conversion). -/
theorem Circuit.exists_unit_product_branches (e₀ : ∀ s, E s)
    (c : Circuit Γ KrausGate (fun s ↦ X s × E s) (fun s ↦ Z s × F s))
    (hc : c.Forall KrausGate.ev KrausFamily.IsUnitary)
    (ψ : EuclideanSpace ℂ (Config X)) (φ : EuclideanSpace ℂ (Config Z))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hexact :
      ((traceCircuit Γ Z F).map KrausGate.ev ∘ₗ c.map KrausGate.ev ∘ₗ
          (prepareCircuit Γ e₀).map KrausGate.ev)
        (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) =
      vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) :
    ∃ (K : Config F → Matrix (Config Z) (Config X) ℂ) (η : EuclideanSpace ℂ (Config F)),
      ‖η‖ = 1 ∧
      (∀ A : Matrix (Config X) (Config X) ℂ,
        ((traceCircuit Γ Z F).map KrausGate.ev ∘ₗ c.map KrausGate.ev ∘ₗ
            (prepareCircuit Γ e₀).map KrausGate.ev) A =
          ∑ f : Config F, K f * A * (K f)ᴴ) ∧
      ∀ f : Config F, K f *ᵥ WithLp.ofLp ψ = η f • WithLp.ofLp φ := by
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev (hc.mono fun _ hK ↦ hK.1)
  let _ : Unique (c.krausFamily KrausGate.ev).Index := u
  have herror : traceNorm
      (((traceCircuit Γ Z F).map KrausGate.ev ∘ₗ c.map KrausGate.ev ∘ₗ
          (prepareCircuit Γ e₀).map KrausGate.ev)
        (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) -
        vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) ≤ 0 := by
    rw [hexact, sub_self, traceNorm_zero]
  obtain ⟨η, hη, hdist⟩ := c.exists_unit_product_approx e₀ hc ψ φ hψ hφ herror default
  rw [mul_zero, Real.sqrt_zero] at hdist
  have hvec :
      (c.kraus KrausGate.ev default *ᵥ fun w ↦
          if (fun s ↦ (w s).2) = e₀ then ψ (fun s ↦ (w s).1) else 0) =
        fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2) := by
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hdist)
    exact congrArg WithLp.ofLp h0
  let U := c.kraus KrausGate.ev default
  have hc_map (M : Matrix (Config fun s ↦ X s × E s) (Config fun s ↦ X s × E s) ℂ) :
      c.map KrausGate.ev M = U * M * Uᴴ := by
    rw [Circuit.map, KrausFamily.map_apply, Fintype.sum_unique]
    rfl
  let K : Config F → Matrix (Config Z) (Config X) ℂ := fun f z x ↦
    U (fun s ↦ (z s, f s)) (fun s ↦ (x s, e₀ s))
  refine ⟨K, η, hη, fun A ↦ ?_, fun f ↦ ?_⟩
  · ext z z'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, map_traceCircuit_apply, hc_map]
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hinner (w : Config fun s ↦ X s × E s) :
        ∑ w₁, U (fun s ↦ (z s, f s)) w₁ *
            (prepareCircuit Γ e₀).map KrausGate.ev A w₁ w =
          if (fun s ↦ (w s).2) = e₀ then
            ∑ x₁, K f z x₁ * A x₁ (fun s ↦ (w s).1) else 0 := by
      by_cases hw : (fun s ↦ (w s).2) = e₀
      · rw [ite_eq_left hw]
        calc
          ∑ w₁, U (fun s ↦ (z s, f s)) w₁ *
              (prepareCircuit Γ e₀).map KrausGate.ev A w₁ w
            = ∑ w₁ ∈ Finset.univ.filter (fun w₁ ↦ (fun s ↦ (w₁ s).2) = e₀),
                U (fun s ↦ (z s, f s)) w₁ * A (fun s ↦ (w₁ s).1) (fun s ↦ (w s).1) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
              by_cases hw₁ : (fun s ↦ (w₁ s).2) = e₀ <;>
                simp [map_prepareCircuit_apply, hw, hw₁]
          _ = ∑ x₁ : Config X, K f z x₁ * A x₁ (fun s ↦ (w s).1) :=
              sum_filter_snd_eq e₀ fun w₁ ↦
                U (fun s ↦ (z s, f s)) w₁ * A (fun s ↦ (w₁ s).1) (fun s ↦ (w s).1)
      · rw [ite_eq_right hw]
        exact Finset.sum_eq_zero fun w₁ _ ↦ by simp [map_prepareCircuit_apply, hw]
    simp_rw [hinner]
    calc
      ∑ w, (if (fun s ↦ (w s).2) = e₀ then ∑ x₁, K f z x₁ * A x₁ (fun s ↦ (w s).1) else 0) *
          star (U (fun s ↦ (z' s, f s)) w)
        = ∑ w ∈ Finset.univ.filter (fun w ↦ (fun s ↦ (w s).2) = e₀),
            (∑ x₁, K f z x₁ * A x₁ (fun s ↦ (w s).1)) *
              star (U (fun s ↦ (z' s, f s)) w) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ x₂ : Config X, (∑ x₁, K f z x₁ * A x₁ x₂) * star (K f z' x₂) :=
          sum_filter_snd_eq e₀ fun w ↦
            (∑ x₁, K f z x₁ * A x₁ (fun s ↦ (w s).1)) * star (U (fun s ↦ (z' s, f s)) w)
  · ext z
    have hz := congrFun hvec (fun s ↦ (z s, f s))
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hz ⊢
    rw [mul_comm (η f) (φ z), ← hz]
    symm
    calc
      ∑ w, U (fun s ↦ (z s, f s)) w *
          (if (fun s ↦ (w s).2) = e₀ then ψ (fun s ↦ (w s).1) else 0)
        = ∑ w ∈ Finset.univ.filter (fun w ↦ (fun s ↦ (w s).2) = e₀),
            U (fun s ↦ (z s, f s)) w * ψ (fun s ↦ (w s).1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ x : Config X, K f z x * ψ x :=
          sum_filter_snd_eq e₀ fun w ↦ U (fun s ↦ (z s, f s)) w * ψ (fun s ↦ (w s).1)

/-- **Environment measurement branches for a dilated map.** If `Φ` admits a unitary dilation of
depth at most `T` with environments on `D` and bases outside `D` bounded by `B`, and `Φ` sends
`|ψ⟩⟨ψ|` exactly to `|φ⟩⟨φ|`, then a dilating circuit yields product-basis environment branch
operators `K f` satisfying `Φ(A) = ∑ f, K f * A * (K f)ᴴ` and `K f *ᵥ ψ = η f • φ`. -/
theorem IsUnitaryDilation.exists_unit_product_branches {D : Finset S} {B T : ℕ}
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsUnitaryDilation Γ D B T Φ) (ψ : EuclideanSpace ℂ (Config X))
    (φ : EuclideanSpace ℂ (Config Z)) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hexact : Φ (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) =
      vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) :
    ∃ (F : S → Type) (_ : ∀ s, Fintype (F s)) (_ : ∀ s, DecidableEq (F s))
      (K : Config F → Matrix (Config Z) (Config X) ℂ) (η : EuclideanSpace ℂ (Config F)),
      (∀ s ∉ D, Subsingleton (F s)) ∧ ‖η‖ = 1 ∧
      (∀ A : Matrix (Config X) (Config X) ℂ, Φ A = ∑ f : Config F, K f * A * (K f)ᴴ) ∧
      ∀ f : Config F, K f *ᵥ WithLp.ofLp ψ = η f • WithLp.ofLp φ := by
  obtain ⟨E, F, i₁, i₂, i₃, i₄, e₀, c, hD, -, hu, -, -, rfl⟩ := h
  obtain ⟨K, η, hη, hmap, hbranch⟩ := c.exists_unit_product_branches e₀ hu ψ φ hψ hφ hexact
  exact ⟨F, i₃, i₄, K, η, fun s hs ↦ (hD s hs).2, hη, hmap, hbranch⟩

omit [∀ s, DecidableEq (Z s)] [∀ s, DecidableEq (F s)] in
/-- **Inner-product preservation on the discarded environment.** If a unitary dilation `c` with
initialized environment `e₀` sends both `ψ₁ ⊗ e₀` and `ψ₂ ⊗ e₀` to exact products `φ ⊗ η₁` and
`φ ⊗ η₂` with a common unit system output `φ`, then `⟨η₁, η₂⟩ = ⟨ψ₁, ψ₂⟩`. In particular,
orthogonal inputs produce orthogonal final environments.

Source: arXiv:2103.13367, main text, paragraph "State transformations with QC and LOCC"
(obstruction to resetting the final ancilla state to a fixed input-independent state). -/
theorem Circuit.inner_env_eq_inner_of_pure_output (e₀ : ∀ s, E s)
    (c : Circuit Γ KrausGate (fun s ↦ X s × E s) (fun s ↦ Z s × F s))
    (hc : c.Forall KrausGate.ev KrausFamily.IsUnitary)
    (p : c.Index) (φ : EuclideanSpace ℂ (Config Z)) (hφ : ‖φ‖ = 1)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Config X))
    (η₁ η₂ : EuclideanSpace ℂ (Config F))
    (h₁ : (c.kraus KrausGate.ev p *ᵥ fun w ↦
        if (fun s ↦ (w s).2) = e₀ then ψ₁ (fun s ↦ (w s).1) else 0) =
      fun w ↦ φ (fun s ↦ (w s).1) * η₁ (fun s ↦ (w s).2))
    (h₂ : (c.kraus KrausGate.ev p *ᵥ fun w ↦
        if (fun s ↦ (w s).2) = e₀ then ψ₂ (fun s ↦ (w s).1) else 0) =
      fun w ↦ φ (fun s ↦ (w s).1) * η₂ (fun s ↦ (w s).2)) :
    @inner ℂ _ _ η₁ η₂ = @inner ℂ _ _ ψ₁ ψ₂ := by
  classical
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev (hc.mono fun _ hK ↦ hK.1)
  let _ : Unique (c.krausFamily KrausGate.ev).Index := u
  have hp : p = default := u.uniq p
  subst hp
  set U := c.kraus KrausGate.ev default
  have hUU : Uᴴ * U = 1 := by
    have hTP := Circuit.isTP_krausFamily KrausGate.ev c (hc.mono fun _ hK ↦ hK.isTP)
    rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect, Fintype.sum_unique] at hTP
  set v₁ : Config (fun s ↦ X s × E s) → ℂ := fun w ↦
    if (fun s ↦ (w s).2) = e₀ then ψ₁ (fun s ↦ (w s).1) else 0
  set v₂ : Config (fun s ↦ X s × E s) → ℂ := fun w ↦
    if (fun s ↦ (w s).2) = e₀ then ψ₂ (fun s ↦ (w s).1) else 0
  have hU_dot : star (U *ᵥ v₁) ⬝ᵥ (U *ᵥ v₂) = star v₁ ⬝ᵥ v₂ := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hUU, one_mulVec]
  have hlhs : star (U *ᵥ v₁) ⬝ᵥ (U *ᵥ v₂) = @inner ℂ _ _ η₁ η₂ := by
    rw [h₁, h₂]
    have hφ_dot : ∑ z : Config Z, star (φ z) * φ z = 1 := by
      have hinner : (@inner ℂ _ _ φ φ) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hφ]
        norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
      simpa only [Pi.star_apply, mul_comm] using hinner
    calc
      star (fun w : Config (fun s ↦ Z s × F s) ↦ φ (fun s ↦ (w s).1) * η₁ (fun s ↦ (w s).2)) ⬝ᵥ
          (fun w ↦ φ (fun s ↦ (w s).1) * η₂ (fun s ↦ (w s).2))
        = ∑ w : Config (fun s ↦ Z s × F s),
            (star (φ (fun s ↦ (w s).1)) * φ (fun s ↦ (w s).1)) *
              (star (η₁ (fun s ↦ (w s).2)) * η₂ (fun s ↦ (w s).2)) := by
          simp only [dotProduct, Pi.star_apply, star_mul']
          refine Finset.sum_congr rfl fun w _ ↦ by ring
      _ = ∑ p : Config Z × Config F,
            (star (φ p.1) * φ p.1) * (star (η₁ p.2) * η₂ p.2) := by
          exact (Equiv.arrowProdEquivProdArrow S Z F).sum_comp
            (fun p : Config Z × Config F ↦ (star (φ p.1) * φ p.1) * (star (η₁ p.2) * η₂ p.2))
      _ = (∑ z : Config Z, star (φ z) * φ z) * (∑ f : Config F, star (η₁ f) * η₂ f) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ = @inner ℂ _ _ η₁ η₂ := by
          rw [hφ_dot, one_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun f _ ↦ mul_comm _ _
  have hrhs : star v₁ ⬝ᵥ v₂ = @inner ℂ _ _ ψ₁ ψ₂ := by
    calc
      star v₁ ⬝ᵥ v₂
        = ∑ p : Config X × Config E,
            star (if p.2 = e₀ then ψ₁ p.1 else 0) * (if p.2 = e₀ then ψ₂ p.1 else 0) := by
          exact (Equiv.arrowProdEquivProdArrow S X E).sum_comp
            (fun p : Config X × Config E ↦
              star (if p.2 = e₀ then ψ₁ p.1 else 0) * (if p.2 = e₀ then ψ₂ p.1 else 0))
      _ = ∑ x : Config X, star (ψ₁ x) * ψ₂ x := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single e₀ (fun e _ he ↦ by simp [he])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
      _ = @inner ℂ _ _ ψ₁ ψ₂ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [← hlhs, ← hrhs, hU_dot]

omit [∀ s, DecidableEq (Z s)] [∀ s, Fintype (F s)] [∀ s, DecidableEq (F s)] in
/-- **Obstruction to universal environment reset.** No unitary dilation sending two orthogonal
inputs `ψ₁, ψ₂` with `‖ψ₁‖ = 1` to a common pure unit output `φ` can return the output environment
to a single input-independent state `η₀`. -/
theorem Circuit.not_exists_fixed_env_of_pure_outputs [∀ s, Finite (F s)] (e₀ : ∀ s, E s)
    (c : Circuit Γ KrausGate (fun s ↦ X s × E s) (fun s ↦ Z s × F s))
    (hc : c.Forall KrausGate.ev KrausFamily.IsUnitary)
    (p : c.Index) (φ : EuclideanSpace ℂ (Config Z)) (hφ : ‖φ‖ = 1)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Config X)) (hψ₁ : ‖ψ₁‖ = 1)
    (horth : @inner ℂ _ _ ψ₁ ψ₂ = 0) :
    ¬ ∃ η₀ : EuclideanSpace ℂ (Config F),
      (c.kraus KrausGate.ev p *ᵥ fun w ↦
          if (fun s ↦ (w s).2) = e₀ then ψ₁ (fun s ↦ (w s).1) else 0) =
        (fun w ↦ φ (fun s ↦ (w s).1) * η₀ (fun s ↦ (w s).2)) ∧
      (c.kraus KrausGate.ev p *ᵥ fun w ↦
          if (fun s ↦ (w s).2) = e₀ then ψ₂ (fun s ↦ (w s).1) else 0) =
        (fun w ↦ φ (fun s ↦ (w s).1) * η₀ (fun s ↦ (w s).2)) := by
  have : ∀ s, Fintype (F s) := fun s ↦ Fintype.ofFinite (F s)
  rintro ⟨η₀, h₁, h₂⟩
  have h11 := c.inner_env_eq_inner_of_pure_output e₀ hc p φ hφ ψ₁ ψ₁ η₀ η₀ h₁ h₁
  have h12 := c.inner_env_eq_inner_of_pure_output e₀ hc p φ hφ ψ₁ ψ₂ η₀ η₀ h₁ h₂
  rw [horth] at h12
  rw [h12, inner_self_eq_norm_sq_to_K, hψ₁] at h11
  norm_num at h11

end QuantumCircuit
