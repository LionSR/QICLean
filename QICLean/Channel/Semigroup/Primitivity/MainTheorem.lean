/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Semigroup.Primitivity.Basic
public import QICLean.Channel.Irreducible.Basic
public import QICLean.Channel.Peripheral.Spectrum.Spectrum
public import QICLean.Channel.Semigroup.Kernel
public import QICLean.Channel.Peripheral.Irreducible.IrreducibleChannel
public import QICLean.Channel.Semigroup.Primitivity.SpectralMapping
public import QICLean.Spectral.Radius.PowerDecay
import QICLean.Channel.Irreducible.Ergodicity
import QICLean.Channel.Irreducible.PositiveMapSpectralCharacterization
import QICLean.Channel.Irreducible.CollatzWielandt

/-!
# Irreducible quantum dynamical semigroups are primitive — Proposition 7.5

Let `T_t = exp(tL)` be a quantum dynamical semigroup.

## Main results

* `irreducible_semigroup_implies_primitive`: if `T_{t₀}` is irreducible for some `t₀ > 0`, then
  `T_t` is primitive and irreducible for every `t > 0`.
* `wolf_prop_7_5_full_equivalence`: the five equivalent conditions of Wolf Proposition 7.5.

## Proof outline

1. If one slice is irreducible, its unique stationary density matrix `σ` is faithful and spans
   `ker L` (`exists_hasSimpleKernel_of_irreducible_time`).
2. If a faithful `σ` spans `ker L`, then `T_u` is irreducible for all small `u > 0`, since the
   fixed points of `T_u` are then exactly `ker L`. A nonzero imaginary eigenvalue `iθ` of `L` is
   impossible: for a small time `u` with `u |θ|` rational, `exp(iuθ)` would be a peripheral
   eigenvalue of the irreducible channel `T_u`, hence a root of unity, and `π` would be rational.
3. By reverse spectral mapping every peripheral eigenvalue of `T_t`, `t > 0`, is `exp(tμ)` with
   `Re μ = 0`, so it is `1`; and a fixed point of `T_t` outside `ker L` would produce a nonzero
   imaginary eigenvalue. Hence `T_t` is primitive and irreducible
   (`HasSimpleKernel.isPrimitive_and_isIrreducibleMap`).
4. The powers of the primitive channel `T_1` contract the traceless matrices, and `T_s` is bounded
   for `s ∈ [0, 1]`, so the semigroup relaxes to `σ`. Conversely, every stationary density matrix of
   `T_1` equals the limit of a relaxing semigroup, so `T_1` is irreducible.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 7.1,
  Proposition 7.5][Wolf2012Quantum]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder TNOperatorSpace Topology
open Matrix Filter

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The powers of an irreducible primitive channel tend to zero on traceless matrices. -/
theorem primitive_channel_pow_tendsto_zero_of_trace_zero [NeZero D]
    (E : Mat →ₗ[ℂ] Mat) (hE : IsChannel E) (hIrr : IsIrreducibleMap E) (hPrim : IsPrimitive E)
    {X : Mat} (htrX : Matrix.trace X = 0) :
    Tendsto (fun n : ℕ => (E ^ n) X) atTop (𝓝 0) := by
  obtain ⟨σ, hσ, hσpd, hfix, -⟩ :=
    IsPositiveMap.exists_unique_density_fixedPoint_of_irreducible E hE.pos hE.tp hIrr
  obtain ⟨htr, hgap⟩ := spectralRadius_compl_lt_one_of_primitive_fixedPoint_of_irreducible_channel
    E hE hIrr hPrim σ hσ.1 hσpd.isUnit.ne_zero hfix
  obtain ⟨C, r, -, hr0, hr1, hbound⟩ := geometric_apply_bound_of_spectralRadius_lt_one _ hgap
  refine squeeze_zero_norm' ?_ (by simpa using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C).mul_const ‖X‖)
  filter_upwards [eventually_ge_atTop 1] with n hn
  convert hbound n X using 2
  have hPX : fixedPointProj σ htr X = 0 := by simp [fixedPointProj, htrX]
  rw [pow_eq_fixedPointProj_add_compl_pow E htr hE.tp hfix hn, ← map_pow, LinearMap.add_apply,
    hPX, zero_add]
  rfl

variable {L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
  {T : ℝ → Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}

/-- **Wolf Proposition 7.5, (1) → (5).** The stationary density matrix of an irreducible slice of a
quantum dynamical semigroup is faithful and spans the kernel of the generator. -/
theorem exists_hasSimpleKernel_of_irreducible_time [NeZero D] (hT : IsQuantumDynSemigroup T)
    (hexp : ∀ t : ℝ, 0 ≤ t → T t = expSemigroup L t) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hirr : IsIrreducibleMap (T t₀)) : ∃ σ ∈ densityMatrices D, HasSimpleKernel L σ := by
  have hE := hT.channel t₀ ht₀.le
  obtain ⟨σ, hσ, hσpd, hfix, huniq⟩ :=
    IsPositiveMap.exists_unique_density_fixedPoint_of_irreducible (T t₀) hE.pos hE.tp hirr
  have hkernel := generator_apply_eq_zero_iff_fixed_nonneg L T hexp
  refine ⟨σ, hσ, (hkernel σ).2 fun u hu ↦ huniq _
    (IsChannel.map_densityMatrices _ (hT.channel u hu) σ hσ) ?_, hσpd, fun X hX ↦ ?_⟩
  · rw [hT.semigroup.semigroup.apply_comm ht₀.le hu, hfix]
  · exact eigenvector_eq_smul_of_irreducible_positive (T t₀) hE.pos hirr zero_le_one hσpd
      (by simpa using hfix) (by simpa using (hkernel X).1 hX t₀ ht₀.le)

namespace HasSimpleKernel

variable [NeZero D] {σ : Matrix (Fin D) (Fin D) ℂ}

/-- If a faithful matrix spans the kernel of the generator, every positive-time channel whose fixed
points lie in that kernel is irreducible. -/
theorem isIrreducibleMap_of_forall_fixedPoint (hσ : HasSimpleKernel L σ)
    (hT : IsQuantumDynSemigroup T) (hexp : ∀ t : ℝ, 0 ≤ t → T t = expSemigroup L t)
    {t : ℝ} (ht : 0 < t) (hfix : ∀ X : Mat, T t X = X → L X = 0) : IsIrreducibleMap (T t) :=
  isIrreducibleMap_of_positive_tracePreserving_posDef_fixedPoint_unique (T t)
    (hT.channel t ht.le).pos (hT.channel t ht.le).tp σ hσ.posDef
    ((generator_apply_eq_zero_iff_fixed_nonneg L T hexp σ).1 hσ.kernel t ht.le)
    fun X _ hX ↦ hσ.unique X (hfix X hX)

/-- If a faithful matrix spans the kernel of the generator of a quantum dynamical semigroup, then
`0` is the only purely imaginary eigenvalue of the generator. For an eigenvalue `iθ ≠ 0`, choose
a rational `q > 0` with `u = q / |θ|` so small that `T_u` is irreducible; then `exp(iuθ)` is a root
of unity although `|uθ| = q` is a positive rational number. -/
theorem eq_zero_of_hasEigenvalue_of_re_eq_zero (hσ : HasSimpleKernel L σ)
    (hT : IsQuantumDynSemigroup T) (hexp : ∀ t : ℝ, 0 ≤ t → T t = expSemigroup L t)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue L μ) (hre : μ.re = 0) : μ = 0 := by
  by_contra hne
  have him : 0 < |μ.im| := abs_pos.2 fun him ↦ hne (Complex.ext hre him)
  obtain ⟨δ, hδ, hfix⟩ :=
    exists_pos_forall_lt_expSemigroup_fixedPoint_iff_generator_apply_eq_zero L
  obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn (mul_pos hδ him)
  set u : ℝ := q / |μ.im|
  have hu : 0 < u := div_pos hq0 him
  have hirr : IsIrreducibleMap (T u) := hσ.isIrreducibleMap_of_forall_fixedPoint hT hexp hu
    fun X hX ↦ (hfix u hu ((div_lt_iff₀ him).2 hqδ) X).1 (hexp u hu.le ▸ hX)
  have hphase : (u : ℂ) * μ = ((u * μ.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
  obtain ⟨p, hp, hroot⟩ := (hT.channel u hu.le).peripheral_isRootOfUnity_of_irreducible hirr
    (μ := Complex.exp ((u : ℂ) * μ))
    ⟨hasEigenvalue_of_eigenvector_eq _ _ X (by
      rw [hexp u hu.le, expSemigroup_apply_eigenvector L X μ hX.apply_eq_smul]) hX.2, by
      rw [hphase, Complex.norm_exp_ofReal_mul_I]⟩
  refine Complex.exp_ofReal_mul_I_pow_ne_one (x := u * μ.im) (q := q) (mod_cast hq0) ?_ hp
    (hphase ▸ hroot)
  rw [abs_mul, abs_of_pos hu, div_mul_cancel₀ _ him.ne']

/-- **Wolf Proposition 7.5, (5) → (2),(3).** If a faithful matrix spans the kernel of the generator
of a quantum dynamical semigroup, every positive-time channel is primitive and irreducible. -/
theorem isPrimitive_and_isIrreducibleMap (hσ : HasSimpleKernel L σ)
    (hT : IsQuantumDynSemigroup T) (hexp : ∀ t : ℝ, 0 ≤ t → T t = expSemigroup L t)
    {t : ℝ} (ht : 0 < t) : IsPrimitive (T t) ∧ IsIrreducibleMap (T t) := by
  have hzero {μ : ℂ} (hμ : Module.End.HasEigenvalue L μ)
      (hnorm : ‖Complex.exp ((t : ℂ) * μ)‖ = 1) : μ = 0 := by
    refine hσ.eq_zero_of_hasEigenvalue_of_re_eq_zero hT hexp hμ ?_
    simpa [Complex.norm_exp, ht.ne'] using hnorm
  refine ⟨isPrimitive_of_unique_norm_one (T t) σ
    ((generator_apply_eq_zero_iff_fixed_nonneg L T hexp σ).1 hσ.kernel t ht.le)
    hσ.posDef.isUnit.ne_zero fun ν hν hnorm ↦ ?_,
    hσ.isIrreducibleMap_of_forall_fixedPoint hT hexp ht fun X hX ↦ by_contra fun hLX ↦ ?_⟩
  · obtain ⟨μ, hμ, rfl⟩ :=
      exists_generator_eigenvalue_of_expSemigroup_hasEigenvalue L t ν (hexp t ht.le ▸ hν)
    simp [hzero hμ hnorm]
  · obtain ⟨μ, hμ0, hμ, hroot⟩ :=
      exists_nonzero_generator_eigenvalue_of_expSemigroup_fixed_not_generator_fixed L t ht.ne'
        (hexp t ht.le ▸ hX) hLX
    exact hμ0 (hzero hμ (by rw [hroot, norm_one]))

/-- **Wolf Proposition 7.5, (5) → (4).** If a faithful density matrix spans the kernel of the
generator of a quantum dynamical semigroup, the semigroup relaxes to it. Write
`t = ⌊t⌋ + s` with `s ∈ [0, 1]`: the powers of `T_1` contract traceless matrices and `T_s` is
uniformly bounded. -/
theorem relaxesTo (hσ : HasSimpleKernel L σ) (hσ_mem : σ ∈ densityMatrices D)
    (hT : IsQuantumDynSemigroup T) (hexp : ∀ t : ℝ, 0 ≤ t → T t = expSemigroup L t) :
    RelaxesTo T σ := by
  obtain ⟨hprim, hirr⟩ := hσ.isPrimitive_and_isIrreducibleMap hT hexp one_pos
  refine ⟨hσ_mem, hσ.posDef, fun ρ hρ ↦ ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hT.semigroup.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hpow := (primitive_channel_pow_tendsto_zero_of_trace_zero (T 1)
    (hT.channel 1 zero_le_one) hirr hprim (X := ρ - σ)
    (by rw [Matrix.trace_sub, hρ.2, hσ_mem.2, sub_self])).comp
      (tendsto_nat_floor_atTop (α := ℝ))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [norm_zero, mul_zero] using hpow.norm.const_mul C))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hs := Nat.zero_le_self_sub_floor ht
  have hsplit : T t ρ - σ = T (t - ⌊t⌋₊) ((T 1 ^ ⌊t⌋₊) (ρ - σ)) := by
    rw [← hT.semigroup.semigroup.map_natCast_mul zero_le_one, mul_one, ← LinearMap.comp_apply,
      ← hT.semigroup.semigroup.comp _ _ hs (Nat.cast_nonneg _), sub_add_cancel, map_sub,
      (generator_apply_eq_zero_iff_fixed_nonneg L T hexp σ).1 hσ.kernel t ht]
  rw [hsplit]
  exact ((endEquiv (T (t - ⌊t⌋₊))).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC _ ⟨hs, (Nat.self_sub_floor_lt_one t).le⟩) (norm_nonneg _))

end HasSimpleKernel

/-- **Wolf Proposition 7.5, (1) → (2),(3).** If `T_{t₀}` is irreducible for some
`t₀ > 0`, then `T_t` is primitive and irreducible for all `t > 0`. -/
theorem irreducible_semigroup_implies_primitive [NeZero D]
    (hT : IsQuantumDynSemigroup T)
    (hexp : ∀ t : ℝ, 0 ≤ t → T t = expSemigroup L t)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hirr : IsIrreducibleMap (T t₀)) :
    ∀ t : ℝ, 0 < t → IsPrimitive (T t) ∧ IsIrreducibleMap (T t) := by
  obtain ⟨σ, -, hσ⟩ := exists_hasSimpleKernel_of_irreducible_time hT hexp ht₀ hirr
  exact fun t ht ↦ hσ.isPrimitive_and_isIrreducibleMap hT hexp ht

/-- **Wolf Proposition 7.5, (4) → (1).** If a quantum dynamical semigroup
relaxes to a faithful density matrix, then its unit-time channel is
irreducible: a stationary density matrix of `T_1` is fixed at every integer time, so it equals the
limit. -/
theorem irreducible_unit_of_relaxesTo
    (hT : IsQuantumDynSemigroup T)
    {σ : Mat} (hrelax : RelaxesTo T σ) :
    IsIrreducibleMap (T 1) := by
  have hE := hT.channel 1 zero_le_one
  refine IsPositiveMap.isIrreducibleMap_of_forall_fixed_density_posDef hE.pos hE.tp
    fun τ hτ hfix ↦ ?_
  have hconst (n : ℕ) : T n τ = τ := by
    rw [← mul_one (n : ℝ), hT.semigroup.semigroup.map_natCast_mul zero_le_one,
      pow_apply_eq_iterate]
    exact Function.IsFixedPt.iterate hfix n
  have hlim := (hrelax.2.2 τ hτ).comp tendsto_natCast_atTop_atTop
  have hστ : τ = σ := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ (hconst n).symm) hlim
  exact hστ ▸ hrelax.2.1

/-- **Wolf Proposition 7.5 (full equivalence).** For a norm-continuous quantum
dynamical semigroup `T_t = exp(tL)`, the five conditions printed in Wolf are
equivalent:

1. some `T_{t₀}`, `t₀ > 0`, is irreducible;
2. every `T_t`, `t > 0`, is irreducible;
3. every `T_t`, `t > 0`, is primitive;
4. all density matrices converge to one faithful density matrix;
5. `ker L` is spanned by a faithful density matrix.

The third Lean predicate is paired with `IsIrreducibleMap`. In this library,
`IsPrimitive E` records only that the set of peripheral eigenvalues is `{1}`
and does not record algebraic multiplicity; the conjunction is the project
predicate corresponding to Wolf's use of “primitive”.

Source: `Notes/WolfNoteTexSource/ch07_semigroup_structure.tex`, lines 268--283. -/
theorem wolf_prop_7_5_full_equivalence
    [NeZero D]
    (L : Mat →ₗ[ℂ] Mat)
    (T : ℝ → Mat →ₗ[ℂ] Mat)
    (hT : IsQuantumDynSemigroup T)
    (hexp : ∀ t : ℝ, 0 ≤ t → T t = expSemigroup L t) :
    ((∃ t₀ : ℝ, 0 < t₀ ∧ IsIrreducibleMap (T t₀)) ↔
      (∀ t : ℝ, 0 < t → IsIrreducibleMap (T t))) ∧
    ((∀ t : ℝ, 0 < t → IsIrreducibleMap (T t)) ↔
      (∀ t : ℝ, 0 < t → IsPrimitive (T t) ∧ IsIrreducibleMap (T t))) ∧
    ((∀ t : ℝ, 0 < t → IsPrimitive (T t) ∧ IsIrreducibleMap (T t)) ↔
      IsRelaxingQDS T) ∧
    (IsRelaxingQDS T ↔ HasSimpleFaithfulKernel L) := by
  have h15 : (∃ t₀ : ℝ, 0 < t₀ ∧ IsIrreducibleMap (T t₀)) → HasSimpleFaithfulKernel L :=
    fun ⟨_, ht₀, hirr⟩ ↦ exists_hasSimpleKernel_of_irreducible_time hT hexp ht₀ hirr
  have h53 : HasSimpleFaithfulKernel L →
      ∀ t : ℝ, 0 < t → IsPrimitive (T t) ∧ IsIrreducibleMap (T t) :=
    fun ⟨_, _, hσ⟩ _ ht ↦ hσ.isPrimitive_and_isIrreducibleMap hT hexp ht
  have h54 : HasSimpleFaithfulKernel L → IsRelaxingQDS T :=
    fun ⟨σ, hσ_mem, hσ⟩ ↦ ⟨σ, hσ.relaxesTo hσ_mem hT hexp⟩
  have h41 : IsRelaxingQDS T → ∃ t₀ : ℝ, 0 < t₀ ∧ IsIrreducibleMap (T t₀) :=
    fun ⟨_, hrelax⟩ ↦ ⟨1, one_pos, irreducible_unit_of_relaxesTo hT hrelax⟩
  exact ⟨⟨fun h t ht ↦ (h53 (h15 h) t ht).2, fun h ↦ ⟨1, one_pos, h 1 one_pos⟩⟩,
    ⟨fun h ↦ h53 (h15 ⟨1, one_pos, h 1 one_pos⟩), fun h t ht ↦ (h t ht).2⟩,
    ⟨fun h ↦ h54 (h15 ⟨1, one_pos, (h 1 one_pos).2⟩), fun h ↦ h53 (h15 (h41 h))⟩,
    ⟨fun h ↦ h15 (h41 h), h54⟩⟩

end -- noncomputable section
