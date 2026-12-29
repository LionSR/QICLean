/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Compression
public import QICLean.Kraus.Wielandt.ExactLength.Normalizer
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Compactness of powers up to scale

For a fixed word space the set of inputs that miss an output is closed. A
normalizing letter preserves this set, as does any limit of its scaled powers.
If the condition numbers of the powers are unbounded, opposite powers
normalized to norm one have limits `P`, `Q` along a common subsequence with
`P Q = 0`. One has rank at most half, so the compression argument applies.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {S W : Submodule ℂ (End ℂ V)} {N k : ℕ} {x : V}

private theorem isClosed_missing (W : Submodule ℂ (End ℂ V)) :
    IsClosed {z | ¬ ∀ y : V, ∃ T ∈ W, T z = y} := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hz
  let E := (applyₗ (R := ℂ) z).comp W.subtype
  have hs : Function.Surjective E := by
    intro y
    obtain ⟨T, hT, ht⟩ := hz y
    exact ⟨⟨T, hT⟩, ht⟩
  obtain ⟨R, hR⟩ := E.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  let L : V →ₗ[ℂ] V →L[ℂ] V :=
    toContinuousLinearMap.toLinearMap.comp (W.subtype.comp R).flip
  have hone : L z = 1 := by
    ext y
    exact LinearMap.congr_fun hR y
  have ho : {v | IsUnit (L v)} ∈ 𝓝 z :=
    (Units.isOpen.preimage L.continuous_of_finiteDimensional).mem_nhds
      (show IsUnit (L z) by rw [hone]; exact isUnit_one)
  apply Filter.mem_of_superset ho
  intro v hv
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  have hu : IsUnit (L v) := hv
  have he : IsUnit (L v).toLinearMap := hu.map ContinuousLinearMap.toLinearMapRingHom
  intro y
  obtain ⟨w, hw⟩ := ((End.isUnit_iff _).mp he).2 y
  exact ⟨(R w).val, (R w).property, hw⟩

private theorem limit_of_normalizing_powers {A B : End ℂ V} {a : ℕ → ℂ} {r : ℕ → ℕ}
    {P : V →L[ℂ] V} (hc : Commute B A)
    (hs : ∀ z : V, (¬ ∀ y : V, ∃ T ∈ W, T z = y) → ¬ ∀ y : V, ∃ T ∈ W, T (B z) = y)
    (ht : Tendsto (fun i ↦ a i • toContinuousLinearMap (B ^ r i)) atTop (𝓝 P)) :
    Commute P.toLinearMap A ∧
    ∀ z : V, (¬ ∀ y : V, ∃ T ∈ W, T z = y) → ¬ ∀ y : V, ∃ T ∈ W, T (P z) = y := by
  constructor
  · have he : P * toContinuousLinearMap A = toContinuousLinearMap A * P := by
      apply tendsto_nhds_unique (ht.mul tendsto_const_nhds)
      refine (tendsto_const_nhds.mul ht).congr' (Eventually.of_forall fun i ↦ ?_)
      apply ContinuousLinearMap.coe_injective
      simp only [ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_smul,
        coe_toContinuousLinearMap, smul_mul_assoc, mul_smul_comm, (hc.pow_left (r i)).eq]
    exact congrArg ContinuousLinearMap.toLinearMap he
  · intro z hz
    have hp (t : ℕ) : ¬ ∀ y : V, ∃ T ∈ W, T ((B ^ t) z) = y := by
      induction t with
      | zero => simpa using hz
      | succ t ih => rw [pow_succ', mul_apply_eq_comp]; exact hs _ ih
    apply (isClosed_missing W).mem_of_tendsto
      (((ContinuousLinearMap.apply ℂ V z).continuous.tendsto P).comp ht)
    refine Eventually.of_forall fun i h ↦ hp (r i) ?_
    intro y
    obtain ⟨T, hT, he⟩ := h y
    exact ⟨a i • T, W.smul_mem _ hT, by
      change a i • T ((B ^ r i) z) = y
      rw [← map_smul]
      exact he⟩

private theorem normalized_pair {A : (End ℂ V)ˣ}
    (h : ¬ ∃ M : ℝ, ∀ t : ℕ, ‖toContinuousLinearMap (A.val ^ t)‖ *
      ‖toContinuousLinearMap ((A⁻¹).val ^ t)‖ ≤ M) :
    ∃ P Q : V →L[ℂ] V, P.toLinearMap ≠ 0 ∧ Q.toLinearMap ≠ 0 ∧
      P.toLinearMap * Q.toLinearMap = 0 ∧
      ∃ (a b : ℕ → ℂ) (r : ℕ → ℕ),
        Tendsto (fun i ↦ a i • toContinuousLinearMap (A.val ^ r i)) atTop (𝓝 P) ∧
        Tendsto (fun i ↦ b i • toContinuousLinearMap ((A⁻¹).val ^ r i)) atTop (𝓝 Q) := by
  let X (t : ℕ) := toContinuousLinearMap (A.val ^ t)
  let Y (t : ℕ) := toContinuousLinearMap ((A⁻¹).val ^ t)
  have hlarge (i : ℕ) : ∃ t : ℕ, (i : ℝ) < ‖X t‖ * ‖Y t‖ := by
    by_contra! hn
    exact h ⟨i, hn⟩
  choose r hr using hlarge
  let a (i : ℕ) := (‖X (r i)‖ : ℂ)⁻¹
  let b (i : ℕ) := (‖Y (r i)‖ : ℂ)⁻¹
  let f (i : ℕ) := (a i • X (r i), b i • Y (r i))
  let H := Metric.sphere (0 : V →L[ℂ] V) 1
  have hm (i : ℕ) : f i ∈ H ×ˢ H := by
    have hn : ‖X (r i)‖ * ‖Y (r i)‖ ≠ 0 := (lt_of_le_of_lt (Nat.cast_nonneg i) (hr i)).ne'
    obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hn
    constructor <;> rw [mem_sphere_zero_iff_norm] <;>
      simp [f, a, b, norm_smul, Complex.norm_real, hx, hy]
  let : ProperSpace (V →L[ℂ] V) := FiniteDimensional.proper ℂ _
  have hc : IsCompact H := isCompact_sphere _ _
  obtain ⟨⟨P, Q⟩, hPQ, s, hs, ht⟩ := (hc.prod hc).tendsto_subseq hm
  have hp (Z : V →L[ℂ] V) (hz : Z ∈ H) : Z.toLinearMap ≠ 0 := by
    intro he
    have h0 : Z = 0 := ContinuousLinearMap.coe_injective he
    simpa [h0] using mem_sphere_zero_iff_norm.mp hz
  refine ⟨P, Q, hp P hPQ.1, hp Q hPQ.2, ?_, a ∘ s, b ∘ s, r ∘ s, ht.fst_nhds, ht.snd_nhds⟩
  have hl : Tendsto (fun i ↦ ‖X (r i)‖ * ‖Y (r i)‖) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ (hr i).le) tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun i ↦ a (s i) * b (s i)) atTop (𝓝 0) := by
    simpa [a, b, Function.comp_def, mul_inv, mul_comm, Complex.ofReal_mul, Complex.ofReal_inv] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((hl.comp hs.tendsto_atTop).inv_tendsto_atTop))
  have he : P * Q = 0 := by
    apply tendsto_nhds_unique (ht.fst_nhds.mul ht.snd_nhds)
    have ht' := hz.smul (tendsto_const_nhds (x := (1 : V →L[ℂ] V)))
    rw [zero_smul] at ht'
    refine ht'.congr' (Eventually.of_forall fun i ↦ ?_)
    have hxy : X (r (s i)) * Y (r (s i)) = 1 := by
      apply ContinuousLinearMap.coe_injective
      have hcom : Commute A.val (A⁻¹).val := by rw [Commute, SemiconjBy, Units.mul_inv,
        Units.inv_mul]
      simp [X, Y, ← hcom.mul_pow]
    change (a (s i) * b (s i)) • (1 : V →L[ℂ] V) =
      (a (s i) • X (r (s i))) * (b (s i) • Y (r (s i)))
    rw [smul_mul_assoc, mul_smul_comm, hxy, smul_smul]
  exact congrArg ContinuousLinearMap.toLinearMap he

/-- If an input misses an output at the candidate sharp bound, the powers of
every invertible letter have uniformly bounded condition numbers. -/
theorem exists_cond_bound_of_missing {A : (End ℂ V)ˣ} (hA : A.val ∈ S)
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hx : x ≠ 0)
    (hk : finrank ℂ V ^ 2 - finrank ℂ V + 1 ≤ k)
    (hbad : ¬ ∀ y : V, ∃ T ∈ S ^ k, T x = y) :
    ∃ M : ℝ, ∀ t : ℕ, ‖toContinuousLinearMap (A.val ^ t)‖ *
      ‖toContinuousLinearMap ((A⁻¹).val ^ t)‖ ≤ M := by
  obtain ⟨b, hb⟩ := exists_cyclic_basis_of_missing hA A.isUnit hN hfull hx hk hbad
  obtain ⟨j, m, rfl, hj, hn⟩ := exists_long_normalized_pow hA A.isUnit hN hfull hx hk hbad
  have hcontra (Z : V →L[ℂ] V) (hz : Z.toLinearMap ≠ 0)
      (hc : Commute Z.toLinearMap A.val ∧
        ∀ z : V, (¬ ∀ y : V, ∃ T ∈ S ^ j, T z = y) → ¬ ∀ y : V, ∃ T ∈ S ^ j, T (Z z) = y) :
      finrank ℂ V < 2 * finrank ℂ (range Z.toLinearMap) := by
    by_contra! hd
    obtain ⟨Y, hY, he⟩ := exists_spreading_compression hA A.isUnit hc.1 hz hN hfull b hb hk hj hd
    apply hc.2 (Y x) _ he
    intro h
    apply hbad
    intro y
    obtain ⟨T, hT, ht⟩ := h y
    exact ⟨T * Y, by rw [pow_add]; exact Submodule.mul_mem_mul hT hY, ht⟩
  by_contra h
  obtain ⟨P, Q, hp, hq, hpq, a, c, r, ht, ht'⟩ := normalized_pair h
  have he := missing_apply_iff_of_normalized A.isUnit hn
  have h₁ := hcontra P hp (limit_of_normalizing_powers (Commute.refl _)
    (fun z ↦ (he z).mpr) ht)
  have hcomm : Commute (A⁻¹).val A.val := by rw [Commute, SemiconjBy, Units.inv_mul, Units.mul_inv]
  have h₂ := hcontra Q hq (limit_of_normalizing_powers hcomm (fun z hz ↦
    (he _).mp (by rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]; exact hz)) ht')
  have hr := Submodule.finrank_mono (range_le_ker_iff.mpr
    (show P.toLinearMap.comp Q.toLinearMap = 0 from hpq))
  have hd := P.toLinearMap.finrank_range_add_finrank_ker
  omega

end Wielandt
