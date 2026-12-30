/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayPropagation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sitewise comparison for propagation

The Volterra recursion can be tested with one scalar trajectory per
site. A term contributes only through sites in its support. A single
supersolution controls all source observables and all target
observables, without summing a bound over the target region.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {β : ι → ℝ → ℝ} {S D : Finset V} {p : ℝ → V → ℝ} {w : V → ℝ} {b : ℝ}

/-- Incidence matrix, weighted on the interactions and applied twice.
For a site `x` this sums the input over every support meeting `x`. -/
noncomputable def siteSum (T : ι → Finset V) (a : ι → ℝ) (w : V → ℝ) (x : V) : ℝ :=
  ∑ k with x ∈ T k, a k * ∑ y ∈ T k, w y

/-- A supersolution of the sitewise recursion with target `D`.
On the target itself a constant boundary value one suffices. -/
structure IsPropagationMajorant (T : ι → Finset V) (β : ι → ℝ → ℝ) (D : Finset V)
    (p : ℝ → V → ℝ) : Prop where
  continuous : ∀ x, Continuous (fun t ↦ p t x)
  nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ p t x
  target : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, 1 ≤ p t x
  growth : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ D,
    2 * (∫ s in (0 : ℝ)..t, siteSum T (fun i ↦ β i s) (p s) x) ≤ p t x - p 0 x

namespace IsPropagationMajorant

private theorem steps (hp : IsPropagationMajorant T β D p)
    (hc : ∀ i, Continuous (β i)) (hβ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 0 ≤ β i t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hSD : Disjoint S D) :
    2 * ∑ i, (if Disjoint S (T i) ∨ T i ⊆ S then 0 else
        ∫ s in (0 : ℝ)..t, β i s * ∑ x ∈ T i, p s x) ≤
      ∑ x ∈ S, (p t x - p 0 x) := by
  let g (i : ι) (s : ℝ) := β i s * ∑ x ∈ T i, p s x
  let v (i : ι) := ∫ s in (0 : ℝ)..t, g i s
  have hg (i : ι) : Continuous (g i) :=
    (hc i).mul (continuous_finsetSum _ fun x _ ↦ hp.continuous x)
  have hv (i : ι) : 0 ≤ v i := intervalIntegral.integral_nonneg ht.1 fun s hs ↦
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    mul_nonneg (hβ s hs' i) (Finset.sum_nonneg fun _ _ ↦ hp.nonneg s hs' _)
  calc
    _ ≤ 2 * ∑ i, ∑ x ∈ S, if x ∈ T i then v i else 0 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
      have hn (x) (_ : x ∈ S) : (0 : ℝ) ≤ if x ∈ T i then v i else 0 :=
        ite_nonneg (hv _) le_rfl
      split_ifs with h
      · exact Finset.sum_nonneg hn
      obtain ⟨x, hx, hi⟩ := Finset.not_disjoint_iff.mp (not_or.mp h).1
      have hle := Finset.single_le_sum hn hx
      rw [ite_eq_left hi] at hle
      exact hle
    _ = ∑ x ∈ S, 2 * (∫ s in (0 : ℝ)..t, siteSum T (fun i ↦ β i s) (p s) x) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      unfold siteSum
      rw [← Finset.sum_filter, intervalIntegral.integral_finsetSum
        (fun i _ ↦ (hg i).intervalIntegrable _ _)]
    _ ≤ _ := Finset.sum_le_sum fun x hx ↦ hp.growth t ht x (Finset.disjoint_left.mp hSD hx)

private theorem extend (hp : IsPropagationMajorant T β D p)
    (hβc : ∀ k, ContinuousOn (β k) (Icc 0 1))
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, 0 ≤ β k t) :
    ∃ γ : ι → ℝ → ℝ, (∀ k, Continuous (γ k)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ k, γ k s = β k s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ k, 0 ≤ γ k s) ∧ IsPropagationMajorant T γ D p := by
  let γ (k : ι) : ℝ → ℝ := IccExtend zero_le_one fun s ↦ β k s.val
  have hγ (k : ι) : Continuous (γ k) :=
    Continuous.Icc_extend' (continuousOn_iff_continuous_domRestrict.mp (hβc k))
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (k : ι) : γ k s = β k s :=
    IccExtend_of_mem zero_le_one _ hs
  have hn (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (k : ι) : 0 ≤ γ k s := by
    rw [heq s hs]
    exact hβ s hs k
  have hp' : IsPropagationMajorant T γ D p := by
    refine ⟨hp.continuous, hp.nonneg, hp.target, fun s hs x hx ↦ ?_⟩
    refine le_trans (le_of_eq ?_) (hp.growth s hs x hx)
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs.1] at hr
    simp only [heq r ⟨hr.1, hr.2.trans hs.2⟩]
  exact ⟨γ, hγ, heq, hn, hp'⟩

/-- Propagate an arbitrary initial commutator estimate dominated by
the weights at time zero. This includes an extensive perturbation `B`. -/
theorem norm_commutator_le_of_initial {n : Type*} [Fintype n] [DecidableEq n]
    {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsLocalNet 𝓡]
    {Φ : ℝ → LocalInteraction 𝓡 T} {U : ℝ → Matrix n n ℂ} {A B : Matrix n n ℂ}
    (hp : IsPropagationMajorant T β ∅ p)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hβc : ∀ k, ContinuousOn (β k) (Icc 0 1))
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, 0 ≤ β k t)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, 1 < (T k).card → ‖(Φ t).term k‖ ≤ β k t)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hA : A ∈ 𝓡 S)
    (hB : ∀ R, ∀ M ∈ 𝓡 R, ‖M * B - B * M‖ ≤ (∑ x ∈ R, p 0 x) * ‖M‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t * B - B * ((U t)ᴴ * A * U t)‖ ≤ (∑ x ∈ S, p t x) * ‖A‖ := by
  obtain ⟨γ, hγ, heq, hn, hp'⟩ := hp.extend hβc hβ
  have hs (R : Finset V) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    hp'.steps hγ hn hs (show Disjoint R ∅ from Finset.disjoint_empty_right _)
  refine (norm_commutator_propagator_le_of_initial (Z := univ) (u := fun R ↦ ∑ x ∈ R, p 0 x)
    (ψ := fun k s ↦ ∑ x ∈ T k, p s x)
    hH hc hγ hn (fun s hs k hk ↦ by rw [heq s hs]; exact he s hs k hk) hU₀ hU
    (mem_univ S) hA
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hp.nonneg 0 ⟨le_rfl, zero_le_one⟩ _)
    (fun R _ ↦ hB R) (fun k ↦ continuous_finsetSum _ fun x _ ↦ hp.continuous x)
    (fun _ _ k hk ↦ absurd (mem_univ (T k)) hk) (fun s hs' k _ ↦ ?_) ht).trans ?_
  · have h := hs (T k) s hs'
    rw [Finset.sum_sub_distrib] at h
    exact (le_sub_iff_add_le'.mp h)
  · rw [mul_comm 2 ‖A‖, mul_assoc, mul_comm ‖A‖, ← add_mul]
    have h := hs S t ht
    rw [Finset.sum_sub_distrib] at h
    exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.mp h) (norm_nonneg _)

/-- Propagation against an arbitrary field observable. The estimate
depends only on the growth at the initial sites. -/
theorem norm_commutator_le {n : Type*} [Fintype n] [DecidableEq n]
    {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕]
    {Φ : ℝ → LocalInteraction 𝓡 T} {U : ℝ → Matrix n n ℂ} {A B : Matrix n n ℂ}
    (hp : IsPropagationMajorant T β D p)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hβc : ∀ k, ContinuousOn (β k) (Icc 0 1))
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, 0 ≤ β k t)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, 1 < (T k).card → ‖(Φ t).term k‖ ≤ β k t)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hd : Disjoint S D) (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t * B - B * ((U t)ᴴ * A * U t)‖ ≤
      2 * ‖A‖ * ‖B‖ * ∑ x ∈ S, (p t x - p 0 x) := by
  obtain ⟨γ, hγ, heq, hn, hp'⟩ := hp.extend hβc hβ
  refine (norm_commutator_propagator_le_of_supersolution hH hc hγ hn
    (fun s hs k hk ↦ by rw [heq s hs]; exact he s hs k hk) hU₀ hU hd hA hB
    (ψ := fun k s ↦ ∑ x ∈ T k, p s x) (fun k ↦ continuous_finsetSum _ fun x _ ↦ hp.continuous x)
    ?_ ?_ ht).trans (mul_le_mul_of_nonneg_left (hp'.steps hγ hn ht hd) (by positivity))
  · intro s hs k hk
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp hk
    exact (hp.target s hs x hx').trans (Finset.single_le_sum (fun y _ ↦ hp.nonneg s hs y) hx)
  intro s hs k hk
  exact (hp'.steps hγ hn hs hk).trans (Finset.sum_le_sum fun x _ ↦
    sub_le_self _ (hp.nonneg 0 ⟨le_rfl, zero_le_one⟩ x))

end IsPropagationMajorant

end ManyBody
