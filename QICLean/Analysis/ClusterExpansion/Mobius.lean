/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Finset.Powerset

/-!
# Möbius transforms on finite sets and their majorants

Ge, Molnár and Cirac, arXiv:1508.00570v2, Supplemental Material, section "Gibbs state preparation
in the non-commuting case for high temperatures". The Möbius transform of a function `f` of finite
sets is `f̌(Ω) = ∑_{Θ ⊆ Ω} (-1)^{|Ω \ Θ|} f(Θ)`, and `f(Ω) = ∑_{Θ ⊆ Ω} f̌(Θ)`. For operator-valued
`f` the norms of `f̌` are bounded by the Möbius transform of a real function `φ`; this relation is
stable under sums, products and exponentials, which gives the bound of the source for the cluster
expansion without an expansion into words.

## Main definitions

* `ClusterExpansion.mobius` — the transform `f̌`.
* `ClusterExpansion.IsMajorant φ f` — `‖f̌(Ω)‖ ≤ φ̌(Ω)` for every `Ω`.

## Main results

* `ClusterExpansion.sum_powerset_mobius`, `ClusterExpansion.mobius_sum_powerset` — the
  Möbius inversion formulas.
* `ClusterExpansion.mobius_mul` — the transform of a product.
* `ClusterExpansion.mobius_eq_zero` — the transform vanishes when an element is redundant.
* `ClusterExpansion.IsMajorant.exp` — majorants of exponentials.
-/

@[expose] public section

open Finset

namespace ClusterExpansion

variable {κ : Type*} [DecidableEq κ]

section Ring

variable {A : Type*} [Ring A]

/-- The Möbius transform `f̌(Ω) = ∑_{Θ ⊆ Ω} (-1)^{|Ω \ Θ|} f(Θ)`, arXiv:1508.00570v2,
Supplemental Material, eq. `eq:check`. -/
def mobius (f : Finset κ → A) (Ω : Finset κ) : A :=
  ∑ Θ ∈ Ω.powerset, (-1) ^ (#(Ω \ Θ)) * f Θ

@[simp] theorem mobius_empty (f : Finset κ → A) : mobius f ∅ = f ∅ := by simp [mobius]

/-- The recursion of the Möbius transform in one element. -/
theorem mobius_insert (f : Finset κ → A) {a : κ} {Ω : Finset κ} (ha : a ∉ Ω) :
    mobius f (insert a Ω) = mobius (fun Θ ↦ f (insert a Θ)) Ω - mobius f Ω := by
  rw [mobius, sum_powerset_insert ha, add_comm, sub_eq_add_neg, mobius, mobius, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun Θ hΘ ↦ ?_
    rw [insert_sdiff_insert, sdiff_insert_of_notMem ha]
  · refine sum_congr rfl fun Θ hΘ ↦ ?_
    have h : a ∉ Θ := fun h ↦ ha (mem_powerset.mp hΘ h)
    rw [insert_sdiff_of_notMem _ h, card_insert_of_notMem fun h' ↦ ha (mem_sdiff.mp h').1,
      pow_succ]
    simp

/-- **Möbius inversion**, arXiv:1508.00570v2, Supplemental Material, Lemma `lem:Mobius`:
`f(Ω) = ∑_{Θ ⊆ Ω} f̌(Θ)`. -/
theorem sum_powerset_mobius (f : Finset κ → A) (Ω : Finset κ) :
    ∑ Θ ∈ Ω.powerset, mobius f Θ = f Ω := by
  induction Ω using Finset.induction_on generalizing f with
  | empty => simp
  | insert a Ω ha ih =>
    rw [sum_powerset_insert ha, sum_congr rfl fun Θ hΘ ↦
      mobius_insert f fun h ↦ ha (mem_powerset.mp hΘ h), sum_sub_distrib, ih, ih]
    abel

/-- **Möbius inversion**, arXiv:1508.00570v2, Supplemental Material, Lemma `lem:Mobius`:
the transform of `Ω ↦ ∑_{Θ ⊆ Ω} g(Θ)` is `g`. -/
theorem mobius_sum_powerset (g : Finset κ → A) (Ω : Finset κ) :
    mobius (fun Λ ↦ ∑ Θ ∈ Λ.powerset, g Θ) Ω = g Ω := by
  induction Ω using Finset.strongInduction with
  | H Ω ih =>
    have h1 := sum_powerset_mobius (fun Λ ↦ ∑ Θ ∈ Λ.powerset, g Θ) Ω
    rw [← sum_erase_add _ _ (mem_powerset_self Ω), ← sum_erase_add _ g (mem_powerset_self Ω)] at h1
    rw [sum_congr rfl fun Θ hΘ ↦ ih Θ ?_] at h1
    · exact add_left_cancel h1
    · obtain ⟨h2, h3⟩ := mem_erase.mp hΘ
      exact (mem_powerset.mp h3).ssubset_of_ne h2

/-- The transform is determined by the inversion formula. -/
theorem eq_mobius_of_sum_powerset {f g : Finset κ → A}
    (h : ∀ Λ, ∑ Θ ∈ Λ.powerset, g Θ = f Λ) : mobius f = g := by
  funext Ω
  rw [← mobius_sum_powerset g Ω]
  exact congrArg (mobius · Ω) (funext fun Λ ↦ (h Λ).symm)

/-- The transform vanishes at every set with an element that does not affect the function. -/
theorem mobius_eq_zero {f : Finset κ → A} {a : κ} {Ω : Finset κ} (ha : a ∈ Ω)
    (h : ∀ Θ ⊆ Ω.erase a, f (insert a Θ) = f Θ) : mobius f Ω = 0 := by
  rw [← insert_erase ha, mobius_insert f (notMem_erase a Ω), sub_eq_zero]
  exact sum_congr rfl fun Θ hΘ ↦ congrArg _ (h Θ (mem_powerset.mp hΘ))

theorem mobius_const (c : A) (Ω : Finset κ) :
    mobius (fun _ ↦ c) Ω = if Ω = ∅ then c else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.mp h
    exact mobius_eq_zero ha fun _ _ ↦ rfl

/-- **The transform of a product**: `(f g)ˇ(Ω) = ∑_{B ∪ C = Ω} f̌(B) ǧ(C)`. -/
theorem mobius_mul (f g : Finset κ → A) (Ω : Finset κ) :
    mobius (fun Θ ↦ f Θ * g Θ) Ω =
      ∑ p ∈ (Ω.powerset ×ˢ Ω.powerset).filter (fun p ↦ p.1 ∪ p.2 = Ω),
        mobius f p.1 * mobius g p.2 := by
  refine congrFun (eq_mobius_of_sum_powerset (g := fun Ω ↦
    ∑ p ∈ (Ω.powerset ×ˢ Ω.powerset).filter (fun p ↦ p.1 ∪ p.2 = Ω),
        mobius f p.1 * mobius g p.2) fun Λ ↦ ?_) Ω
  rw [← sum_powerset_mobius f Λ, ← sum_powerset_mobius g Λ, sum_mul_sum, ← sum_product',
    ← sum_fiberwise_of_maps_to (g := fun p : Finset κ × Finset κ ↦ p.1 ∪ p.2)
      (t := Λ.powerset) fun p hp ↦ mem_powerset.mpr (by
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        exact union_subset (mem_powerset.mp h1) (mem_powerset.mp h2))]
  refine sum_congr rfl fun Ω hΩ ↦ sum_congr ?_ fun _ _ ↦ rfl
  have hΩ' := mem_powerset.mp hΩ
  ext p
  simp only [mem_filter, mem_product, mem_powerset]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨h1.trans hΩ', h2.trans hΩ'⟩, h⟩
  · rintro ⟨-, rfl⟩; exact ⟨⟨subset_union_left, subset_union_right⟩, rfl⟩

/-- The transform of an additive function `Ω ↦ ∑_{k ∈ Ω} h k`. -/
theorem mobius_sum (h : κ → A) :
    mobius (fun Ω ↦ ∑ k ∈ Ω, h k) = fun Ω ↦ ∑ k ∈ Ω, if Ω = {k} then h k else 0 := by
  refine eq_mobius_of_sum_powerset fun Λ ↦ ?_
  calc ∑ Θ ∈ Λ.powerset, ∑ k ∈ Θ, (if Θ = {k} then h k else 0)
      = ∑ Θ ∈ Λ.powerset, ∑ k ∈ Λ, (if Θ = {k} then h k else 0) := by
        refine sum_congr rfl fun Θ hΘ ↦ sum_subset (mem_powerset.mp hΘ) fun k _ hk ↦ ?_
        exact ite_eq_right fun e ↦ hk (by rw [e]; exact mem_singleton_self k)
    _ = ∑ k ∈ Λ, h k := by
        rw [sum_comm]
        refine sum_congr rfl fun k hk ↦ ?_
        rw [sum_ite_eq' _ ({k} : Finset κ) fun _ ↦ h k, ite_eq_left (by simpa using hk)]

/-- The transform of the multiplicative function `Ω ↦ a ^ |Ω|`. -/
theorem mobius_pow_card {R : Type*} [CommRing R] (a : R) (Ω : Finset κ) :
    mobius (fun Θ ↦ a ^ #Θ) Ω = (a - 1) ^ #Ω := by
  refine congrFun (eq_mobius_of_sum_powerset (g := fun Θ ↦ (a - 1) ^ #Θ) fun Λ ↦ ?_) Ω
  have h := (Finset.prod_add (fun _ ↦ a - 1) (fun _ ↦ (1 : R)) Λ).symm
  simpa using h

theorem mobius_add (f g : Finset κ → A) (Ω : Finset κ) :
    mobius (fun Θ ↦ f Θ + g Θ) Ω = mobius f Ω + mobius g Ω := by
  simp [mobius, mul_add, sum_add_distrib]

theorem mobius_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Finset κ → A) (Ω : Finset κ) :
    mobius (fun Θ ↦ ∑ i ∈ s, f i Θ) Ω = ∑ i ∈ s, mobius (f i) Ω := by
  simp only [mobius, mul_sum]
  exact sum_comm

theorem mobius_smul {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 A] (c : 𝕜) (f : Finset κ → A)
    (Ω : Finset κ) : mobius (fun Θ ↦ c • f Θ) Ω = c • mobius f Ω := by
  simp [mobius, smul_sum]

end Ring

/-! ### Majorants -/

section Normed

variable {A : Type*} [NormedRing A]

/-- The Möbius transform of `f` is bounded in norm by that of the real function `φ`. -/
def IsMajorant (φ : Finset κ → ℝ) (f : Finset κ → A) : Prop :=
  ∀ Ω, ‖mobius f Ω‖ ≤ mobius φ Ω

theorem IsMajorant.mobius_nonneg {φ : Finset κ → ℝ} {f : Finset κ → A} (h : IsMajorant φ f)
    (Ω : Finset κ) : 0 ≤ mobius φ Ω := (norm_nonneg _).trans (h Ω)

theorem isMajorant_const {c : A} {C : ℝ} (h : ‖c‖ ≤ C) :
    IsMajorant (κ := κ) (fun _ ↦ C) (fun _ ↦ c) := fun Ω ↦ by
  rw [mobius_const, mobius_const]
  split_ifs
  · exact h
  · simp

theorem IsMajorant.mul {φ ψ : Finset κ → ℝ} {f g : Finset κ → A} (hf : IsMajorant φ f)
    (hg : IsMajorant ψ g) : IsMajorant (fun Θ ↦ φ Θ * ψ Θ) (fun Θ ↦ f Θ * g Θ) := fun Ω ↦ by
  rw [mobius_mul, mobius_mul]
  exact norm_sum_le_of_le _ fun p _ ↦ (norm_mul_le _ _).trans
    (mul_le_mul (hf _) (hg _) (norm_nonneg _) (hf.mobius_nonneg _))

theorem IsMajorant.pow {φ : Finset κ → ℝ} {f : Finset κ → A} (h1 : ‖(1 : A)‖ ≤ 1)
    (hf : IsMajorant φ f) (n : ℕ) : IsMajorant (fun Θ ↦ φ Θ ^ n) (fun Θ ↦ f Θ ^ n) := by
  induction n with
  | zero => simpa using isMajorant_const h1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem IsMajorant.finset_sum {ι : Type*} {s : Finset ι} {φ : ι → Finset κ → ℝ}
    {f : ι → Finset κ → A} (h : ∀ i ∈ s, IsMajorant (φ i) (f i)) :
    IsMajorant (fun Θ ↦ ∑ i ∈ s, φ i Θ) (fun Θ ↦ ∑ i ∈ s, f i Θ) := fun Ω ↦ by
  rw [mobius_finset_sum, mobius_finset_sum]
  exact norm_sum_le_of_le _ fun i hi ↦ h i hi Ω

theorem IsMajorant.smul [NormedAlgebra ℝ A] {φ : Finset κ → ℝ} {f : Finset κ → A}
    (hf : IsMajorant φ f) (c : ℝ) : IsMajorant (fun Θ ↦ |c| * φ Θ) (fun Θ ↦ c • f Θ) := fun Ω ↦ by
  have h := mobius_smul (𝕜 := ℝ) |c| φ Ω
  simp only [smul_eq_mul] at h
  rw [mobius_smul, h, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf Ω) (abs_nonneg c)

/-- A sum of terms of norm at most `J` has the majorant `J |Θ|`. -/
theorem isMajorant_sum {h : κ → A} {J : ℝ} (hJ : ∀ k, ‖h k‖ ≤ J) :
    IsMajorant (fun Θ ↦ J * #Θ) (fun Θ ↦ ∑ k ∈ Θ, h k) := fun Ω ↦ by
  have h1 : (fun Θ : Finset κ ↦ J * (#Θ : ℝ)) = fun Θ ↦ ∑ _k ∈ Θ, J := by
    funext Θ; rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, mobius_sum, mobius_sum]
  refine norm_sum_le_of_le _ fun k _ ↦ ?_
  split_ifs
  · exact hJ k
  · simp

theorem isMajorant_of_tendsto {φ : ℕ → Finset κ → ℝ} {f : ℕ → Finset κ → A}
    {φ' : Finset κ → ℝ} {f' : Finset κ → A} (h : ∀ n, IsMajorant (φ n) (f n))
    (hφ : ∀ Θ, Filter.Tendsto (fun n ↦ φ n Θ) Filter.atTop (nhds (φ' Θ)))
    (hf : ∀ Θ, Filter.Tendsto (fun n ↦ f n Θ) Filter.atTop (nhds (f' Θ))) :
    IsMajorant φ' f' := fun Ω ↦ by
  refine le_of_tendsto_of_tendsto' (b := Filter.atTop)
    (f := fun n ↦ ‖mobius (f n) Ω‖) (g := fun n ↦ mobius (φ n) Ω)
    (Filter.Tendsto.norm ?_) ?_ fun n ↦ h n Ω
  · exact tendsto_finsetSum _ fun Θ _ ↦ (hf Θ).const_mul _
  · exact tendsto_finsetSum _ fun Θ _ ↦ (hφ Θ).const_mul _

/-- **Majorants of exponentials.** If `φ` majorizes `f`, then `e^φ` majorizes `e^f`. -/
theorem IsMajorant.exp [NormedAlgebra ℝ A] [CompleteSpace A] {φ : Finset κ → ℝ}
    {f : Finset κ → A} (h1 : ‖(1 : A)‖ ≤ 1) (hf : IsMajorant φ f) :
    IsMajorant (fun Θ ↦ Real.exp (φ Θ)) (fun Θ ↦ NormedSpace.exp (f Θ)) := by
  refine isMajorant_of_tendsto
    (φ := fun n Θ ↦ ∑ k ∈ range n, |((k.factorial : ℝ)⁻¹)| * φ Θ ^ k)
    (f := fun n Θ ↦ ∑ k ∈ range n, ((k.factorial : ℝ)⁻¹) • f Θ ^ k)
    (fun n ↦ IsMajorant.finset_sum fun k _ ↦ (hf.pow h1 k).smul _) (fun Θ ↦ ?_) fun Θ ↦ ?_
  · have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (φ Θ)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at this
    refine this.congr fun n ↦ sum_congr rfl fun k _ ↦ ?_
    rw [abs_of_nonneg (by positivity), div_eq_inv_mul]
  · exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (f Θ)).tendsto_sum_nat

end Normed

end ClusterExpansion
