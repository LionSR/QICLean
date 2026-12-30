/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CommutingLocalization
public import QICLean.ManyBody.Dynamics.IsingLocalization

/-!
# Exact worst-case error for one site

Under pairwise decay, only the smaller of the site budget and the
sum of the pair caps to the exterior can be spent. An Ising star
attains the resulting angular error for every finite graph, region,
kernel and time, even if the approximant may be any local operator.
-/

@[expose] public section

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T}
  {A H K : Matrix (Config X) (Config X) ℂ} {S D : Finset V}
  {G : SimpleGraph V} {F : ℕ∞ → ℝ} {b : ℝ}

/-- Available total strength outside `D` for a single central spin. -/
noncomputable def exteriorCapacity (G : SimpleGraph V) (x : V) (D : Finset V)
    (F : ℕ∞ → ℝ) (b : ℝ) : ℝ :=
  min (b * F 0) (b * ∑ y ∈ Dᶜ, F (G.edist x y))

theorem exteriorCapacity_nonneg (G : SimpleGraph V) (x : V) (D : Finset V)
    (hF : ∀ d, 0 ≤ F d) (hb : 0 ≤ b) : 0 ≤ exteriorCapacity G x D F b :=
  le_min (mul_nonneg hb (hF _)) (mul_nonneg hb (sum_nonneg fun _ _ ↦ hF _))

/-- The sharp bound for a single observable, on arbitrary spin systems. -/
theorem Interaction.exists_local_of_exteriorCapacity {x : V}
    (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))
    (hb : HasDecayBound G T (fun i ↦ ‖Φ.term i‖) F b)
    (hx : x ∈ D) (hA : A ∈ supportedOperators X {x}) (t : ℝ) :
    ∃ B ∈ supportedOperators X D, ‖heisenbergEvolution Φ.hamiltonian t A - B‖ ≤
      localizationModulus t (exteriorCapacity G x D F b) * ‖A‖ := by
  obtain ⟨B, hB, h⟩ := Interaction.exists_local_of_commute hΦ (fun i j _ _ ↦ hc i j)
    (singleton_subset_iff.mpr hx) hA t
  exact ⟨B, hB, h.trans (mul_le_mul_of_nonneg_right
    (localizationModulus_mono (Φ.exteriorStrength_nonneg _ _)
      (Interaction.exteriorStrength_singleton_le hb x D) t) (norm_nonneg _))⟩

namespace Ising

local notation "Spins" => (fun _ : V ↦ Bool)
variable {x : V} {J : V → ℝ}

/-- **Exact optimal error for a fixed star**, up to a quarter turn. -/
theorem isLeast_spinFlip_error (hx : x ∈ S) (hd : Disjoint S D)
    (J : V → ℝ) (t : ℝ) (ht : 2 * ((∑ y ∈ D, |J y|) * |t|) ≤ π / 2) :
    IsLeast {δ : ℝ | ∃ B ∈ supportedOperators Spins S,
      ‖heisenbergEvolution (starInteraction x D J).hamiltonian t (spinFlip x) - B‖ = δ}
      (sin (2 * ((∑ y ∈ D, |J y|) * |t|))) := by
  let Φ := starInteraction x D J
  have hh := Interaction.isHermitian_hamiltonian (starInteraction_isHermitian x D J)
  have hn : ‖Φ.hamiltonian - 0‖ ≤ ∑ y ∈ D, |J y| := by
    rw [sub_zero, LocalInteraction.hamiltonian]
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [Φ, starInteraction, norm_bond]
    exact sum_attach D fun y ↦ |J y|
  have hl (B) (hB : B ∈ supportedOperators Spins S) :
      sin (2 * ((∑ y ∈ D, |J y|) * |t|)) ≤
        ‖heisenbergEvolution Φ.hamiltonian t (spinFlip x) - B‖ := by
    refine le_trans ?_ (sin_le_spinFlip_error hx hd J t hB)
    rcases le_total 0 t with hp | hp
    · rw [abs_of_nonneg hp, mul_comm (∑ y ∈ D, |J y|), ← mul_assoc]
      exact le_abs_self _
    rw [abs_of_nonpos hp, mul_neg, mul_neg, sin_neg, mul_comm (∑ y ∈ D, |J y|), ← mul_assoc]
    exact neg_le_abs _
  constructor
  · obtain ⟨B, hB, hu⟩ := exists_local_of_norm_sub_le hh isHermitian_zero (zero_mem _)
      (supportedOperators_mono (singleton_subset_iff.mpr hx) (spinFlip_mem x)) hn t
    rw [localizationModulus, min_eq_left ht, norm_spinFlip, mul_one] at hu
    exact ⟨B, hB, le_antisymm hu (hl B hB)⟩
  rintro δ ⟨B, hB, rfl⟩
  exact hl _ hB

omit [Fintype V] [DecidableEq V] in
private theorem allocate {w : V → ℝ} (hw : ∀ y, 0 ≤ w y)
    {s : ℝ} (hs : 0 ≤ s) (hc : s ≤ ∑ y ∈ D, w y) :
    ∃ J : V → ℝ, (∑ y ∈ D, |J y|) = s ∧ ∀ y, |J y| ≤ w y := by
  let W := ∑ y ∈ D, w y
  by_cases h0 : W = 0
  · have : s = 0 := le_antisymm (hc.trans_eq h0) hs
    exact ⟨fun _ ↦ 0, by simp [this], by simp [hw]⟩
  have hp : 0 < W := lt_of_le_of_ne (hs.trans hc) (Ne.symm h0)
  have he (y : V) : |s / W * w y| = s / W * w y :=
    abs_of_nonneg (mul_nonneg (by positivity) (hw y))
  refine ⟨fun y ↦ s / W * w y, ?_, fun y ↦ (he y).trans_le ?_⟩
  · simp only [he, ← mul_sum]
    exact div_mul_cancel₀ s h0
  exact mul_le_of_le_one_left (hw _) ((div_le_one hp).mpr hc)

/-- **Attainment.** Any fraction of the exterior capacity can be used
to witness the corresponding lower bound. The extremal choice is the
whole capacity. No monotonicity of `F` is needed. -/
theorem exists_star_error_ge {s : ℝ} (hx : x ∈ D)
    (hF : ∀ d, 0 ≤ F d) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hc : s ≤ exteriorCapacity G x D F b) (t : ℝ) :
    ∃ J : V → ℝ,
      HasDecayBound G (fun y : ↥(Dᶜ) ↦ {x, y.val})
        (fun y ↦ ‖(starInteraction x Dᶜ J).term y‖) F b ∧
      ∀ B ∈ supportedOperators Spins D,
        localizationModulus t s ≤
          ‖heisenbergEvolution (starInteraction x Dᶜ J).hamiltonian t (spinFlip x) - B‖ := by
  obtain ⟨c, ⟨hc0, hcs⟩, he⟩ := exists_sin_eq_localizationModulus hs t
  obtain ⟨h0, hd⟩ := le_min_iff.mp hc
  rw [mul_sum] at hd
  obtain ⟨J, hJ, hcap⟩ := allocate (fun y ↦ mul_nonneg hb (hF (G.edist x y))) hc0
    (hcs.trans hd)
  refine ⟨J, ?_, fun B hB ↦ ?_⟩
  · have h := starInteraction_hasDecayBound (D := Dᶜ) (x := x) (G := G) (J := J)
      (fun d ↦ mul_nonneg hb (hF d)) (hJ.trans_le (hcs.trans h0)) (fun y _ ↦ hcap y)
    exact fun u v ↦ (h u v).trans_eq (one_mul _)
  have h := sin_le_spinFlip_error hx disjoint_compl_right J t hB
  rwa [hJ, he] at h

end Ising

end ManyBody
