/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.IsingStar
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.ClusteringRate
import QICLean.ManyBody.Dynamics.CommutatorRecursion

/-!
# Sharp width threshold for band clustering

Choose any two distinct spins, however far apart. Each excitation costs `γ`.
Keep the vacuum and the two single excitations, discarding only configurations
with both spins excited. The two local flips commute at every relative time.
Nevertheless their excursion through the discarded space has norm one. Thus
even an on-site Hamiltonian need not cluster at `w = γ`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- A diagonal spectral patch can be checked on configurations. -/
theorem isLowEnergyPatch_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (a : n → ℝ) (r : n → Prop) [DecidablePred r] {w γ : ℝ}
    (hw : ∀ i j, r i → r j → a i - a j ≤ w)
    (hg : ∀ i j, r i → ¬r j → a i + γ ≤ a j) :
    IsLowEnergyPatch (diagonal fun i ↦ (a i : ℂ))
      (diagonal fun i ↦ if r i then 1 else 0) w γ := by
  let p i : ℂ := if r i then 1 else 0
  have he {v : n → ℂ} {E : ℝ} {z : ℂ} (hv : v ≠ 0)
      (h1 : (diagonal fun i ↦ (a i : ℂ)) *ᵥ v = (E : ℂ) • v)
      (h2 : diagonal p *ᵥ v = z • v) : ∃ i, a i = E ∧ p i = z := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    refine ⟨i, Complex.ofReal_injective (mul_right_cancel₀ hi ?_), mul_right_cancel₀ hi ?_⟩
    · simpa only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun h1 i
    · simpa only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun h2 i
  have hlow {v : n → ℂ} {E : ℝ} (hv : v ≠ 0)
      (h1 : (diagonal fun i ↦ (a i : ℂ)) *ᵥ v = (E : ℂ) • v)
      (h2 : diagonal p *ᵥ v = v) : ∃ i, a i = E ∧ r i := by
    simpa [p] using he hv h1 (z := 1) (by rw [one_smul]; exact h2)
  constructor
  · constructor
    · rw [IsIdempotentElem, diagonal_mul_diagonal]
      congr 1
      funext i
      split <;> simp
    · exact isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by
        simp [Pi.star_apply, apply_ite])
  · unfold Commute SemiconjBy
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  · intro E F v u hv hu h1 h2 h3 h4
    obtain ⟨i, rfl, hi⟩ := hlow hv h1 h2
    obtain ⟨j, rfl, hj⟩ := hlow hu h3 h4
    exact hw i j hi hj
  · intro E F v u hv hu h1 h2 h3 h4
    obtain ⟨i, rfl, hi⟩ := hlow hv h1 h2
    obtain ⟨j, rfl, hj⟩ := he hu h3 (z := 0) (by rw [zero_smul]; exact h4)
    exact hg i j hi (by intro h; simp [p, h] at hj)

namespace Ising

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => (fun _ : V ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

/-- Two independent fields of excitation energy `γ`. -/
noncomputable def twoFields (x y : V) (γ : ℝ) :
    Interaction Spins (fun i : Bool ↦ {if i then y else x}) where
  term i := diagonal fun σ ↦ if σ (if i then y else x) then (γ : ℂ) else 0
  mem i := diagonal_mem_supportedOperators fun σ τ h ↦ by rw [h _ (Finset.mem_singleton_self _)]

/-- Projection excluding precisely the simultaneous excitation at `x,y`. -/
def lowPair (x y : V) : Op :=
  diagonal fun σ ↦ if ¬(σ x = true ∧ σ y = true) then 1 else 0

theorem twoFields_patch (x y : V) {γ w : ℝ} (hγ : 0 < γ) (hw : γ ≤ w) :
    IsLowEnergyPatch (twoFields x y γ).hamiltonian (lowPair x y) w γ := by
  let a (σ : Ω) : ℝ := (if σ x then γ else 0) + if σ y then γ else 0
  have hH : (twoFields x y γ).hamiltonian = diagonal fun σ ↦ (a σ : ℂ) := by
    simp only [LocalInteraction.hamiltonian, Fintype.sum_bool, twoFields, add_comm,
      diagonal_add, a, Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_zero]
    rfl
  rw [hH]
  refine isLowEnergyPatch_diagonal a (fun σ ↦ ¬(σ x = true ∧ σ y = true)) ?_ ?_
  all_goals
    intro σ τ hσ hτ
    unfold a
    cases hx : σ x <;> cases hy : σ y <;> cases hz : τ x <;> cases hu : τ y <;>
      simp [hx, hy, hz, hu] at hσ hτ ⊢ <;> linarith

/-- An exact excursion of norm one through the doubly excited state. -/
theorem norm_lowPair_excursion {x y : V} (hxy : x ≠ y) :
    ‖lowPair x y * spinFlip x * (1 - lowPair x y) * spinFlip y * lowPair x y‖ = 1 := by
  let P := lowPair x y
  let τ : Ω := fun _ ↦ true
  let σ := flipAt x τ
  let ρ := flipAt y τ
  have hP := (twoFields_patch x y zero_lt_one le_rfl).isStarProjection
  refine le_antisymm ?_ ?_
  · have mul_contr {M N : Op} (hm : ‖M‖ ≤ 1) (hn : ‖N‖ ≤ 1) : ‖M * N‖ ≤ 1 :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans hm)
    exact mul_contr (mul_contr (mul_contr (mul_contr hP.norm_le (norm_spinFlip _).le)
      hP.one_sub.norm_le) (norm_spinFlip _).le) hP.norm_le
  refine le_trans ?_ (norm_apply_le_l2_opNorm _ σ ρ)
  have hflip : flipAt x σ = τ := (flipAt x).apply_symm_apply _
  have he : (P * spinFlip x * (1 - P) * spinFlip y * P) σ ρ = 1 := by
    have hd : 1 - P = diagonal (fun ω ↦ 1 - if ¬(ω x = true ∧ ω y = true) then 1 else 0) := by
      unfold P lowPair
      rw [← diagonal_one, diagonal_sub]
    rw [hd]
    unfold P lowPair
    rw [mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single τ]
    · rw [mul_diagonal, diagonal_mul, spinFlip_apply, hflip, spinFlip_apply]
      simp [σ, ρ, flipAt, τ, hxy, hxy.symm]
    · intro ω _ hω
      simp only [mul_diagonal, diagonal_mul, spinFlip_apply, hflip, ite_eq_right hω.symm,
        mul_zero, zero_mul]
    · simp
  exact le_of_eq (by rw [he, norm_one])

/-- Sharpness on every graph with the given sphere bounds. The fields are on-site
and the two Pauli observables commute at every relative time. -/
theorem patch_threshold {x y : V} (hxy : x ≠ y) {γ w : ℝ} (hγ : 0 < γ) (hw : γ ≤ w)
    (G : SimpleGraph V) {Kg : ℝ} {kg : ℕ} (hg : ∀ x (d : ℕ),
      ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤ Kg * ((d : ℝ) + 1) ^ kg) :
    let Φ := twoFields x y γ
    let P := lowPair x y
    IsUniformlyLocal G Φ 0 1 γ Kg kg ∧ (∀ i, (Φ.term i).IsHermitian) ∧
      IsLowEnergyPatch Φ.hamiltonian P w γ ∧
      (∀ t, Commute (heisenbergEvolution Φ.hamiltonian t (spinFlip x)) (spinFlip y)) ∧
      ‖P * spinFlip x * (1 - P) * spinFlip y * P‖ = 1 := by
  intro Φ P
  refine ⟨?_, ?_, twoFields_patch _ _ hγ hw, ?_, norm_lowPair_excursion hxy⟩
  · refine ⟨fun _ ↦ Finset.singleton_nonempty _, ?_, by simp, ?_, hg⟩
    · intro i a ha b hb
      rw [Finset.mem_singleton] at ha hb
      simp [ha, hb]
    intro z
    have hn (i : Bool) : ‖Φ.term i‖ ≤ γ := by
      unfold Φ twoFields
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hγ.le]
      intro σ
      change ‖if σ (if i then y else x) then (γ : ℂ) else 0‖ ≤ γ
      by_cases ht : σ (if i then y else x) = true <;> simp only [ht, Bool.false_eq_true,
        ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ, norm_zero, le_refl]
      exact hγ.le
    rw [Finset.sum_filter, Fintype.sum_bool]
    by_cases hx : z = x
    · subst z
      simpa [hxy] using hn false
    by_cases hy : z = y
    · subst z
      simpa [hxy.symm] using hn true
    simp [hx, hy, hγ.le]
  · intro i
    exact isHermitian_diagonal_of_self_adjoint _ (funext fun σ ↦ by
      by_cases ht : σ (if i then y else x) = true <;>
        simp only [Pi.star_apply, ht, Bool.false_eq_true, ↓reduceIte, Complex.star_def,
          Complex.conj_ofReal, map_zero])
  intro t
  exact commute_heisenbergEvolution_of_closed Φ {x} {y}
    (by rintro (_ | _) <;> simp [hxy.symm]) (by simp [hxy]) (spinFlip_mem x) (spinFlip_mem y) t

end Ising
/-- Exact width threshold for universal factorization when all relative-time
commutators vanish. The two-site obstruction already lives in dimension four. -/
theorem patch_factorization_iff {γ w : ℝ} (hγ : 0 < γ) :
    (∀ {n : Type} [Fintype n] [DecidableEq n] {H P : Matrix n n ℂ},
      IsLowEnergyPatch H P w γ → H.IsHermitian → ∀ A B : Matrix n n ℂ,
      (∀ t, Commute (heisenbergEvolution H t A) B) → P * A * (1 - P) * B * P = 0) ↔ w < γ := by
  constructor
  · intro h
    by_contra! hw
    have hg (x : Bool) (d : ℕ) :
        ((Finset.univ.filter fun y ↦ (⊥ : SimpleGraph Bool).edist x y = d).card : ℝ) ≤
          2 * ((d : ℝ) + 1) ^ 0 := by
      rw [pow_zero, mul_one]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq
        (show (Finset.univ : Finset Bool).card = 2 by simp)
    obtain ⟨_, hh, hp, hc, hn⟩ := Ising.patch_threshold (by decide : false ≠ true) hγ hw ⊥ hg
    rw [h hp (LocalInteraction.isHermitian_hamiltonian hh) _ _ hc, norm_zero] at hn
    exact zero_ne_one hn
  intro hw n _ _ H P hp hh A B hc
  have hn := hp.norm_connected_le_rpow hh hw (v := 0) (C := 0) le_rfl le_rfl
    (A := A) (B := B) (fun t ↦ by simp [(hc t).eq])
  rw [Real.zero_rpow (GaussianFilter.clusteringPower_pos (by linarith :
    0 < (γ - w) / 2) 0).ne', mul_zero, zero_mul] at hn
  exact norm_le_zero_iff.mp hn

end ManyBody
