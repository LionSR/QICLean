/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.MomentEnvelope
public import QICLean.ManyBody.ChargeTransport.DimerChain

/-!
# Exact optimization over the physical models

These extremizers apply to every nonempty perfect matching. The
measurement coordinate has two levels, separated by the bond length
`R`. The gap and the strength are equal after centering the triplet term.
The weight optimization can therefore be realized by rescaling that
interaction, at arbitrary volume.
-/

@[expose] public section

open Matrix Equiv Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody.Dimer

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ

open Real

variable {ι : Type*} [Fintype ι] {p q : ι → V}
variable {δ J k ν R L : ℝ}

namespace IsCover

variable (h : IsCover p q)

include h

/-- The exact site budget with a common moment weight `a`. Take `a=1`
for the strength or `a=R^ν` for the order-`ν` moment. -/
theorem budget (hδ : 0 ≤ δ) (a : ℝ) (x : V) :
    let Φ := δ • interaction p q
    let z := (δ : ℂ) * 2⁻¹
    ∑ i ∈ univ.filter (fun i ↦ x ∈ ({p i, q i} : Finset V)),
      (({p i, q i} : Finset V).card : ℝ) * (a * ‖Φ.term i - z • 1‖) = δ * a := by
  dsimp only
  conv_rhs => rw [← mul_one (δ * a), ← h.strength x, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [LocalInteraction.smul_term, ← smul_smul, ← Complex.coe_smul, ← smul_sub, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
  ring

variable [Nonempty ι]

/-- The two-level profile works for all wave numbers at once. -/
theorem response (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ (u : V → ℝ) (Ω : EuclideanSpace ℂ (Config Spins)),
      let Φ := δ • interaction p q
      Φ.hamiltonian.IsHermitian ∧ Commute Φ.hamiltonian (regionCharge spin univ) ∧
      IsGapped Φ.hamiltonian 0 δ ∧ ‖Ω‖ = 1 ∧
      groundSpace Φ.hamiltonian 0 = Submodule.span ℂ {Ω} ∧
      (∀ i, ∀ x ∈ ({p i, q i} : Finset V), ∀ y ∈ ({p i, q i} : Finset V), |u x - u y| ≤ R) ∧
      (∀ i, u (q i) - u (p i) = R) ∧
      ∀ k : ℝ, staticStructureFactor Ω spin (fun x ↦ k * u x) = 2 * sin (k * R / 2) ^ 2 := by
  let u (x : V) := if x ∈ univ.image p then 0 else R
  have hq (i : ι) : q i ∉ univ.image p := by
    rintro he
    obtain ⟨j, -, hj⟩ := mem_image.mp he
    by_cases hij : i = j
    · subst j; exact h.ne i hj
    exact disjoint_left.mp (h.disjoint hij) (mem_insert.mpr (.inr (mem_singleton.mpr rfl)))
      (mem_insert.mpr (.inl hj.symm))
  have hd (i : ι) : u (q i) - u (p i) = R := by
    unfold u
    rw [ite_eq_right (hq i), ite_eq_left (mem_image_of_mem p (mem_univ i)), sub_zero]
  obtain ⟨Ω, hΩ, hline⟩ := h.ground.2
  obtain ⟨hg, he⟩ := h.scaled_ground hδ
  refine ⟨u, Ω, ?_, ?_, hg, hΩ, he.trans hline, ?_, hd, fun k ↦ ?_⟩
  · rw [LocalInteraction.hamiltonian_smul]
    exact (hermitian p q).smul (IsSelfAdjoint.all _)
  · rw [LocalInteraction.hamiltonian_smul]
    exact (conserves p q).smul_left _
  · intro _ x _ y _
    unfold u
    split_ifs <;> simp [hR, abs_of_nonneg hR]
  exact h.wave_uniform hΩ hline _ fun i ↦ by rw [← mul_sub, hd i]

/-- **Sharp physical response at fixed strength and moment.**
The two scalar inequalities here are precisely the two site bounds
by `budget`. Equality holds for every allowed moment order and every
positive wave number. -/
theorem attains_envelope (hν : ν ∈ Set.Ioc 0 2) (hk : 0 < k) (hL : 0 ≤ L) (hJ : 0 < J) :
    ∃ (δ R : ℝ) (u : V → ℝ) (Ω : EuclideanSpace ℂ (Config Spins)),
      let Φ := δ • interaction p q
      0 < δ ∧ 0 ≤ R ∧ δ ≤ J ∧ δ * R ^ ν ≤ J * L ^ ν ∧
      Φ.hamiltonian.IsHermitian ∧ Commute Φ.hamiltonian (regionCharge spin univ) ∧
      IsGapped Φ.hamiltonian 0 δ ∧ ‖Ω‖ = 1 ∧
      groundSpace Φ.hamiltonian 0 = Submodule.span ℂ {Ω} ∧
      (∀ i, ∀ x ∈ ({p i, q i} : Finset V), ∀ y ∈ ({p i, q i} : Finset V), |u x - u y| ≤ R) ∧
      δ * staticStructureFactor Ω spin (fun x ↦ k * u x) =
        2 * J * chordEnvelope ν (|k| / 2 * L) := by
  obtain ⟨x, w, hx, hw, hm, he⟩ := exists_chord_extremizer hν
    (show 0 ≤ k / 2 * L by positivity)
  let R := x / (k / 2)
  have hR := div_nonneg hx.1 (by positivity : (0 : ℝ) ≤ k / 2)
  have hδ := mul_pos hJ hw.1
  obtain ⟨u, Ω, hH, hc, hg, hΩ, hl, hd, -, hs⟩ := h.response hR hδ
  refine ⟨J * w, R, u, Ω, hδ, hR, mul_le_of_le_one_right hJ.le hw.2, ?_, hH, hc, hg,
    hΩ, hl, hd, ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hJ.le
    rw [show R = x / (k / 2) from rfl, Real.div_rpow hx.1 (by positivity), ← mul_div_assoc,
      div_le_iff₀ (by positivity), mul_comm (L ^ ν), ← Real.mul_rpow (by positivity) hL]
    exact hm
  rw [hs, abs_of_pos hk, show k * R / 2 = x by unfold R; field_simp, ← he]
  ring

/-- **Sharp single-moment coefficient below order two.** At order two
the matching formula instead gives the limiting coefficient at zero. -/
theorem attains_chordConstant (hν : ν ∈ Set.Ico 0 2) (hk : 0 < k) (hJ : 0 < J) :
    ∃ (δ R : ℝ) (u : V → ℝ) (Ω : EuclideanSpace ℂ (Config Spins)),
      let Φ := δ • interaction p q
      0 < δ ∧ 0 < R ∧ δ * R ^ ν = J ∧ IsGapped Φ.hamiltonian 0 δ ∧ ‖Ω‖ = 1 ∧
      groundSpace Φ.hamiltonian 0 = Submodule.span ℂ {Ω} ∧
      (∀ i, ∀ x ∈ ({p i, q i} : Finset V), ∀ y ∈ ({p i, q i} : Finset V), |u x - u y| ≤ R) ∧
      δ * staticStructureFactor Ω spin (fun x ↦ k * u x) =
        2 * J * (chordConstant ν * (|k| / 2) ^ ν) := by
  have ht := chordAngle_pos hν
  let R := chordAngle ν / (k / 2)
  have hR : 0 < R := by unfold R; positivity
  have hδ : 0 < J / R ^ ν := by positivity
  obtain ⟨u, Ω, -, -, hg, hΩ, hl, hd, -, hs⟩ := h.response hR.le hδ
  refine ⟨_, R, u, Ω, hδ, hR, div_mul_cancel₀ _ (by positivity), hg, hΩ, hl, hd, ?_⟩
  rw [hs, abs_of_pos hk, show k * R / 2 = chordAngle ν by unfold R; field_simp,
    ← chordConstant_mul_eq (Set.Ico_subset_Icc_self hν)]
  unfold R
  rw [Real.div_rpow ht.le (by positivity)]
  field_simp

end IsCover

end ManyBody.Dimer
