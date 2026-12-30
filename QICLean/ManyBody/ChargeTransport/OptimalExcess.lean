/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.FieldVariation
public import QICLean.Analysis.Norm.CompactRatio

/-!
# Physical response ratios on the quotient by invisible fields

The full response need not be computed to locate its zero set.
The disjoint lower bound and the fractional upper bound have
exactly the same kernel.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset Incidence
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}
variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {w : ι → ℝ} {b c : V → ℝ} {k : ℕ}
variable {B : ℝ} {I : Finset ι} {Φ : Interaction (fun _ : V ↦ Bool) T}

variable {g : V → ℝ} {s : ℝ}

/-- Relative excess of the local optimum over the full one.
Only used at strictly positive full response. -/
noncomputable def fieldExcess (T : ι → Finset V) (k : ℕ) (f : V → ℝ) : ℝ :=
  fractionalProfile T 1 k f / totalProfile T 1 k f - 1

theorem totalProfile_zero_iff (T : ι → Finset V) (hk : 0 < k) (f : V → ℝ) :
    totalProfile T 1 k f = 0 ↔ integralProfile T k f = 0 := by
  have hb (x : V) : 0 ≤ (1 : V → ℝ) x := zero_le_one
  exact ⟨fun he ↦ le_antisymm ((integralProfile_le_total T f hk).trans_eq he)
    ((integralProfile_optimal T hk).nonneg _), fun he ↦
      le_antisymm ((totalProfile_le_fractional T hb f hk).trans_eq
        ((fractionalProfile_zero_iff T hk f).mpr he)) (totalProfile_nonneg T hb f hk)⟩

theorem totalProfile_pos_iff (T : ι → Finset V) (hk : 0 < k) (f : V → ℝ) :
    0 < totalProfile T 1 k f ↔ f ∉ (integralProfile_optimal T hk).root.nullSpace := by
  have hh := integralProfile_optimal T hk
  rw [Seminorm.mem_nullSpace_iff, hh.root_zero_iff, ← totalProfile_zero_iff T hk f]
  exact ⟨fun h ↦ h.ne', fun h ↦ (totalProfile_nonneg (b := 1) T
    (fun _ ↦ zero_le_one) f hk).lt_of_ne (Ne.symm h)⟩

/-- Operator-free ratio formula with the optimized values for
arbitrary supports. -/
theorem hasResponseExcess_iff (hk : 0 < k) :
    HasResponseExcess T f k s ↔ 0 < totalProfile T 1 k f ∧ fieldExcess T k f = s := by
  have hb (x : V) : 0 ≤ (1 : V → ℝ) x := zero_le_one
  have ht := (isGreatest_totalProfile T hb f hk).1
  have ha := (isGreatest_fractionalProfile T hb f hk).1
  constructor
  · rintro ⟨M, hm, hu, hv⟩
    rw [fieldExcess, ht.unique hu, ha.unique hv, mul_div_cancel_right₀ _ hm.ne']
    exact ⟨hm, by ring⟩
  rintro ⟨hp, rfl⟩
  refine ⟨_, hp, ht, ?_⟩
  rw [fieldExcess, add_sub_cancel, div_mul_cancel₀ _ hp.ne']
  exact ha

theorem HasResponseExcess.nonneg (h : HasResponseExcess T f k s) (hk : 0 < k) : 0 ≤ s := by
  obtain ⟨hp, rfl⟩ := (hasResponseExcess_iff hk).mp h
  exact sub_nonneg.mpr ((one_le_div hp).mpr
    (totalProfile_le_fractional (b := 1) T (fun _ ↦ zero_le_one) f hk))

theorem isProjectiveValue_fieldExcess (T : ι → Finset V) (hk : 0 < k) :
    IsProjectiveValue (integralProfile_optimal T hk).root.nullSpace (fieldExcess T k) := by
  have hb (x : V) : 0 ≤ (1 : V → ℝ) x := zero_le_one
  have ha := fractionalProfile_optimal T hb hk
  refine ⟨(ha.continuous.continuousOn.div (continuous_totalProfile T 1 hk).continuousOn
    (fun f hf ↦ ((totalProfile_pos_iff T hk f).mpr hf).ne')).sub continuousOn_const, ?_, ?_⟩
  · intro f g he
    have hi := integralProfile_optimal T hk
    rw [Seminorm.mem_nullSpace_iff, hi.root_zero_iff] at he
    have hz := (ha.root_zero_iff (f - g)).mpr ((fractionalProfile_zero_iff T hk _).mpr he)
    have hh := abs_sub_map_le_sub ha.root f g
    rw [hz] at hh
    have hr := sub_eq_zero.mp (abs_nonpos_iff.mp hh)
    rw [fieldExcess, fieldExcess,
      totalProfile_congr hb hk ((integralProfile_zero_iff _ hk _).mp he),
      ← ha.root_pow, ← ha.root_pow g, hr]
  intro r hr f
  rw [fieldExcess, fieldExcess, ha.smul, totalProfile_smul T hb hk,
    mul_div_mul_left _ _ (pow_ne_zero k (abs_ne_zero.mpr hr))]

end ManyBody.Wire
