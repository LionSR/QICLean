/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.MedianCurrent
public import QICLean.Analysis.Optimization.IncidenceDuality

/-!
# Sharp aggregate derivative bounds on a prescribed support family

The observable being maximized is the sum of the individual derivative
norms. Different terms need not have a common maximizing vector. For
every positive order the sharp constant is a fractional packing value,
with an exact dual price certificate.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset Incidence
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}
variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {w : ι → ℝ} {b c : V → ℝ} {k : ℕ}

/-- Values of the sum of termwise derivative norms at fixed strength
budgets and with a prescribed class of terms `P`. -/
def fieldResponses (T : ι → Finset V) (b : V → ℝ) (f : V → ℝ) (k : ℕ) (P : Op → Prop) :
    Set ℝ :=
  {r | ∃ Φ : Interaction Spins T, (∀ i, P (Φ.term i)) ∧
    (∀ i, Commute (Φ.term i) (regionCharge occupation Finset.univ)) ∧
    Packing T b (fun i ↦ ‖Φ.term i‖) ∧
    (∑ i, ‖(commutatorCLM (field f) ^ k) (Φ.term i)‖) = r}

private theorem responses_of_packing {P : Op → Prop} {a : ℝ}
    (hw : Packing T b w) (f : V → ℝ) (hk : 0 < k)
    (h : ∀ i, ∃ A : Op, A ∈ supportedOperators Spins (T i) ∧ ‖A‖ ≤ w i ∧ P A ∧
      Commute A (regionCharge occupation Finset.univ) ∧
      ∀ u : ℝ → ℝ, Monotone u → ∀ n : ℕ, 0 < n →
        ‖(commutatorCLM (field (u ∘ f)) ^ n) A‖ =
          w i * a * (T i).medianCost (u ∘ f) ^ n) :
    (∑ i, w i * (T i).medianCost f ^ k) * a ∈ fieldResponses T b f k P := by
  choose A hA hn hp hc he using h
  let Φ : Interaction Spins T := ⟨A, hA⟩
  refine ⟨Φ, hp, hc, ⟨fun _ ↦ norm_nonneg _, fun x ↦
    (sum_le_sum fun i _ ↦ hn i).trans (hw.2 x)⟩, ?_⟩
  rw [sum_mul]
  exact sum_congr rfl fun i _ ↦ (he i id monotone_id k hk).trans (by simp; ring)

/-- With specified term budgets both optima can be realized. -/
theorem fieldResponses_of_packing (hw : Packing T b w) (f : V → ℝ) (hk : 0 < k) :
    let r := ∑ i, w i * (T i).medianCost f ^ k
    r ∈ fieldResponses T b f k IsHermitian ∧
    r / 2 ∈ fieldResponses T b f k PosSemidef := by
  constructor
  · simpa only [mul_one] using responses_of_packing (P := IsHermitian) (a := 1) hw f hk
      (fun i ↦ by simpa only [mul_one] using exists_hermitian_exchange (hw.1 i) (T i) f)
  · simpa only [div_eq_mul_inv] using responses_of_packing (P := PosSemidef)
      (a := 2⁻¹) hw f hk (fun i ↦ by
        simpa only [div_eq_mul_inv] using exists_positive_exchange (hw.1 i) (T i) f)

/-- An arbitrary cover gives an upper certificate for each of the
two extremal problems. -/
theorem fieldResponses_le_of_cover
    (hc : Cover T (fun i ↦ (T i).medianCost f ^ k) c) (hk : 0 < k) (b : V → ℝ) :
    let r := ∑ x, b x * c x
    (∀ t ∈ fieldResponses T b f k IsHermitian, t ≤ r) ∧
    (∀ t ∈ fieldResponses T b f k PosSemidef, t ≤ r / 2) := by
  constructor
  · rintro _ ⟨Φ, _, h, hp, rfl⟩
    refine le_trans ?_ (hp.le hc)
    exact sum_le_sum fun i _ ↦ (norm_field_commutator_pow_le (Φ.mem i)
      (h i) f k).trans_eq (mul_comm _ _)
  · rintro _ ⟨Φ, hpos, h, hp, rfl⟩
    refine le_trans ?_ (div_le_div_of_nonneg_right (hp.le hc) zero_le_two)
    rw [sum_div]
    exact sum_le_sum fun i _ ↦ (norm_field_commutator_pow_le_of_pos (Φ.mem i) (h i)
      (hpos i) f hk).trans_eq (by ring)

/-- Every pair of matching certificates identifies the physical optima. -/
theorem isGreatest_fieldResponses_of_eq (hw : Packing T b w)
    (hc : Cover T (fun i ↦ (T i).medianCost f ^ k) c) (hk : 0 < k)
    (he : ∑ i, w i * (T i).medianCost f ^ k = ∑ x, b x * c x) :
    let r := ∑ i, w i * (T i).medianCost f ^ k
    IsGreatest (fieldResponses T b f k IsHermitian) r ∧
    IsGreatest (fieldResponses T b f k PosSemidef) (r / 2) := by
  have h₁ := fieldResponses_of_packing hw f hk
  have h₂ := fieldResponses_le_of_cover hc hk b
  dsimp only at h₂
  rw [← he] at h₂
  exact ⟨⟨h₁.1, fun _ ht ↦ h₂.1 _ ht⟩, ⟨h₁.2, fun _ ht ↦ h₂.2 _ ht⟩⟩

/-- **Attained optimum for arbitrary nonnegative site budgets.** Each
demand is the corresponding power of the median cost. Positivity divides
the optimum by two, independent of the order. -/
theorem exists_optimal_fieldResponses (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x)
    (f : V → ℝ) (hk : 0 < k) :
    ∃ w c, Packing T b w ∧ Cover T (fun i ↦ (T i).medianCost f ^ k) c ∧
      (∑ i, w i * (T i).medianCost f ^ k) = ∑ x, b x * c x ∧
      IsGreatest (fieldResponses T b f k IsHermitian) (∑ x, b x * c x) ∧
      IsGreatest (fieldResponses T b f k PosSemidef) ((∑ x, b x * c x) / 2) := by
  have hn (i : ι) (hi : 0 < (T i).medianCost f ^ k) : (T i).Nonempty := by
    by_contra! he
    have hm := (medianCost_nonneg (T i) f).antisymm'
      ((medianCost_le (T i) f 0).trans_eq (by simp [he]))
    exact (show (T i).medianCost f ^ k = 0 by rw [hm, zero_pow hk.ne']).not_gt hi
  obtain ⟨w, c, hw, hc, he⟩ := exists_optimal_pair hb
    (fun i ↦ pow_nonneg (medianCost_nonneg (T i) f) k) hn
  refine ⟨w, c, hw, hc, he, ?_⟩
  rw [← he]
  exact isGreatest_fieldResponses_of_eq hw hc hk he

end ManyBody.Wire
