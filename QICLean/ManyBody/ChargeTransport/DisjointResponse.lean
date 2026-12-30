/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.GlobalResponse
public import QICLean.ManyBody.ChargeTransport.ExchangeEigenvalue

/-!
# Local optima that add without cancellation

Choose the involutions once. The norm of the derivative of the entire
Hamiltonian attains the sum of the individual optima for every monotone
transform and every positive order. Terms with zero weight may intersect
any other terms.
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

/-- **Simultaneous response of disjoint exchange terms.** The equality
is a norm of the sum, including all threshold cuts at once. -/
theorem exists_disjoint_response (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, 0 < w i → ∀ j, 0 < w j → i ≠ j → Disjoint (T i) (T j)) (f : V → ℝ) :
    ∃ Φ : Interaction Spins T, (∀ i, (Φ.term i).IsHermitian) ∧
      (∀ i, Commute (Φ.term i) (regionCharge occupation Finset.univ)) ∧
      (∀ i, ‖Φ.term i‖ = w i) ∧
      ∀ u : ℝ → ℝ, Monotone u → ∀ k : ℕ, 0 < k →
        ‖(commutatorCLM (field (u ∘ f)) ^ k) Φ.hamiltonian‖ =
          ∑ i, w i * (T i).medianCost (u ∘ f) ^ k := by
  classical
  choose m p hp using fun i ↦ (T i).exists_medianReversal f
  let Φ : Interaction Spins T :=
    ⟨fun i ↦ w i • sitePermOp (p i), fun i ↦ by
      rw [← Complex.coe_smul]
      exact SMulMemClass.smul_mem _ (sitePermOp_mem_supportedOperators (hp i).fix)⟩
  refine ⟨Φ, ?_, fun i ↦ (commute_total (p i)).smul_left (w i), ?_, ?_⟩
  · intro i
    have h : (sitePermOp (α := Bool) (p i)).IsHermitian := by
      rw [IsHermitian, conjTranspose_sitePermOp, (hp i).inv_eq]
    exact h.smul (star_trivial _)
  · intro i
    change ‖w i • (sitePermOp (p i) : Op)‖ = w i
    rw [norm_smul, Real.norm_of_nonneg (hw i),
      CStarRing.norm_of_mem_unitary (sitePermOp_mem_unitary _), mul_one]
  intro u hu n hn
  let I := univ.filter fun i ↦ 0 < w i
  let L := commutatorCLM (field (u ∘ f)) ^ n
  have hi (i) (hi : i ∈ I) := (mem_filter.mp hi).2
  have hd' : Set.Pairwise (↑I) fun i j ↦ Disjoint (T i) (T j) :=
    fun i hi' j hj' ↦ hd i (hi i hi') j (hi j hj')
  have he (i : ι) : ‖L (Φ.term i)‖ = w i * (T i).medianCost (u ∘ f) ^ n := by
    change ‖L (w i • (sitePermOp (p i) : Op))‖ = _
    rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hw i), norm_field_commutator_pow_reversal ((hp i).map hu)]
  have hs : Φ.hamiltonian = ∑ i ∈ I, Φ.term i := by
    symm
    refine sum_subset (subset_univ I) fun i _ hi' ↦ ?_
    have hz := (hw i).eq_or_lt.resolve_right
      (fun h ↦ hi' (mem_filter.mpr ⟨mem_univ i, h⟩))
    change w i • (sitePermOp (p i) : Op) = 0
    rw [← hz, zero_smul]
  rw [hs, map_sum]
  refine (HasLocalEigenvalue.norm_sum_eq
    (show ‖Complex.I ^ n‖ = 1 by simp)
    (fun i _ ↦ hasLocalEigenvalue_weighted_exchange ((hp i).map hu) hn (hw i)) hd').trans ?_
  refine (sum_congr rfl (fun i _ ↦ he i)).trans (sum_subset (subset_univ I) fun i _ hi' ↦ ?_)
  have hz := (hw i).eq_or_lt.resolve_right (fun h ↦ hi' (mem_filter.mpr ⟨mem_univ i, h⟩))
  rw [← hz, zero_mul]

/-- Any feasible disjoint packing is a lower bound on the realizable
response. In fact the packing value itself occurs. -/
theorem response_of_disjoint (hw : Packing T b w)
    (hd : ∀ i, 0 < w i → ∀ j, 0 < w j → i ≠ j → Disjoint (T i) (T j)) (f : V → ℝ) (hk : 0 < k) :
    (∑ i, w i * (T i).medianCost f ^ k) ∈ hamiltonianResponses T b f k IsHermitian := by
  obtain ⟨Φ, hH, hc, he, hp⟩ := exists_disjoint_response hw.1 hd f
  exact ⟨Φ, hH, (Φ.commute_hamiltonian fun i ↦ (hc i).symm).symm,
    by simp only [he]; exact hw, hp id monotone_id k hk⟩

/-- A price certificate matching a disjoint packing identifies both
extrema, even with only global conservation in the upper bound. -/
theorem isGreatest_response_of_disjoint (hw : Packing T b w)
    (hd : ∀ i, 0 < w i → ∀ j, 0 < w j → i ≠ j → Disjoint (T i) (T j))
    (hc : Cover T (fun i ↦ (T i).medianCost f ^ k) c) (hk : 0 < k)
    (he : ∑ i, w i * (T i).medianCost f ^ k = ∑ x, b x * c x) :
    let r := ∑ i, w i * (T i).medianCost f ^ k
    IsGreatest (hamiltonianResponses T b f k IsHermitian) r ∧
    IsGreatest (hamiltonianResponses T b f k PosSemidef) (r / 2) := by
  have h : IsGreatest (hamiltonianResponses T b f k IsHermitian)
      (∑ i, w i * (T i).medianCost f ^ k) :=
    ⟨response_of_disjoint hw hd f hk, fun _ hr ↦
      (hamiltonianResponses_le_of_cover hc hk hr).trans_eq he.symm⟩
  exact ⟨h, isGreatest_positive_response hk h⟩

end ManyBody.Wire
