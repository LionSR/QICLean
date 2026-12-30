/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.MatchingResponse
public import QICLean.ManyBody.ChargeTransport.ActiveResponse
public import QICLean.Analysis.Optimization.WeightedMatching
public import QICLean.Analysis.Real.MedianPairs

/-!
# Exact response on arbitrary pair graphs

No bipartiteness hypothesis is required. Occupation conservation
converts the operator bound to a single cut, on which weighted
matching is integral.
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

/-- The norm of the sum is bounded by an ordinary maximum-weight
matching with one edge per two-site term. This includes scalar
centering and non-Hermitian local operators. -/
theorem norm_pairResponse_le
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (ht : ∀ i, (T i).card ≤ 2) (hb : 0 ≤ B)
    (z : ι → ℂ) (hw : Packing T (fun _ ↦ B) (fun i ↦ ‖Φ.term i - z i • 1‖))
    (f : V → ℝ) (hk : 0 < k) :
    ‖(commutatorCLM (field f) ^ k) Φ.hamiltonian‖ ≤
      B * matchingValue T (fun i ↦ (T i).medianCost f ^ k) := by
  refine norm_hamiltonianResponse_le_of_cuts hc hk z fun Γ ↦
    hw.sum_le_matchingValue (Γ := Γ) hb ?_ (fun s ↦ s.medianCost f ^ k)
  intro i hi
  obtain ⟨⟨x, hx, h₁⟩, ⟨y, hy, h₂⟩⟩ := (cutMultiplicity_pos Γ _).mp (mem_filter.mp hi).2
  exact ⟨x, h₁, y, h₂, (eq_of_subset_of_card_le
    (insert_subset hx (singleton_subset_iff.mpr hy))
    (by rw [card_pair (ne_of_mem_of_not_mem h₁ h₂)]; exact ht i)).symm⟩

/-- **Sharp response of the full Hamiltonian on a pair graph.**
The same formula holds at every positive order. Only global number
conservation is assumed, and all overlaps and parallel edges are allowed. -/
theorem isGreatest_pair_response (ht : ∀ i, (T i).card ≤ 2) (hb : 0 ≤ B)
    (f : V → ℝ) (hk : 0 < k) :
    let r := B * matchingValue T (fun i ↦ (T i).medianCost f ^ k)
    IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian) r ∧
    IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k PosSemidef) (r / 2) := by
  intro r
  have hg : IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian) r := by
    refine ⟨matchingValue_mem_responses T hb f hk, ?_⟩
    rintro _ ⟨Ψ, _, hc, hw, rfl⟩
    exact norm_pairResponse_le hc ht hb (fun _ ↦ 0) (by simpa only [zero_smul, sub_zero]) f hk
  exact ⟨hg, isGreatest_positive_response hk hg⟩

/-- Endpoint form of the exact result. Loops have weight zero. -/
theorem isGreatest_edge_response (x y : ι → V) (hb : 0 ≤ B)
    (f : V → ℝ) (hk : 0 < k) :
    let T (i : ι) : Finset V := {x i, y i}
    let r := B * matchingValue T (fun i ↦ |f (x i) - f (y i)| ^ k)
    IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian) r ∧
    IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k PosSemidef) (r / 2) := by
  intro U
  have ht (i) : (U i).card ≤ 2 := by
    by_cases h : x i = y i
    · simp [U, h]
    rw [show U i = {x i, y i} from rfl, card_pair h]
  simpa only [U, medianCost_pair] using isGreatest_pair_response ht hb f hk

end ManyBody.Wire
