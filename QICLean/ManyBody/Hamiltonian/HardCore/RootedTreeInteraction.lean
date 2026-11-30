/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.ManyBody.Dynamics.Interaction
import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeHamiltonian

/-!
# The local terms of the Hastings tree Hamiltonian

The outgoing edge squares at a vertex are supplemented by an alternating Pauli field
with a discrete divergence: each nonroot field appears once at its own vertex and
once with the opposite sign at its parent. The total Hamiltonian is unchanged.
The term at a vertex is Hermitian, supported on the vertex and its children, and
bounded uniformly in operator norm.

Source: Section 4 of `docs/paper-gaps/hastings05_tree_basis_counterexample.tex`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody.HardCore.RootedTree

variable {b L : ℕ}

/-- The edges with the specified parent. -/
noncomputable def outgoing (v : Site b L) : Finset (Edge b L) := by
  classical
  exact Finset.univ.filter fun e ↦ parent e = v

@[simp] theorem mem_outgoing {v : Site b L} {e : Edge b L} :
    e ∈ outgoing v ↔ parent e = v := by
  classical
  simp [outgoing]

/-- The image of the child map is exactly the nonroot vertices. -/
theorem range_child : Set.range (child : Edge b L → Site b L) = {root}ᶜ := by
  ext v
  change (∃ e : Edge b L, child e = v) ↔ v ≠ root
  constructor
  · rintro ⟨e, rfl⟩ h
    have hdepth := congrArg (fun w : Site b L ↦ w.1.val) h
    change e.1.val + 1 = 0 at hdepth
    omega
  · rintro hn
    rcases v with ⟨d, w⟩
    cases d using Fin.cases with
    | zero =>
        exfalso
        apply hn
        exact congrArg (Sigma.mk (0 : Fin (L + 1))) (funext fun i ↦ Fin.elim0 i)
    | succ j => exact ⟨⟨j, w⟩, rfl⟩

/-- Summing at child endpoints counts exactly the nonroot vertices. -/
theorem sum_child_eq_sum_erase_root {A : Type*} [AddCommMonoid A]
    (F : Site b L → A) :
    (∑ e : Edge b L, F (child e)) =
      ∑ v ∈ Finset.univ.erase root, F v := by
  classical
  refine Finset.sum_bij (fun e _ ↦ child e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro e _
    exact Finset.mem_erase.mpr ⟨by
      have h : child e ∈ Set.range (child : Edge b L → Site b L) := ⟨e, rfl⟩
      simpa [range_child] using h, Finset.mem_univ _⟩
  · exact fun _ _ _ _ h ↦ child_injective h
  · intro v hv
    have h : v ∈ Set.range (child : Edge b L → Site b L) := by
      simpa [range_child] using (Finset.mem_erase.mp hv).1
    obtain ⟨e, he⟩ := h
    exact ⟨e, Finset.mem_univ e, he⟩

/-- The support of the local term consists of a vertex and its children. -/
noncomputable def localSupport (v : Site b L) : Finset (Site b L) := by
  classical
  exact insert v ((outgoing v).image child)

theorem self_mem_localSupport (v : Site b L) : v ∈ localSupport v := by
  classical
  simp [localSupport]

theorem child_mem_localSupport {v : Site b L} {e : Edge b L} (h : e ∈ outgoing v) :
    child e ∈ localSupport v := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)

/-- There are at most `b + 1` sites in the support of one local term. -/
theorem card_localSupport_le (v : Site b L) : (localSupport v).card ≤ b + 1 := by
  classical
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans (card_parent_fiber_le v)) 1)

/-- At even depths use Pauli X; at odd depths use Pauli Y in the occupation basis. -/
noncomputable def depthPauli (d : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if d % 2 = 0 then !![0, 1; 1, 0] else !![0, -Complex.I; Complex.I, 0]

theorem depthPauli_isHermitian (d : ℕ) : (depthPauli d).IsHermitian := by
  unfold depthPauli
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply]

theorem norm_depthPauli (d : ℕ) : ‖depthPauli d‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (depthPauli_isHermitian d).eq]
  unfold depthPauli
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I]

/-- The alternating field placed on a single physical site. -/
noncomputable def siteField (v : Site 256 L) : Matrix (Configuration L) (Configuration L) ℂ :=
  placeAt (X := fun _ ↦ Fin 2) v (depthPauli v.1.val)

theorem siteField_isHermitian (v : Site 256 L) : (siteField v).IsHermitian := by
  change (placeAt (X := fun _ : Site 256 L ↦ Fin 2) v (depthPauli v.1.val))ᴴ = _
  rw [← placeAt_conjTranspose, (depthPauli_isHermitian _).eq]
  rfl

theorem norm_siteField_le_one (v : Site 256 L) : ‖siteField v‖ ≤ 1 :=
  (norm_placeAt_le (X := fun _ ↦ Fin 2) v _).trans_eq (norm_depthPauli _)

/-- The positive field contribution vanishes at the root; every child is subtracted once. -/
noncomputable def cancellingField (v : Site 256 L) :
    Matrix (Configuration L) (Configuration L) ℂ := by
  classical
  exact (if v = root then 0 else siteField v) - ∑ e ∈ outgoing v, siteField (child e)

/-- Each nonroot field appears once with each sign in the total. -/
theorem sum_cancellingField (L : ℕ) : ∑ v : Site 256 L, cancellingField v = 0 := by
  classical
  simp only [cancellingField, Finset.sum_sub_distrib]
  rw [show (∑ v : Site 256 L, if v = root then 0 else siteField v) =
      ∑ v ∈ Finset.univ.erase root, siteField v by
    rw [← Finset.filter_ne', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : v = root <;> simp [h]]
  change _ - (∑ v : Site 256 L, ∑ e ∈ Finset.univ.filter (fun e ↦ parent e = v),
    siteField (child e)) = 0
  rw [Finset.sum_fiberwise Finset.univ parent, sum_child_eq_sum_erase_root, sub_self]

/-- The Hastings local term is the outgoing edge squares plus the cancelling field. -/
noncomputable def localTerm (v : Site 256 L) : Matrix (Configuration L) (Configuration L) ℂ :=
  (∑ e ∈ outgoing v, (hastingsEdgeLowering e)ᴴ * hastingsEdgeLowering e) + cancellingField v

/-- Summing the local terms recovers the original positive Hamiltonian. -/
theorem sum_localTerm (L : ℕ) : ∑ v : Site 256 L, localTerm v = hastingsHamiltonian L := by
  simp only [localTerm, Finset.sum_add_distrib, sum_cancellingField, add_zero]
  rw [hastingsHamiltonian_eq_sum_edges]
  exact Finset.sum_fiberwise Finset.univ parent _

theorem localTerm_isHermitian (v : Site 256 L) : (localTerm v).IsHermitian := by
  classical
  have hp : (if v = root then 0 else siteField v : Matrix _ _ ℂ).IsHermitian := by
    split_ifs
    · exact Matrix.isHermitian_zero
    · exact siteField_isHermitian v
  change (localTerm v)ᴴ = localTerm v
  simp [localTerm, cancellingField, conjTranspose_add, conjTranspose_sub, conjTranspose_sum,
    conjTranspose_mul, hp.eq, fun e : Edge 256 L ↦ (siteField_isHermitian (child e)).eq]

private theorem placed_mem_localSupport {v u : Site 256 L} (h : u ∈ localSupport v)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    placeAt (X := fun _ : Site 256 L ↦ Fin 2) u M ∈
      supportedOperators (fun _ : Site 256 L ↦ Fin 2) (localSupport v) := by
  have hsub : {u} ⊆ localSupport v := Finset.singleton_subset_iff.mpr h
  exact supportedOperators_mono (X := fun _ : Site 256 L ↦ Fin 2) hsub
    (placeAt_mem_supportedOperators (X := fun _ : Site 256 L ↦ Fin 2) u M)

private theorem edgeLowering_mem_localSupport {v : Site 256 L} {e : Edge 256 L}
    (h : e ∈ outgoing v) :
    hastingsEdgeLowering e ∈ supportedOperators (fun _ ↦ Fin 2) (localSupport v) := by
  unfold hastingsEdgeLowering lowering
  refine sub_mem (placed_mem_localSupport (child_mem_localSupport h) _) ?_
  rw [mem_outgoing.mp h]
  exact Subalgebra.smul_mem _
    (placed_mem_localSupport (self_mem_localSupport v) _) _

theorem localTerm_mem_supportedOperators (v : Site 256 L) :
    localTerm v ∈ supportedOperators (fun _ ↦ Fin 2) (localSupport v) := by
  classical
  unfold localTerm cancellingField
  refine add_mem (sum_mem fun e he ↦ ?_) (sub_mem ?_ (sum_mem fun e he ↦ ?_))
  · have hh := edgeLowering_mem_localSupport he
    exact mul_mem (star_mem hh) hh
  · split_ifs
    · exact zero_mem _
    · exact placed_mem_localSupport (self_mem_localSupport v) _
  · exact placed_mem_localSupport (child_mem_localSupport he) _

/-- The vertex-indexed supported interaction realizing the Hastings Hamiltonian. -/
noncomputable def hastingsInteraction (L : ℕ) :
    Interaction (fun _ : Site 256 L ↦ Fin 2) localSupport :=
  ⟨localTerm, localTerm_mem_supportedOperators⟩

/-- The physical Hamiltonian of the supported interaction is the hard-core lift. -/
theorem hastingsInteraction_hamiltonian (L : ℕ) :
    (hastingsInteraction L).hamiltonian = hastingsHamiltonian L :=
  sum_localTerm L

private theorem norm_edgeSquare_le_two (e : Edge 256 L) :
    ‖(hastingsEdgeLowering e)ᴴ * hastingsEdgeLowering e‖ ≤ 2 := by
  have ha : ‖hastingsEdgeLowering e‖ ≤ 1 + 1 / 128 := by
    unfold hastingsEdgeLowering
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_div, norm_one, show ‖(128 : ℂ)‖ = 128 from Complex.norm_of_nonneg
      (by norm_num)]
    exact add_le_add (norm_lowering_le_one _) (mul_le_of_le_one_right (by positivity)
      (norm_lowering_le_one _))
  calc
    _ ≤ ‖hastingsEdgeLowering e‖ * ‖hastingsEdgeLowering e‖ := by
      simpa only [Matrix.l2_opNorm_conjTranspose] using
        (norm_mul_le (hastingsEdgeLowering e)ᴴ (hastingsEdgeLowering e))
    _ ≤ (1 + 1 / 128) * (1 + 1 / 128) := by gcongr
    _ ≤ 2 := by norm_num

private theorem norm_cancellingField_le (v : Site 256 L) :
    ‖cancellingField v‖ ≤ 1 + (outgoing v).card := by
  classical
  unfold cancellingField
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · simp
    · exact norm_siteField_le_one _
  · calc
      _ ≤ ∑ e ∈ outgoing v, ‖siteField (child e)‖ := norm_sum_le _ _
      _ ≤ ∑ _e ∈ outgoing v, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ norm_siteField_le_one (child e)
      _ = (outgoing v).card := by simp

/-- Every local interaction term has norm at most `769`, independent of the tree depth. -/
theorem norm_localTerm_le (v : Site 256 L) : ‖localTerm v‖ ≤ 769 := by
  have hc : ((outgoing v).card : ℝ) ≤ 256 := by
    exact_mod_cast card_parent_fiber_le v
  have he : ‖∑ e ∈ outgoing v, (hastingsEdgeLowering e)ᴴ * hastingsEdgeLowering e‖ ≤
      2 * (outgoing v).card := by
    calc
      _ ≤ ∑ e ∈ outgoing v, ‖(hastingsEdgeLowering e)ᴴ * hastingsEdgeLowering e‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _e ∈ outgoing v, (2 : ℝ) := Finset.sum_le_sum fun e _ ↦ norm_edgeSquare_le_two e
      _ = _ := by simp [mul_comm]
  unfold localTerm
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * (outgoing v).card + (1 + (outgoing v).card) :=
      add_le_add he (norm_cancellingField_le v)
    _ ≤ 769 := by linarith

end ManyBody.HardCore.RootedTree
