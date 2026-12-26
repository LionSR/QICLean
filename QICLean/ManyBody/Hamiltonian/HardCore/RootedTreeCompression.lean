/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeGap
public import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeInteraction
import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeAdjoint

/-!
# Ground-space compression of the Hastings tree interaction

Use the ordered ground basis given by the physical vacuum and the normalized
one-particle depth mode. The edge lowerings annihilate that ground space.
The cancelling Pauli fields compress to alternating two-by-two matrices
whose coefficients are the depth-mode amplitudes.

Source: Section 4 of `docs/paper-gaps/hastings05_tree_basis_counterexample.tex`.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace ManyBody.HardCore.RootedTree

variable {b L : ℕ}

/-- An internal vertex has exactly one outgoing edge for each letter. -/
theorem card_outgoing_of_lt (v : Site b L) (h : v.1.val < L) :
    (outgoing v).card = b := by
  classical
  rcases v with ⟨d, w⟩
  let e (a : Fin b) : Edge b L := ⟨⟨d.val, h⟩, Fin.snoc w a⟩
  have he (a : Fin b) : e a ∈ outgoing ⟨d, w⟩ := by
    apply mem_outgoing.mpr
    have hdepth : (⟨d.val, h⟩ : Fin L).castSucc = d := Fin.ext rfl
    have hw : @Fin.init d.val (fun _ ↦ Fin b) (@Fin.snoc d.val (fun _ ↦ Fin b) w a) = w :=
      @Fin.init_snoc d.val (fun _ ↦ Fin b) a w
    exact Sigma.ext hdepth (heq_of_eq hw)
  have hinj : Function.Injective e := by
    intro a a' haa
    have hl := congrArg (fun f : Edge b L ↦ f.2 (Fin.last f.1.val)) haa
    simpa [e] using hl
  refine le_antisymm (a := (outgoing ⟨d, w⟩).card) (card_parent_fiber_le ⟨d, w⟩) ?_
  simpa using Finset.card_le_card_of_injOn e (fun a _ ↦ he a)
    (fun a _ a' _ haa ↦ hinj haa : Set.InjOn e (↑(Finset.univ : Finset (Fin b)) : Set (Fin b)))

/-- A vertex at maximal depth has no children. -/
theorem outgoing_eq_empty_of_depth_eq (v : Site b L) (h : v.1.val = L) :
    outgoing v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hp := congrArg (fun v : Site b L ↦ v.1.val) (mem_outgoing.mp he)
  change e.1.val = v.1.val at hp
  omega

/-- The columns are the physical ground vectors in the order vacuum, depth mode. -/
noncomputable def groundColumns (L : ℕ) : Matrix (Configuration L) (Fin 2) ℂ :=
  fun σ j ↦ (![hastingsVacuum L, hastingsModeVector L] j).ofLp σ

/-- The columns form an isometry from the two-dimensional coordinate space. -/
theorem groundColumns_isometry (L : ℕ) : (groundColumns L)ᴴ * groundColumns L = 1 := by
  classical
  ext i j
  have h := orthonormal_iff_ite.mp (hastings_ground_vectors_orthonormal L) i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  simpa only [groundColumns, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    dotProduct, Pi.star_apply] using h

/-- The isometry has range equal to the full zero-energy space. -/
theorem range_groundColumns (L : ℕ) :
    LinearMap.range (Matrix.toEuclideanLin (groundColumns L)) =
      groundSpace (hastingsHamiltonian L) 0 := by
  rw [hastings_groundSpace_eq_span]
  ext x
  rw [LinearMap.mem_range, Submodule.mem_span_pair]
  have h (z : EuclideanSpace ℂ (Fin 2)) :
      Matrix.toEuclideanLin (groundColumns L) z =
        z 0 • hastingsVacuum L + z 1 • hastingsModeVector L := by
    ext σ
    change (groundColumns L).mulVec z.ofLp σ =
      z 0 * (hastingsVacuum L).ofLp σ + z 1 * (hastingsModeVector L).ofLp σ
    simp [groundColumns, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z 0, z 1, (h z).symm⟩
  · rintro ⟨a, c, rfl⟩
    refine ⟨WithLp.toLp 2 ![a, c], ?_⟩
    rw [h]
    rfl

/-- Identify the ground-space restriction in the ordered orthonormal ground basis. -/
noncomputable def compressGround (L : ℕ) (M : Matrix (Configuration L) (Configuration L) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (groundColumns L)ᴴ * (M * groundColumns L)

private theorem compressGround_add (A B : Matrix (Configuration L) (Configuration L) ℂ) :
    compressGround L (A + B) = compressGround L A + compressGround L B := by
  simp only [compressGround, Matrix.add_mul, Matrix.mul_add]

private theorem compressGround_sub (A B : Matrix (Configuration L) (Configuration L) ℂ) :
    compressGround L (A - B) = compressGround L A - compressGround L B := by
  simp only [compressGround, Matrix.sub_mul, Matrix.mul_sub]

private theorem compressGround_smul (c : ℂ) (A : Matrix (Configuration L) (Configuration L) ℂ) :
    compressGround L (c • A) = c • compressGround L A := by
  simp only [compressGround, Matrix.smul_mul, Matrix.mul_smul]

private theorem compressGround_sum {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Configuration L) (Configuration L) ℂ) :
    compressGround L (∑ i ∈ s, A i) = ∑ i ∈ s, compressGround L (A i) := by
  simp only [compressGround, Matrix.sum_mul, Matrix.mul_sum]

private theorem compressGround_adjoint (A : Matrix (Configuration L) (Configuration L) ℂ) :
    compressGround L Aᴴ = (compressGround L A)ᴴ := by
  simp only [compressGround, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The weighted identity for a child's complex amplitude follows from the incidence kernel. -/
theorem hastingsComplexMode_child (e : Edge 256 L) :
    hastingsComplexMode L (child e) = (1 / 128 : ℂ) * hastingsComplexMode L (parent e) := by
  have h := congrFun (incidenceMatrix_mulVec_hastingsMode (L := L)) e
  rw [incidenceMatrix_mulVec] at h
  have hr := sub_eq_zero.mp h
  simpa only [hastingsComplexMode, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] using congrArg Complex.ofReal hr

private theorem lowering_mul_groundColumns (v : Site 256 L) :
    lowering v * groundColumns L = groundColumns L * (hastingsComplexMode L v • qubitLowering) := by
  ext σ j
  fin_cases j
  · have h := congrFun (lowering_mulVec_zero_config (v := v)) σ
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at h
    simpa [groundColumns, hastingsVacuum, qubitLowering, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] using h
  · have h := congrFun (lowering_mulVec_oneParticleEmbedding v (hastingsComplexMode L)) σ
    by_cases hσ : σ = 0 <;>
      simpa [groundColumns, hastingsVacuum, hastingsModeVector, hastingsPhysicalMode,
        qubitLowering, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hσ,
        Pi.single_eq_of_ne] using h

/-- On the ground-space coordinates the physical lowering has only a vacuum-mode entry. -/
theorem compressGround_lowering (v : Site 256 L) :
    compressGround L (lowering v) = hastingsComplexMode L v • qubitLowering := by
  rw [compressGround, lowering_mul_groundColumns, ← Matrix.mul_assoc, groundColumns_isometry,
    Matrix.one_mul]

/-- All edge lowerings annihilate both ground basis vectors. -/
theorem edgeLowering_mul_groundColumns (e : Edge 256 L) :
    hastingsEdgeLowering e * groundColumns L = 0 := by
  rw [hastingsEdgeLowering, Matrix.sub_mul, Matrix.smul_mul, lowering_mul_groundColumns,
    lowering_mul_groundColumns, hastingsComplexMode_child]
  simp only [Matrix.mul_smul, smul_smul, sub_self]

/-- Consequently every positive edge square compresses to zero. -/
theorem compressGround_edgeSquare (e : Edge 256 L) :
    compressGround L ((hastingsEdgeLowering e)ᴴ * hastingsEdgeLowering e) = 0 := by
  rw [compressGround, Matrix.mul_assoc (hastingsEdgeLowering e)ᴴ, edgeLowering_mul_groundColumns,
    Matrix.mul_zero, Matrix.mul_zero]

private theorem depthPauli_eq_lowerings (d : ℕ) :
    depthPauli d = if d % 2 = 0 then qubitLowering + qubitLoweringᴴ
      else Complex.I • (qubitLoweringᴴ - qubitLowering) := by
  unfold depthPauli
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [qubitLowering, Matrix.conjTranspose_apply]

/-- A physical Pauli field compresses to its amplitude times the same Pauli matrix. -/
theorem compressGround_siteField (v : Site 256 L) :
    compressGround L (siteField v) = hastingsComplexMode L v • depthPauli v.1.val := by
  have hA : compressGround L (lowering v)ᴴ =
      hastingsComplexMode L v • qubitLoweringᴴ := by
    rw [compressGround_adjoint, compressGround_lowering, conjTranspose_smul]
    simp [hastingsComplexMode]
  rw [depthPauli_eq_lowerings, siteField, depthPauli_eq_lowerings]
  split_ifs
  · rw [placeAt_add, placeAt_conjTranspose]
    change compressGround L (lowering v + (lowering v)ᴴ) = _
    rw [compressGround_add, compressGround_lowering, hA, smul_add]
  · rw [placeAt_smul, placeAt_sub, placeAt_conjTranspose]
    change compressGround L (Complex.I • ((lowering v)ᴴ - lowering v)) = _
    rw [compressGround_smul, compressGround_sub, hA, compressGround_lowering, ← smul_sub]
    simp only [smul_smul, mul_comm Complex.I]

private theorem sum_compressed_child_field (v : Site 256 L) :
    (∑ e ∈ outgoing v, hastingsComplexMode L (child e) • depthPauli (child e).1.val) =
      (((outgoing v).card : ℂ) * (1 / 128) * hastingsComplexMode L v) •
        depthPauli (v.1.val + 1) := by
  calc
    _ = ∑ _e ∈ outgoing v,
        ((1 / 128 : ℂ) * hastingsComplexMode L v) • depthPauli (v.1.val + 1) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hp := mem_outgoing.mp he
      have hd := congrArg (fun u : Site 256 L ↦ u.1.val) hp
      change e.1.val = v.1.val at hd
      change hastingsComplexMode L (child e) • depthPauli (e.1.val + 1) = _
      rw [hastingsComplexMode_child, hp, hd]
    _ = _ := by simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_assoc]

/-- The local ground compression is precisely the difference of the compressed fields. -/
theorem compressGround_localTerm (v : Site 256 L) :
    compressGround L (localTerm v) =
      (if v = root then 0 else hastingsComplexMode L v • depthPauli v.1.val) -
      (((outgoing v).card : ℂ) * (1 / 128) * hastingsComplexMode L v) •
        depthPauli (v.1.val + 1) := by
  classical
  rw [localTerm, compressGround_add, compressGround_sum, cancellingField,
    compressGround_sub, compressGround_sum]
  simp only [compressGround_edgeSquare, Finset.sum_const_zero, zero_add,
    compressGround_siteField, sum_compressed_child_field, apply_ite]
  by_cases h : v = root <;> simp [h, compressGround]

/-- At the root the compression is minus twice the root amplitude times Pauli Y. -/
theorem compressGround_localTerm_root (hL : 0 < L) :
    compressGround L (localTerm root) =
      (-2 * hastingsComplexMode L root) • depthPauli 1 := by
  classical
  have hc := card_outgoing_of_lt (root : Site 256 L) hL
  rw [compressGround_localTerm, ite_eq_left rfl, hc, zero_sub, ← neg_smul]
  congr 1
  push_cast
  ring

/-- At an internal nonroot vertex the compression is the difference of consecutive Paulis. -/
theorem compressGround_localTerm_internal (v : Site 256 L) (hv : v ≠ root) (h : v.1.val < L) :
    compressGround L (localTerm v) =
      hastingsComplexMode L v • (depthPauli v.1.val - (2 : ℂ) • depthPauli (v.1.val + 1)) := by
  classical
  rw [compressGround_localTerm, ite_eq_right hv, card_outgoing_of_lt v h, smul_sub, smul_smul]
  congr 2
  push_cast
  ring

/-- At a nonroot leaf only the Pauli field at the leaf remains. -/
theorem compressGround_localTerm_leaf (v : Site 256 L) (hv : v ≠ root) (h : v.1.val = L) :
    compressGround L (localTerm v) = hastingsComplexMode L v • depthPauli v.1.val := by
  classical
  rw [compressGround_localTerm, ite_eq_right hv, outgoing_eq_empty_of_depth_eq v h]
  simp

end ManyBody.HardCore.RootedTree
