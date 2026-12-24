/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Replica.BandMetric.Setup
import QICLean.ManyBody.Replica.BandMetric.SymmetricMetric
import QICLean.Channel.OperatorMean.Derivative
import QICLean.Channel.OperatorMean.Commutant
import QICLean.Analysis.FunctionalCalculus.MatrixPowers
import QICLean.Channel.OperatorMean.NormDerivative

/-!
# Metrics, transport states and the exact derivative for replica histories

For admissible finite data with cross-band commutation on `𝒮_k`, the old and new metrics
(products of the extended band metrics `symBandMetric`) are positive definite, the
transport states `σ_{j,u}` are density matrices on the symmetric
subspace `𝒮_k`, and the exact derivative of the area-law paper, Proposition 7.4
(display `transport:exact-derivative`, `06-transport.tex` lines 402--408), holds for the
replica root `M(p)`.

The proofs are written from the paper; no Lean source was adapted.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator unitInterval
open Matrix Set PermutationRepresentation Entropy

noncomputable section

namespace TensorPower.ReplicaTransport

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ} [∀ v, NeZero (n v)]

/-- A valid move of a partition gives a partition. -/
theorem Move.isPartition_apply {π : PYF V} (hπ : π.IsPartition) {m : Move V}
    (hm : m.IsValid π) : (m.apply π).IsPartition := by
  obtain ⟨hPY, hPF, hYF, hU⟩ := hπ
  rw [Finset.disjoint_left] at hPY hPF hYF
  cases m with
  | stay => exact ⟨Finset.disjoint_left.mpr hPY, Finset.disjoint_left.mpr hPF,
      Finset.disjoint_left.mpr hYF, hU⟩
  | toP x =>
    have hx : x ⊆ π.Y := hm
    refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
      Finset.disjoint_left.mpr ?_, ?_⟩
    · intro a ha hb
      simp only [Move.apply, Finset.mem_union, Finset.mem_sdiff] at ha hb
      rcases ha with ha | ha
      · exact hPY ha hb.1
      · exact hb.2 ha
    · intro a ha hb
      simp only [Move.apply, Finset.mem_union] at ha hb
      rcases ha with ha | ha
      · exact hPF ha hb
      · exact hYF (hx ha) hb
    · intro a ha hb
      simp only [Move.apply, Finset.mem_sdiff] at ha hb
      exact hYF ha.1 hb
    · rw [← hU]
      ext a
      simp only [Move.apply, Finset.mem_union, Finset.mem_sdiff]
      have := @hx a
      tauto
  | toF x =>
    have hx : x ⊆ π.Y := hm
    refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
      Finset.disjoint_left.mpr ?_, ?_⟩
    · intro a ha hb
      simp only [Move.apply, Finset.mem_sdiff] at ha hb
      exact hPY ha hb.1
    · intro a ha hb
      simp only [Move.apply, Finset.mem_union] at ha hb
      rcases hb with hb | hb
      · exact hPF ha hb
      · exact hPY ha (hx hb)
    · intro a ha hb
      simp only [Move.apply, Finset.mem_union, Finset.mem_sdiff] at ha hb
      rcases hb with hb | hb
      · exact hYF ha.1 hb
      · exact ha.2 hb
    · rw [← hU]
      ext a
      simp only [Move.apply, Finset.mem_union, Finset.mem_sdiff]
      have := @hx a
      tauto

namespace TransportData

variable {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H] {C : H → Type*}
  [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)] (D : TransportData V K H C)

omit [Fintype H] [∀ h, Fintype (C h)] in
/-- Every terminal partition is a partition. -/
theorem isPartition_leafPart (hD : D.IsAdmissible) (j : Σ h, Option (C h)) (g : Fin K) :
    (D.leafPart j g).IsPartition := by
  obtain ⟨h, _ | c⟩ := j
  · exact hD.old_isPartition h g
  · exact Move.isPartition_apply (hD.old_isPartition h g) (hD.move_isValid h c g)

omit [Fintype H] [∀ h, Fintype (C h)] in
/-- The terminal inputs are positive definite. -/
theorem posDef_input (hD : D.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hcomm : D.CrossBandCommute n t k) (j : Σ h, Option (C h)) :
    (D.input n t k j).PosDef := by
  have key : (List.ofFn fun g => symBandMetric n t k (D.leafPart j g)).prod.PosDef :=
    MeanTree.posDef_listProd_ofFn
      (fun g => posDef_symBandMetric (D.isPartition_leafPart hD j g) ht k)
      (fun g g' hgg' => (D.crossBandCommute_iff t k).mp hcomm j j g g' hgg')
  obtain ⟨h, _ | c⟩ := j
  · exact key
  · exact key

omit [∀ v, NeZero (n v)] [Fintype H] [DecidableEq H] [∀ h, Fintype (C h)]
  [∀ h, DecidableEq (C h)] in
/-- The terminal inputs commute with every copy permutation. -/
theorem commute_permOp_input {t : ℝ} (k : ℕ) (s : Equiv.Perm (Fin k))
    (j : Σ h, Option (C h)) :
    Commute (permOp (copyPerm (∀ v, Fin (n v)) k) s) (D.input n t k j) := by
  have key : Commute (permOp (copyPerm (∀ v, Fin (n v)) k) s)
      (List.ofFn fun g => symBandMetric n t k (D.leafPart j g)).prod :=
    Commute.list_prod_right _ _ fun y hy => by
      obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hy
      exact commute_permOp_symBandMetric t k _ s
  obtain ⟨h, _ | c⟩ := j
  · exact key
  · exact key

omit [Fintype H] [∀ h, Fintype (C h)] in
/-- Every terminal weight is positive for `0 < p < 1`. -/
theorem weight_tree_pos (hD : D.IsAdmissible) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (j : Σ h, Option (C h)) : 0 < (D.tree (projIcc (0 : ℝ) 1 zero_le_one p)).weight j := by
  have hp' : ((projIcc (0 : ℝ) 1 zero_le_one p : I) : ℝ) = p :=
    congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self hp))
  obtain ⟨h, _ | c⟩ := j
  · rw [tree, MeanTree.weight_interpTree_old, hp']
    exact mul_pos (by linarith [hp.2]) (hD.histWeight_pos h)
  · rw [tree, MeanTree.weight_interpTree_new, hp']
    exact mul_pos (mul_pos hp.1 (hD.histWeight_pos h)) (hD.choiceWeight_pos h c)

omit [Fintype H] [∀ h, Fintype (C h)] in
/-- The transport states are density matrices on `𝒮_k` (`06-transport.tex` line 491). -/
theorem posSemidef_state (hD : D.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hcomm : D.CrossBandCommute n t k) (pre : Config k (fun v => Fin (n v)) → ℂ) (p : ℝ)
    (j : Σ h, Option (C h)) (u : ℝ) : (D.state n t k pre p j u).PosSemidef :=
  Transport.posSemidef_transportState (D.posDef_input hD ht hcomm) _ _ _

omit [Fintype H] [∀ h, Fintype (C h)] in
/-- The transport state of the zero vector vanishes at every leaf and every parameter. -/
@[simp] theorem state_zero_pre (n : V → ℕ) [∀ v, NeZero (n v)] (t : ℝ) (k : ℕ) (p : ℝ)
    (j : Σ h, Option (C h)) (u : ℝ) : D.state n t k 0 p j u = 0 := by
  simp [state, Transport.transportState, Transport.filteredVector, Transport.filteredRaw]

omit [Fintype H] [∀ h, Fintype (C h)] in
/-- A nonzero-weight terminal leaf of a nonzero vector has trace one. -/
theorem trace_state_of_weight_ne_zero (hD : D.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hcomm : D.CrossBandCommute n t k) {pre : Config k (fun v => Fin (n v)) → ℂ}
    (hpre : pre ≠ 0) {p : ℝ} {j : Σ h, Option (C h)}
    (hw : (D.tree (projIcc (0 : ℝ) 1 zero_le_one p)).weight j ≠ 0) (u : ℝ) :
    (D.state n t k pre p j u).trace = 1 := by
  rw [state, Transport.trace_transportState (D.posDef_input hD ht hcomm) hw]
  exact Transport.star_dotProduct_filteredVector
    (MeanTree.posDef_eval (D.posDef_input hD ht hcomm) _) hpre

omit [Fintype H] [∀ h, Fintype (C h)] in
theorem trace_state (hD : D.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hcomm : D.CrossBandCommute n t k) {pre : Config k (fun v => Fin (n v)) → ℂ}
    (hpre : pre ≠ 0) {p : ℝ} (hp : p ∈ Ioo 0 1) (j : Σ h, Option (C h)) (u : ℝ) :
    (D.state n t k pre p j u).trace = 1 :=
  D.trace_state_of_weight_ne_zero hD ht hcomm hpre (D.weight_tree_pos hD hp j).ne' u

omit [Fintype H] [∀ h, Fintype (C h)] in
theorem symProj_mul_state (hD : D.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hcomm : D.CrossBandCommute n t k) {pre : Config k (fun v => Fin (n v)) → ℂ}
    (hpre : pre ∈ symmetricSubspace k (fun v => Fin (n v))) (p : ℝ)
    (j : Σ h, Option (C h)) (u : ℝ) :
    symProj (copyPerm (∀ v, Fin (n v)) k) * D.state n t k pre p j u = D.state n t k pre p j u := by
  have hIn := D.posDef_input hD ht hcomm
  have hP : ∀ j, Commute (symProj (copyPerm (∀ v, Fin (n v)) k)) (D.input n t k j) := fun j =>
    (Commute.sum_left _ _ _ fun s _ => D.commute_permOp_input k s j).smul_left _
  exact Transport.mul_transportState hIn hP (Transport.mulVec_filteredVector
    (MeanTree.posDef_eval hIn _) (MeanTree.commute_eval_right hIn hP _)
    (symProj_mulVec_of_mem _ hpre)) j u

omit [∀ h, Fintype (C h)] in
/-- **Exact derivative for replica histories** (area-law paper, Proposition 7.4, display
`transport:exact-derivative`, `06-transport.tex` lines 402--408). -/
theorem hasDerivAt_exactDerivative (hD : D.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hcomm : D.CrossBandCommute n t k) {pre : Config k (fun v => Fin (n v)) → ℂ}
    (hpre : pre ≠ 0) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt (fun q => -Real.log (Transport.filteredNormSq (D.rootPath n t k q) pre))
      (D.exactDerivative n t k pre p) p := by
  have hA : ∀ h, (D.oldMetric n t k h).PosDef := fun h => D.posDef_input hD ht hcomm ⟨h, none⟩
  have hA' : ∀ h c, (D.newMetric n t k h c).PosDef := fun h c =>
    D.posDef_input hD ht hcomm ⟨h, some c⟩
  exact Transport.hasDerivAt_neg_log_filteredNormSq hA hA' hD.histWeight_pos hp hpre

end TransportData

end TensorPower.ReplicaTransport

section LabelPreservation

/-!
# Original one-site labels under replica transport

Each original one-site label projector commutes with the terminal metrics.
The terminal labels, history tree, conditional trees and ordered products
are those of the supplied transport data.

Source: the area-law paper, `05-replicas.tex`, Lemma 6.1(2), lines 101–103
and 168–181; `06-transport.tex`, lines 388–401; `07-comparators.tex`,
lines 421–443.
-/

noncomputable section

open Matrix PermutationRepresentation

namespace TensorPower.ReplicaTransport.TransportData

variable {V : Type*} [Fintype V] [DecidableEq V] (n : V → ℕ)
variable {K : ℕ} {H : Type*} {C : H → Type*} (D : TransportData V K H C)

/-- Every terminal metric commutes with each original one-site label projector.
No partition, positive-dimension or sign assumption is needed for this
commutation identity. Area-law paper, Lemma 6.1(2), `05-replicas.tex`,
lines 101–103; `06-transport.tex`, lines 388–401. -/
theorem commute_labelProj_singleton_input (t : ℝ) (k : ℕ) (a : V)
    (ell : IrrepLabel (Equiv.Perm (Fin k))) (j : Σ h, Option (C h)) :
    Commute (labelProj (subsystemPerm k (fun v => Fin (n v)) {a}) ell)
      (D.input n t k j) := by
  classical
  have key : Commute (labelProj (subsystemPerm k (fun v => Fin (n v)) {a}) ell)
      (List.ofFn fun g => symBandMetric n t k (D.leafPart j g)).prod :=
    Commute.list_prod_right _ _ fun y hy =>
      (List.mem_ofFn.mp hy).elim fun g hg =>
        hg ▸ commute_labelProj_singleton_symBandMetric (n := n) t k (D.leafPart j g) a ell
  rcases j with ⟨h, _ | c⟩
  all_goals exact key

variable [∀ v, NeZero (n v)] [DecidableEq H] [∀ h, DecidableEq (C h)]

/-- Filtering by the replica root preserves each one-site label of the
initial vector. Area-law paper, `05-replicas.tex`, Lemma 6.1(2), lines
101–103 and 168–181; `06-transport.tex`, lines 388–401;
`07-comparators.tex`, lines 421–443. -/
theorem labelProj_singleton_mulVec_filteredVector
    (hD : D.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hcomm : D.CrossBandCommute n t k)
    {pre : Config k (fun v => Fin (n v)) → ℂ}
    (a : V) (ell : IrrepLabel (Equiv.Perm (Fin k)))
    (hlabel : labelProj (subsystemPerm k (fun v => Fin (n v)) {a}) ell *ᵥ pre = pre)
    (p : ℝ) :
    labelProj (subsystemPerm k (fun v => Fin (n v)) {a}) ell *ᵥ
        Matrix.Transport.filteredVector (D.rootPath n t k p) pre =
      Matrix.Transport.filteredVector (D.rootPath n t k p) pre := by
  classical
  exact Transport.mulVec_filteredVector
    (MeanTree.posDef_eval (D.posDef_input hD ht hcomm) _)
    (MeanTree.commute_eval_right (D.posDef_input hD ht hcomm)
      (fun j => D.commute_labelProj_singleton_input n t k a ell j) _) hlabel

end TensorPower.ReplicaTransport.TransportData
end

end LabelPreservation
