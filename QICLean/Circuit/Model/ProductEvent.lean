/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Model.LOCC
import QICLean.Analysis.Convexity.ConvexHullCompact
import QICLean.Analysis.Norm.FrobeniusHilbert
import Mathlib.Topology.Instances.Matrix

/-!
# Postselected multipartite product operations

Work with subnormalized outputs at a fixed input. Any collection of
successful records of a finite-round LOCC circuit yields a
trace-nonincreasing sum of product Kraus operators. The set of outputs
of such sums is compact, so an upper bound on them passes to limits
even if the number of records is unbounded.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit

open Matrix ManyBody Finset
open scoped Matrix ComplexOrder MatrixOrder

variable {V : Type} [Fintype V] [DecidableEq V] {X Y : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Fintype (Y v)]

/-- All subnormalized outputs of trace-nonincreasing product Kraus
families with a common classical record. The complement need not
have a product decomposition. -/
def productEvents (V : Type) [Fintype V] [DecidableEq V] {X Y : V → Type}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Fintype (Y v)]
    (σ : Matrix (Config X) (Config X) ℂ) : Set (Matrix (Config Y) (Config Y) ℂ) :=
  {τ | ∃ (J : Type) (_ : Fintype J) (M : J → (v : V) → Matrix (Y v) (X v) ℂ),
    (KrausFamily.mk J (fun j ↦ piKronecker (M j))).IsTraceNonincreasing ∧
    Kraus.map (fun j ↦ piKronecker (M j)) σ = τ}

/-- Selecting any event among the complete records of an adaptive
circuit gives a subnormalized output in `productEvents`. -/
theorem Circuit.selected_mem_productEvents
    (c : Circuit (Geometry.sites V) KrausGate X Y)
    (hc : c.Forall KrausGate.ev KrausFamily.IsTP)
    (D : Finset c.Index) (σ : Matrix (Config X) (Config X) ℂ) :
    (∑ i ∈ D, c.kraus KrausGate.ev i * σ * (c.kraus KrausGate.ev i)ᴴ) ∈
      productEvents V (Y := Y) σ := by
  classical
  refine ⟨D, inferInstance, fun i ↦ c.partyKraus KrausGate.ev i, ?_, ?_⟩
  · have ht := (c.isTP_krausFamily KrausGate.ev hc).isTraceNonincreasing
    change (∑ i : c.Index, (c.kraus KrausGate.ev i)ᴴ * c.kraus KrausGate.ev i) ≤ 1 at ht
    change (∑ i : D, (piKronecker (c.partyKraus KrausGate.ev i))ᴴ *
      piKronecker (c.partyKraus KrausGate.ev i)) ≤ 1
    simp_rw [← c.kraus_eq_piKronecker_partyKraus KrausGate.ev]
    rw [Finset.sum_coe_sort D (fun i ↦ (c.kraus KrausGate.ev i)ᴴ * c.kraus KrausGate.ev i)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ D)
      (fun i _ _ ↦ (posSemidef_conjTranspose_mul_self _).nonneg)).trans ht
  · unfold Kraus.map
    simp_rw [← c.kraus_eq_piKronecker_partyKraus KrausGate.ev]
    rw [Finset.sum_coe_sort D (fun i ↦ c.kraus KrausGate.ev i * σ * (c.kraus KrausGate.ev i)ᴴ)]

theorem IsFiniteRoundLOCC.mem_productEvents
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ}
    (h : IsFiniteRoundLOCC V Φ) (σ : Matrix (Config X) (Config X) ℂ) :
    Φ σ ∈ productEvents V (Y := Y) σ := by
  obtain ⟨c, hc, rfl⟩ := isFiniteRoundLOCC_iff.mp h
  exact c.selected_mem_productEvents hc univ σ

namespace ProductEvent

open scoped Matrix.Norms.Frobenius

private abbrev Factors (X Y : V → Type) := (v : V) → Matrix (Y v) (X v) ℂ

private abbrev Pair (X Y : V → Type) :=
  Matrix (Config X) (Config X) ℂ × Matrix (Config Y) (Config Y) ℂ

variable (σ : Matrix (Config X) (Config X) ℂ)

private def record (A : Matrix (Config Y) (Config X) ℂ) : Pair X Y :=
  (Aᴴ * A, A * σ * Aᴴ)

private def atoms : Set (Pair X Y) :=
  (fun M : Factors X Y ↦ record σ (piKronecker M)) ''
    Set.univ.pi (fun _ ↦ Metric.closedBall 0 1)

omit [∀ v, DecidableEq (X v)] in
private theorem compact_atoms : IsCompact (atoms (Y := Y) σ) := by
  have hk : Continuous (fun M : Factors X Y ↦ piKronecker M) := by
    apply continuous_matrix
    intro x y
    simp only [piKronecker_apply]
    exact continuous_finsetProd _ fun v _ ↦
      ((continuous_apply _).matrix_elem _ _)
  apply (isCompact_univ_pi (fun v ↦ isCompact_closedBall (0 : Matrix (Y v) (X v) ℂ) 1)).image
  unfold record
  exact (hk.matrix_conjTranspose.matrix_mul hk).prodMk
    ((hk.matrix_mul continuous_const).matrix_mul hk.matrix_conjTranspose)

omit [∀ v, DecidableEq (X v)] in
private theorem squared (M : Factors X Y) :
    (∏ v, ‖M v‖) ^ 2 = ((piKronecker M)ᴴ * piKronecker M).trace.re := by
  rw [trace_mul_comm, ← frobeniusNormSq_eq_re_trace_mul_conjTranspose, ← prod_pow]
  change (∏ v, frobeniusNormSq (M v)) = _
  simp only [frobeniusNormSq_eq_sum_norm_sq, piKronecker_apply,
    norm_prod, ← prod_pow]
  rw [Fintype.prod_sum]
  simp_rw [Fintype.prod_sum]

omit [∀ v, DecidableEq (X v)] in
private theorem record_smul (u : ℝ) (A : Matrix (Config Y) (Config X) ℂ) :
    record σ ((u : ℂ) • A) = u ^ 2 • record σ A := by
  simp only [record, Complex.coe_smul, conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, sq, Prod.smul_mk]

omit [∀ v, DecidableEq (X v)] in
private theorem normalize (M : Factors X Y) :
    ∃ w : Pair X Y, w ∈ atoms σ ∧ record σ (piKronecker M) = (∏ v, ‖M v‖) ^ 2 • w := by
  let N : Factors X Y := fun v ↦ ((‖M v‖ : ℂ)⁻¹) • M v
  have he : M = fun v ↦ (‖M v‖ : ℂ) • N v := by
    funext v
    by_cases h : M v = 0
    · simp [N, h]
    exact (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)) _).symm
  refine ⟨_, ⟨N, ?_, rfl⟩, ?_⟩
  · intro v _
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases h : M v = 0
    · simp [N, h]
    exact (norm_smul_inv_norm h).le
  · conv_lhs => rw [he, piKronecker_pi_smul, ← Complex.ofReal_prod, record_smul]

variable [Nonempty V]

omit [∀ v, DecidableEq (X v)] in
private theorem zero_atom : (0 : Pair X Y) ∈ atoms σ := by
  refine ⟨0, fun v _ ↦ ?_, ?_⟩
  · simp
  have he : piKronecker (0 : Factors X Y) = 0 := by
    ext a b
    simp only [piKronecker_apply, Pi.zero_apply, Matrix.zero_apply, prod_const,
      card_univ, zero_pow Fintype.card_ne_zero]
  simp [he, record]

omit [∀ v, DecidableEq (X v)] in
private theorem realize_atom (a : Pair X Y) (ha : a ∈ atoms σ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ M : Factors X Y, record σ (piKronecker M) = b • a := by
  classical
  obtain ⟨M, _, rfl⟩ := ha
  let v : V := Classical.arbitrary _
  refine ⟨Function.update M v ((Real.sqrt b : ℂ) • M v), ?_⟩
  rw [piKronecker_update_smul, record_smul, Real.sq_sqrt hb]

private def budget (X : V → Type) [∀ v, Fintype (X v)] : ℝ := Fintype.card (Config X) + 1

omit [∀ v, DecidableEq (X v)] [Nonempty V] in
private theorem budget_pos : 0 < budget X := by unfold budget; positivity

omit [Nonempty V] in
private theorem bound {J : Type} [Fintype J] (M : J → Factors X Y)
    (h : (KrausFamily.mk J (fun j ↦ piKronecker (M j))).IsTraceNonincreasing) :
    ∑ j, (∏ v, ‖M j v‖) ^ 2 ≤ budget X := by
  let K := KrausFamily.mk J (fun j ↦ piKronecker (M j))
  have hm : K.effect ≤ 1 := h
  have hi := (Complex.nonneg_iff.mp (Matrix.le_iff.mp hm).trace_nonneg).1
  rw [trace_sub, Complex.sub_re, sub_nonneg, trace_one, Complex.natCast_re] at hi
  simp_rw [squared]
  rw [← Complex.re_sum, ← trace_sum]
  exact hi.trans (le_add_of_nonneg_right zero_le_one)

omit [∀ v, DecidableEq (X v)] in
private theorem mixture {J : Type} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j ≤ budget X) (a : J → Pair X Y) (ha : ∀ j, a j ∈ atoms σ) :
    (budget X)⁻¹ • (∑ j, w j • a j) ∈ convexHull ℝ (atoms σ) := by
  let W : Option J → ℝ := fun i ↦ Option.elim i (1 - (budget X)⁻¹ * ∑ j, w j)
    (fun j ↦ (budget X)⁻¹ * w j)
  let Z : Option J → Pair X Y := fun i ↦ Option.elim i 0 a
  have hpos : 0 < budget X := budget_pos
  apply mem_convexHull_of_exists_fintype W Z
  · rintro (_ | j)
    · exact sub_nonneg.mpr ((inv_mul_le_iff₀ hpos).mpr (by simpa using hs))
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (hw j)
  · rw [Fintype.sum_option]
    simp only [W, Option.elim, ← Finset.mul_sum, sub_add_cancel]
  · rintro (_ | j)
    · exact zero_atom σ
    exact ha j
  rw [Fintype.sum_option, Finset.smul_sum]
  simp only [W, Z, Option.elim, smul_zero, zero_add, smul_smul]

private theorem representation :
    productEvents V (Y := Y) σ =
      Prod.snd '' (((fun x : Pair X Y ↦ budget X • x) '' convexHull ℝ (atoms σ)) ∩
        {x : Pair X Y | x.1 ≤ 1}) := by
  classical
  ext τ
  constructor
  · rintro ⟨J, _, M, ht, rfl⟩
    let z := ∑ i, record σ (piKronecker (M i))
    refine ⟨z, ⟨⟨(budget X)⁻¹ • z, ?_, smul_inv_smul₀ budget_pos.ne' _⟩, ?_⟩, ?_⟩
    · choose a ha he using fun i ↦ normalize σ (M i)
      unfold z
      simp_rw [he]
      exact mixture σ _ (fun i ↦ sq_nonneg _) (bound M ht) a ha
    · change z.1 ≤ 1
      unfold z
      rw [Prod.fst_sum]
      exact ht
    · unfold z
      rw [Prod.snd_sum]
      rfl
  · rintro ⟨_, ⟨⟨q, hq, rfl⟩, h₁⟩, rfl⟩
    obtain ⟨J, _, w, a, hw, _, ha, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hq
    choose M he using fun i ↦ realize_atom σ (a i) (ha i)
      (mul_nonneg (budget_pos (X := X)).le (hw i))
    have hm : ∑ i, record σ (piKronecker (M i)) = budget X • ∑ i, w i • a i := by
      simp_rw [he]
      rw [Finset.smul_sum]
      simp only [smul_smul]
    refine ⟨J, inferInstance, M, ?_, ?_⟩
    · change (budget X • ∑ i, w i • a i).1 ≤ 1 at h₁
      rw [← hm, Prod.fst_sum] at h₁
      exact h₁
    · change _ = (budget X • ∑ i, w i • a i).2
      rw [← hm, Prod.snd_sum]
      rfl

end ProductEvent

open ProductEvent
open scoped Matrix.Norms.Frobenius

/-- The successful-event outputs form a compact set, with no prior
bound on the number of records. This also covers any limit of
postselections on the same finite-dimensional input and output. -/
theorem isCompact_productEvents [Nonempty V] (σ : Matrix (Config X) (Config X) ℂ) :
    IsCompact (productEvents V (Y := Y) σ) := by
  rw [representation]
  have hc : IsClosed {x : Pair X Y | x.1 ≤ 1} := by
    simp only [Matrix.le_iff]
    exact isClosed_setOfPred_posSemidef.preimage (continuous_const.sub continuous_fst)
  have h₀ : IsCompact (convexHull ℝ (atoms (Y := Y) σ)) :=
    (compact_atoms (Y := Y) σ).convexHull
  have h₁ : Continuous (fun x : Pair X Y ↦ budget X • x) :=
    (continuous_const (y := budget X)).smul (continuous_id (X := Pair X Y))
  exact ((h₀.image h₁).inter_right hc).image continuous_snd

end QuantumCircuit
