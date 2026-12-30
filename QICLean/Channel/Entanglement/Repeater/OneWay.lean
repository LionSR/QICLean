/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.Repeater.Link
public import QICLean.Algebra.OperatorSchmidt.Exchange
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Sending a quantum register to change local dimensions

Suppose a bipartite isometry `U` has a product expansion of length `r`;
the input and output dimensions on either side may differ. The left
party can send a single register of dimension at most `r` to the right
party and the right party can perform a complete measurement. Every
branch is `U` preceded by a known Weyl error on the right input, times
a fixed scalar. The resulting correction can require joint access to
both outputs. This is useful when all live registers eventually meet at
one receiver.
-/

@[expose] public section

noncomputable section
namespace QuantumInfo.Repeater

open Matrix Finset
open scoped Matrix Kronecker

variable {X Y L R I : Type} [Fintype R] [Fintype Y] {r : ℕ}

/-- Orthonormalise the right factors in the Hilbert--Schmidt inner product,
absorbing all coefficients in the left factors. -/
theorem right_frame {U : Matrix (L × R) (X × Y) ℂ}
    (A : Fin r → Matrix L X ℂ) (B : Fin r → Matrix R Y ℂ)
    (h : U = ∑ i, A i ⊗ₖ B i) :
    ∃ s ≤ r, ∃ (C : Fin s → Matrix L X ℂ) (D : Fin s → Matrix R Y ℂ),
      U = ∑ i, C i ⊗ₖ D i ∧
      ∀ i j, (∑ v, ∑ y, star (D i v y) * D j v y) = if i = j then 1 else 0 := by
  classical
  let b : Fin r → EuclideanSpace ℂ (R × Y) := fun i ↦ WithLp.toLp 2 fun p ↦ B i p.1 p.2
  let W := Submodule.span ℂ (Set.range b)
  let s := Module.finrank ℂ W
  let f := stdOrthonormalBasis ℂ W
  let w : Fin r → W := fun i ↦ ⟨b i, Submodule.subset_span (Set.mem_range_self i)⟩
  let v : Fin s → EuclideanSpace ℂ (R × Y) := fun i ↦ (f i).val
  have hv : Orthonormal ℂ v := f.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have hr (i : Fin r) (z : R) (y : Y) :
      ∑ j, f.repr (w i) j * v j (z, y) = B i z y := by
    have hx := congrArg (fun a : W ↦ a.val (z, y)) (f.sum_repr (w i))
    simpa [Submodule.coe_sum, v, w, b] using hx
  have hs : s ≤ r := by
    have hcard : s ≤ Fintype.card (Fin r) := finrank_range_le_card b
    simpa only [Fintype.card_fin] using hcard
  refine ⟨s, hs, fun j ↦ of fun u x ↦ ∑ i, A i u x * f.repr (w i) j,
    fun j ↦ of fun z y ↦ v j (z, y), ?_, ?_⟩
  · ext ⟨u, z⟩ ⟨x, y⟩
    simp only [h, Matrix.sum_apply, kronecker_apply, of_apply,
      sum_mul, mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum]
    exact congrArg (A i u x * ·) (hr i z y).symm
  intro i j
  have hg : (of (fun p k ↦ v k p))ᴴ * of (fun p k ↦ v k p) = 1 := by
    rw [← gram_eq_one_iff_orthonormal.mpr hv]
    simpa only [EuclideanSpace.basisFun_repr] using
      (gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (R × Y) ℂ) v).symm
  simpa only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply,
    Fintype.sum_prod_type] using congrArg (fun M ↦ M i j) hg



variable [DecidableEq Y] [Nonempty Y]

private theorem bell_inner (x y z w : Y) :
    (∑ o, star (bell Y o () (x, z)) * bell Y o () (y, w)) =
      if x = y ∧ z = w then 1 else 0 := by
  have h := congrArg (fun M ↦ M (x, z) (y, w)) (bell_tp Y)
  simpa only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_unique,
    Matrix.one_apply, Prod.mk.injEq] using h

/-- The left party produces a quantum message in `I`, keeping `L`. -/
def write (Y : Type) [Fintype Y] (C : I → Matrix L X ℂ) : Matrix (L × I) X ℂ :=
  of fun p x ↦ amp (Fintype.card Y) * C p.2 p.1 x

/-- The right party receives `I`, applies the frame isometry, then
Bell-measures the old and new copies of `Y`, retaining `R`. -/
def read (D : I → Matrix R Y ℂ) (o : Y × Y) : Matrix R (I × Y) ℂ :=
  of fun v p ↦ ∑ z, D p.1 v z * bell Y o () (p.2, z)

omit [Fintype R] in
private theorem read_inner (D : I → Matrix R Y ℂ) (i j : I) (x y : Y) (v : R) :
    (∑ o, star (read D o v (i, x)) * read D o v (j, y)) =
      if x = y then ∑ z, star (D i v z) * D j v z else 0 := by
  simp only [read, of_apply, star_sum, star_mul, sum_mul_sum]
  rw [sum_comm]
  have hs (z : Y) :
      (∑ o, ∑ w, star (bell Y o () (x, z)) * star (D i v z) *
        (D j v w * bell Y o () (y, w))) =
      if x = y then star (D i v z) * D j v z else 0 := by
    rw [sum_comm]
    have h (w : Y) (o : Y × Y) :
        star (bell Y o () (x, z)) * star (D i v z) * (D j v w * bell Y o () (y, w)) =
        star (D i v z) * D j v w * (star (bell Y o () (x, z)) * bell Y o () (y, w)) := by
      ring
    simp_rw [h, ← mul_sum, bell_inner]
    by_cases hxy : x = y <;> simp [hxy]
  simp_rw [hs]
  split <;> simp [*]

variable [DecidableEq I]

/-- The receiver's instrument is complete on the entire message and input space. -/
theorem read_tp (D : I → Matrix R Y ℂ)
    (hd : ∀ i j, (∑ v, ∑ y, star (D i v y) * D j v y) = if i = j then 1 else 0) :
    Kraus.IsTP (read D) := by
  unfold Kraus.IsTP
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    Matrix.one_apply, Prod.mk.injEq]
  rw [sum_comm]
  simp_rw [read_inner]
  by_cases hxy : x = y
  · simpa [hxy] using hd i j
  simp [hxy]

variable [Fintype I]

/-- Branch matrix for one application of a directed identity channel
with alphabet `I` between two local operations. -/
def handoff (A : Matrix (L × I) X ℂ) (B : Matrix R (I × Y) ℂ) :
    Matrix (L × R) (X × Y) ℂ :=
  of fun p q ↦ ∑ i, A (p.1, i) q.1 * B p.2 (i, q.2)



variable [DecidableEq X] [Fintype X]

omit [Fintype R] [DecidableEq I] [DecidableEq Y] in
theorem handoff_eq {U : Matrix (L × R) (X × Y) ℂ}
    (C : I → Matrix L X ℂ) (D : I → Matrix R Y ℂ) (h : U = ∑ i, C i ⊗ₖ D i) (o : Y × Y) :
    handoff (write Y C) (read D o) =
      (Fintype.card Y : ℂ)⁻¹ • (U * ((1 : Matrix X X ℂ) ⊗ₖ errorOp Y o)) := by
  ext ⟨u, v⟩ ⟨x, y⟩
  have hh : (U * ((1 : Matrix X X ℂ) ⊗ₖ errorOp Y o)) (u, v) (x, y) =
      ∑ z, U (u, v) (x, z) * errorOp Y o z y := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single_of_mem x (mem_univ _)]
    · simp
    intro j _ hj
    simp [hj]
  rw [Matrix.smul_apply, hh]
  simp only [handoff, write, read, of_apply, bell, h, smul_eq_mul, Matrix.sum_apply,
    kronecker_apply, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [← amp_sq]
  ring

private theorem swap_four {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := (univ : Finset (α × β))) (t := (univ : Finset (γ × δ)))
      (f := fun p q ↦ f p.1 p.2 q.1 q.2))

omit [DecidableEq Y] [Nonempty Y] in
private theorem frame_inner (D : I → Matrix R Y ℂ)
    (hd : ∀ i j, (∑ v, ∑ y, star (D i v y) * D j v y) = if i = j then 1 else 0)
    (f g : I → ℂ) :
    (∑ v, ∑ y, star (∑ i, f i * D i v y) * (∑ j, g j * D j v y)) =
      ∑ i, star (f i) * g i := by
  simp only [star_sum, star_mul, sum_mul_sum]
  rw [swap_four]
  have he (i j : I) (v : R) (y : Y) :
      star (D i v y) * star (f i) * (g j * D j v y) =
      star (f i) * g j * (star (D i v y) * D j v y) := by ring
  simp_rw [he, ← mul_sum, hd]
  simp

variable [Fintype L]

omit [Fintype X] in
/-- The left party's map into its retained register and the message
is an isometry, including for unequal input and output dimensions. -/
theorem write_isometry {U : Matrix (L × R) (X × Y) ℂ} (hu : U.IsIsometry)
    (C : I → Matrix L X ℂ) (D : I → Matrix R Y ℂ) (h : U = ∑ i, C i ⊗ₖ D i)
    (hd : ∀ i j, (∑ v, ∑ y, star (D i v y) * D j v y) = if i = j then 1 else 0) :
    (write Y C).IsIsometry := by
  unfold IsIsometry
  ext x x'
  have hxy (y : Y) :
      (∑ u, ∑ v, star (U (u, v) (x, y)) * U (u, v) (x', y)) =
        if x = x' then (1 : ℂ) else 0 := by
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using
      congrArg (fun M ↦ M (x, y) (x', y)) hu
  have hall := sum_congr (s₁ := univ) rfl (fun y _ ↦ hxy y)
  rw [sum_comm] at hall
  have hh (u : L) :
      (∑ y, ∑ v, star (U (u, v) (x, y)) * U (u, v) (x', y)) =
        ∑ i, star (C i u x) * C i u x' := by
    rw [sum_comm, h]
    simpa only [Matrix.sum_apply, kronecker_apply] using
      frame_inner D hd (fun i ↦ C i u x) (fun i ↦ C i u x')
  simp_rw [hh] at hall
  have ha (u : L) (i : I) :
      star (amp (Fintype.card Y) * C i u x) * (amp (Fintype.card Y) * C i u x') =
      (Fintype.card Y : ℂ)⁻¹ * (star (C i u x) * C i u x') := by
    rw [star_mul, star_amp, ← amp_sq]
    ring
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, write, of_apply,
    ha, ← mul_sum, hall, Matrix.one_apply, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]



variable [Nonempty X]

/-- One finite quantum message suffices. A branch has the indicated
matrix on the whole input space, so the same identity holds against
arbitrary references. Only the right party produces a classical outcome. -/
theorem exists_handoff {U : Matrix (L × R) (X × Y) ℂ} (hu : U.IsIsometry)
    (A : Fin r → Matrix L X ℂ) (B : Fin r → Matrix R Y ℂ)
    (h : U = ∑ i, A i ⊗ₖ B i) :
    ∃ s : ℕ, 0 < s ∧ s ≤ r ∧
      ∃ (M : Matrix (L × Fin s) X ℂ) (K : Y × Y → Matrix R (Fin s × Y) ℂ),
        M.IsIsometry ∧ Kraus.IsTP K ∧
        ∀ o, handoff M (K o) =
          (Fintype.card Y : ℂ)⁻¹ • (U * ((1 : Matrix X X ℂ) ⊗ₖ errorOp Y o)) := by
  obtain ⟨s, hs, C, D, he, hd⟩ := right_frame A B h
  have hm := write_isometry hu C D he hd
  have hn : 0 < s := by
    have hp := lt_of_lt_of_le Fintype.card_pos (hm.card_le _)
    rw [Fintype.card_prod, Fintype.card_fin] at hp
    exact Nat.pos_of_ne_zero fun hz ↦ (by simp [hz] at hp)
  exact ⟨s, hn, hs, write Y C, read D, hm, read_tp D hd, handoff_eq C D he⟩

omit [Nonempty X] in
/-- The Weyl error preceding a branch leaves an isometry. -/
theorem branch_isometry {U : Matrix (L × R) (X × Y) ℂ} (hu : U.IsIsometry)
    (o : Y × Y) : (U * ((1 : Matrix X X ℂ) ⊗ₖ errorOp Y o)).IsIsometry := by
  have hW := ((isUnitaryBetween_iff_mem_unitaryGroup _).mpr (errorOp_unitary Y o)).1
  exact IsIsometry.mul _ _ hu (IsIsometry.kronecker _ _ (by simp [IsIsometry]) hW)

omit [Nonempty X] [Fintype X] in
/-- Complete measurement with equally likely reports for every input. -/
theorem uniform_tp (W : Y × Y → Matrix (L × R) (X × Y) ℂ)
    (hw : ∀ o, (W o).IsIsometry) :
    Kraus.IsTP (fun o ↦ (Fintype.card Y : ℂ)⁻¹ • W o) := by
  have he (o : Y × Y) :
      ((Fintype.card Y : ℂ)⁻¹ • W o)ᴴ * ((Fintype.card Y : ℂ)⁻¹ • W o) =
        ((Fintype.card Y : ℂ)⁻¹ * (Fintype.card Y : ℂ)⁻¹) •
          (1 : Matrix (X × Y) (X × Y) ℂ) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hw o, smul_smul]
    simp
  unfold Kraus.IsTP
  simp only [he, sum_const, card_univ, Fintype.card_prod, ← Nat.cast_smul_eq_nsmul ℂ,
    Nat.cast_mul, smul_smul]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    one_mul, one_smul]



variable {m n : ℕ} {P Q : Type}

omit [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y] in
private theorem with_spectators (h : Matrix.Exchange m n r)
    (a : X ≃ Fin m × P) (b : Y ≃ Fin n × Q)
    (c : L ≃ Fin n × P) (d : R ≃ Fin m × Q) :
    ∃ (U : Matrix (L × R) (X × Y) ℂ) (A : Fin r → Matrix L X ℂ) (B : Fin r → Matrix R Y ℂ),
      U.IsIsometry ∧ U = ∑ i, A i ⊗ₖ B i := by
  classical
  obtain ⟨e, A, B, he⟩ := h
  let p := Equiv.prodProdProdComm (Fin m) P (Fin n) Q
  let q := Equiv.prodProdProdComm (Fin n) P (Fin m) Q
  let s := (a.prodCongr b).trans p
  let t := (c.prodCongr d).trans q
  let u := (s.trans (e.prodCongr (Equiv.refl (P × Q)))).trans t.symm
  let C : Fin r → Matrix L X ℂ := fun i ↦ of fun l x ↦
    if (c l).2 = (a x).2 then A i (c l).1 (a x).1 else 0
  let D : Fin r → Matrix R Y ℂ := fun i ↦ of fun v y ↦
    if (d v).2 = (b y).2 then B i (d v).1 (b y).1 else 0
  refine ⟨basisInclusion u.toEmbedding, C, D, basisInclusion_isIsometry _, ?_⟩
  ext ⟨l, v⟩ ⟨x, y⟩
  have hi : (l, v) = u (x, y) ↔
      e ((a x).1, (b y).1) = ((c l).1, (d v).1) ∧
      (c l).2 = (a x).2 ∧ (d v).2 = (b y).2 := by
    rw [← t.injective.eq_iff]
    simp only [u, Equiv.trans_apply, Equiv.apply_symm_apply]
    change (((c l).1, (d v).1), (c l).2, (d v).2) =
      (e ((a x).1, (b y).1), (a x).2, (b y).2) ↔ _
    rw [Prod.mk.injEq]
    exact and_congr eq_comm (Prod.mk.injEq _ _ _ _).to_iff
  simp only [basisInclusion, submatrix_apply, id_eq, Equiv.toEmbedding_apply, Matrix.one_apply,
    hi, Matrix.sum_apply, kronecker_apply, C, D, of_apply]
  by_cases hl : (c l).2 = (a x).2
  · by_cases hv : (d v).2 = (b y).2
    · simpa [hl, hv] using he (a x).1 (b y).1 (c l).1 (d v).1
    simp [hv]
  simp [hl]

omit [Fintype X] in
/-- Implement a dimension exchange with arbitrary local spectator
factors, using a single quantum message and a complete instrument.
The branch isometries include all the spectator systems. -/
theorem exchange_handoff [Finite X] (h : Matrix.Exchange m n r)
    (a : X ≃ Fin m × P) (b : Y ≃ Fin n × Q)
    (c : L ≃ Fin n × P) (d : R ≃ Fin m × Q) :
    ∃ s : ℕ, 0 < s ∧ s ≤ r ∧
      ∃ (M : Matrix (L × Fin s) X ℂ) (K : Y × Y → Matrix R (Fin s × Y) ℂ)
        (W : Y × Y → Matrix (L × R) (X × Y) ℂ),
        M.IsIsometry ∧ Kraus.IsTP K ∧ (∀ o, (W o).IsIsometry) ∧
          ∀ o, handoff M (K o) = (Fintype.card Y : ℂ)⁻¹ • W o := by
  let := Fintype.ofFinite X
  obtain ⟨U, A, B, hu, he⟩ := with_spectators h a b c d
  obtain ⟨s, hs, hr, M, K, hm, hk, ho⟩ := exists_handoff hu A B he
  exact ⟨s, hs, hr, M, K, _, hm, hk, branch_isometry hu, ho⟩

end QuantumInfo.Repeater
