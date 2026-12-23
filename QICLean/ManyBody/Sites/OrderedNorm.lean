/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Placement.Basic
public import QICLean.Analysis.Norm.KroneckerOperatorNorm
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Ordered product norms and on-site unitary expansions

This module formalizes the projective bilinear ordered product norm on a finite many-body spin
system `X`:
$$\|M\|_{R_1 : R_2} := \inf \left\{ \sum_j \|L_j\| \, \|R_j\| \;\middle|\;
  M = \sum_j L_j R_j,\; L_j \in \mathcal{A}_{R_1},\; R_j \in \mathcal{A}_{R_2} \right\}.$$
This unifies Kim's ordered norm `ManyBody.orderedNorm A B C := orderedProductNorm (A ∪ B) (B ∪ C)`
(`hexagon:2612.03328v1`, Sections 2–3) and the submultiplicative bipartition norm
`ManyBody.splitNorm A := orderedProductNorm A Aᶜ` (Section 4), together with the shift-and-clock
on-site unitary expansion of local operators.

## Main definitions

* `ManyBody.orderedProductNorm`, `ManyBody.orderedNorm`, `ManyBody.splitNorm`.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker Pointwise

namespace ManyBody

/-! ### Elementary operator-norm helpers -/

section NormHelpers

private theorem l2_opNorm_entry_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h1 := A.l2_opNorm_mulVec (EuclideanSpace.single j (1 : ℂ))
  have hsing : ‖(EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ n)‖ = 1 := by simp
  rw [hsing, mul_one] at h1
  have h2 : A i j = ((EuclideanSpace.equiv m ℂ).symm
      (A *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp)) i := by
    simp only [PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp, mulVec, dotProduct]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [EuclideanSpace.single, hk]) (by simp)]; simp
  rw [h2]; exact (PiLp.norm_apply_le _ i).trans h1

private theorem l2_opNorm_single_one_le {n : Type*} [Fintype n] [DecidableEq n]
    (a b : n) : ‖(Matrix.single a b (1 : ℂ) : Matrix n n ℂ)‖ ≤ 1 := by
  refine Matrix.l2_opNorm_le_of_forall zero_le_one fun v ↦ ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hmul (i : n) : (Matrix.single a b (1 : ℂ) *ᵥ v) i = if i = a then v b else 0 := by
    simp only [mulVec, dotProduct, Matrix.single_apply]
    rw [Finset.sum_eq_single b (fun _ _ hj ↦ by simp [Ne.symm hj]) (by simp)]
    by_cases hi : i = a <;> simp [hi, Ne.symm]
  rw [Finset.sum_eq_single a (fun _ _ hi ↦ by simp [hmul, hi]) (by simp)]
  simpa [hmul] using Finset.single_le_sum (f := fun i ↦ ‖v i‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)

private theorem l2_opNorm_trace_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : ‖A.trace‖ ≤ (Fintype.card n : ℝ) * ‖A‖ :=
  (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun i _ ↦ l2_opNorm_entry_le A i i).trans_eq (by simp)

private theorem l2_opNorm_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with h | h
  · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]; exact zero_le_one
  · rw [norm_one]

private theorem l2_opNorm_mul_left_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖U * A‖ = ‖A‖ := by
  have hle : ∀ {W B : Matrix n n ℂ}, W ∈ Matrix.unitaryGroup n ℂ → ‖W * B‖ ≤ ‖B‖ := by
    intro W B hW
    have hmul : ‖W‖ * ‖W‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, Matrix.mem_unitaryGroup_iff'.mp hW]
      exact l2_opNorm_one_le
    have hW1 : ‖W‖ ≤ 1 := by nlinarith [norm_nonneg W]
    exact (norm_mul_le W B).trans <| (mul_le_mul_of_nonneg_right hW1 (norm_nonneg B)).trans_eq
      (one_mul _)
  refine le_antisymm (hle hU) ?_
  simpa only [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul] using
    hle (Unitary.star_mem hU) (B := U * A)

end NormHelpers

/-! ### Ordered product norm: definition and core properties -/

section OrderedProductNorm

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

abbrev orderedDecompSet (R₁ R₂ : Finset V) (M : Matrix (Config X) (Config X) ℂ) : Set ℝ :=
  {c : ℝ | ∃ (n : ℕ) (L R : Fin n → Matrix (Config X) (Config X) ℂ),
    (∀ j, L j ∈ supportedOperators X R₁) ∧ (∀ j, R j ∈ supportedOperators X R₂) ∧
    M = ∑ j, L j * R j ∧ c = ∑ j, ‖L j‖ * ‖R j‖}

/-- The projective bilinear norm `‖M‖_{R₁ : R₂}`: the infimum of `∑ j, ‖L j‖ * ‖R j‖` over
finite decompositions `M = ∑ j, L j * R j` with `L j ∈ supportedOperators X R₁` and
`R j ∈ supportedOperators X R₂`. -/
noncomputable def orderedProductNorm (R₁ R₂ : Finset V) (M : Matrix (Config X) (Config X) ℂ) : ℝ :=
  sInf (orderedDecompSet R₁ R₂ M)

/-- Kim's three-region ordered norm `‖M‖_{A:C|B} := ‖M‖_{A ∪ B : B ∪ C}`. -/
noncomputable def orderedNorm (A B C : Finset V) (M : Matrix (Config X) (Config X) ℂ) : ℝ :=
  orderedProductNorm (A ∪ B) (B ∪ C) M

/-- The submultiplicative bipartition norm `‖M‖_{A : Aᶜ}`. -/
noncomputable def splitNorm (A : Finset V) (M : Matrix (Config X) (Config X) ℂ) : ℝ :=
  orderedProductNorm A Aᶜ M

private theorem orderedDecompSet_nonneg {R₁ R₂ : Finset V} {M : Matrix (Config X) (Config X) ℂ}
    {c : ℝ} (hc : c ∈ orderedDecompSet R₁ R₂ M) : 0 ≤ c := by
  rcases hc with ⟨_, _, _, -, -, -, rfl⟩
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The ordered product norm is nonnegative. -/
theorem orderedProductNorm_nonneg (R₁ R₂ : Finset V) (M : Matrix (Config X) (Config X) ℂ) :
    0 ≤ orderedProductNorm R₁ R₂ M := Real.sInf_nonneg fun _ ↦ orderedDecompSet_nonneg

/-- Taking the conjugate transpose swaps the two regions in `orderedProductNorm`. -/
theorem orderedProductNorm_conjTranspose (R₁ R₂ : Finset V) (M : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ Mᴴ = orderedProductNorm R₂ R₁ M := by
  have hsub (A B : Finset V) (N : Matrix (Config X) (Config X) ℂ) :
      orderedDecompSet B A N ⊆ orderedDecompSet A B Nᴴ := by
    rintro c ⟨n, L, R, hL, hR, hN, rfl⟩
    refine ⟨n, fun j ↦ (R j)ᴴ, fun j ↦ (L j)ᴴ, fun j ↦ star_mem (hR j), fun j ↦ star_mem (hL j),
      by rw [hN, conjTranspose_sum]; exact Finset.sum_congr rfl fun _ _ ↦ conjTranspose_mul _ _,
      Finset.sum_congr rfl fun j _ ↦ ?_⟩
    dsimp only; rw [← star_eq_conjTranspose, ← star_eq_conjTranspose, norm_star, norm_star]
    exact mul_comm _ _
  refine congrArg sInf (Set.Subset.antisymm ?_ (hsub R₁ R₂ M))
  simpa only [conjTranspose_conjTranspose] using hsub R₂ R₁ Mᴴ

/-- Any finite decomposition `M = ∑ j ∈ s, L j * R j` with `L j ∈ supportedOperators X R₁` and
`R j ∈ supportedOperators X R₂` bounds `orderedProductNorm R₁ R₂ M`. -/
theorem orderedProductNorm_le_of_decomp {α : Type*} {R₁ R₂ : Finset V}
    {M : Matrix (Config X) (Config X) ℂ} (s : Finset α)
    (L R : α → Matrix (Config X) (Config X) ℂ)
    (hL : ∀ j ∈ s, L j ∈ supportedOperators X R₁) (hR : ∀ j ∈ s, R j ∈ supportedOperators X R₂)
    (hM : M = ∑ j ∈ s, L j * R j) : orderedProductNorm R₁ R₂ M ≤ ∑ j ∈ s, ‖L j‖ * ‖R j‖ := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine csInf_le ⟨0, fun _ ↦ orderedDecompSet_nonneg⟩
    ⟨s.card, fun i ↦ L (e i).val, fun i ↦ R (e i).val,
      fun i ↦ hL _ (e i).property, fun i ↦ hR _ (e i).property, ?_, ?_⟩
  · rw [hM, ← Finset.sum_attach s]; exact (e.sum_comp fun x : s ↦ L x.val * R x.val).symm
  · rw [← Finset.sum_attach s]; exact (e.sum_comp fun x : s ↦ ‖L x.val‖ * ‖R x.val‖).symm

/-- For `L` supported on `R₁` and `R` supported on `R₂`, `‖L * R‖_{R₁:R₂} ≤ ‖L‖ * ‖R‖`. -/
theorem orderedProductNorm_mul_le_of_mem {R₁ R₂ : Finset V}
    {L R : Matrix (Config X) (Config X) ℂ}
    (hL : L ∈ supportedOperators X R₁) (hR : R ∈ supportedOperators X R₂) :
    orderedProductNorm R₁ R₂ (L * R) ≤ ‖L‖ * ‖R‖ := by
  simpa using orderedProductNorm_le_of_decomp (Finset.univ : Finset (Fin 1))
    (fun _ ↦ L) (fun _ ↦ R) (fun _ _ ↦ hL) (fun _ _ ↦ hR) (by simp)

/-- When `R₁ ∪ R₂ = Finset.univ`, every operator admits a finite ordered product decomposition
with cost at most `(card (Config X))² * ‖M‖`. -/
theorem exists_orderedProduct_decomp {R₁ R₂ : Finset V} (hcover : R₁ ∪ R₂ = Finset.univ)
    (M : Matrix (Config X) (Config X) ℂ) :
    ∃ (n : ℕ) (L R : Fin n → Matrix (Config X) (Config X) ℂ),
      (∀ j, L j ∈ supportedOperators X R₁) ∧ (∀ j, R j ∈ supportedOperators X R₂) ∧
      M = ∑ j, L j * R j ∧ ∑ j, ‖L j‖ * ‖R j‖ ≤ (Fintype.card (Config X) : ℝ) ^ 2 * ‖M‖ := by
  let S₂ : Finset V := R₂ \ R₁
  have hcov : R₁ ∪ S₂ = Finset.univ := by rw [Finset.union_sdiff_self_eq_union, hcover]
  have hsing (σ τ : Config X) : Matrix.single σ τ (1 : ℂ) =
      place R₁ (Matrix.single (fun v : R₁ ↦ σ v.val) (fun v : R₁ ↦ τ v.val) (1 : ℂ)) *
        place S₂ (Matrix.single (fun v : S₂ ↦ σ v.val) (fun v : S₂ ↦ τ v.val) (1 : ℂ)) := by
    rw [place_single, place_single, piKronecker_mul]
    rw [show (fun v ↦ (if h : v ∈ R₁ then Matrix.single (σ v) (τ v) (1 : ℂ) else 1) *
          (if h : v ∈ S₂ then Matrix.single (σ v) (τ v) (1 : ℂ) else 1)) =
        fun v ↦ Matrix.single (σ v) (τ v) (1 : ℂ) from funext fun v ↦ by
      by_cases hv : v ∈ R₁
      · have hnot : v ∉ S₂ := Finset.disjoint_left.mp Finset.disjoint_sdiff hv
        simp [hv, hnot]
      · simp [hv, (Finset.mem_union.mp (hcov ▸ Finset.mem_univ v)).resolve_left hv]]
    ext x y; rw [Matrix.single_apply, piKronecker_apply]
    simp_rw [Matrix.single_apply, Fintype.prod_boole]
    exact if_congr ⟨fun ⟨h1, h2⟩ v ↦ ⟨congrFun h1 v, congrFun h2 v⟩,
      fun h ↦ ⟨funext fun v ↦ (h v).1, funext fun v ↦ (h v).2⟩⟩ rfl rfl
  let e := (Fintype.equivFin (Config X × Config X)).symm
  let L0 (p : Config X × Config X) : Matrix (Config X) (Config X) ℂ :=
    M p.1 p.2 • place R₁ (Matrix.single (fun v : R₁ ↦ p.1 v.val) (fun v : R₁ ↦ p.2 v.val) (1 : ℂ))
  let R0 (p : Config X × Config X) : Matrix (Config X) (Config X) ℂ :=
    place S₂ (Matrix.single (fun v : S₂ ↦ p.1 v.val) (fun v : S₂ ↦ p.2 v.val) (1 : ℂ))
  refine ⟨Fintype.card (Config X × Config X), fun j ↦ L0 (e j), fun j ↦ R0 (e j),
    fun _ ↦ SMulMemClass.smul_mem _ (place_mem_supportedOperators _),
    fun _ ↦ supportedOperators_mono Finset.sdiff_subset (place_mem_supportedOperators _), ?_, ?_⟩
  · rw [e.sum_comp (fun p ↦ L0 p * R0 p), Fintype.sum_prod_type]
    refine (matrix_eq_sum_single M).trans (Finset.sum_congr rfl fun σ _ ↦
      Finset.sum_congr rfl fun τ _ ↦ by
        simp only [L0, R0, Matrix.smul_mul]
        rw [← hsing σ τ, Matrix.smul_single, smul_eq_mul, mul_one])
  · rw [e.sum_comp (fun p ↦ ‖L0 p‖ * ‖R0 p‖)]
    refine (Finset.sum_le_sum (g := fun _ ↦ ‖M‖) fun p _ ↦ ?_).trans_eq
      (by simp [Fintype.card_prod, sq])
    have hL : ‖L0 p‖ ≤ ‖M‖ := by
      rw [norm_smul]
      exact (mul_le_mul (l2_opNorm_entry_le M p.1 p.2)
        ((norm_place_le _).trans (l2_opNorm_single_one_le _ _))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    exact (mul_le_mul hL ((norm_place_le _).trans (l2_opNorm_single_one_le _ _))
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)

private theorem orderedDecompSet_nonempty {R₁ R₂ : Finset V} (hcover : R₁ ∪ R₂ = Finset.univ)
    (M : Matrix (Config X) (Config X) ℂ) : (orderedDecompSet R₁ R₂ M).Nonempty := by
  obtain ⟨n, L, R, hL, hR, hM, -⟩ := exists_orderedProduct_decomp hcover M
  exact ⟨∑ j, ‖L j‖ * ‖R j‖, n, L, R, hL, hR, hM, rfl⟩

/-- Explicit finite-dimensional equivalence bound: `‖M‖_{R₁:R₂} ≤ (card (Config X))² * ‖M‖`. -/
theorem orderedProductNorm_le_card_sq_mul_norm {R₁ R₂ : Finset V}
    (hcover : R₁ ∪ R₂ = Finset.univ) (M : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ M ≤ (Fintype.card (Config X) : ℝ) ^ 2 * ‖M‖ := by
  obtain ⟨_, L, R, hL, hR, hM, hle⟩ := exists_orderedProduct_decomp hcover M
  exact (orderedProductNorm_le_of_decomp Finset.univ L R (fun j _ ↦ hL j) (fun j _ ↦ hR j) hM).trans
    hle

/-- The operator norm is bounded above by the ordered product norm. -/
theorem norm_le_orderedProductNorm {R₁ R₂ : Finset V} (hcover : R₁ ∪ R₂ = Finset.univ)
    (M : Matrix (Config X) (Config X) ℂ) : ‖M‖ ≤ orderedProductNorm R₁ R₂ M := by
  refine le_csInf (orderedDecompSet_nonempty hcover M) ?_
  rintro c ⟨_, L, R, -, -, rfl, rfl⟩
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le (L j) (R j))

/-- The ordered product norm of zero is zero. -/
@[simp]
theorem orderedProductNorm_zero (R₁ R₂ : Finset V) : orderedProductNorm (X := X) R₁ R₂ 0 = 0 := by
  refine le_antisymm ?_ (orderedProductNorm_nonneg R₁ R₂ 0)
  have h := orderedProductNorm_le_of_decomp (X := X) (R₁ := R₁) (R₂ := R₂)
    (M := (0 : Matrix (Config X) (Config X) ℂ)) (∅ : Finset Unit) (fun _ ↦ 0) (fun _ ↦ 0)
    (by simp) (by simp) (by simp)
  simpa using h

/-- The ordered product norm of the identity is at most `1`. -/
theorem orderedProductNorm_one_le (R₁ R₂ : Finset V) : orderedProductNorm (X := X) R₁ R₂ 1 ≤ 1 := by
  have h := orderedProductNorm_mul_le_of_mem (one_mem (supportedOperators X R₁))
    (one_mem (supportedOperators X R₂))
  rw [Matrix.one_mul] at h
  have h1 : ‖(1 : Matrix (Config X) (Config X) ℂ)‖ ≤ 1 := l2_opNorm_one_le
  exact h.trans (by nlinarith [norm_nonneg (1 : Matrix (Config X) (Config X) ℂ)])

/-- When every site basis is nonempty, the ordered product norm of the identity is `1`. -/
@[simp]
theorem orderedProductNorm_one [∀ v, Nonempty (X v)] (R₁ R₂ : Finset V) :
    orderedProductNorm (X := X) R₁ R₂ 1 = 1 := by
  refine le_antisymm (orderedProductNorm_one_le R₁ R₂) (le_csInf
    ⟨‖(1 : Matrix (Config X) (Config X) ℂ)‖ * ‖(1 : Matrix (Config X) (Config X) ℂ)‖,
      1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ one_mem _, fun _ ↦ one_mem _, by simp, by simp⟩ ?_)
  rintro c ⟨_, L, R, -, -, h1, rfl⟩
  rw [← norm_one (α := Matrix (Config X) (Config X) ℂ), h1]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le (L j) (R j))

/-- Triangle inequality for the ordered product norm. -/
theorem orderedProductNorm_add_le {R₁ R₂ : Finset V} (hcover : R₁ ∪ R₂ = Finset.univ)
    (M N : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (M + N) ≤ orderedProductNorm R₁ R₂ M + orderedProductNorm R₁ R₂ N := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨n₁, L₁, R₁', hL₁, hR₁, hM, rfl⟩, hc₁⟩ :=
    exists_lt_of_csInf_lt (orderedDecompSet_nonempty hcover M) (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨_, ⟨n₂, L₂, R₂', hL₂, hR₂, hN, rfl⟩, hc₂⟩ :=
    exists_lt_of_csInf_lt (orderedDecompSet_nonempty hcover N) (lt_add_of_pos_right _ (half_pos hε))
  have hle := orderedProductNorm_le_of_decomp (M := M + N)
    (Finset.univ : Finset (Fin n₁ ⊕ Fin n₂)) (Sum.elim L₁ L₂) (Sum.elim R₁' R₂')
    (fun j _ ↦ by cases j with | inl i => exact hL₁ i | inr i => exact hL₂ i)
    (fun j _ ↦ by cases j with | inl i => exact hR₁ i | inr i => exact hR₂ i)
    (by simp [Fintype.sum_sum_type, hM, hN])
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hle
  change _ < orderedProductNorm R₁ R₂ M + ε / 2 at hc₁
  change _ < orderedProductNorm R₁ R₂ N + ε / 2 at hc₂; linarith

/-- Complex scalar homogeneity of the ordered product norm. -/
theorem orderedProductNorm_smul (R₁ R₂ : Finset V) (c : ℂ) (M : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (c • M) = ‖c‖ * orderedProductNorm R₁ R₂ M := by
  by_cases hc : c = 0
  · simp [hc]
  have hset : orderedDecompSet R₁ R₂ (c • M) = ‖c‖ • orderedDecompSet R₁ R₂ M := by
    ext d; simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
    · rintro ⟨n, L, R, hL, hR, hM, rfl⟩
      refine ⟨∑ j, ‖c⁻¹ • L j‖ * ‖R j‖, ⟨n, fun j ↦ c⁻¹ • L j, R,
        fun j ↦ SMulMemClass.smul_mem _ (hL j), hR,
        by rw [← inv_smul_smul₀ hc M, hM]; simp [Finset.smul_sum], rfl⟩, ?_⟩
      simp_rw [norm_smul, norm_inv, mul_assoc, ← Finset.mul_sum,
        mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hc)]
    · rintro ⟨_, ⟨n, L, R, hL, hR, hM, rfl⟩, rfl⟩
      exact ⟨n, fun j ↦ c • L j, R, fun j ↦ SMulMemClass.smul_mem _ (hL j), hR,
        by rw [hM, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.smul_mul],
        by simp_rw [norm_smul, mul_assoc, ← Finset.mul_sum]⟩
  rw [orderedProductNorm, hset, Real.sInf_smul_of_nonneg (norm_nonneg c)]; rfl

/-- Real scalar homogeneity of the ordered product norm. -/
theorem orderedProductNorm_real_smul (R₁ R₂ : Finset V) (r : ℝ)
    (M : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (r • M) = |r| * orderedProductNorm R₁ R₂ M := by
  change orderedProductNorm R₁ R₂ ((r : ℂ) • M) = _
  rw [orderedProductNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Negation invariance of the ordered product norm. -/
@[simp]
theorem orderedProductNorm_neg (R₁ R₂ : Finset V) (M : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (-M) = orderedProductNorm R₁ R₂ M := by
  rw [← neg_one_smul ℂ M, orderedProductNorm_smul, norm_neg, norm_one, one_mul]

/-- Finite-sum triangle inequality for the ordered product norm. -/
theorem orderedProductNorm_sum_le {α : Type*} {R₁ R₂ : Finset V} (hcover : R₁ ∪ R₂ = Finset.univ)
    (s : Finset α) (f : α → Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, orderedProductNorm R₁ R₂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (orderedProductNorm_add_le hcover _ _).trans (add_le_add le_rfl ih)

/-- Enlarging either support region can only decrease the ordered product norm. -/
theorem orderedProductNorm_mono {R₁ R₂ R₁' R₂' : Finset V} (hcover : R₁ ∪ R₂ = Finset.univ)
    (h₁ : R₁ ⊆ R₁') (h₂ : R₂ ⊆ R₂') (M : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁' R₂' M ≤ orderedProductNorm R₁ R₂ M :=
  csInf_le_csInf ⟨0, fun _ ↦ orderedDecompSet_nonneg⟩ (orderedDecompSet_nonempty hcover M)
    fun _ ⟨n, L, R, hL, hR, hM, h⟩ ↦ ⟨n, L, R, fun j ↦ supportedOperators_mono h₁ (hL j),
      fun j ↦ supportedOperators_mono h₂ (hR j), hM, h⟩

/-- Reverse triangle inequality for the ordered product norm. -/
theorem abs_orderedProductNorm_sub_le {R₁ R₂ : Finset V} (hcover : R₁ ∪ R₂ = Finset.univ)
    (M N : Matrix (Config X) (Config X) ℂ) :
    |orderedProductNorm R₁ R₂ M - orderedProductNorm R₁ R₂ N| ≤
      orderedProductNorm R₁ R₂ (M - N) := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · have h := orderedProductNorm_add_le hcover (M - N) N; rw [sub_add_cancel] at h; linarith
  · have h := orderedProductNorm_add_le hcover (N - M) M
    rw [sub_add_cancel, ← neg_sub M N, orderedProductNorm_neg] at h; linarith

/-- The ordered product norm is continuous with respect to the operator norm topology. -/
theorem continuous_orderedProductNorm {R₁ R₂ : Finset V} (hcover : R₁ ∪ R₂ = Finset.univ) :
    Continuous (orderedProductNorm (X := X) R₁ R₂) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨(Fintype.card (Config X) : ℝ) ^ 2, sq_nonneg _⟩)
    fun M N ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact (abs_orderedProductNorm_sub_le hcover M N).trans
        (orderedProductNorm_le_card_sq_mul_norm hcover (M - N))).continuous

/-- Integral triangle inequality for the ordered product norm on `[a, b]` (`a ≤ b`). -/
theorem orderedProductNorm_intervalIntegral_le {R₁ R₂ : Finset V} (hcover : R₁ ∪ R₂ = Finset.univ)
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → Matrix (Config X) (Config X) ℂ}
    (hf : IntervalIntegrable f volume a b) :
    orderedProductNorm R₁ R₂ (∫ t in a..b, f t) ≤ ∫ t in a..b, orderedProductNorm R₁ R₂ (f t) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let g : Matrix (Config X) (Config X) ℂ → ℝ := orderedProductNorm R₁ R₂
  have hconv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun _ _ _ _ x y hx hy _ ↦
    (orderedProductNorm_add_le hcover _ _).trans_eq (by
      simp only [g, smul_eq_mul, orderedProductNorm_real_smul, abs_of_nonneg hx, abs_of_nonneg hy])⟩
  have hcont := continuous_orderedProductNorm (X := X) hcover
  have hgi : IntegrableOn (g ∘ f) (Set.Ioc a b) volume :=
    (hf.1.norm.const_mul ((Fintype.card (Config X) : ℝ) ^ 2)).mono'
      (hcont.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [Function.comp_apply, g]
        rw [Real.norm_eq_abs, abs_of_nonneg (orderedProductNorm_nonneg R₁ R₂ (f t))]
        exact orderedProductNorm_le_card_sq_mul_norm hcover (f t))
  have hpos : 0 < b - a := sub_pos.mpr hlt
  have hjensen := hconv.map_set_average_le hcont.continuousOn isClosed_univ
    (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr hpos).ne')
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hf.1 hgi
  rw [setAverage_eq, setAverage_eq, Real.volume_real_Ioc_of_le hab, smul_eq_mul] at hjensen
  change orderedProductNorm R₁ R₂ ((b - a)⁻¹ • ∫ t in Set.Ioc a b, f t) ≤
    (b - a)⁻¹ * ∫ t in Set.Ioc a b, orderedProductNorm R₁ R₂ (f t) at hjensen
  rw [orderedProductNorm_real_smul, abs_of_pos (inv_pos.mpr hpos)] at hjensen
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact le_of_mul_le_mul_left hjensen (inv_pos.mpr hpos)

/-- Continuous-function specialization of `orderedProductNorm_intervalIntegral_le`. -/
theorem orderedProductNorm_intervalIntegral_le_of_continuousOn {R₁ R₂ : Finset V}
    (hcover : R₁ ∪ R₂ = Finset.univ) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → Matrix (Config X) (Config X) ℂ} (hf : ContinuousOn f (Set.Icc a b)) :
    orderedProductNorm R₁ R₂ (∫ t in a..b, f t) ≤ ∫ t in a..b, orderedProductNorm R₁ R₂ (f t) :=
  orderedProductNorm_intervalIntegral_le hcover hab (hf.intervalIntegrable_of_Icc hab)

/-! ### Unitary invariance, duality, and submultiplicativity -/

/-- Left multiplication by a unitary supported on `R₁` preserves `orderedProductNorm R₁ R₂`. -/
theorem orderedProductNorm_mul_unitary_left {R₁ R₂ : Finset V} {U : Matrix (Config X) (Config X) ℂ}
    (hUsupp : U ∈ supportedOperators X R₁) (hU : U ∈ Matrix.unitaryGroup (Config X) ℂ)
    (M : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (U * M) = orderedProductNorm R₁ R₂ M := by
  have hsub : ∀ {W A : Matrix (Config X) (Config X) ℂ}, W ∈ supportedOperators X R₁ →
      W ∈ Matrix.unitaryGroup (Config X) ℂ →
      orderedDecompSet R₁ R₂ A ⊆ orderedDecompSet R₁ R₂ (W * A) := by
    rintro W A hWs hW _ ⟨n, L, R, hL, hR, hA, rfl⟩
    exact ⟨n, fun j ↦ W * L j, R, fun j ↦ mul_mem hWs (hL j), hR,
      by rw [hA, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_assoc],
      Finset.sum_congr rfl fun j _ ↦ by rw [l2_opNorm_mul_left_of_mem_unitaryGroup hW]⟩
  refine congrArg sInf (Set.Subset.antisymm ?_ (hsub hUsupp hU))
  simpa only [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul] using
    hsub (star_mem hUsupp) (Unitary.star_mem hU) (A := U * M)

/-- Right multiplication by a unitary supported on `R₂` preserves `orderedProductNorm R₁ R₂`. -/
theorem orderedProductNorm_mul_unitary_right {R₁ R₂ : Finset V}
    {U : Matrix (Config X) (Config X) ℂ} (hUsupp : U ∈ supportedOperators X R₂)
    (hU : U ∈ Matrix.unitaryGroup (Config X) ℂ) (M : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (M * U) = orderedProductNorm R₁ R₂ M := by
  rw [← orderedProductNorm_conjTranspose, conjTranspose_mul, ← star_eq_conjTranspose U,
    orderedProductNorm_mul_unitary_left (star_mem hUsupp) (Unitary.star_mem hU),
    orderedProductNorm_conjTranspose]

/-- Left multiplication by a unitary supported on `R₁ᶜ` and `R₂` preserves `orderedProductNorm`. -/
theorem orderedProductNorm_mul_commuting_unitary_left {R₁ R₂ : Finset V}
    {U : Matrix (Config X) (Config X) ℂ} (hUc : U ∈ supportedOperators X R₁ᶜ)
    (hU2 : U ∈ supportedOperators X R₂) (hU : U ∈ Matrix.unitaryGroup (Config X) ℂ)
    (M : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (U * M) = orderedProductNorm R₁ R₂ M := by
  have hsub : ∀ {W A : Matrix (Config X) (Config X) ℂ}, W ∈ supportedOperators X R₁ᶜ →
      W ∈ supportedOperators X R₂ → W ∈ Matrix.unitaryGroup (Config X) ℂ →
      orderedDecompSet R₁ R₂ A ⊆ orderedDecompSet R₁ R₂ (W * A) := by
    rintro W A hWc hW2 hW _ ⟨n, L, R, hL, hR, hA, rfl⟩
    refine ⟨n, L, fun j ↦ W * R j, hL, fun j ↦ mul_mem hW2 (hR j), ?_,
      Finset.sum_congr rfl fun j _ ↦ by rw [l2_opNorm_mul_left_of_mem_unitaryGroup hW]⟩
    rw [hA, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm := commute_of_mem_supportedOperators_of_disjoint hWc (hL j) disjoint_compl_left
    rw [← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc]
  refine congrArg sInf (Set.Subset.antisymm ?_ (hsub hUc hU2 hU))
  simpa only [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul] using
    hsub (star_mem hUc) (star_mem hU2) (Unitary.star_mem hU) (A := U * M)

/-- Right multiplication by a unitary supported on `R₂ᶜ` and `R₁` preserves `orderedProductNorm`. -/
theorem orderedProductNorm_mul_commuting_unitary_right {R₁ R₂ : Finset V}
    {U : Matrix (Config X) (Config X) ℂ} (hUc : U ∈ supportedOperators X R₂ᶜ)
    (hU1 : U ∈ supportedOperators X R₁) (hU : U ∈ Matrix.unitaryGroup (Config X) ℂ)
    (M : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (M * U) = orderedProductNorm R₁ R₂ M := by
  rw [← orderedProductNorm_conjTranspose, conjTranspose_mul, ← star_eq_conjTranspose U,
    orderedProductNorm_mul_commuting_unitary_left (star_mem hUc) (star_mem hU1)
      (Unitary.star_mem hU), orderedProductNorm_conjTranspose]

/-- Left multiplication by a product of on-site unitaries preserves `orderedProductNorm R₁ R₂`. -/
theorem orderedProductNorm_mul_onsite_left {R₁ R₂ : Finset V} (hcover : R₁ ∪ R₂ = Finset.univ)
    (l : List V) (u : V → Matrix (Config X) (Config X) ℂ)
    (hsupp : ∀ v ∈ l, u v ∈ supportedOperators X {v})
    (hunit : ∀ v ∈ l, u v ∈ Matrix.unitaryGroup (Config X) ℂ)
    (M : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ ((l.map u).prod * M) = orderedProductNorm R₁ R₂ M := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    have hv_s := hsupp v List.mem_cons_self; have hv_u := hunit v List.mem_cons_self
    have hstep : orderedProductNorm R₁ R₂ (u v * ((l.map u).prod * M)) =
        orderedProductNorm R₁ R₂ ((l.map u).prod * M) := by
      by_cases hv : v ∈ R₁
      · exact orderedProductNorm_mul_unitary_left
          (supportedOperators_mono (Finset.singleton_subset_iff.mpr hv) hv_s) hv_u _
      · exact orderedProductNorm_mul_commuting_unitary_left
          (supportedOperators_mono (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hv)) hv_s)
          (supportedOperators_mono (Finset.singleton_subset_iff.mpr
            ((Finset.mem_union.mp (hcover ▸ Finset.mem_univ v)).resolve_left hv)) hv_s) hv_u _
    rw [hstep]
    exact ih (fun w hw ↦ hsupp w (List.mem_cons_of_mem v hw))
      (fun w hw ↦ hunit w (List.mem_cons_of_mem v hw))

/-- Right multiplication by a product of on-site unitaries preserves `orderedProductNorm R₁ R₂`. -/
theorem orderedProductNorm_mul_onsite_right {R₁ R₂ : Finset V} (hcover : R₁ ∪ R₂ = Finset.univ)
    (l : List V) (u : V → Matrix (Config X) (Config X) ℂ)
    (hsupp : ∀ v ∈ l, u v ∈ supportedOperators X {v})
    (hunit : ∀ v ∈ l, u v ∈ Matrix.unitaryGroup (Config X) ℂ)
    (M : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (M * (l.map u).prod) = orderedProductNorm R₁ R₂ M := by
  have hprod : ∀ l' : List V, ((l'.map u).prod)ᴴ = (l'.reverse.map (fun v ↦ (u v)ᴴ)).prod := by
    intro l'; induction l' with | nil => simp | cons _ _ ih => simp [conjTranspose_mul, ih]
  rw [← orderedProductNorm_conjTranspose, conjTranspose_mul, hprod,
    orderedProductNorm_mul_onsite_left (by rw [Finset.union_comm, hcover]) l.reverse
      (fun v ↦ (u v)ᴴ) (fun v hv ↦ star_mem (hsupp v (List.mem_reverse.mp hv)))
      (fun v hv ↦ Unitary.star_mem (hunit v (List.mem_reverse.mp hv))),
    orderedProductNorm_conjTranspose]

/-- **Dual functional bound** for `orderedProductNorm R₁ R₂`. -/
theorem norm_apply_le_orderedProductNorm {R₁ R₂ : Finset V} (hcover : R₁ ∪ R₂ = Finset.univ)
    (ℓ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] ℂ)
    (hℓ : ∀ L ∈ supportedOperators X R₁, ∀ R ∈ supportedOperators X R₂, ‖ℓ (L * R)‖ ≤ ‖L‖ * ‖R‖)
    (M : Matrix (Config X) (Config X) ℂ) : ‖ℓ M‖ ≤ orderedProductNorm R₁ R₂ M :=
  le_csInf (orderedDecompSet_nonempty hcover M) fun _ ⟨_, L, R, hL, hR, hM, hc⟩ ↦ by
    rw [hM, hc, map_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hℓ (L j) (hL j) (R j) (hR j))

/-- **Submultiplicativity for disjoint regions**: when `Disjoint R₁ R₂` and `R₁ ∪ R₂ = Finset.univ`,
`orderedProductNorm R₁ R₂` is submultiplicative. -/
theorem orderedProductNorm_mul_le_of_disjoint {R₁ R₂ : Finset V}
    (hcover : R₁ ∪ R₂ = Finset.univ) (hdisj : Disjoint R₁ R₂)
    (M N : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (M * N) ≤ orderedProductNorm R₁ R₂ M * orderedProductNorm R₁ R₂ N := by
  have hprod : ∀ c₁ ∈ orderedDecompSet R₁ R₂ M, ∀ c₂ ∈ orderedDecompSet R₁ R₂ N,
      orderedProductNorm R₁ R₂ (M * N) ≤ c₁ * c₂ := by
    rintro c₁ ⟨n₁, L₁, R₁', hL₁, hR₁, hM, rfl⟩ c₂ ⟨n₂, L₂, R₂', hL₂, hR₂, hN, rfl⟩
    have hMN : M * N = ∑ p : Fin n₁ × Fin n₂, (L₁ p.1 * L₂ p.2) * (R₁' p.1 * R₂' p.2) := by
      rw [hM, hN, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomm := commute_of_mem_supportedOperators_of_disjoint (hR₁ i) (hL₂ j) hdisj.symm
      simp only [Matrix.mul_assoc]; congr 1; rw [← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc]
    refine (orderedProductNorm_le_of_decomp (Finset.univ : Finset (Fin n₁ × Fin n₂))
      (fun p ↦ L₁ p.1 * L₂ p.2) (fun p ↦ R₁' p.1 * R₂' p.2)
      (fun p _ ↦ mul_mem (hL₁ p.1) (hL₂ p.2)) (fun p _ ↦ mul_mem (hR₁ p.1) (hR₂ p.2)) hMN).trans ?_
    refine (Finset.sum_le_sum fun p _ ↦ mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hstep1 : ∀ c₁ ∈ orderedDecompSet R₁ R₂ M,
      orderedProductNorm R₁ R₂ (M * N) ≤ c₁ * orderedProductNorm R₁ R₂ N := fun c₁ hc₁ ↦ by
    rcases eq_or_lt_of_le (orderedDecompSet_nonneg hc₁) with rfl | hc₁_pos
    · obtain ⟨c₂, hc₂⟩ := orderedDecompSet_nonempty hcover N; simpa using hprod 0 hc₁ c₂ hc₂
    · exact ((div_le_iff₀ hc₁_pos).mp <| le_csInf (orderedDecompSet_nonempty hcover N) fun c₂ hc₂ ↦
        (div_le_iff₀ hc₁_pos).mpr (by rw [mul_comm]; exact hprod c₁ hc₁ c₂ hc₂)).trans_eq
        (mul_comm _ _)
  rcases eq_or_lt_of_le (orderedProductNorm_nonneg R₁ R₂ N) with hN0 | hNpos
  · obtain ⟨c₁, hc₁⟩ := orderedDecompSet_nonempty hcover M; simpa [← hN0] using hstep1 c₁ hc₁
  · exact (div_le_iff₀ hNpos).mp <| le_csInf (orderedDecompSet_nonempty hcover M) fun c₁ hc₁ ↦
      (div_le_iff₀ hNpos).mpr (hstep1 c₁ hc₁)

/-- The bipartition norm `splitNorm A` is submultiplicative. -/
theorem splitNorm_mul_le (A : Finset V) (M N : Matrix (Config X) (Config X) ℂ) :
    splitNorm A (M * N) ≤ splitNorm A M * splitNorm A N :=
  orderedProductNorm_mul_le_of_disjoint (Finset.union_compl A) disjoint_compl_right M N

/-- The operator norm is bounded above by `splitNorm A`. -/
theorem norm_le_splitNorm (A : Finset V) (M : Matrix (Config X) (Config X) ℂ) :
    ‖M‖ ≤ splitNorm A M := norm_le_orderedProductNorm (Finset.union_compl A) M

/-- When `Aᶜ ⊆ B ∪ C`, the ordered norm `orderedNorm A B C` is bounded by `splitNorm A`. -/
theorem orderedNorm_le_splitNorm {A B C : Finset V} (h : Aᶜ ⊆ B ∪ C)
    (M : Matrix (Config X) (Config X) ℂ) : orderedNorm A B C M ≤ splitNorm A M :=
  orderedProductNorm_mono (Finset.union_compl A) Finset.subset_union_left h M

end OrderedProductNorm

/-! ### Shift-and-clock on-site unitary expansion -/

section OnsiteUnitaryExpansion

private noncomputable def rootOfUnity (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

private theorem star_rootOfUnity_mul_self (d : ℕ) : star (rootOfUnity d) * rootOfUnity d = 1 := by
  have hnorm : ‖rootOfUnity d‖ = 1 := by
    rw [rootOfUnity, show (2 * Real.pi * Complex.I / d : ℂ) =
      ((2 * Real.pi / d : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [RCLike.star_def, Complex.conj_mul', hnorm]; simp

private theorem sum_star_rootOfUnity_mul (d : ℕ) [NeZero d] (b b' : Fin d) :
    ∑ k : Fin d, star (rootOfUnity d ^ (b.val * k.val)) * rootOfUnity d ^ (b'.val * k.val) =
      if b = b' then (d : ℂ) else 0 := by
  have hpow (k : ℕ) : rootOfUnity d ^ k = Complex.exp (2 * Real.pi * Complex.I * k / d) := by
    rw [rootOfUnity, ← Complex.exp_natCast_mul]; congr 1; ring
  let r : ℂ := star (rootOfUnity d) ^ b.val * rootOfUnity d ^ b'.val
  simp_rw [show ∀ k : Fin d, star (rootOfUnity d ^ (b.val * k.val)) *
      rootOfUnity d ^ (b'.val * k.val) = r ^ k.val from fun k ↦ by
    rw [star_pow, pow_mul, pow_mul, ← mul_pow]]
  by_cases hbb' : b = b'
  · subst hbb'
    simp [show r = 1 by simp only [r, ← mul_pow, star_rootOfUnity_mul_self, one_pow]]
  · rw [ite_eq_right hbb']
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hself : rootOfUnity d ^ d = 1 := by
      rw [hpow, mul_div_cancel_right₀ _ hd, Complex.exp_two_pi_mul_I]
    have hrd : r ^ d = 1 := by
      simp only [r, mul_pow, ← pow_mul, mul_comm _ d]
      rw [pow_mul, pow_mul, ← star_pow, hself, star_one, one_pow, one_pow, mul_one]
    have hr1 : r ≠ 1 := fun hr1 ↦ by
      have heq : rootOfUnity d ^ b'.val = rootOfUnity d ^ b.val := by
        calc rootOfUnity d ^ b'.val
            = (rootOfUnity d ^ b.val * star (rootOfUnity d) ^ b.val) * rootOfUnity d ^ b'.val := by
              rw [← mul_pow, mul_comm (rootOfUnity d), star_rootOfUnity_mul_self, one_pow, one_mul]
          _ = rootOfUnity d ^ b.val * r := by simp [r, mul_assoc]
          _ = rootOfUnity d ^ b.val := by rw [hr1, mul_one]
      rw [hpow, hpow, Complex.exp_eq_exp_iff_exists_int] at heq
      obtain ⟨m, hm⟩ := heq
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : ((b'.val : ℂ) - b.val) = (m : ℂ) * d := (div_eq_iff hd).mp <|
        mul_left_cancel₀ hpi (by have h' := sub_eq_of_eq_add' hm; linear_combination h')
      have h3 : (b'.val : ℤ) - (b.val : ℤ) = m * (d : ℤ) := by exact_mod_cast h2
      have hne : (b'.val : ℤ) ≠ (b.val : ℤ) := by exact_mod_cast Ne.symm (Fin.val_ne_of_ne hbb')
      have hm0 : m ≠ 0 := fun hm0 ↦ hne (by rw [hm0, zero_mul] at h3; omega)
      rcases lt_or_gt_of_ne hm0 with hml | hmg
      · have : m * (d : ℤ) ≤ -(d : ℤ) := by nlinarith
        omega
      · have : (d : ℤ) ≤ m * (d : ℤ) := by nlinarith
        omega
    have hgeom : (∑ k : Fin d, r ^ k.val) * (r - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k), geom_sum_mul, hrd, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr1)

private noncomputable def weylUnitary (d : ℕ) [NeZero d] (a b : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if i + a = j then rootOfUnity d ^ (b.val * i.val) else 0

private theorem weylUnitary_mem_unitaryGroup (d : ℕ) [NeZero d] (a b : Fin d) :
    weylUnitary d a b ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ k : Fin d, star (weylUnitary d a b k i) * weylUnitary d a b k j = if i = j then 1 else 0
  rw [Finset.sum_eq_single (i - a)
    (fun k _ hk ↦ by simp [weylUnitary, show k + a ≠ i from fun h ↦ hk (eq_sub_of_add_eq h)])
    (by simp)]
  simp only [weylUnitary, Matrix.of_apply, sub_add_cancel, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, star_pow, ← mul_pow, star_rootOfUnity_mul_self, one_pow]
  · simp [hij]

private theorem trace_conjTranspose_weylUnitary_mul (d : ℕ) [NeZero d] (a b a' b' : Fin d) :
    ((weylUnitary d a b)ᴴ * weylUnitary d a' b').trace =
      if (a, b) = (a', b') then (d : ℂ) else 0 := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  have hinner (k : Fin d) : ∑ i : Fin d, star (weylUnitary d a b k i) * weylUnitary d a' b' k i =
      if a = a' then star (rootOfUnity d ^ (b.val * k.val)) * rootOfUnity d ^ (b'.val * k.val)
      else 0 := by
    rw [Finset.sum_eq_single (k + a) (fun _ _ hi ↦ by simp [weylUnitary, Ne.symm hi]) (by simp)]
    by_cases ha : a = a'
    · subst ha; simp [weylUnitary]
    · simp [weylUnitary, ha, show k + a' ≠ k + a from fun h ↦ ha (add_left_cancel h).symm]
  simp_rw [hinner]
  by_cases ha : a = a'
  · subst ha; simp only [↓reduceIte, sum_star_rootOfUnity_mul, Prod.mk.injEq, true_and]
  · simp [ha]

section SystemExpansion

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

private def singleSiteOp (v : V) (A : Matrix (X v) (X v) ℂ) : Matrix (Config X) (Config X) ℂ :=
  piKronecker fun w ↦ if h : w = v then h ▸ A else 1

private theorem singleSiteOp_mem_unitaryGroup {v : V} {A : Matrix (X v) (X v) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (X v) ℂ) :
    singleSiteOp v A ∈ Matrix.unitaryGroup (Config X) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, singleSiteOp,
    conjTranspose_piKronecker, piKronecker_mul]
  have h1 : (fun w ↦ ((if h : w = v then h ▸ A else 1) : Matrix (X w) (X w) ℂ)ᴴ *
      (if h : w = v then h ▸ A else 1)) = fun _ ↦ 1 := funext fun w ↦ by
    by_cases hw : w = v
    · subst hw; simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA
    · simp [hw]
  rw [h1, piKronecker_one]

private theorem prod_map_singleSiteOp (l : List V) (hl : l.Nodup)
    (m : (v : V) → Matrix (X v) (X v) ℂ) :
    (l.map fun v ↦ singleSiteOp v (m v)).prod =
      piKronecker fun w ↦ if w ∈ l then m w else 1 := by
  induction l with
  | nil => simp [piKronecker_one]
  | cons v l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2, singleSiteOp, piKronecker_mul]
    congr 1; funext w
    by_cases hw : w = v
    · subst hw; simp [hl.1]
    · simp [hw]

variable [∀ v, Nonempty (X v)]

private noncomputable def siteWeyl (v : V)
    (p : Fin (Fintype.card (X v)) × Fin (Fintype.card (X v))) : Matrix (X v) (X v) ℂ :=
  haveI : NeZero (Fintype.card (X v)) := ⟨Fintype.card_ne_zero⟩
  Matrix.reindex (Fintype.equivFin (X v)).symm (Fintype.equivFin (X v)).symm
    (weylUnitary (Fintype.card (X v)) p.1 p.2)

omit [Fintype V] [DecidableEq V] in
private theorem siteWeyl_mem_unitaryGroup (v : V)
    (p : Fin (Fintype.card (X v)) × Fin (Fintype.card (X v))) :
    siteWeyl v p ∈ Matrix.unitaryGroup (X v) ℂ := by
  have : NeZero (Fintype.card (X v)) := ⟨Fintype.card_ne_zero⟩
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [siteWeyl, star_eq_conjTranspose, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]
  have h := Matrix.mem_unitaryGroup_iff'.mp
    (weylUnitary_mem_unitaryGroup (Fintype.card (X v)) p.1 p.2)
  rw [star_eq_conjTranspose] at h; rw [h]; ext i j; simp [Matrix.one_apply]

omit [Fintype V] [DecidableEq V] [∀ v, DecidableEq (X v)] in
private theorem trace_conjTranspose_siteWeyl_mul (v : V)
    (p q : Fin (Fintype.card (X v)) × Fin (Fintype.card (X v))) :
    ((siteWeyl v p)ᴴ * siteWeyl v q).trace =
      if p = q then (Fintype.card (X v) : ℂ) else 0 := by
  have : NeZero (Fintype.card (X v)) := ⟨Fintype.card_ne_zero⟩
  have htr (A : Matrix (Fin (Fintype.card (X v))) (Fin (Fintype.card (X v))) ℂ) :
      (A.submatrix (Fintype.equivFin (X v)) (Fintype.equivFin (X v))).trace = A.trace :=
    (Fintype.equivFin (X v)).sum_comp fun i ↦ A i i
  simp only [siteWeyl, Matrix.reindex_apply, Equiv.symm_symm, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, htr]
  exact trace_conjTranspose_weylUnitary_mul (Fintype.card (X v)) p.1 p.2 q.1 q.2

/-- **Shift-and-clock on-site unitary expansion**: any operator `M` supported on a region `Z`
expands as a sum of products of on-site unitaries over `Z.toList` with
`∑ k, ‖c k‖ ≤ (∏ v ∈ Z, (card (X v))²) * ‖M‖`. -/
theorem exists_onsite_unitary_expansion (Z : Finset V)
    {M : Matrix (Config X) (Config X) ℂ} (hM : M ∈ supportedOperators X Z) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (u : Fin n → V → Matrix (Config X) (Config X) ℂ),
      (∀ k v, u k v ∈ supportedOperators X {v}) ∧
      (∀ k v, u k v ∈ Matrix.unitaryGroup (Config X) ℂ) ∧
      M = ∑ k, c k • (Z.toList.map (u k)).prod ∧
      ∑ k, ‖c k‖ ≤ (∏ v ∈ Z, (Fintype.card (X v) : ℝ) ^ 2) * ‖M‖ := by
  obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hM
  let Idx := (v : Z) → Fin (Fintype.card (X v.val)) × Fin (Fintype.card (X v.val))
  let P (α : Idx) : Matrix (RegionConfig X Z) (RegionConfig X Z) ℂ :=
    piKronecker fun v : Z ↦ siteWeyl v.val (α v)
  have hP_unit (α : Idx) : P α ∈ Matrix.unitaryGroup (RegionConfig X Z) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
    simp only [P, conjTranspose_piKronecker, piKronecker_mul]
    rw [show (fun v : Z ↦ (siteWeyl v.val (α v))ᴴ * siteWeyl v.val (α v)) = fun _ ↦ 1 from
      funext fun v ↦ Matrix.mem_unitaryGroup_iff'.mp (siteWeyl_mem_unitaryGroup v.val (α v)),
      piKronecker_one]
  have hP_orth (α β : Idx) :
      ((P α)ᴴ * P β).trace = if α = β then (Fintype.card (RegionConfig X Z) : ℂ) else 0 := by
    simp only [P, conjTranspose_piKronecker, piKronecker_mul, trace_piKronecker,
      trace_conjTranspose_siteWeyl_mul]
    by_cases h : α = β
    · subst h; simp [Fintype.card_pi]
    · rw [ite_eq_right h]; obtain ⟨v, hv⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)
  have htr_sum (f : Idx → ℂ) (α : Idx) :
      ((P α)ᴴ * ∑ β : Idx, f β • P β).trace = f α * (Fintype.card (RegionConfig X Z) : ℂ) := by
    simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, hP_orth]
    rw [Finset.sum_eq_single α (fun _ _ hβα ↦ by simp [Ne.symm hβα]) (by simp)]; simp
  have hcard_ne : (Fintype.card (RegionConfig X Z) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlin : LinearIndependent ℂ P := Fintype.linearIndependent_iff.mpr fun f hf α ↦ by
    have htr : ((P α)ᴴ * ∑ β, f β • P β).trace = 0 := by rw [hf, Matrix.mul_zero, Matrix.trace_zero]
    rw [htr_sum] at htr; exact (mul_eq_zero.mp htr).resolve_right hcard_ne
  have hcard_eq : Fintype.card Idx =
      Module.finrank ℂ (Matrix (RegionConfig X Z) (RegionConfig X Z) ℂ) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_pi, Fintype.card_pi]
    simp only [Fintype.card_prod, Fintype.card_fin, ← Finset.prod_mul_distrib]
  let B := Module.Basis.mk hlin (le_of_eq (hlin.span_eq_top_of_card_eq_finrank hcard_eq).symm)
  let c0 (α : Idx) : ℂ := B.repr K α
  have hK_eq : K = ∑ α : Idx, c0 α • P α := by simpa [B, c0] using (B.sum_repr K).symm
  have hc0_le (α : Idx) : ‖c0 α‖ ≤ ‖K‖ := by
    have hc0 : c0 α = (Fintype.card (RegionConfig X Z) : ℂ)⁻¹ * ((P α)ᴴ * K).trace := by
      rw [hK_eq, htr_sum, mul_comm (c0 α), inv_mul_cancel_left₀ hcard_ne]
    rw [hc0, norm_mul, norm_inv, Complex.norm_natCast]
    have hpos : (0 : ℝ) < (Fintype.card (RegionConfig X Z) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact (mul_le_mul_of_nonneg_left (l2_opNorm_trace_le _) (inv_nonneg.mpr hpos.le)).trans_eq (by
      rw [inv_mul_cancel_left₀ hpos.ne', ← star_eq_conjTranspose,
        l2_opNorm_mul_left_of_mem_unitaryGroup (Unitary.star_mem (hP_unit α))])
  let e := (Fintype.equivFin Idx).symm
  let u0 (α : Idx) (v : V) : Matrix (Config X) (Config X) ℂ :=
    singleSiteOp v (if hv : v ∈ Z then siteWeyl v (α ⟨v, hv⟩) else 1)
  refine ⟨Fintype.card Idx, fun k ↦ c0 (e k), fun k ↦ u0 (e k),
    fun _ v ↦ piKronecker_mem_supportedOperators fun w hw ↦ by simp [Finset.notMem_singleton.mp hw],
    fun k v ↦ singleSiteOp_mem_unitaryGroup (by
      split_ifs
      · exact siteWeyl_mem_unitaryGroup v _
      · exact one_mem _), ?_, ?_⟩
  · rw [e.sum_comp fun α ↦ c0 α • (Z.toList.map (u0 α)).prod, hK_eq, place_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by
      rw [place_smul, prod_map_singleSiteOp Z.toList Z.nodup_toList,
        piKronecker_eq_place (D := Z) _ (fun w hw ↦ by simp [Finset.mem_toList, hw])]
      congr 2; simp only [P]; congr 1; funext w; simp [Finset.mem_toList, w.property]
  · rw [e.sum_comp fun α ↦ ‖c0 α‖, norm_place]
    refine (Finset.sum_le_sum fun α _ ↦ hc0_le α).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; congr 1; rw [Fintype.card_pi]
    simp only [Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_prod, Nat.cast_pow]
    exact Finset.prod_coe_sort Z (fun v ↦ (Fintype.card (X v) : ℝ) ^ 2)

/-- Left local-operator multiplication bound in `orderedProductNorm`. -/
theorem orderedProductNorm_mul_left_le_of_supported {R₁ R₂ Z : Finset V}
    (hcover : R₁ ∪ R₂ = Finset.univ) {M : Matrix (Config X) (Config X) ℂ}
    (hM : M ∈ supportedOperators X Z) (N : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (M * N) ≤
      (∏ v ∈ Z, (Fintype.card (X v) : ℝ) ^ 2) * ‖M‖ * orderedProductNorm R₁ R₂ N := by
  obtain ⟨_, c, u, hsupp, hunit, hMeq, hcle⟩ := exists_onsite_unitary_expansion Z hM
  conv_lhs => rw [hMeq, Finset.sum_mul]
  refine (orderedProductNorm_sum_le hcover Finset.univ _).trans ?_
  have heq : ∑ k, orderedProductNorm R₁ R₂ ((c k • (Z.toList.map (u k)).prod) * N) =
      (∑ k, ‖c k‖) * orderedProductNorm R₁ R₂ N := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.smul_mul, orderedProductNorm_smul, orderedProductNorm_mul_onsite_left hcover
        Z.toList (u k) (fun v _ ↦ hsupp k v) (fun v _ ↦ hunit k v)]
  rw [heq]; exact mul_le_mul_of_nonneg_right hcle (orderedProductNorm_nonneg R₁ R₂ N)

/-- Right local-operator multiplication bound in `orderedProductNorm`. -/
theorem orderedProductNorm_mul_right_le_of_supported {R₁ R₂ Z : Finset V}
    (hcover : R₁ ∪ R₂ = Finset.univ) {M : Matrix (Config X) (Config X) ℂ}
    (hM : M ∈ supportedOperators X Z) (N : Matrix (Config X) (Config X) ℂ) :
    orderedProductNorm R₁ R₂ (N * M) ≤
      (∏ v ∈ Z, (Fintype.card (X v) : ℝ) ^ 2) * ‖M‖ * orderedProductNorm R₁ R₂ N := by
  rw [← orderedProductNorm_conjTranspose, conjTranspose_mul, ← star_eq_conjTranspose M,
    ← star_eq_conjTranspose N]
  have h := orderedProductNorm_mul_left_le_of_supported (R₁ := R₂) (R₂ := R₁)
    (by rw [Finset.union_comm, hcover]) (star_mem hM) (star N)
  rwa [norm_star, star_eq_conjTranspose N, orderedProductNorm_conjTranspose] at h

end SystemExpansion

end OnsiteUnitaryExpansion

end ManyBody
