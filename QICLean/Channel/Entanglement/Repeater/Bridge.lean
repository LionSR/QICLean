/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Repeater.TerminalRigidity
public import QICLean.Algebra.OperatorSchmidt.Isometry

/-!
# A necessary condition for saturating a two-relay network

The four external dimensions are `X,Y,L,R`, with `|X| |Y| = |L| |R| = D`.
A pair of dimension `r` joins the relays. Give all four parties
arbitrary product Kraus operators with a common branch index. Trace
preservation and exact preparation of a `D`-dimensional maximally
entangled pair force an isometry from `X × Y` to `L × R` with a product
expansion of length `r`. This also gives a dimension obstruction.
-/

@[expose] public section

noncomputable section
namespace QuantumInfo.Repeater.Bridge

open Matrix Finset Terminal
open scoped Kronecker Matrix

variable {D r : ℕ} {X Y L R H J : Type}
  {e : Fin D ≃ X × Y} {f : Fin D ≃ L × R} {σ : Links D × Pair r ≃ H}

section Insert

variable {I : Type} [DecidableEq I]

/-- Append an arbitrary pure vector on the bridge and arrange the
coordinates by party. -/
def attach (σ : I × Pair r ≃ H) (w : Pair r → ℂ) : Matrix H I ℂ :=
  Matrix.of fun h u ↦ if (σ.symm h).1 = u then w (σ.symm h).2 else 0

theorem attach_apply (σ : I × Pair r ≃ H) (w : Pair r → ℂ) (x : I) (j : Pair r) (u : I) :
    attach σ w (σ (x, j)) u = if x = u then w j else 0 := by
  simp [attach]

/-- Append a normalized maximally entangled pair on the bridge. -/
def insert (σ : I × Pair r ≃ H) : Matrix H I ℂ := attach σ (omegaVec r)

theorem insert_apply (σ : I × Pair r ≃ H) (x : I) (j : Pair r) (u : I) :
    insert σ (σ (x, j)) u = if x = u then omegaVec r j else 0 :=
  attach_apply _ _ _ _ _

variable [Fintype H]

theorem attach_isometry [Finite I] (σ : I × Pair r ≃ H) {w : Pair r → ℂ}
    (hw : star w ⬝ᵥ w = 1) : (attach σ w)ᴴ * attach σ w = 1 := by
  let _ := Fintype.ofFinite I
  have ht : ∑ j : Pair r, star (w j) * w j = 1 := hw
  ext u v
  rw [Matrix.mul_apply, ← σ.sum_comp, Fintype.sum_prod_type]
  by_cases h : u = v
  · subst v
    simp only [conjTranspose_apply, attach_apply, apply_ite star, star_zero,
      ite_mul, mul_ite, zero_mul, mul_zero]
    simpa [Matrix.one_apply] using ht
  simp [attach_apply, h, Ne.symm h, ite_mul, mul_ite]

theorem insert_isometry [Finite I] (hr : 0 < r) (σ : I × Pair r ≃ H) :
    (insert σ)ᴴ * insert σ = 1 :=
  attach_isometry σ (w := omegaVec r) (by rw [star_omegaVec, omegaVec_dotProduct_self hr])

theorem attach_mul {O : Type} [Finite I]
    (σ : I × Pair r ≃ H) (w : Pair r → ℂ) (K : Matrix O H ℂ) (y : O) (x : I) :
    (K * attach σ w) y x = ∑ j, K y (σ (x, j)) * w j := by
  let _ := Fintype.ofFinite I
  rw [Matrix.mul_apply, ← σ.sum_comp, Fintype.sum_prod_type, sum_comm]
  simp only [attach_apply, mul_ite, mul_zero, Fintype.sum_ite_eq']

end Insert

variable [Fintype H]

/-- Two maximally entangled terminal links plus the shared relay pair. -/
def state (σ : Links D × Pair r ≃ H) : Matrix H H ℂ :=
  insert σ * input D * (insert σ)ᴴ

/-- Four independent local matrices per outcome. The two relay
operators are rows on their three respective incident links.
No independence across outcomes is required. -/
def ProductBranch (e : Fin D ≃ X × Y) (f : Fin D ≃ L × R) (σ : Links D × Pair r ≃ H)
    (K : Matrix (Pair D) H ℂ) : Prop :=
  ∃ (A C : Matrix (Fin D) (Fin D) ℂ) (P : Fin r → Matrix L X ℂ)
    (Q : Fin r → Matrix R Y ℂ), ∀ y x j j',
      K y (σ (x, j, j')) =
        A y.1 x.1.1 * C x.1.2 y.2 *
        P j (f x.2.1).1 (e x.2.2).1 * Q j' (f x.2.1).2 (e x.2.2).2

/-- The interior bra after the central pair is inserted. -/
def Length (e : Fin D ≃ X × Y) (f : Fin D ≃ L × R) (r : ℕ)
    (B : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∃ (P : Fin r → Matrix L X ℂ) (Q : Fin r → Matrix R Y ℂ),
    B = (∑ j, P j ⊗ₖ Q j).submatrix f e

theorem effective_apply {I O : Type} [Finite I] [DecidableEq I]
    (σ : I × Pair r ≃ H) (K : Matrix O H ℂ) (y : O) (x : I) :
    (K * insert σ) y x = ∑ j : Fin r, K y (σ (x, j, j)) * (1 / ((r : ℝ).sqrt : ℂ)) := by
  rw [insert, attach_mul, Fintype.sum_prod_type]
  simp only [omegaVec_apply, mul_ite, mul_zero, Fintype.sum_ite_eq]

theorem ProductBranch.effective {K : Matrix (Pair D) H ℂ}
    (hk : ProductBranch e f σ K) :
    ∃ A B C, K * insert σ = branch A B C ∧ Length e f r B := by
  obtain ⟨A, C, P, Q, h⟩ := hk
  let W := fun i ↦ (1 / ((r : ℝ).sqrt : ℂ)) • P i
  refine ⟨A, (∑ i, W i ⊗ₖ Q i).submatrix f e, C, ?_, W, Q, rfl⟩
  ext y x
  rw [effective_apply]
  simp only [branch, of_apply, submatrix_apply, Matrix.sum_apply, kroneckerMap_apply,
    W, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, h]
  exact sum_congr rfl fun j _ ↦ by ac_rfl

variable [Fintype J] [DecidableEq H] {K : J → Matrix (Pair D) H ℂ}

theorem attach_tp {I O : Type} [Finite I] [DecidableEq I] [Fintype O]
    {K : J → Matrix O H ℂ} (σ : I × Pair r ≃ H) {w : Pair r → ℂ}
    (hw : star w ⬝ᵥ w = 1) (htp : Kraus.IsTP K) :
    Kraus.IsTP (fun j ↦ K j * attach σ w) := by
  unfold Kraus.IsTP at *
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (K _)ᴴ]
  rw [← Matrix.mul_sum, ← Matrix.sum_mul, htp, Matrix.one_mul, attach_isometry σ hw]

theorem effective_tp {I O : Type} [Finite I] [DecidableEq I] [Fintype O]
    {K : J → Matrix O H ℂ} (σ : I × Pair r ≃ H) (hr : 0 < r) (htp : Kraus.IsTP K) :
    Kraus.IsTP (fun j ↦ K j * insert σ) :=
  attach_tp σ (w := omegaVec r) (by rw [star_omegaVec, omegaVec_dotProduct_self hr]) htp

omit [DecidableEq H] in
theorem effective_map (σ : Links D × Pair r ≃ H) (K : J → Matrix (Pair D) H ℂ) :
    Kraus.map (fun j ↦ K j * insert σ) (input D) = Kraus.map K (state σ) := by
  simp only [Kraus.map, state, conjTranspose_mul, Matrix.mul_assoc]

/-- A scaled isometry on the full terminal alphabet is necessary even
under arbitrary four-party separable operations. -/
theorem necessary (hD : 0 < D) (hr : 0 < r) (hk : ∀ i, ProductBranch e f σ (K i))
    (htp : Kraus.IsTP K) (h : Kraus.map K (state σ) = omegaProj D) :
    ∃ B : Matrix (Fin D) (Fin D) ℂ, Length e f r B ∧ ∃ c : ℂ, c ≠ 0 ∧ Bᴴ * B = c • 1 := by
  choose A B C he hb using fun i ↦ (hk i).effective
  have ht := effective_tp σ hr htp
  have hm := (effective_map σ K).trans h
  rw [show (fun i ↦ K i * insert σ) = fun i ↦ branch (A i) (B i) (C i) from funext he]
    at ht hm
  obtain ⟨i, hi⟩ := Terminal.exists_isometry hD ht hm
  exact ⟨B i, hb i, hi⟩

section

variable [Fintype X] [Fintype Y] [Fintype L] [Fintype R] [Nonempty Y]

omit [Fintype H] [DecidableEq H] [Fintype J] in
theorem Length.card_le {B : Matrix (Fin D) (Fin D) ℂ} (hb : Length e f r B)
    {c : ℂ} (hc : c ≠ 0) (hu : Bᴴ * B = c • 1)
    (hd : (r - 1) * Fintype.card L < Fintype.card X) :
    r * Fintype.card Y ≤ Fintype.card R := by
  classical
  obtain ⟨P, Q, h⟩ := hb
  have hg : (B.submatrix f.symm e.symm)ᴴ * B.submatrix f.symm e.symm = c • 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, hu]
    simp [submatrix_smul, submatrix_one_equiv]
  have hp : B.submatrix f.symm e.symm = ∑ i, P i ⊗ₖ Q i := by
    ext u x
    simp only [h, submatrix_apply, Equiv.apply_symm_apply]
  simpa only [Fintype.card_fin] using ProductIsometry.card_le hg hc hp
    (by simpa only [Fintype.card_fin] using hd)

/-- **One-shot obstruction.** Even a trace-preserving product Kraus
family cannot saturate both terminal cuts in the indicated open gap. -/
theorem no_saturation (hD : 0 < D) (hr : 0 < r)
    (hl : (r - 1) * Fintype.card L < Fintype.card X)
    (hu : Fintype.card R < r * Fintype.card Y)
    (hk : ∀ i, ProductBranch e f σ (K i)) (htp : Kraus.IsTP K) :
    Kraus.map K (state σ) ≠ omegaProj D := by
  intro h
  obtain ⟨_, hb, _, hc, hg⟩ := necessary hD hr hk htp h
  exact hu.not_ge (hb.card_le hc hg hl)

end

end QuantumInfo.Repeater.Bridge
