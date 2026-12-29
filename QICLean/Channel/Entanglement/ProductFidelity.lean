/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.IsotropicCost
public import QICLean.Channel.Entanglement.EnsembleFidelity

/-!
# Fidelity cost of losing one Schmidt dimension

For independent pairs with arbitrary dimensions, local singlet
fractions bound the squared fidelity to states missing at least one
Schmidt dimension. Independent maximally correlated dephased pairs
and independent isotropic pairs attain the same optimum. The former
admit a flat spectral factor, and the latter are reached by a finite
trace-preserving separable operation.
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension

open Finset QuantumInfo
open scoped Matrix Kronecker ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {ε : ℝ}

/-- Trace-preserving separable operations preserve feasibility of
the ensemble approximation by transporting both families together. -/
theorem EnsembleErrorLE.map (S : SeparableOperation X X X X) (hs : S.IsTP)
    {ρ : Matrix (X × X) (X × X) ℂ} (h : EnsembleErrorLE k ρ ε) :
    EnsembleErrorLE k (S.map ρ) ε := by
  obtain ⟨J, _, x, y, hy, rfl, he⟩ := h
  let K (j : S.Index) := S.left j ⊗ₖ S.right j
  refine ⟨S.Index × J, inferInstance, fun p ↦ K p.1 *ᵥ x p.2,
    fun p ↦ K p.1 *ᵥ y p.2, fun p ↦ (S.rank_le _ _).trans (hy p.2), ?_, ?_⟩
  · rw [SeparableOperation.map_apply, Fintype.sum_prod_type]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_vecMulVec_mul_conjTranspose, K]
  have hh (z : X × X → ℂ) : ∑ j, lengthSq (K j *ᵥ z) = lengthSq z := by
    have ht : trace (S.map (vecMulVec z (star z))) = trace (vecMulVec z (star z)) :=
      KrausFamily.isTP_iff_forall_trace_map.mp hs _
    rw [SeparableOperation.map_apply, trace_sum] at ht
    simp only [lengthSq_trace, K,
      ← mul_vecMulVec_mul_conjTranspose, ← Complex.re_sum, ht]
  rw [Fintype.sum_prod_type, sum_comm]
  simpa only [← mulVec_sub, hh] using he

omit [DecidableEq X] in
theorem EnsembleErrorLE.positive {ρ : Matrix (X × X) (X × X) ℂ} (h : EnsembleErrorLE k ρ ε) :
    ρ.PosSemidef := by
  obtain ⟨_, _, _, _, _, rfl, _⟩ := h
  exact posSemidef_sum _ fun _ _ ↦ posSemidef_vecMulVec_self_star _

/-- A square factor of a coherence matrix gives an explicit
approximation by erasing one entry per column. -/
theorem diagonal_error (B : Matrix X X ℂ) :
    EnsembleErrorLE (Fintype.card X - 1) (correlated (B * Bᴴ)) (∑ i, ‖B i i‖ ^ 2) := by
  classical
  let x (i : X) (p : X × X) := if p.1 = p.2 then B p.1 i else 0
  let y (i : X) (p : X × X) := if p.1 = p.2 then if p.1 = i then 0 else B p.1 i else 0
  refine ⟨X, inferInstance, x, y, fun i ↦ ?_, ?_, ?_⟩
  · let a (j : X) := if j = i then (0 : ℂ) else B j i
    have he : schmidtCoeffMatrix (y i) = diagonal a := by
      ext j l
      simp only [schmidtCoeffMatrix_apply, diagonal_apply, y, a]
    rw [schmidtRank, he, rank_diagonal]
    apply Nat.le_sub_one_of_lt
    exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      (fun hsurj ↦ by
        obtain ⟨⟨j, hj⟩, hji⟩ := hsurj i
        change j = i at hji
        exact hj (by simp [a, hji]))
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [correlated, of_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply,
      vecMulVec_apply, Pi.star_apply, x]
    by_cases h : a = b <;> by_cases g : c = d <;> simp [h, g]
  refine le_of_eq (sum_congr rfl fun i _ ↦ ?_)
  have ha : x i - y i = Pi.single (i, i) (B i i) := by
    funext ⟨a, b⟩
    simp only [x, y, Pi.sub_apply, Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [ha, lengthSq, Pi.star_single, dotProduct_single, Pi.single_eq_same, mul_comm,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]


variable {I : Type} [Fintype I] {D : I → ℕ} {F : I → ℝ}

/-- The squared fidelity loss due to forbidding full Schmidt rank. -/
def loss (D : I → ℕ) (F : I → ℝ) :=
  max 0 (2 - score D (fun i ↦ ratio (D i) (F i))) ^ 2 * (∏ i, F i) / (∏ i, (D i : ℝ))

private theorem size_pos (hd : ∀ i, 1 < D i) : 0 < ∏ i, (D i : ℝ) :=
  prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hd i))

theorem loss_lt_one (hd : ∀ i, 1 < D i) (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1)
    (hm : 1 < ∏ i, D i) : loss D F < 1 := by
  have hs : 1 ≤ score D (fun i ↦ ratio (D i) (F i)) := by
    refine one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (mul_nonneg ?_ (Real.sqrt_nonneg _))
    exact sub_nonneg.mpr (by exact_mod_cast (hd i).le)
  have hq := max_le (zero_le_one : (0 : ℝ) ≤ 1) (show 2 - score D
    (fun i ↦ ratio (D i) (F i)) ≤ 1 by linarith)
  rw [loss, div_lt_iff₀ (size_pos hd), one_mul]
  have hv : 1 < ∏ i, (D i : ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast hm
  refine lt_of_le_of_lt ?_ hv
  exact (mul_le_of_le_one_left (prod_nonneg fun i _ ↦ (hp i).1.le)
    (pow_le_one₀ (le_max_left _ _) hq)).trans
    (prod_le_one₀ (fun i _ ↦ (hp i).1.le) fun i _ ↦ (hp i).2)

/-- Product lower bound for every ensemble approximation. -/
theorem loss_le [DecidableEq I] (hd : ∀ i, 1 < D i) {ρ : ∀ i, Pair (D i)}
    (hρ : ∀ i, trace (ρ i) = 1) (hf : ∀ i, trace (omegaProj (D i) * ρ i) = (F i : ℂ))
    (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1) (hl : ∀ i, 1 ≤ D i * F i)
    (hr : EnsembleErrorLE k (gather D ρ) ε) (hk : k < ∏ i, D i) : loss D F ≤ ε := by
  have ha (i : I) := ratio_spec (hd i) (hp i) (hl i)
  have hm : k < Fintype.card (Word D) := by
    simpa only [Word, Fintype.card_pi, Fintype.card_fin] using hk
  have hh := error_lower D (fun i ↦ Nat.zero_lt_of_lt (hd i)) (fun i ↦ (ha i).1)
    hρ hf hp (fun i ↦ (ha i).2.le) hr hm
  rw [loss, div_le_iff₀ (size_pos hd), mul_comm ε]
  simpa only [Word, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod] using hh

/-- Exact ensemble achieving the error bound on the maximally
correlated product. Zeroing one entry of each column suffices. -/
theorem twinned_error [DecidableEq I] (hd : ∀ i, 1 < D i)
    (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1) (hl : ∀ i, 1 ≤ D i * F i) :
    EnsembleErrorLE ((∏ i, D i) - 1) (gather D fun i ↦ twinned (D i) (F i)) (loss D F) := by
  obtain ⟨B, hB, hh⟩ := source_factor hd hp hl
  have hsz : Fintype.card (Word D) = ∏ i, D i := by
    simp only [Word, Fintype.card_pi, Fintype.card_fin]
  have he : (∑ i, ‖B i i‖ ^ 2) = loss D F := by
    have hf : (∏ i, Real.sqrt (F i)) ^ 2 = ∏ i, F i := by
      rw [← prod_pow]
      exact prod_congr rfl fun i _ ↦ Real.sq_sqrt (hp i).1.le
    simp only [hh, sum_const, card_univ, hsz, nsmul_eq_mul, div_pow, mul_pow, hf,
      loss, Nat.cast_prod]
    have hv := (size_pos hd).ne'
    field_simp
  have hb := diagonal_error B
  rw [he, hB, hsz, ← gather_twinned] at hb
  exact hb

/-- The same error is achieved on the isotropic product by
independent finite basis randomizations. -/
theorem isotropic_error [DecidableEq I] (hd : ∀ i, 1 < D i)
    (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1) (hl : ∀ i, 1 ≤ D i * F i) :
    EnsembleErrorLE ((∏ i, D i) - 1) (gather D fun i ↦ isotropic (D i) (F i)) (loss D F) := by
  obtain ⟨S, hS, he⟩ := Matched.exists_product hd
  rw [← he]
  exact (twinned_error hd hp hl).map S hS

/-- Upper bound for any approximation by a state with Schmidt
number below the full local dimension. -/
theorem product_fidelity [DecidableEq I] (hd : ∀ i, 1 < D i) {ρ : ∀ i, Pair (D i)}
    (hρ : ∀ i, trace (ρ i) = 1) (hpos : ∀ i, (ρ i).PosSemidef)
    (hf : ∀ i, trace (omegaProj (D i) * ρ i) = (F i : ℂ))
    (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1) (hl : ∀ i, 1 ≤ D i * F i)
    (e : Fin (∏ i, D i) ≃ Word D) {r : ℝ}
    (hr : r ∈ squaredFidelities e (gather D ρ) k) (hk : k < ∏ i, D i) : r ≤ 1 - loss D F := by
  obtain ⟨σ, hs, hσ, rfl⟩ := hr
  have ht : trace (gather D ρ) = 1 := by simp only [gather_trace, hρ, prod_const_one]
  have he := EnsembleErrorLE.of_fidelity e (gather_posSemidef D hpos) ht hs hσ
  have hh := loss_le hd hρ hf hp hl he hk
  linarith


private theorem optimum [DecidableEq I] (hd : ∀ i, 1 < D i) {ρ : ∀ i, Pair (D i)}
    (hρ : ∀ i, trace (ρ i) = 1) (hf : ∀ i, trace (omegaProj (D i) * ρ i) = (F i : ℂ))
    (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1) (hl : ∀ i, 1 ≤ D i * F i)
    (hm : 1 < ∏ i, D i) (e : Fin (∏ i, D i) ≃ Word D)
    (he : EnsembleErrorLE ((∏ i, D i) - 1) (gather D ρ) (loss D F)) :
    IsGreatest (squaredFidelities e (gather D ρ) ((∏ i, D i) - 1)) (1 - loss D F) := by
  have ht : trace (gather D ρ) = 1 := by simp only [gather_trace, hρ, prod_const_one]
  exact isGreatest_of_error e he.positive ht (loss_lt_one hd hp hm)
    ⟨he, fun _ h ↦ loss_le hd hρ hf hp hl h
      (Nat.sub_lt (Nat.zero_lt_of_lt hm) zero_lt_one)⟩

/-- Optimal squared fidelity of the dephased product to states
of Schmidt number at most the full dimension minus one. -/
theorem twinned_fidelity [DecidableEq I] (hd : ∀ i, 1 < D i)
    (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1) (hl : ∀ i, 1 ≤ D i * F i)
    (hm : 1 < ∏ i, D i) (e : Fin (∏ i, D i) ≃ Word D) :
    IsGreatest (squaredFidelities e (gather D (fun i ↦ twinned (D i) (F i)))
      ((∏ i, D i) - 1)) (1 - loss D F) :=
  optimum hd (fun i ↦ trace_twinned (hd i) _) (fun i ↦ fraction_twinned (hd i) _)
    hp hl hm e (twinned_error hd hp hl)

/-- Optimal squared fidelity of the isotropic product to states
of Schmidt number at most the full dimension minus one. -/
theorem isotropic_fidelity [DecidableEq I] (hd : ∀ i, 1 < D i)
    (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1) (hl : ∀ i, 1 ≤ D i * F i)
    (hm : 1 < ∏ i, D i) (e : Fin (∏ i, D i) ≃ Word D) :
    IsGreatest (squaredFidelities e (gather D (fun i ↦ isotropic (D i) (F i)))
      ((∏ i, D i) - 1)) (1 - loss D F) :=
  optimum hd (fun i ↦ trace_isotropic (hd i) _) (fun i ↦ fraction_isotropic (hd i) _)
    hp hl hm e (isotropic_error hd hp hl)

variable {d n : ℕ} {f : ℝ}

/-- Formula for n identical copies on the standard tensor power
with an arbitrary numbering of the word basis. -/
theorem copies_fidelity (hd : 1 < d) (hp : f ∈ Set.Ioc (0 : ℝ) 1) (hl : 1 ≤ d * f)
    (hn : 0 < n) (e : Fin (d ^ n) ≃ (Fin n → Fin d)) :
    IsGreatest (squaredFidelities e (bipartiteCopies n (isotropic d f)) (d ^ n - 1))
      (1 - max 0 (2 - (1 + (d - 1 : ℝ) * ratio d f) ^ n) ^ 2 * f ^ n / (d : ℝ) ^ n) := by
  let D := fun _ : Fin n ↦ d
  have hm : (∏ i, D i) = d ^ n := by simp [D]
  have hu : 1 < ∏ i, D i := hm.symm ▸ one_lt_pow₀ hd hn.ne'
  have hh := isotropic_fidelity (D := D) (F := fun _ ↦ f) (fun _ ↦ hd)
    (fun _ ↦ hp) (fun _ ↦ hl) hu
  unfold loss score at hh
  rw [hm] at hh
  simpa only [D, prod_const, card_univ, Fintype.card_fin] using! hh e


/-- Sharp fidelity formula including separable letters. The factors
below 1/d are clipped to 1/d, in which case the loss vanishes. -/
theorem isotropic_all_fidelity [DecidableEq I] (hd : ∀ i, 1 < D i)
    (hp : ∀ i, F i ∈ Set.Icc (0 : ℝ) 1)
    (hm : 1 < ∏ i, D i) (e : Fin (∏ i, D i) ≃ Word D) :
    IsGreatest (squaredFidelities e (gather D (fun i ↦ isotropic (D i) (F i)))
      ((∏ i, D i) - 1)) (1 - loss D (fun i ↦ costFactor (D i) (F i) / D i)) := by
  have h0 (i : I) : 1 < (D i : ℝ) := by exact_mod_cast hd i
  have hn (i : I) := zero_lt_one.trans (h0 i)
  by_cases h : ∀ i, 1 ≤ D i * F i
  · have he (i : I) : costFactor (D i) (F i) / D i = F i := by
      rw [costFactor, max_eq_right (h i), mul_div_cancel_left₀ _ (hn i).ne']
    have hh (i : I) : 0 < F i := pos_of_mul_pos_right (zero_lt_one.trans_le (h i)) (hn i).le
    simp_rw [he]
    exact isotropic_fidelity hd (fun i ↦ ⟨hh i, (hp i).2⟩) h hm e
  push Not at h
  obtain ⟨j, hj⟩ := h
  let G (i : I) := costFactor (D i) (F i) / D i
  let a (i : I) := 1 + (D i - 1 : ℝ) * ratio (D i) (G i)
  have hjr : ratio (D j) (G j) = 1 := by
    have hm' := (sub_pos.mpr (h0 j)).ne'
    have hn' := (hn j).ne'
    have he : (1 - G j) / ((D j - 1 : ℝ) * G j) = 1 := by
      unfold G costFactor
      rw [max_eq_left hj.le]
      field_simp
    rw [ratio, he, Real.sqrt_one]
  have ha (i : I) : 1 ≤ a i :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (h0 i).le) (Real.sqrt_nonneg _))
  have h2 : 2 ≤ score D (fun i ↦ ratio (D i) (G i)) := by
    have haj : 2 ≤ a j := by
      unfold a
      rw [hjr, mul_one, add_sub_cancel]
      exact_mod_cast hd j
    change 2 ≤ ∏ i, a i
    rw [← mul_prod_erase _ _ (mem_univ j)]
    exact haj.trans (le_mul_of_one_le_right (zero_le_one.trans (ha j))
      (one_le_prod₀ fun i _ ↦ ha i))
  have hh : loss D G = 0 := by
    rw [loss, max_eq_left (sub_nonpos.mpr h2), zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div]
  have hr := EnsembleErrorLE.of_number e ((isotropic_all hd hp e).mpr h2)
  have ht : trace (gather D fun i ↦ isotropic (D i) (F i)) = 1 := by
    simp only [gather_trace, trace_isotropic (hd _), prod_const_one]
  change IsGreatest _ (1 - loss D G)
  rw [hh]
  exact isGreatest_of_error e hr.positive ht zero_lt_one ⟨hr, fun _ h ↦ h.nonneg⟩


/-- A rational tolerance at the two-copy point. Every rank-three
ensemble loses at least 1/1600 in squared fidelity there. -/
theorem two_qubit_gap (e : Fin 4 ≃ (Fin 2 → Fin 2)) {r : ℝ}
    (hr : r ∈ squaredFidelities e
      (bipartiteCopies 2 (isotropicState2 (Real.sqrt 3 / 2))) 3) :
    r ≤ 1599 / 1600 := by
  let f := Real.sqrt 3 / 2
  have hsq : f ^ 2 = 3 / 4 := by
    unfold f
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : 0 < f := by unfold f; positivity
  have h1 : f ≤ 1 := by nlinarith
  have h2 : 433 / 500 ≤ f := by nlinarith
  have hl : 1 ≤ ((2 : ℕ) : ℝ) * f := by push_cast; linarith
  rw [← isotropic_two] at hr
  have hub := (copies_fidelity (d := 2) (n := 2) (by decide) ⟨h0, h1⟩ hl
    (by decide) e).2 hr
  have he := (ratio_spec (by decide : 1 < 2) ⟨h0, h1⟩ hl).2
  norm_num at he hub
  have hsq' : (2 * f * ratio 2 f) ^ 2 = 4 * f * (1 - f) := by
    rw [he]
    ring
  have hs : 4 * f * (1 - f) ≤ 4 * (433 / 500) * (1 - 433 / 500) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ f + 433 / 500 - 1 by linarith)]
  have ht : 2 * f * ratio 2 f ≤ 341 / 500 := by nlinarith
  have hb : 1 / 20 ≤ max 0 (2 - (1 + ratio 2 f) ^ 2) * f := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h0.le)
    linarith
  have hh := pow_le_pow_left₀ (by norm_num) hb 2
  rw [mul_pow] at hh
  linarith

end Matrix.FullDimension
