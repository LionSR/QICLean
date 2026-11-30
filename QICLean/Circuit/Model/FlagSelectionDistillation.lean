/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Model.BipartiteRateTransfer
import QICLean.Circuit.Model.DistillationRateEquivalence

/-!
# Flag-01 distillation rate transfer and superadditivity discharge

This module combines the two-copy local flag-01 extraction circuit of
`QICLean.Circuit.Model.FlagSelectionCircuit` and the parallel copy-management
combinators of `QICLean.Circuit.Model.BipartiteRateTransfer` to transfer
asymptotic finite-round LOCC distillation rates from `bipartiteTensor ρ σ` to
`flaggedHalf ρ σ`, and discharges the achievable-rate hypothesis of
`QuantumCircuit.sum_distillableEntanglement_lt_tensor_of_eq_zero_of_achievable`.

Given `n` copies of `flaggedHalf ρ σ`, Alice and Bob group the first
`M = n / 2` pairs, measure all `M` pairs' flag bits locally in one onsite
round (`multiPairFlagMeasureKraus`), exchange the classical outcomes, select
`m = ⌊c * M⌋₊` pairs with matched flag `01` (whose count concentrates around
`M / 4` by Chebyshev's inequality on the uniform four-outcome matched flag
distribution), locally extract `bipartiteCopies m (bipartiteTensor ρ σ)` on
those pairs (`flag01ExtractOrFallbackKraus`), and apply the `m`-copy LOCC
distillation protocol for `bipartiteTensor ρ σ`. Because each pair uses two
copies and succeeds with probability `1 / 4`, every achievable rate `r` of
`bipartiteTensor ρ σ` transfers to every rate `r' < r / 8` on
`flaggedHalf ρ σ`, giving `(1 / 8) * E_D(ρ ⊠ σ) ≤ E_D(flaggedHalf ρ σ)`.

## Main results

* `QuantumCircuit.isAchievableDistillationRate_flaggedHalf_of_bipartiteTensor`
  — quantitative flag-01 extraction rate transfer from `bipartiteTensor ρ σ`
  to `flaggedHalf ρ σ` under `IsBipartiteFiniteRoundLOCC`.
* `QuantumCircuit.eighth_mul_distillableEntanglement_bipartiteTensor_le_flaggedHalf`
  — `(1 / 8) * E_D(ρ ⊠ σ) ≤ E_D(flaggedHalf ρ σ)` under
  `IsBipartiteFiniteRoundLOCC`.
* `QuantumCircuit.isAchievableDistillationRate_flaggedHalf_omegaProj_two` —
  concrete unconditional instance showing `flaggedHalf (omegaProj 2) (omegaProj 2)`
  achieves rate `1 / 8` under `IsBipartiteFiniteRoundLOCC`.
* `QuantumCircuit.exists_ppt_flagSelection_superadditive_and_nonconvex_of_npt_undistillable`
  — discharges the achievable-rate hypothesis of
  `QuantumCircuit.sum_distillableEntanglement_lt_tensor_of_eq_zero_of_achievable`
  and derives strict nonconvexity on `flagLeft`, `flagRight`, and `flaggedHalf`
  across all protocol classes `IsBipartiteFiniteRoundLOCC ≤ P ≤ IsSeparableTPChannelClosure`.
-/

open Filter Matrix ManyBody QuantumInfo Topology
open scoped BigOperators ComplexOrder MatrixOrder Kronecker NNReal ENNReal

namespace QuantumCircuit

section Flag01RateTransfer

/-- Party-major product of a family of `M` bipartite matrices. -/
private def bipartitePiProd {X Y : Type} {M : ℕ} (F : Fin M → Matrix (X × Y) (X × Y) ℂ) :
    Matrix ((Fin M → X) × (Fin M → Y)) ((Fin M → X) × (Fin M → Y)) ℂ :=
  Matrix.of fun p q ↦ ∏ j : Fin M, F j (p.1 j, p.2 j) (q.1 j, q.2 j)

private theorem trace_bipartitePiProd {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    (F : Fin M → Matrix (X × Y) (X × Y) ℂ) :
    (bipartitePiProd F).trace = ∏ j : Fin M, (F j).trace := by
  simp only [Matrix.trace, Matrix.diag, bipartitePiProd, Matrix.of_apply]
  let e := Equiv.arrowProdEquivProdArrow (Fin M) (fun _ ↦ X) (fun _ ↦ Y)
  rw [← e.sum_comp]
  have hterm : ∀ f : Fin M → X × Y,
      (∏ j : Fin M, F j ((e f).1 j, (e f).2 j) ((e f).1 j, (e f).2 j)) =
        ∏ j : Fin M, F j (f j) (f j) := fun _ ↦ rfl
  simp_rw [hterm]
  exact (Fintype.prod_sum fun j p ↦ F j p p).symm

/-- Given a subset `S ⊆ Fin M` of size at least `m`, produce a permutation `π : Fin M ≃ Fin M`
placing `m` elements of `S` in the prefix `0, ..., m - 1`. -/
private noncomputable def prefixPermOfCardGe {M m : ℕ} (S : Finset (Fin M)) (hm : m ≤ S.card) :
    Fin M ≃ Fin M := by
  have hmM : m ≤ M := hm.trans (by simpa using S.card_le_univ)
  let emb : Fin m ↪ Fin M :=
    (Fin.castLEEmb hm).trans (S.orderEmbOfFin rfl).toEmbedding
  let T : Finset (Fin M) := Finset.univ.map emb
  have hTcard : T.card = m := by simp [T]
  have hTc : Tᶜ.card = M - m := by
    rw [Finset.card_compl, Fintype.card_fin, hTcard]
  let e1 : Fin m ≃ {x : Fin M // x ∈ T} :=
    { toFun := fun i ↦ ⟨emb i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      invFun := fun x ↦ Classical.choose (Finset.mem_map.mp x.2)
      left_inv := fun i ↦ emb.injective (Classical.choose_spec (Finset.mem_map.mp
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩))).2
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Finset.mem_map.mp x.2)).2 }
  let e2 : Fin (M - m) ≃ {x : Fin M // x ∉ T} :=
    ((finCongr hTc.symm).trans Tᶜ.equivFin.symm).trans
      (Equiv.subtypeEquivRight fun x ↦ Finset.mem_compl)
  exact ((finCongr (Nat.add_sub_of_le hmM).symm).trans finSumFinEquiv.symm).trans
    ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))

private theorem prefixPermOfCardGe_mem {M m : ℕ} (S : Finset (Fin M)) (hm : m ≤ S.card)
    (i : Fin m) :
    prefixPermOfCardGe S hm (Fin.castLE (hm.trans (by simpa using S.card_le_univ)) i) ∈ S := by
  have hmM : m ≤ M := hm.trans (by simpa using S.card_le_univ)
  have hcast : finCongr (Nat.add_sub_of_le hmM).symm (Fin.castLE hmM i) =
      Fin.castAdd (M - m) i := by
    ext; simp
  simp only [prefixPermOfCardGe, Equiv.trans_apply, hcast, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  exact Finset.orderEmbOfFin_mem S rfl (Fin.castLE hm i)

/-- Elementary Chebyshev tail bound for the number of `(false, true)` occurrences in a uniform
string `b : Fin M → Bool × Bool`. -/
private theorem uniform_flag01_tail_le {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : c < 1 / 4) :
    (((Finset.univ.filter fun b : Fin M → Bool × Bool ↦
          ((Finset.univ.filter fun j : Fin M ↦ b j = (false, true)).card : ℝ) < c * M).card : ℝ) /
        (4 : ℝ) ^ M) ≤
      (3 / 16 : ℝ) / ((M : ℝ) * (1 / 4 - c) ^ 2) := by
  let g : Bool × Bool → ℝ := fun x ↦ (if x = (false, true) then (1 : ℝ) else 0) - 1 / 4
  have hg_sum : ∑ x : Bool × Bool, g x = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [g, Fintype.sum_bool, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, ↓reduceIte]
    norm_num
  have hg_sq : ∑ x : Bool × Bool, g x ^ 2 = 3 / 4 := by
    rw [Fintype.sum_prod_type]
    simp only [g, Fintype.sum_bool, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, ↓reduceIte]
    norm_num
  have hvar :
      ∑ b : Fin M → Bool × Bool, (∑ j : Fin M, g (b j)) ^ 2 =
        (M : ℝ) * (3 / 16 : ℝ) * (4 : ℝ) ^ M := by
    have hexp : ∀ b : Fin M → Bool × Bool,
        (∑ j : Fin M, g (b j)) ^ 2 = ∑ j₁ : Fin M, ∑ j₂ : Fin M, g (b j₁) * g (b j₂) := fun b ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.mul_sum ..
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ j₁ : Fin M,
        ∑ b : Fin M → Bool × Bool, ∑ j₂ : Fin M, g (b j₁) * g (b j₂) =
          (3 / 16 : ℝ) * (4 : ℝ) ^ M := by
      intro j₁
      rw [Finset.sum_comm, Finset.sum_eq_single j₁]
      · simp_rw [← sq]
        have hfun : ∀ b : Fin M → Bool × Bool,
            g (b j₁) ^ 2 = ∏ j : Fin M, if j = j₁ then g (b j) ^ 2 else 1 := fun b ↦ by
          rw [Finset.prod_eq_single j₁]
          · simp
          · intro j _ hj; simp [hj]
          · simp
        simp_rw [hfun]
        rw [← Fintype.prod_sum (fun j x ↦ if j = j₁ then g x ^ 2 else 1),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
        have h1 : (∑ x : Bool × Bool, if j₁ = j₁ then g x ^ 2 else 1) = 3 / 4 := by
          simpa using hg_sq
        have h2 : ∏ j ∈ Finset.univ.erase j₁,
            (∑ x : Bool × Bool, if j = j₁ then g x ^ 2 else 1) = (4 : ℝ) ^ (M - 1) := by
          have hconst : ∀ j ∈ Finset.univ.erase j₁,
              (∑ x : Bool × Bool, if j = j₁ then g x ^ 2 else 1) = (4 : ℝ) := fun j hj ↦ by
            have hne : j ≠ j₁ := Finset.ne_of_mem_erase hj
            simp [hne]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem
            (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin]
        rw [h1, h2]
        have hpow : (4 : ℝ) ^ M = 4 * (4 : ℝ) ^ (M - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hM, pow_succ']
        rw [hpow]; ring
      · intro j₂ _ hne
        let F : Fin M → Bool × Bool → ℝ := fun j x ↦ if j = j₁ ∨ j = j₂ then g x else 1
        have hfun : ∀ b : Fin M → Bool × Bool, g (b j₁) * g (b j₂) = ∏ j : Fin M, F j (b j) := by
          intro b
          have hmem2 : j₂ ∈ Finset.univ.erase j₁ :=
            Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ F j (b j)) (Finset.mem_univ j₁),
            ← Finset.mul_prod_erase (Finset.univ.erase j₁) (fun j ↦ F j (b j)) hmem2]
          have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂, F j (b j) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by
              have h2 := Finset.ne_of_mem_erase hj
              have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
              simp [F, h1, h2]
          simp [F, hrest]
        simp_rw [hfun]
        rw [← Fintype.prod_sum,
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ x, F j x) (Finset.mem_univ j₁)]
        have h0 : ∑ x : Bool × Bool, F j₁ x = 0 := by simpa [F] using hg_sum
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    simp_rw [hinner]
    simp [mul_assoc]
  set bad := Finset.univ.filter fun b : Fin M → Bool × Bool ↦
    ((Finset.univ.filter fun j : Fin M ↦ b j = (false, true)).card : ℝ) < c * M
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hδ : (0 : ℝ) < 1 / 4 - c := by linarith
  have hpoint : ∀ b ∈ bad, ((M : ℝ) * (1 / 4 - c)) ^ 2 ≤ (∑ j : Fin M, g (b j)) ^ 2 := by
    intro b hb
    have hlt : ((Finset.univ.filter fun j : Fin M ↦ b j = (false, true)).card : ℝ) < c * M :=
      (Finset.mem_filter.mp hb).2
    have hsum_g : ∑ j : Fin M, g (b j) =
        ((Finset.univ.filter fun j : Fin M ↦ b j = (false, true)).card : ℝ) -
          (M : ℝ) * (1 / 4) := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hneg : (M : ℝ) * (1 / 4 - c) < -(∑ j : Fin M, g (b j)) := by linarith
    nlinarith [mul_pos hMpos hδ]
  have hsum_le : (bad.card : ℝ) * ((M : ℝ) * (1 / 4 - c)) ^ 2 ≤
      (M : ℝ) * (3 / 16 : ℝ) * (4 : ℝ) ^ M := by
    calc (bad.card : ℝ) * ((M : ℝ) * (1 / 4 - c)) ^ 2
        = ∑ _ ∈ bad, ((M : ℝ) * (1 / 4 - c)) ^ 2 := by simp
      _ ≤ ∑ b ∈ bad, (∑ j : Fin M, g (b j)) ^ 2 := Finset.sum_le_sum hpoint
      _ ≤ ∑ b : Fin M → Bool × Bool, (∑ j : Fin M, g (b j)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = (M : ℝ) * (3 / 16 : ℝ) * (4 : ℝ) ^ M := hvar
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ M := by positivity
  rw [div_le_div_iff₀ h4pos (mul_pos hMpos (sq_pos_of_pos hδ))]
  have hmul : (bad.card : ℝ) * ((M : ℝ) * (1 / 4 - c) ^ 2) * (M : ℝ) =
      (bad.card : ℝ) * ((M : ℝ) * (1 / 4 - c)) ^ 2 := by ring
  nlinarith

/-- Single-pair post-measurement branch matrix for outcomes `bA, bB` on
`bipartiteCopies 2 (flaggedHalf ρ σ)`. -/
private noncomputable def pairFlagBranch {A B C D : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (C × D) (C × D) ℂ) (bA bB : Bool × Bool) :
    Matrix ((Fin 2 → A ⊕ C) × (Fin 2 → B ⊕ D)) ((Fin 2 → A ⊕ C) × (Fin 2 → B ⊕ D)) ℂ :=
  (twoCopyFlagProj A C bA ⊗ₖ twoCopyFlagProj B D bB) *
    bipartiteCopies 2 (flaggedHalf ρ σ) *
    (twoCopyFlagProj A C bA ⊗ₖ twoCopyFlagProj B D bB)ᴴ

private theorem multiPairFlagProj_sandwich_flaggedHalf {A B C D : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (C × D) (C × D) ℂ)
    {M : ℕ} (bA bB : Fin M → Bool × Bool) :
    (multiPairFlagProj A C M bA ⊗ₖ multiPairFlagProj B D M bB) *
        bipartiteCopies M (bipartiteCopies 2 (flaggedHalf ρ σ)) *
      (multiPairFlagProj A C M bA ⊗ₖ multiPairFlagProj B D M bB)ᴴ =
      bipartitePiProd fun j ↦ pairFlagBranch ρ σ (bA j) (bB j) := by
  ext ⟨fA, fB⟩ ⟨gA, gB⟩
  have hdiag_proj : ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (b : Fin M → Bool × Bool)
      (u v : Fin M → Fin 2 → X ⊕ Y),
      multiPairFlagProj X Y M b u v =
        if u = v then ∏ j : Fin M,
          (if (u j 0).isRight = (b j).1 ∧ (u j 1).isRight = (b j).2 then (1 : ℂ) else 0)
        else 0 := by
    intro X Y _ _ b u v
    simp only [multiPairFlagProj, Matrix.piKronecker_apply, twoCopyFlagProj,
      Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp huv
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    hdiag_proj, bipartitePiProd, Matrix.of_apply]
  rw [Finset.sum_eq_single (gA, gB)]
  · rw [Finset.sum_eq_single (fA, fB)]
    · simp only [↓reduceIte, star_prod, bipartiteCopies_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [pairFlagBranch, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, twoCopyFlagProj, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (gA j, gB j)]
      · rw [Finset.sum_eq_single (fA j, fB j)]
        · simp
        · rintro ⟨pA, pB⟩ _ hp
          by_cases h1 : fA j = pA
          · by_cases h2 : fB j = pB
            · exact absurd (Prod.ext h1.symm h2.symm) hp
            · simp [h2]
          · simp [h1]
        · simp
      · rintro ⟨qA, qB⟩ _ hq
        by_cases h1 : gA j = qA
        · by_cases h2 : gB j = qB
          · exact absurd (Prod.ext h1.symm h2.symm) hq
          · simp [h2]
        · simp [h1]
      · simp
    · rintro ⟨pA, pB⟩ _ hp
      by_cases h1 : fA = pA
      · by_cases h2 : fB = pB
        · exact absurd (Prod.ext h1.symm h2.symm) hp
        · simp [h2]
      · simp [h1]
    · simp
  · rintro ⟨qA, qB⟩ _ hq
    by_cases h1 : gA = qA
    · by_cases h2 : gB = qB
      · exact absurd (Prod.ext h1.symm h2.symm) hq
      · simp [h2]
    · simp [h1]
  · simp

private theorem keepPrefixCopies_permute_pairFlagBranch {A B C D : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {ρ : Matrix (A × B) (A × B) ℂ} {σ : Matrix (C × D) (C × D) ℂ}
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1)
    {M m : ℕ} (hm_le_M : m ≤ M) (bA : Fin M → Bool × Bool)
    (π : Fin M ≃ Fin M) (hπ : ∀ i : Fin m, bA (π (Fin.castLE hm_le_M i)) = (false, true)) :
    (((bipartiteReindexCircuit
        (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2 → A ⊕ C)))
        (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2 → B ⊕ D)))).comp
      (keepPrefixCopiesCircuit (Fin 2 → A ⊕ C) (Fin 2 → B ⊕ D)
        hm_le_M)).toSeparableOperation KrausGate.ev).map
      (bipartitePiProd fun j ↦ pairFlagBranch ρ σ (bA j) (bA j)) =
    ((1 / 4 : ℂ) ^ (M - m)) •
      bipartiteCopies m (pairFlagBranch ρ σ (false, true) (false, true)) := by
  have hperm :
      ((bipartiteReindexCircuit
        (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2 → A ⊕ C)))
        (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2 → B ⊕ D)))).toSeparableOperation
          KrausGate.ev).map
        (bipartitePiProd fun j ↦ pairFlagBranch ρ σ (bA j) (bA j)) =
      bipartitePiProd fun j ↦ pairFlagBranch ρ σ (bA (π j)) (bA (π j)) := by
    rw [toSeparableOperation_map_bipartiteReindexCircuit]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
      bipartitePiProd, Matrix.of_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
      Equiv.symm_symm]
    rw [← π.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ by simp
  rw [toSeparableOperation_map_comp, hperm]
  have hEqM : M = m + (M - m) := (Nat.add_sub_of_le hm_le_M).symm
  dsimp only [keepPrefixCopiesCircuit]
  rw [toSeparableOperation_map_comp, toSeparableOperation_map_comp,
    toSeparableOperation_map_bipartiteReindexCircuit,
    toSeparableOperation_map_bipartiteReindexCircuit]
  have hsplit_pi :
      ((bipartitePiProd fun j ↦ pairFlagBranch ρ σ (bA (π j)) (bA (π j))).submatrix
        (Equiv.prodCongr (castCopiesEquiv hEqM _).symm (castCopiesEquiv hEqM _).symm)
        (Equiv.prodCongr (castCopiesEquiv hEqM _).symm (castCopiesEquiv hEqM _).symm)).submatrix
        (Equiv.prodCongr (splitAddCopiesEquiv m (M - m) _).symm
          (splitAddCopiesEquiv m (M - m) _).symm)
        (Equiv.prodCongr (splitAddCopiesEquiv m (M - m) _).symm
          (splitAddCopiesEquiv m (M - m) _).symm) =
      bipartiteTensor (bipartiteCopies m (pairFlagBranch ρ σ (false, true) (false, true)))
        (bipartitePiProd fun j : Fin (M - m) ↦
          pairFlagBranch ρ σ (bA (π ((finCongr hEqM.symm) (Fin.natAdd m j))))
            (bA (π ((finCongr hEqM.symm) (Fin.natAdd m j))))) := by
    ext ⟨⟨x1A, x2A⟩, ⟨x1B, x2B⟩⟩ ⟨⟨y1A, y2A⟩, ⟨y1B, y2B⟩⟩
    simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
      bipartitePiProd, Matrix.of_apply, bipartiteTensor_apply, bipartiteCopies_apply]
    rw [← (finCongr hEqM.symm).prod_comp, Fin.prod_univ_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hidx : (finCongr hEqM.symm) (Fin.castAdd (M - m) i) =
          Fin.castLE hm_le_M i := by ext; simp
      rw [hidx, hπ i]
      simp [castCopiesEquiv, splitAddCopiesEquiv, i.isLt]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hnot : ¬(m + (j : ℕ) < m) := by omega
      simp [castCopiesEquiv, splitAddCopiesEquiv, hnot]
  rw [hsplit_pi, toSeparableOperation_map_discardRightBipartiteCircuit, trace_bipartitePiProd]
  have htr : (∏ j : Fin (M - m),
      (pairFlagBranch ρ σ (bA (π ((finCongr hEqM.symm) (Fin.natAdd m j))))
        (bA (π ((finCongr hEqM.symm) (Fin.natAdd m j))))).trace) =
      (1 / 4 : ℂ) ^ (M - m) := by
    have h1 : ∀ j : Fin (M - m),
        (pairFlagBranch ρ σ (bA (π ((finCongr hEqM.symm) (Fin.natAdd m j))))
          (bA (π ((finCongr hEqM.symm) (Fin.natAdd m j))))).trace = (1 / 4 : ℂ) :=
      fun _ ↦ trace_twoCopyFlagProj_sandwich_flaggedHalf hρtr hσtr _
    simp_rw [h1]
    simp
  rw [htr]

/-- **Flag-01 two-copy extraction rate transfer under finite-round LOCC.**
If `ρ, σ` have unit trace and `bipartiteTensor ρ σ` achieves rate `r` under
`IsBipartiteFiniteRoundLOCC`, then every rate `r'` with `(r' : ℝ) < (r : ℝ) / 8` is achievable
for `flaggedHalf ρ σ` under `IsBipartiteFiniteRoundLOCC`. -/
theorem isAchievableDistillationRate_flaggedHalf_of_bipartiteTensor
    {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {ρ : Matrix (A × B) (A × B) ℂ} {σ : Matrix (C × D) (C × D) ℂ}
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1)
    {r r' : ℝ≥0} (hr' : (r' : ℝ) < (r : ℝ) / 8)
    (hach : IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC (bipartiteTensor ρ σ) r) :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC (flaggedHalf ρ σ) r' := by
  have hA : Nonempty A := by
    by_contra h; rw [not_nonempty_iff] at h
    have : IsEmpty (A × B) := inferInstance
    simp [Matrix.trace] at hρtr
  have hB : Nonempty B := by
    by_contra h; rw [not_nonempty_iff] at h
    have : IsEmpty (A × B) := inferInstance
    simp [Matrix.trace] at hρtr
  have hC : Nonempty C := by
    by_contra h; rw [not_nonempty_iff] at h
    have : IsEmpty (C × D) := inferInstance
    simp [Matrix.trace] at hσtr
  have hD : Nonempty D := by
    by_contra h; rw [not_nonempty_iff] at h
    have : IsEmpty (C × D) := inferInstance
    simp [Matrix.trace] at hσtr
  obtain ⟨a₀⟩ := hA; obtain ⟨b₀⟩ := hB; obtain ⟨c₀⟩ := hC; obtain ⟨d₀⟩ := hD
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    have : (0 : ℝ) ≤ (r' : ℝ) := r'.2
    linarith
  set c : ℝ := (1 / 4 + 2 * (r' : ℝ) / (r : ℝ)) / 2
  have hratio_lt : 2 * (r' : ℝ) / (r : ℝ) < 1 / 4 := by
    rw [div_lt_iff₀ hrpos]; linarith
  have hc_lt : c < 1 / 4 := by dsimp only [c]; linarith
  have hc_gt : 2 * (r' : ℝ) / (r : ℝ) < c := by dsimp only [c]; linarith
  have hc_pos : 0 < c := lt_of_le_of_lt (by positivity) hc_gt
  obtain ⟨Λ, hΛP, hΛerr⟩ := hach
  rw [isAchievableDistillationRate_iff_tendsto_minDistillationError]
  let mOf : ℕ → ℕ := fun n ↦ Nat.floor (c * ((n / 2 : ℕ) : ℝ))
  have hm_tendsto : Tendsto mOf atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b : ℝ) / c + 1)
    refine ⟨2 * N₁, fun n hn ↦ ?_⟩
    have hdiv : N₁ ≤ n / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
    have hle : (b : ℝ) ≤ c * ((n / 2 : ℕ) : ℝ) := by
      have h1 : (b : ℝ) / c < ((n / 2 : ℕ) : ℝ) :=
        (by linarith : (b : ℝ) / c < (N₁ : ℝ)).trans_le (Nat.cast_le.mpr hdiv)
      have h2 := ((div_lt_iff₀ hc_pos).mp h1).le
      linarith
    exact Nat.le_floor hle
  have htail_tendsto :
      Tendsto (fun n : ℕ ↦ (3 / 8 : ℝ) / (((n / 2 : ℕ) : ℝ) * (1 / 4 - c) ^ 2)) atTop (𝓝 0) := by
    have hM_tend : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦
        ⟨2 * b, fun n hn ↦ (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)⟩)
    have hden : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) * (1 / 4 - c) ^ 2) atTop atTop :=
      Tendsto.atTop_mul_const (sq_pos_of_pos (by linarith)) hM_tend
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul (3 / 8 : ℝ)
  have herr_sum :
      Tendsto (fun n : ℕ ↦
        ENNReal.ofReal
          (Matrix.rectangularTraceNorm
            (Λ (mOf n) (bipartiteCopies (mOf n) (bipartiteTensor ρ σ)) -
              bellPairTarget (Nat.floor ((r : ℝ) * (mOf n)))) +
          (3 / 8 : ℝ) / (((n / 2 : ℕ) : ℝ) * (1 / 4 - c) ^ 2)))
        atTop (𝓝 0) := by
    have h1 := (hΛerr.comp hm_tendsto).add htail_tendsto
    rw [add_zero] at h1
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have hgap : (0 : ℝ) < (r : ℝ) * (c / 2) - (r' : ℝ) := by
    have h1 : 2 * (r' : ℝ) < c * (r : ℝ) := (div_lt_iff₀ hrpos).mp hc_gt
    linarith
  obtain ⟨N₀, hN₀⟩ :=
    exists_nat_gt (max 4 ((2 + (r : ℝ) * (1 + c)) / ((r : ℝ) * (c / 2) - (r' : ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_sum
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hm_tendsto.eventually hΛP, eventually_ge_atTop N₀] with n hPm hn
  set M := n / 2
  set m := mOf n
  set k := Nat.floor ((r' : ℝ) * n)
  set km := Nat.floor ((r : ℝ) * m)
  have hMpos : 0 < M := by
    have : (4 : ℝ) < (N₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN₀
    have : 4 < N₀ := by exact_mod_cast this
    omega
  have h2M_le : M * 2 ≤ n := Nat.div_mul_le_self n 2
  have hm_le_M : m ≤ M := by
    have : c * (M : ℝ) ≤ (M : ℝ) := by nlinarith
    exact Nat.floor_le_of_le this
  have hk_le_km : k ≤ km := by
    have hNbig : (2 + (r : ℝ) * (1 + c)) / ((r : ℝ) * (c / 2) - (r' : ℝ)) < (n : ℝ) :=
      (lt_of_le_of_lt (le_max_right _ _) hN₀).trans_le (Nat.cast_le.mpr hn)
    have hmul : 2 + (r : ℝ) * (1 + c) < ((r : ℝ) * (c / 2) - (r' : ℝ)) * (n : ℝ) := by
      have h := (div_lt_iff₀ hgap).mp hNbig
      linarith
    have hMge : (n : ℝ) / 2 - 1 ≤ (M : ℝ) := by
      have : n ≤ 2 * M + 1 := by omega
      have hcast : (n : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hmge : c * (M : ℝ) - 1 < (m : ℝ) := by
      have := Nat.lt_floor_add_one (c * (M : ℝ)); linarith
    have hk_le : (k : ℝ) ≤ (r' : ℝ) * n := Nat.floor_le (by positivity)
    have hkm_gt : (r : ℝ) * (m : ℝ) - 1 < (km : ℝ) := by
      have := Nat.lt_floor_add_one ((r : ℝ) * (m : ℝ)); linarith
    have hrm_gt : (r : ℝ) * (c * ((n : ℝ) / 2 - 1) - 1) < (r : ℝ) * (m : ℝ) :=
      mul_lt_mul_of_pos_left (by nlinarith) hrpos
    have hlt : (k : ℝ) < (km : ℝ) := by linarith
    exact_mod_cast hlt.le
  obtain ⟨Ψ, hLOCC, hΨeq⟩ := hPm
  obtain ⟨H, hHTP, rfl⟩ := isFiniteRoundLOCC_iff.mp hLOCC
  have hHmap : (H.toSeparableOperation KrausGate.ev).map = Λ m :=
    LinearMap.ext fun X ↦ (H.toSeparableOperation_map KrausGate.ev X).trans (hΨeq X).symm
  let cPre := keepPrefixCopiesCircuit (A ⊕ C) (B ⊕ D) h2M_le
  let cGroup := bipartiteReindexCircuit
    (flattenCopiesEquiv M 2 (A ⊕ C)) (flattenCopiesEquiv M 2 (B ⊕ D))
  let Lmeas := bipartiteOnsiteLayer
    (multiPairFlagMeasureKraus A C M) (multiPairFlagMeasureKraus B D M)
  let eMeas := bipartiteOnsiteIndexEquiv
    (multiPairFlagMeasureKraus A C M) (multiPairFlagMeasureKraus B D M)
  let cExtract1 := Circuit.ofLayer (bipartiteOnsiteLayer
    (flag01ExtractOrFallbackKraus A C a₀ c₀) (flag01ExtractOrFallbackKraus B D b₀ d₀))
  let cExtractM := bipartiteTensorCopies cExtract1 m
  let cKeepBell := keepPrefixCopiesCircuit (Fin 2) (Fin 2) hk_le_km
  let cAbort : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin M → Fin 2 → A ⊕ C) (Fin M → Fin 2 → B ⊕ D))
      (bipartiteBasis (Fin k → Fin 2) (Fin k → Fin 2)) :=
    Circuit.ofLayer (bipartiteOnsiteLayer
      (constPrepKraus (Fin M → Fin 2 → A ⊕ C) (Fin k → Fin 2) (fun _ ↦ 0))
      (constPrepKraus (Fin M → Fin 2 → B ⊕ D) (Fin k → Fin 2) (fun _ ↦ 0)))
  let cCont : (Circuit.ofLayer Lmeas).Index →
      Circuit (Geometry.sites Bool) KrausGate
        (bipartiteBasis (Fin M → Fin 2 → A ⊕ C) (Fin M → Fin 2 → B ⊕ D))
        (bipartiteBasis (Fin k → Fin 2) (Fin k → Fin 2)) := fun q ↦
    let b : (Fin M → Bool × Bool) × (Fin M → Bool × Bool) := eMeas q.1
    if h : b.1 = b.2 ∧ m ≤ (Finset.univ.filter fun j : Fin M ↦ b.1 j = (false, true)).card then
      let π := prefixPermOfCardGe (Finset.univ.filter fun j : Fin M ↦ b.1 j = (false, true)) h.2
      let cPerm := bipartiteReindexCircuit
        (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2 → A ⊕ C)))
        (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2 → B ⊕ D)))
      (((cPerm.comp (keepPrefixCopiesCircuit (Fin 2 → A ⊕ C) (Fin 2 → B ⊕ D) hm_le_M)).comp
        cExtractM).comp H).comp cKeepBell
    else cAbort
  let cAdapt := (Circuit.ofLayer Lmeas).append cCont
  let cFull := (cPre.comp cGroup).comp cAdapt
  have hFullTP : cFull.Forall KrausGate.ev KrausFamily.IsTP := by
    refine ((forall_isTP_keepPrefixCopiesCircuit _ _ h2M_le).comp _
      (forall_isTP_bipartiteReindexCircuit _ _)).comp _ ?_
    have hLmeasTP : (Circuit.ofLayer Lmeas).Forall KrausGate.ev KrausFamily.IsTP :=
      ⟨forall_isTP_bipartiteOnsiteLayer (isTP_multiPairFlagMeasureKraus A C M)
        (isTP_multiPairFlagMeasureKraus B D M), fun _ ↦ trivial⟩
    refine hLmeasTP.append KrausGate.ev fun q ↦ ?_
    dsimp only [cCont]
    split_ifs
    · have hExt1TP : cExtract1.Forall KrausGate.ev KrausFamily.IsTP :=
        ⟨forall_isTP_bipartiteOnsiteLayer (isTP_flag01ExtractOrFallbackKraus A C a₀ c₀)
          (isTP_flag01ExtractOrFallbackKraus B D b₀ d₀), fun _ ↦ trivial⟩
      refine ((((forall_isTP_bipartiteReindexCircuit _ _).comp _
        (forall_isTP_keepPrefixCopiesCircuit _ _ hm_le_M)).comp _
        (forall_isTP_bipartiteTensorCopies hExt1TP m)).comp _
        hHTP).comp _ (forall_isTP_keepPrefixCopiesCircuit _ _ hk_le_km)
    · exact ⟨forall_isTP_bipartiteOnsiteLayer (isTP_constPrepKraus _ _ _)
        (isTP_constPrepKraus _ _ _), fun _ ↦ trivial⟩
  have hpre :
      ((cPre.comp cGroup).toSeparableOperation KrausGate.ev).map
          (bipartiteCopies n (flaggedHalf ρ σ)) =
        bipartiteCopies M (bipartiteCopies 2 (flaggedHalf ρ σ)) := by
    rw [toSeparableOperation_map_comp,
      toSeparableOperation_map_keepPrefixCopiesCircuit h2M_le (trace_flaggedHalf ρ σ hρtr hσtr),
      toSeparableOperation_map_bipartiteReindexCircuit, bipartiteCopies_mul_eq_submatrix]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply]
  set goodSet := Finset.univ.filter fun b : Fin M → Bool × Bool ↦
    m ≤ (Finset.univ.filter fun j : Fin M ↦ b j = (false, true)).card
  set badSet := Finset.univ.filter fun b : Fin M → Bool × Bool ↦
    ¬(m ≤ (Finset.univ.filter fun j : Fin M ↦ b j = (false, true)).card)
  let outGood := (cKeepBell.toSeparableOperation KrausGate.ev).map
    (Λ m (bipartiteCopies m (bipartiteTensor ρ σ)))
  let zeroBell : Matrix ((Fin k → Fin 2) × (Fin k → Fin 2))
      ((Fin k → Fin 2) × (Fin k → Fin 2)) ℂ :=
    Matrix.single (fun _ ↦ 0, fun _ ↦ 0) (fun _ ↦ 0, fun _ ↦ 0) 1
  have hfull_eq :
      (cFull.toSeparableOperation KrausGate.ev).map (bipartiteCopies n (flaggedHalf ρ σ)) =
        (((goodSet.card : ℂ) / (4 : ℂ) ^ M) • outGood) +
          (((badSet.card : ℂ) / (4 : ℂ) ^ M) • zeroBell) := by
    rw [toSeparableOperation_map_comp, hpre, toSeparableOperation_map_append]
    change (∑ q : Σ i : Lmeas.Index, Unit, _) = _
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_unique]
    rw [← eMeas.symm.sum_comp, Fintype.sum_prod_type]
    have hbranch_eval : ∀ (bA bB : Fin M → Bool × Bool),
        ((cCont ⟨eMeas.symm (bA, bB), ()⟩).toSeparableOperation KrausGate.ev).map
          (((Circuit.ofLayer Lmeas).partyKraus KrausGate.ev ⟨eMeas.symm (bA, bB), ()⟩ false ⊗ₖ
            (Circuit.ofLayer Lmeas).partyKraus KrausGate.ev ⟨eMeas.symm (bA, bB), ()⟩ true) *
            bipartiteCopies M (bipartiteCopies 2 (flaggedHalf ρ σ)) *
            ((Circuit.ofLayer Lmeas).partyKraus KrausGate.ev ⟨eMeas.symm (bA, bB), ()⟩ false ⊗ₖ
              (Circuit.ofLayer Lmeas).partyKraus KrausGate.ev ⟨eMeas.symm (bA, bB), ()⟩ true)ᴴ) =
        if bA = bB then
          if m ≤ (Finset.univ.filter fun j : Fin M ↦ bA j = (false, true)).card then
            ((1 / 4 : ℂ) ^ M) • outGood
          else ((1 / 4 : ℂ) ^ M) • zeroBell
        else 0 := by
      intro bA bB
      have hA : ((Circuit.ofLayer Lmeas).partyKraus KrausGate.ev
          ⟨eMeas.symm (bA, bB), ()⟩ false :
            Matrix (Fin M → Fin 2 → A ⊕ C) (Fin M → Fin 2 → A ⊕ C) ℂ) =
          multiPairFlagProj A C M bA := by
        change (1 : Matrix _ _ ℂ) * Lmeas.siteKraus KrausGate.ev (eMeas.symm (bA, bB)) false = _
        rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_false]
        exact congrArg (multiPairFlagMeasureKraus A C M).op
          (congrArg Prod.fst (eMeas.apply_symm_apply (bA, bB)))
      have hB : ((Circuit.ofLayer Lmeas).partyKraus KrausGate.ev
          ⟨eMeas.symm (bA, bB), ()⟩ true :
            Matrix (Fin M → Fin 2 → B ⊕ D) (Fin M → Fin 2 → B ⊕ D) ℂ) =
          multiPairFlagProj B D M bB := by
        change (1 : Matrix _ _ ℂ) * Lmeas.siteKraus KrausGate.ev (eMeas.symm (bA, bB)) true = _
        rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_true]
        exact congrArg (multiPairFlagMeasureKraus B D M).op
          (congrArg Prod.snd (eMeas.apply_symm_apply (bA, bB)))
      rw [hA, hB, multiPairFlagProj_sandwich_flaggedHalf]
      by_cases hEq : bA = bB
      · subst hEq
        simp only [↓reduceIte, cCont, Equiv.apply_symm_apply, true_and]
        by_cases hcard : m ≤ (Finset.univ.filter fun j : Fin M ↦ bA j = (false, true)).card
        · simp only [hcard, ↓reduceDIte, ↓reduceIte]
          have hπ : ∀ i : Fin m,
              bA (prefixPermOfCardGe (Finset.univ.filter fun j : Fin M ↦ bA j = (false, true))
                hcard (Fin.castLE hm_le_M i)) = (false, true) :=
            fun i ↦ (Finset.mem_filter.mp (prefixPermOfCardGe_mem _ hcard i)).2
          have hkeep := keepPrefixCopies_permute_pairFlagBranch hρtr hσtr hm_le_M bA _ hπ
          rw [toSeparableOperation_map_comp, toSeparableOperation_map_comp,
            toSeparableOperation_map_comp, hkeep, map_smul,
            toSeparableOperation_map_bipartiteTensorCopies]
          have hbranch01 :
              (cExtract1.toSeparableOperation KrausGate.ev).map
                (pairFlagBranch ρ σ (false, true) (false, true)) =
                (1 / 4 : ℂ) • bipartiteTensor ρ σ :=
            toSeparableOperation_map_flag01ExtractOrFallback_branch01 a₀ b₀ c₀ d₀ ρ σ
          rw [hbranch01]
          have hsmul_copies :
              bipartiteCopies m ((1 / 4 : ℂ) • bipartiteTensor ρ σ) =
                ((1 / 4 : ℂ) ^ m) • bipartiteCopies m (bipartiteTensor ρ σ) := by
            ext ⟨a, b⟩ ⟨a', b'⟩
            simp [bipartiteCopies_apply, Finset.prod_mul_distrib]
          simp only [hHmap, hsmul_copies, map_smul, smul_smul, ← pow_add,
            Nat.sub_add_cancel hm_le_M, outGood]
        · simp only [hcard, ↓reduceDIte, ↓reduceIte, cAbort]
          rw [toSeparableOperation_map_bipartiteConstPrep, trace_bipartitePiProd]
          have htr : (∏ j : Fin M, (pairFlagBranch ρ σ (bA j) (bA j)).trace) =
              (1 / 4 : ℂ) ^ M := by
            simp [pairFlagBranch, trace_twoCopyFlagProj_sandwich_flaggedHalf hρtr hσtr]
          rw [htr]
      · simp only [hEq, ↓reduceIte, cCont, Equiv.apply_symm_apply, false_and, ↓reduceDIte]
        have hzero : (bipartitePiProd fun j ↦ pairFlagBranch ρ σ (bA j) (bB j)) = 0 := by
          obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hEq
          ext ⟨fA, fB⟩ ⟨gA, gB⟩
          simp only [bipartitePiProd, Matrix.of_apply, Matrix.zero_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          have hz := twoCopyFlagProj_sandwich_flaggedHalf_eq_zero_of_ne ρ σ hj₀
          exact congrFun (congrFun hz _) _
        rw [hzero, map_zero]
    refine (Finset.sum_congr rfl fun bA _ ↦
      Finset.sum_congr rfl fun bB _ ↦ hbranch_eval bA bB).trans ?_
    change (∑ bA : Fin M → Bool × Bool, ∑ bB : Fin M → Bool × Bool,
        if bA = bB then
          if m ≤ (Finset.univ.filter fun j : Fin M ↦ bA j = (false, true)).card then
            ((1 / 4 : ℂ) ^ M) • outGood
          else ((1 / 4 : ℂ) ^ M) • zeroBell
        else 0) = _
    have hdiag_sum :
        (∑ bA : Fin M → Bool × Bool, ∑ bB : Fin M → Bool × Bool,
          if bA = bB then
            if m ≤ (Finset.univ.filter fun j : Fin M ↦ bA j = (false, true)).card then
              ((1 / 4 : ℂ) ^ M) • outGood
            else ((1 / 4 : ℂ) ^ M) • zeroBell
          else 0) =
        ∑ b : Fin M → Bool × Bool,
          if m ≤ (Finset.univ.filter fun j : Fin M ↦ b j = (false, true)).card then
            ((1 / 4 : ℂ) ^ M) • outGood
          else ((1 / 4 : ℂ) ^ M) • zeroBell := by
      refine Finset.sum_congr rfl fun b _ ↦ by simp
    rw [hdiag_sum, Finset.sum_ite]
    simp only [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, one_div, inv_pow,
      ← div_eq_mul_inv]
    rfl
  have hcard_sum : (goodSet.card : ℝ) + (badSet.card : ℝ) = (4 : ℝ) ^ M := by
    have hnat : goodSet.card + badSet.card = Fintype.card (Fin M → Bool × Bool) := by
      simpa [goodSet, badSet] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin M → Bool × Bool)))
        (p := fun b : Fin M → Bool × Bool ↦
          m ≤ (Finset.univ.filter fun j : Fin M ↦ b j = (false, true)).card)
    have h4 : Fintype.card (Fin M → Bool × Bool) = 4 ^ M := by
      simp
    exact_mod_cast hnat.trans h4
  have hp_sum : ((goodSet.card : ℂ) / (4 : ℂ) ^ M) + ((badSet.card : ℂ) / (4 : ℂ) ^ M) = 1 := by
    have h4ne : ((4 : ℂ) ^ M) ≠ 0 := by positivity
    rw [← add_div, div_eq_one_iff_eq h4ne]
    exact_mod_cast hcard_sum
  have hdiff :
      (cFull.toSeparableOperation KrausGate.ev).map (bipartiteCopies n (flaggedHalf ρ σ)) -
          bellPairTarget k =
        (((goodSet.card : ℂ) / (4 : ℂ) ^ M) • (outGood - bellPairTarget k)) +
          (((badSet.card : ℂ) / (4 : ℂ) ^ M) • (zeroBell - bellPairTarget k)) := by
    rw [hfull_eq]
    have hbell : bellPairTarget k =
        (((goodSet.card : ℂ) / (4 : ℂ) ^ M) • bellPairTarget k) +
          (((badSet.card : ℂ) / (4 : ℂ) ^ M) • bellPairTarget k) := by
      rw [← add_smul, hp_sum, one_smul]
    conv_lhs => rhs; rw [hbell]
    rw [smul_sub, smul_sub]
    abel
  have hpgood_le : ‖(goodSet.card : ℂ) / (4 : ℂ) ^ M‖ ≤ 1 := by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ M := by positivity
    rw [norm_div, Complex.norm_natCast, norm_pow, Complex.norm_ofNat, div_le_one h4pos]
    linarith [show (0 : ℝ) ≤ (badSet.card : ℝ) from Nat.cast_nonneg _]
  have hpbad_eq : ‖(badSet.card : ℂ) / (4 : ℂ) ^ M‖ = (badSet.card : ℝ) / (4 : ℝ) ^ M := by
    rw [norm_div, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
  have hbad_le : (badSet.card : ℝ) / (4 : ℝ) ^ M ≤ (3 / 16 : ℝ) / ((M : ℝ) * (1 / 4 - c) ^ 2) := by
    have hsub : badSet ⊆ Finset.univ.filter (fun b : Fin M → Bool × Bool ↦
        ((Finset.univ.filter fun j : Fin M ↦ b j = (false, true)).card : ℝ) < c * M) := by
      intro b hb
      have hnot : ¬(m ≤ (Finset.univ.filter fun j : Fin M ↦ b j = (false, true)).card) :=
        (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      push Not at hge
      exact hnot (Nat.floor_le_of_le hge)
    have hcard_le : (badSet.card : ℝ) ≤ ((Finset.univ.filter fun b : Fin M → Bool × Bool ↦
        ((Finset.univ.filter fun j : Fin M ↦ b j = (false, true)).card : ℝ) < c * M).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact (div_le_div_of_nonneg_right hcard_le (by positivity)).trans
      (uniform_flag01_tail_le hMpos hc_lt)
  have hzero_dist : Matrix.rectangularTraceNorm (zeroBell - bellPairTarget k) ≤ 2 := by
    have hzb_psd : zeroBell.PosSemidef := by
      have hvec : zeroBell =
          Matrix.vecMulVec (Pi.single (fun _ ↦ (0 : Fin 2), fun _ ↦ (0 : Fin 2)) (1 : ℂ))
            (star (Pi.single (fun _ ↦ (0 : Fin 2), fun _ ↦ (0 : Fin 2)) (1 : ℂ))) := by
        ext p q
        by_cases hp : p = (fun _ ↦ 0, fun _ ↦ 0) <;> by_cases hq : q = (fun _ ↦ 0, fun _ ↦ 0) <;>
          simp [zeroBell, Matrix.vecMulVec_apply, hp, hq, eq_comm]
      rw [hvec]; exact Matrix.posSemidef_vecMulVec_self_star _
    have hzb_norm : Matrix.rectangularTraceNorm zeroBell = 1 := by
      rw [Matrix.rectangularTraceNorm_eq_re_trace_of_posSemidef hzb_psd]
      simp [zeroBell]
    have hbt_norm : Matrix.rectangularTraceNorm (bellPairTarget k) = 1 := by
      dsimp only [bellPairTarget]
      rw [Matrix.rectangularTraceNorm_eq_re_trace_of_posSemidef
        (bipartiteCopies_posSemidef k (Matrix.omegaProj_posSemidef 2)),
        trace_bipartiteCopies_eq_one k (Matrix.trace_omegaProj (d := 2) (by decide)),
        Complex.one_re]
    have hneg_norm : Matrix.rectangularTraceNorm (-bellPairTarget k) =
        Matrix.rectangularTraceNorm (bellPairTarget k) := by
      rw [← neg_one_smul ℂ, Matrix.rectangularTraceNorm_smul]
      simp
    calc Matrix.rectangularTraceNorm (zeroBell - bellPairTarget k)
        = Matrix.rectangularTraceNorm (zeroBell + (-bellPairTarget k)) := by rw [sub_eq_add_neg]
      _ ≤ Matrix.rectangularTraceNorm zeroBell + Matrix.rectangularTraceNorm (-bellPairTarget k) :=
        Matrix.rectangularTraceNorm_add_le _ _
      _ = 2 := by rw [hneg_norm, hzb_norm, hbt_norm]; norm_num
  have hgood_dist :
      Matrix.rectangularTraceNorm (outGood - bellPairTarget k) ≤
        Matrix.rectangularTraceNorm
          (Λ m (bipartiteCopies m (bipartiteTensor ρ σ)) - bellPairTarget km) := by
    have hkeep_bell :
        (cKeepBell.toSeparableOperation KrausGate.ev).map (bellPairTarget km) =
          bellPairTarget k :=
      toSeparableOperation_map_keepPrefixCopiesCircuit hk_le_km
        (Matrix.trace_omegaProj (d := 2) (by decide))
    dsimp only [outGood]
    rw [← hkeep_bell, ← map_sub]
    exact (cKeepBell.isTP_toSeparableOperation KrausGate.ev
      (forall_isTP_keepPrefixCopiesCircuit (Fin 2) (Fin 2) hk_le_km)).rectangularTraceNorm_map_le _
  have htotal_dist :
      Matrix.rectangularTraceNorm
          ((cFull.toSeparableOperation KrausGate.ev).map (bipartiteCopies n (flaggedHalf ρ σ)) -
            bellPairTarget k) ≤
        Matrix.rectangularTraceNorm
          (Λ m (bipartiteCopies m (bipartiteTensor ρ σ)) - bellPairTarget km) +
        (3 / 8 : ℝ) / ((M : ℝ) * (1 / 4 - c) ^ 2) := by
    rw [hdiff]
    calc Matrix.rectangularTraceNorm
            ((((goodSet.card : ℂ) / (4 : ℂ) ^ M) • (outGood - bellPairTarget k)) +
              (((badSet.card : ℂ) / (4 : ℂ) ^ M) • (zeroBell - bellPairTarget k)))
        ≤ Matrix.rectangularTraceNorm
            (((goodSet.card : ℂ) / (4 : ℂ) ^ M) • (outGood - bellPairTarget k)) +
          Matrix.rectangularTraceNorm
            (((badSet.card : ℂ) / (4 : ℂ) ^ M) • (zeroBell - bellPairTarget k)) :=
          Matrix.rectangularTraceNorm_add_le _ _
      _ = ‖(goodSet.card : ℂ) / (4 : ℂ) ^ M‖ *
            Matrix.rectangularTraceNorm (outGood - bellPairTarget k) +
          ‖(badSet.card : ℂ) / (4 : ℂ) ^ M‖ *
            Matrix.rectangularTraceNorm (zeroBell - bellPairTarget k) := by
          rw [Matrix.rectangularTraceNorm_smul, Matrix.rectangularTraceNorm_smul]
      _ ≤ 1 * Matrix.rectangularTraceNorm
            (Λ m (bipartiteCopies m (bipartiteTensor ρ σ)) - bellPairTarget km) +
          ((3 / 16 : ℝ) / ((M : ℝ) * (1 / 4 - c) ^ 2)) * 2 := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hpgood_le hgood_dist (Matrix.rectangularTraceNorm_nonneg _) zero_le_one
          · rw [hpbad_eq]
            exact mul_le_mul hbad_le hzero_dist (Matrix.rectangularTraceNorm_nonneg _)
              (by positivity)
      _ = _ := by ring
  have hmin := minDistillationError_le_of_mem IsBipartiteFiniteRoundLOCC (flaggedHalf ρ σ)
    (n := n) (k := k) (isBipartiteFiniteRoundLOCC_toSeparableOperation cFull hFullTP)
  exact hmin.trans (ENNReal.ofReal_le_ofReal htotal_dist)

/-- **Quantitative `1 / 8` distillable-entanglement lower bound from two-copy flag-01 extraction:**
`(1 / 8) * E_D^{LOCC_ℕ}(ρ ⊠ σ) ≤ E_D^{LOCC_ℕ}(flaggedHalf ρ σ)`. -/
theorem eighth_mul_distillableEntanglement_bipartiteTensor_le_flaggedHalf
    {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {ρ : Matrix (A × B) (A × B) ℂ} {σ : Matrix (C × D) (C × D) ℂ}
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    (1 / 8 : ℝ≥0∞) *
        distillableEntanglement IsBipartiteFiniteRoundLOCC (bipartiteTensor ρ σ) ≤
      distillableEntanglement IsBipartiteFiniteRoundLOCC (flaggedHalf ρ σ) := by
  let S : Set ℝ≥0∞ := {x | ∃ r : ℝ≥0, (r : ℝ≥0∞) = x ∧
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC (bipartiteTensor ρ σ) r}
  change (1 / 8 : ℝ≥0∞) * sSup S ≤ _
  rw [ENNReal.mul_sSup]
  refine iSup₂_le ?_
  rintro _ ⟨r, rfl, hr⟩
  have h18 : (1 / 8 : ℝ≥0∞) * (r : ℝ≥0∞) = ((r / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [show (1 / 8 : ℝ≥0∞) = ((1 / 8 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_mul]
    congr 1; ring
  rw [h18]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0; simp
  · set r8 : ℝ≥0 := r / 8
    have hr8pos : 0 < r8 := div_pos (pos_iff_ne_zero.mpr hr0) (by norm_num)
    set δ : ℝ≥0 := min (r8 / 2) (ε / 2)
    have hδpos : 0 < δ := lt_min (half_pos hr8pos) (half_pos hε)
    have hδlt : δ < r8 := (min_le_left _ _).trans_lt (half_lt_self hr8pos)
    set r' : ℝ≥0 := r8 - δ
    have hr'lt : (r' : ℝ) < (r : ℝ) / 8 := by
      have : r' < r8 := tsub_lt_self hr8pos hδpos
      exact_mod_cast this
    have hach := isAchievableDistillationRate_flaggedHalf_of_bipartiteTensor
      hρtr hσtr hr'lt hr
    have hle : (r' : ℝ≥0∞) ≤ distillableEntanglement IsBipartiteFiniteRoundLOCC (flaggedHalf ρ σ) :=
      le_distillableEntanglement_of_achievable hach
    have hδle : (δ : ℝ≥0∞) ≤ (ε : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr ((min_le_right _ _).trans (half_le_self bot_le))
    have hadd : (r8 : ℝ≥0∞) = (r' : ℝ≥0∞) + (δ : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, tsub_add_cancel_of_le hδlt.le]
    rw [hadd]
    exact add_le_add hle hδle

end Flag01RateTransfer

section ConcreteInstances

/-- Concrete unconditional flag-01 instance: `flaggedHalf (omegaProj 2) (omegaProj 2)` achieves
rate `1 / 8` under `IsBipartiteFiniteRoundLOCC` via the two-copy flag-01 extraction circuit. -/
theorem isAchievableDistillationRate_flaggedHalf_omegaProj_two :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
      (flaggedHalf (Matrix.omegaProj 2) (Matrix.omegaProj 2)) (1 / 8 : ℝ≥0) := by
  have h15 : IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
      (bipartiteTensor (Matrix.omegaProj 2) (Matrix.omegaProj 2)) (3 / 2 : ℝ≥0) :=
    isAchievableDistillationRate_bipartiteTensor_omegaProj_two (by norm_num)
  exact isAchievableDistillationRate_flaggedHalf_of_bipartiteTensor
    (Matrix.trace_omegaProj (d := 2) (by decide))
    (Matrix.trace_omegaProj (d := 2) (by decide))
    (by norm_num) h15

private theorem isFiniteCopyUndistillable_flagLeft {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hundist : IsFiniteCopyUndistillable ρ) :
    IsFiniteCopyUndistillable (flagLeft (C := C) (D := D) ρ) := by
  classical
  rw [isFiniteCopyUndistillable_iff_not_isFiniteCopyDistillable]
  rintro ⟨K, hKdist⟩
  have hKpos : 0 < K := hKdist.1
  have hLpsd : (flagLeft (C := C) (D := D) ρ).PosSemidef := flagLeft_posSemidef hρ
  obtain ⟨_, KA, KB, hgt⟩ :=
    (isNDistillable_iff_exists_localFilter_bellOverlap_gt_half_trace K hLpsd.1).mp hKdist
  let embA : Matrix (A ⊕ C) A ℂ := Matrix.of fun x a ↦ if x = .inl a then 1 else 0
  let embB : Matrix (B ⊕ D) B ℂ := Matrix.of fun y b ↦ if y = .inl b then 1 else 0
  have hflag : flagLeft (C := C) (D := D) ρ = (embA ⊗ₖ embB) * ρ * (embA ⊗ₖ embB)ᴴ := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    cases x with
    | inr c => simp [flagLeft, embA, Matrix.mul_apply, Matrix.kroneckerMap_apply]
    | inl a =>
      cases y with
      | inr d => simp [flagLeft, embB, Matrix.mul_apply, Matrix.kroneckerMap_apply]
      | inl b =>
        cases x' with
        | inr c' => simp [flagLeft, embA, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.kroneckerMap_apply]
        | inl a' =>
          cases y' with
          | inr d' => simp [flagLeft, embB, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.kroneckerMap_apply]
          | inl b' =>
            simp only [flagLeft, embA, embB, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.kroneckerMap_apply, Matrix.of_apply, Sum.inl.injEq]
            rw [Finset.sum_eq_single (a', b')]
            · rw [Finset.sum_eq_single (a, b)]
              · simp
              · rintro ⟨p, q⟩ _ hp
                by_cases h1 : a = p
                · by_cases h2 : b = q
                  · exact absurd (Prod.ext h1.symm h2.symm) hp
                  · simp [h2]
                · simp [h1]
              · simp
            · rintro ⟨p, q⟩ _ hp
              by_cases h1 : a' = p
              · by_cases h2 : b' = q
                · exact absurd (Prod.ext h1.symm h2.symm) hp
                · simp [h2]
              · simp [h1]
            · simp
  let EA : Matrix (Fin K → A ⊕ C) (Fin K → A) ℂ := Matrix.piKronecker fun _ ↦ embA
  let EB : Matrix (Fin K → B ⊕ D) (Fin K → B) ℂ := Matrix.piKronecker fun _ ↦ embB
  have hcopy : bipartiteCopies K (flagLeft (C := C) (D := D) ρ) =
      (EA ⊗ₖ EB) * bipartiteCopies K ρ * (EA ⊗ₖ EB)ᴴ := by
    have h1 := SeparableOperation.map_tensorCopies_bipartiteCopies K
      (SeparableOperation.single embA embB) ρ
    simpa only [EA, EB, hflag, SeparableOperation.map_apply, SeparableOperation.tensorCopies,
      SeparableOperation.single, Finset.univ_unique, Finset.sum_singleton] using h1.symm
  have hdistK : IsNDistillable K ρ := by
    rw [isNDistillable_iff_exists_localFilter_bellOverlap_gt_half_trace K hρ.1]
    refine ⟨hKpos, KA * EA, KB * EB, ?_⟩
    have hmul : ((KA * EA) ⊗ₖ (KB * EB)) * bipartiteCopies K ρ * ((KA * EA) ⊗ₖ (KB * EB))ᴴ =
        (KA ⊗ₖ KB) * bipartiteCopies K (flagLeft (C := C) (D := D) ρ) * (KA ⊗ₖ KB)ᴴ := by
      rw [hcopy, Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rwa [hmul]
  exact (isNUndistillable_iff_not_isNDistillable K ρ).mp (hundist K) hdistK

private theorem partialTransposeFst_flagRight_posSemidef {A B C D : Type}
    [Finite A] [Finite B] [Finite C] [Finite D]
    {σ : Matrix (C × D) (C × D) ℂ} (hppt : (Matrix.partialTransposeFst σ).PosSemidef) :
    (Matrix.partialTransposeFst (flagRight (A := A) (B := B) σ)).PosSemidef := by
  have heq : Matrix.partialTransposeFst (flagRight (A := A) (B := B) σ) =
      flagRight (A := A) (B := B) (Matrix.partialTransposeFst σ) := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    cases x <;> cases y <;> cases x' <;> cases y' <;>
      simp [Matrix.partialTransposeFst_apply, flagRight]
  rw [heq]
  exact flagRight_posSemidef hppt

/-- **Discharging `sum_distillableEntanglement_lt_tensor_of_eq_zero_of_achievable` and
`flaggedHalf` nonconvexity via the two-copy flag-01 LOCC protocol.**
Given any NPT finite-copy undistillable density matrix `ρ` and any `N > 0`, there exist a PPT
entangled partner `σ` and a strictly positive rate `r > 0` achievable on
`bipartiteTensor (bipartiteCopies N ρ) σ` under `IsBipartiteFiniteRoundLOCC` (hence under every
`P ≥ IsBipartiteFiniteRoundLOCC`). Feeding this rate into
`sum_distillableEntanglement_lt_tensor_of_eq_zero_of_achievable` yields strict superadditivity,
while the flag-01 extraction rate-transfer theorem yields `r / 16 > 0` achievable on
`flaggedHalf (bipartiteCopies N ρ) σ` even though `flagLeft (bipartiteCopies N ρ)` and
`flagRight σ` both have zero distillable entanglement across all `LOCC_ℕ ≤ P ≤ cl(SEP)`. -/
theorem exists_ppt_flagSelection_superadditive_and_nonconvex_of_npt_undistillable
    {dA dB N : ℕ} (hN : 0 < N)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hnppt : ¬ Matrix.IsPPT ρ) (hundist : IsFiniteCopyUndistillable ρ) :
    ∃ (dC dD : ℕ) (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ) (r : ℝ≥0),
      σ.PosSemidef ∧ σ.trace = 1 ∧ Matrix.IsPPT σ ∧ ¬ Matrix.IsSeparable σ ∧ 0 < r ∧
      IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
        (bipartiteTensor (bipartiteCopies N ρ) σ) r ∧
      IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
        (flaggedHalf (bipartiteCopies N ρ) σ) (r / 16) ∧
      ∀ {P : BipartiteProtocolClass},
        ClassLe IsBipartiteFiniteRoundLOCC P →
        ClassLe P IsSeparableTPChannelClosure →
        distillableEntanglement P (bipartiteCopies N ρ) + distillableEntanglement P σ <
          distillableEntanglement P (bipartiteTensor (bipartiteCopies N ρ) σ) ∧
        distillableEntanglement P
          (flagLeft (C := Fin dC) (D := Fin dD) (bipartiteCopies N ρ)) = 0 ∧
        distillableEntanglement P
          (flagRight (A := Fin N → Fin dA) (B := Fin N → Fin dB) σ) = 0 ∧
        0 < distillableEntanglement P (flaggedHalf (bipartiteCopies N ρ) σ) := by
  obtain ⟨dC, dD, σ, hσpsd, hσtr, hσppt, hσent, hAll⟩ :=
    exists_ppt_entangled_distillableEntanglement_superadditive_of_npt_undistillable
      hN hρ hρtr hnppt hundist
  have hLOCC_pos :
      0 < distillableEntanglement IsBipartiteFiniteRoundLOCC
        (bipartiteTensor (bipartiteCopies N ρ) σ) :=
    (hAll (fun h ↦ h) (fun h ↦ classLe_isBipartiteLOCCClosure_isSeparableTPChannelClosure
      (classLe_isBipartiteFiniteRoundLOCC_isBipartiteLOCCClosure h))).2.2.1
  obtain ⟨r, hrpos, hr_ach⟩ := distillableEntanglement_pos_iff.mp hLOCC_pos
  have hρN_psd : (bipartiteCopies N ρ).PosSemidef := bipartiteCopies_posSemidef N hρ
  have hρN_tr : (bipartiteCopies N ρ).trace = 1 := trace_bipartiteCopies_eq_one N hρtr
  have hflag_ach :
      IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
        (flaggedHalf (bipartiteCopies N ρ) σ) (r / 16) := by
    refine isAchievableDistillationRate_flaggedHalf_of_bipartiteTensor
      hρN_tr hσtr ?_ hr_ach
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    push_cast; linarith
  refine ⟨dC, dD, σ, r, hσpsd, hσtr, hσppt, hσent, hrpos, hr_ach, hflag_ach, fun {P} hlo hhi ↦ ?_⟩
  have h0_ρN : distillableEntanglement P (bipartiteCopies N ρ) = 0 := (hAll hlo hhi).1
  have h0_σ : distillableEntanglement P σ = 0 := (hAll hlo hhi).2.1
  have hach_P : IsAchievableDistillationRate P (bipartiteTensor (bipartiteCopies N ρ) σ) r := by
    obtain ⟨Λ, hΛP, hΛerr⟩ := hr_ach
    exact ⟨Λ, hΛP.mono fun _ h ↦ hlo h, hΛerr⟩
  have hsuper :=
    sum_distillableEntanglement_lt_tensor_of_eq_zero_of_achievable h0_ρN h0_σ hrpos hach_P
  have h0_left :
      distillableEntanglement P
        (flagLeft (C := Fin dC) (D := Fin dD) (bipartiteCopies N ρ)) = 0 :=
    distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable hhi
      (flagLeft_posSemidef hρN_psd) (by rw [trace_flagLeft, hρN_tr])
      (isFiniteCopyUndistillable_flagLeft hρN_psd
        (isFiniteCopyUndistillable_bipartiteCopies N hρ hundist))
  have h0_right :
      distillableEntanglement P
        (flagRight (A := Fin N → Fin dA) (B := Fin N → Fin dB) σ) = 0 :=
    distillableEntanglement_eq_zero_of_partialTransposeFst_posSemidef hhi
      (flagRight_posSemidef hσpsd) (by rw [trace_flagRight, hσtr])
      (partialTransposeFst_flagRight_posSemidef hσppt)
  have hflag_pos : 0 < distillableEntanglement P (flaggedHalf (bipartiteCopies N ρ) σ) := by
    have hr16 : (0 : ℝ≥0) < r / 16 := div_pos hrpos (by norm_num)
    have hach_flag_P :
        IsAchievableDistillationRate P (flaggedHalf (bipartiteCopies N ρ) σ) (r / 16) := by
      obtain ⟨Λ, hΛP, hΛerr⟩ := hflag_ach
      exact ⟨Λ, hΛP.mono fun _ h ↦ hlo h, hΛerr⟩
    exact distillableEntanglement_pos_iff.mpr ⟨r / 16, hr16, hach_flag_P⟩
  exact ⟨hsuper, h0_left, h0_right, hflag_pos⟩

end ConcreteInstances

end QuantumCircuit
