/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Circuit.Model.DistillationNonadditivity
import QICLean.Circuit.Model.FlagSelectionCircuit

/-!
# Parallel finite-round LOCC distillation rate transfer

This module builds reusable bipartite finite-round LOCC combinators
(`discardRightBipartiteCircuit`, `keepPrefixCopiesCircuit`) and proves parallel
rate transfer under `IsBipartiteFiniteRoundLOCC`:

* `QuantumCircuit.isAchievableDistillationRate_zero_isBipartiteFiniteRoundLOCC`
  — rate `0` is achievable for every unit-trace bipartite state under
  `IsBipartiteFiniteRoundLOCC`.
* `QuantumCircuit.isAchievableDistillationRate_bipartiteTensor_of_lt_add` — if
  `ρ` achieves rate `r₁` and `σ` achieves rate `r₂` under
  `IsBipartiteFiniteRoundLOCC`, then every rate `r' < r₁ + r₂` is achievable
  for `bipartiteTensor ρ σ` under `IsBipartiteFiniteRoundLOCC`.
* `QuantumCircuit.add_le_distillableEntanglement_bipartiteTensor` —
  superadditivity `E_D(ρ) + E_D(σ) ≤ E_D(bipartiteTensor ρ σ)` under
  `IsBipartiteFiniteRoundLOCC`.
* `QuantumCircuit.isAchievableDistillationRate_one_isBipartiteFiniteRoundLOCC_omegaProj_two`
  and `QuantumCircuit.isAchievableDistillationRate_bipartiteTensor_omegaProj_two`
  — concrete unconditional finite-round LOCC Bell-pair instances.

## Main definitions

* `QuantumCircuit.discardRightBipartiteCircuit` — trace-preserving local
  partial-trace circuit discarding right-hand registers `C` and `D`.
* `QuantumCircuit.splitAddCopiesEquiv` — equivalence splitting `Fin (k + rem) → X`
  into `(Fin k → X) × (Fin rem → X)`.
* `QuantumCircuit.keepPrefixCopiesCircuit` — finite-round LOCC circuit keeping
  the first `k ≤ n` party-major copies and tracing out the rest.

## Main results

* `QuantumCircuit.forall_isTP_discardRightBipartiteCircuit`,
  `QuantumCircuit.toSeparableOperation_map_discardRightBipartiteCircuit`,
  `QuantumCircuit.forall_isTP_keepPrefixCopiesCircuit`,
  `QuantumCircuit.toSeparableOperation_map_keepPrefixCopiesCircuit`,
  `QuantumCircuit.toSeparableOperation_map_bipartiteTensorRight` — trace
  preservation and channel identities for bipartite copy-management circuits.
* `QuantumCircuit.isAchievableDistillationRate_zero_isBipartiteFiniteRoundLOCC`,
  `QuantumCircuit.isAchievableDistillationRate_bipartiteTensor_of_lt_add`,
  `QuantumCircuit.add_le_distillableEntanglement_bipartiteTensor` — general
  parallel rate transfer and superadditivity under `IsBipartiteFiniteRoundLOCC`.
* `QuantumCircuit.isAchievableDistillationRate_one_isBipartiteFiniteRoundLOCC_omegaProj_two`,
  `QuantumCircuit.isAchievableDistillationRate_bipartiteTensor_omegaProj_two` —
  concrete unconditional finite-round LOCC instances on two-qubit Bell pairs.
-/

open Filter Matrix ManyBody QuantumInfo Topology
open scoped BigOperators ComplexOrder MatrixOrder Kronecker NNReal ENNReal

namespace QuantumCircuit

section CopyCombinators

/-- Trace-preserving local partial-trace circuit discarding the right-hand registers `C` and `D`. -/
def discardRightBipartiteCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (A × C) (B × D)) (bipartiteBasis A B) :=
  Circuit.ofLayer (bipartiteOnsiteLayer (KrausFamily.traceRight A C) (KrausFamily.traceRight B D))

theorem forall_isTP_discardRightBipartiteCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    (discardRightBipartiteCircuit A B C D).Forall KrausGate.ev KrausFamily.IsTP :=
  ⟨forall_isTP_bipartiteOnsiteLayer KrausFamily.isTP_traceRight KrausFamily.isTP_traceRight,
    fun _ ↦ trivial⟩

theorem toSeparableOperation_map_discardRightBipartiteCircuit {A B C D : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (σ : Matrix (A × B) (A × B) ℂ) (τ : Matrix (C × D) (C × D) ℂ) :
    ((discardRightBipartiteCircuit A B C D).toSeparableOperation KrausGate.ev).map
        (bipartiteTensor σ τ) = τ.trace • σ := by
  rw [discardRightBipartiteCircuit, toSeparableOperation_map_bipartiteOnsiteLayer]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.basisInclusion, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
    Function.Embedding.sectL_apply]
  rw [Finset.sum_eq_single ((a', c), (b', d))]
  · rw [Finset.sum_eq_single ((a, c), (b, d))]
    · simp [bipartiteTensor_apply]; ring
    · rintro ⟨⟨pA, pC⟩, ⟨pB, pD⟩⟩ _ hp
      by_cases h1 : (pA, pC) = (a, c)
      · by_cases h2 : (pB, pD) = (b, d)
        · exact absurd (Prod.ext h1 h2) hp
        · simp [h2]
      · simp [h1]
    · simp
  · rintro ⟨⟨qA, qC⟩, ⟨qB, qD⟩⟩ _ hq
    by_cases h1 : (qA, qC) = (a', c)
    · by_cases h2 : (qB, qD) = (b', d)
      · exact absurd (Prod.ext h1 h2) hq
      · simp [h2]
    · simp [h1]
  · simp

/-- Equivalence splitting `Fin (k + rem) → X` into prefix and suffix copy tuples. -/
def splitAddCopiesEquiv (k rem : ℕ) (X : Type) :
    (Fin (k + rem) → X) ≃ (Fin k → X) × (Fin rem → X) where
  toFun f := (fun i ↦ f (Fin.castAdd rem i), fun j ↦ f (Fin.natAdd k j))
  invFun p i :=
    if h : (i : ℕ) < k then p.1 ⟨i, h⟩ else p.2 ⟨i - k, by omega⟩
  left_inv f := funext fun i ↦ by
    by_cases h : (i : ℕ) < k
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    refine Prod.ext (funext fun i ↦ by simp [i.isLt]) (funext fun j ↦ ?_)
    have hnot : ¬(k + (j : ℕ) < k) := by omega
    simp [hnot]

private theorem bipartiteCopies_splitAdd {A B : Type} (k rem : ℕ)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (bipartiteCopies (k + rem) ρ).submatrix
        (Equiv.prodCongr (splitAddCopiesEquiv k rem A).symm (splitAddCopiesEquiv k rem B).symm)
        (Equiv.prodCongr (splitAddCopiesEquiv k rem A).symm (splitAddCopiesEquiv k rem B).symm) =
      bipartiteTensor (bipartiteCopies k ρ) (bipartiteCopies rem ρ) := by
  ext ⟨⟨x1A, x2A⟩, ⟨x1B, x2B⟩⟩ ⟨⟨y1A, y2A⟩, ⟨y1B, y2B⟩⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
    bipartiteCopies_apply, bipartiteTensor_apply]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ by simp [splitAddCopiesEquiv, i.isLt]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnot : ¬(k + (j : ℕ) < k) := by omega
    simp [splitAddCopiesEquiv, hnot]

/-- Finite-round LOCC circuit keeping the first `k ≤ n` party-major copies and discarding the
trailing `n - k` copies. -/
def keepPrefixCopiesCircuit (A B : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {k n : ℕ} (hkn : k ≤ n) :
    Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin n → A) (Fin n → B))
      (bipartiteBasis (Fin k → A) (Fin k → B)) :=
  let hEq : n = k + (n - k) := (Nat.add_sub_of_le hkn).symm
  let cCast := bipartiteReindexCircuit (castCopiesEquiv hEq A) (castCopiesEquiv hEq B)
  let cSplit := bipartiteReindexCircuit
    (splitAddCopiesEquiv k (n - k) A) (splitAddCopiesEquiv k (n - k) B)
  (cCast.comp cSplit).comp
    (discardRightBipartiteCircuit (Fin k → A) (Fin k → B) (Fin (n - k) → A) (Fin (n - k) → B))

theorem forall_isTP_keepPrefixCopiesCircuit (A B : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {k n : ℕ} (hkn : k ≤ n) :
    (keepPrefixCopiesCircuit A B hkn).Forall KrausGate.ev KrausFamily.IsTP :=
  ((forall_isTP_bipartiteReindexCircuit _ _).comp _
    (forall_isTP_bipartiteReindexCircuit _ _)).comp _
    (forall_isTP_discardRightBipartiteCircuit _ _ _ _)

theorem toSeparableOperation_map_keepPrefixCopiesCircuit {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {k n : ℕ} (hkn : k ≤ n) {ρ : Matrix (A × B) (A × B) ℂ} (hρtr : ρ.trace = 1) :
    ((keepPrefixCopiesCircuit A B hkn).toSeparableOperation KrausGate.ev).map
        (bipartiteCopies n ρ) =
      bipartiteCopies k ρ := by
  have hEq : n = k + (n - k) := (Nat.add_sub_of_le hkn).symm
  dsimp only [keepPrefixCopiesCircuit]
  rw [toSeparableOperation_map_comp, toSeparableOperation_map_comp,
    toSeparableOperation_map_bipartiteReindexCircuit
      (castCopiesEquiv hEq A) (castCopiesEquiv hEq B)]
  have hcast :
      (bipartiteCopies n ρ).submatrix
        (Equiv.prodCongr (castCopiesEquiv hEq A).symm (castCopiesEquiv hEq B).symm)
        (Equiv.prodCongr (castCopiesEquiv hEq A).symm (castCopiesEquiv hEq B).symm) =
      bipartiteCopies (k + (n - k)) ρ := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
      bipartiteCopies_apply, castCopiesEquiv]
    exact (finCongr hEq).prod_comp fun i : Fin (k + (n - k)) ↦ ρ (a i, b i) (a' i, b' i)
  rw [hcast, toSeparableOperation_map_bipartiteReindexCircuit, bipartiteCopies_splitAdd,
    toSeparableOperation_map_discardRightBipartiteCircuit, trace_bipartiteCopies_eq_one _ hρtr,
    one_smul]

/-- Channel action of `bipartiteTensorRight c C D` on a party-grouped tensor product. -/
theorem toSeparableOperation_map_bipartiteTensorRight {A B Aout Bout C D : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (c : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis A B) (bipartiteBasis Aout Bout))
    (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (C × D) (C × D) ℂ) :
    ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).map (bipartiteTensor ρ σ) =
      bipartiteTensor ((c.toSeparableOperation KrausGate.ev).map ρ) σ := by
  rw [SeparableOperation.map_apply]
  have hsum :
      (∑ r : ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).Index,
        (((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).left r ⊗ₖ
          ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).right r) *
          bipartiteTensor ρ σ *
        (((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).left r ⊗ₖ
          ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).right r)ᴴ) =
      ∑ r : (bipartiteTensorRight c C D).Index,
        bipartiteTensor
          ((c.partyKraus KrausGate.ev ((bipartiteTensorRightIndexEquiv c C D) r) false ⊗ₖ
            c.partyKraus KrausGate.ev ((bipartiteTensorRightIndexEquiv c C D) r) true) * ρ *
          (c.partyKraus KrausGate.ev ((bipartiteTensorRightIndexEquiv c C D) r) false ⊗ₖ
            c.partyKraus KrausGate.ev ((bipartiteTensorRightIndexEquiv c C D) r) true)ᴴ) σ :=
    Finset.sum_congr rfl fun r _ ↦ branchMap_bipartiteTensorRight c r ρ σ
  rw [hsum, ← (bipartiteTensorRightIndexEquiv c C D).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  ext ⟨⟨a', c'⟩, ⟨b', d'⟩⟩ ⟨⟨a'', c''⟩, ⟨b'', d''⟩⟩
  simp only [Matrix.sum_apply, bipartiteTensor_apply, SeparableOperation.map_apply, Finset.sum_mul]
  rfl

end CopyCombinators

section ParallelRateTransfer

/-- Rate `0` is achievable for every unit-trace bipartite matrix under
`IsBipartiteFiniteRoundLOCC`. -/
theorem isAchievableDistillationRate_zero_isBipartiteFiniteRoundLOCC
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρtr : ρ.trace = 1) :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC ρ 0 := by
  let C : ∀ n : ℕ, Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin n → A) (Fin n → B))
      (bipartiteBasis (Fin (Nat.floor (((0 : ℝ≥0) : ℝ) * n)) → Fin 2)
        (Fin (Nat.floor (((0 : ℝ≥0) : ℝ) * n)) → Fin 2)) :=
    fun n ↦ Circuit.ofLayer (bipartiteOnsiteLayer
      (constPrepKraus (Fin n → A) _ (fun _ ↦ 0))
      (constPrepKraus (Fin n → B) _ (fun _ ↦ 0)))
  refine ⟨fun n ↦ ((C n).toSeparableOperation KrausGate.ev).map,
    Eventually.of_forall fun n ↦
      isBipartiteFiniteRoundLOCC_toSeparableOperation (C n)
        ⟨forall_isTP_bipartiteOnsiteLayer (isTP_constPrepKraus _ _ _)
          (isTP_constPrepKraus _ _ _), fun _ ↦ trivial⟩, ?_⟩
  have hzero : ∀ n : ℕ,
      Matrix.rectangularTraceNorm
        (((C n).toSeparableOperation KrausGate.ev).map (bipartiteCopies n ρ) -
          bellPairTarget (Nat.floor (((0 : ℝ≥0) : ℝ) * n))) = 0 := by
    intro n
    have hEq : ((C n).toSeparableOperation KrausGate.ev).map (bipartiteCopies n ρ) =
        bellPairTarget (Nat.floor (((0 : ℝ≥0) : ℝ) * n)) := by
      rw [toSeparableOperation_map_bipartiteConstPrep, trace_bipartiteCopies_eq_one n hρtr,
        one_smul]
      ext ⟨xA, xB⟩ ⟨yA, yB⟩
      have h0 : Nat.floor (((0 : ℝ≥0) : ℝ) * n) = 0 := by simp
      have hxA : xA = fun _ ↦ 0 := funext fun i ↦ Fin.elim0 (h0 ▸ i)
      have hxB : xB = fun _ ↦ 0 := funext fun i ↦ Fin.elim0 (h0 ▸ i)
      have hyA : yA = fun _ ↦ 0 := funext fun i ↦ Fin.elim0 (h0 ▸ i)
      have hyB : yB = fun _ ↦ 0 := funext fun i ↦ Fin.elim0 (h0 ▸ i)
      subst hxA; subst hxB; subst hyA; subst hyB
      simp only [Matrix.single_apply, bellPairTarget, bipartiteCopies_apply]
      have hemp : (Finset.univ : Finset (Fin (Nat.floor (((0 : ℝ≥0) : ℝ) * n)))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i; exact Fin.elim0 (h0 ▸ i)
      rw [hemp, Finset.prod_empty]
      simp
    rw [hEq, sub_self, Matrix.rectangularTraceNorm_zero]
  simp_rw [hzero]
  exact tendsto_const_nhds

private theorem rectangularTraceNorm_bipartiteTensor_sub_le
    {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {X₁ Y₁ : Matrix (A × B) (A × B) ℂ} {X₂ Y₂ : Matrix (C × D) (C × D) ℂ}
    (hX₁ : X₁.PosSemidef) (hX₁tr : X₁.trace = 1) (hY₂ : Y₂.PosSemidef) (hY₂tr : Y₂.trace = 1) :
    Matrix.rectangularTraceNorm (bipartiteTensor X₁ X₂ - bipartiteTensor Y₁ Y₂) ≤
      Matrix.rectangularTraceNorm (X₁ - Y₁) + Matrix.rectangularTraceNorm (X₂ - Y₂) := by
  have hsplit : bipartiteTensor X₁ X₂ - bipartiteTensor Y₁ Y₂ =
      bipartiteTensor X₁ (X₂ - Y₂) + bipartiteTensor (X₁ - Y₁) Y₂ := by
    ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
    simp [bipartiteTensor_apply]; ring
  have hnorm_bt : ∀ (U : Matrix (A × B) (A × B) ℂ) (V : Matrix (C × D) (C × D) ℂ),
      Matrix.rectangularTraceNorm (bipartiteTensor U V) =
        Matrix.rectangularTraceNorm U * Matrix.rectangularTraceNorm V := fun U V ↦ by
    have hre : bipartiteTensor U V =
        Matrix.reindex (bipartiteTensorEquiv A B C D).symm (bipartiteTensorEquiv A B C D).symm
          (U ⊗ₖ V) := by
      rw [bipartiteTensor_eq_submatrix_kronecker]; rfl
    rw [hre, Matrix.rectangularTraceNorm_reindex, Matrix.rectangularTraceNorm_kronecker]
  have htrX₁ : Matrix.rectangularTraceNorm X₁ = 1 := by
    rw [Matrix.rectangularTraceNorm_eq_re_trace_of_posSemidef hX₁, hX₁tr, Complex.one_re]
  have htrY₂ : Matrix.rectangularTraceNorm Y₂ = 1 := by
    rw [Matrix.rectangularTraceNorm_eq_re_trace_of_posSemidef hY₂, hY₂tr, Complex.one_re]
  rw [hsplit]
  calc Matrix.rectangularTraceNorm (bipartiteTensor X₁ (X₂ - Y₂) + bipartiteTensor (X₁ - Y₁) Y₂)
      ≤ Matrix.rectangularTraceNorm (bipartiteTensor X₁ (X₂ - Y₂)) +
          Matrix.rectangularTraceNorm (bipartiteTensor (X₁ - Y₁) Y₂) :=
        Matrix.rectangularTraceNorm_add_le _ _
    _ = Matrix.rectangularTraceNorm (X₁ - Y₁) + Matrix.rectangularTraceNorm (X₂ - Y₂) := by
        rw [hnorm_bt, hnorm_bt, htrX₁, htrY₂, one_mul, mul_one, add_comm]

/-- **Parallel tensor-product rate transfer under finite-round LOCC.**
If `ρ` achieves rate `r₁` and `σ` achieves rate `r₂` under `IsBipartiteFiniteRoundLOCC`, then
every rate `r' < r₁ + r₂` is achievable for `bipartiteTensor ρ σ` under
`IsBipartiteFiniteRoundLOCC`. -/
theorem isAchievableDistillationRate_bipartiteTensor_of_lt_add
    {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {ρ : Matrix (A × B) (A × B) ℂ} {σ : Matrix (C × D) (C × D) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    {r₁ r₂ r' : ℝ≥0} (hr' : r' < r₁ + r₂)
    (h1 : IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC ρ r₁)
    (h2 : IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC σ r₂) :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC (bipartiteTensor ρ σ) r' := by
  obtain ⟨Λ₁, hΛ₁P, hΛ₁err⟩ := h1
  obtain ⟨Λ₂, hΛ₂P, hΛ₂err⟩ := h2
  rw [isAchievableDistillationRate_iff_tendsto_minDistillationError]
  have hsum_tend :
      Tendsto (fun n : ℕ ↦
        ENNReal.ofReal
          (Matrix.rectangularTraceNorm
            (Λ₁ n (bipartiteCopies n ρ) - bellPairTarget (Nat.floor ((r₁ : ℝ) * n))) +
          Matrix.rectangularTraceNorm
            (Λ₂ n (bipartiteCopies n σ) - bellPairTarget (Nat.floor ((r₂ : ℝ) * n)))))
        atTop (𝓝 0) := by
    have hadd := hΛ₁err.add hΛ₂err
    rw [add_zero] at hadd
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hadd
  have hδ : (0 : ℝ) < ((r₁ : ℝ) + (r₂ : ℝ)) - (r' : ℝ) := by
    have : (r' : ℝ) < (r₁ : ℝ) + (r₂ : ℝ) := by exact_mod_cast hr'
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (((r₁ : ℝ) + (r₂ : ℝ)) - (r' : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hΛ₁P, hΛ₂P, eventually_ge_atTop N₀] with n hP1 hP2 hn
  set k₁ := Nat.floor ((r₁ : ℝ) * n)
  set k₂ := Nat.floor ((r₂ : ℝ) * n)
  set k := Nat.floor ((r' : ℝ) * n)
  have hk_le : k ≤ k₁ + k₂ := by
    have h1lt : (r₁ : ℝ) * n - 1 < (k₁ : ℝ) := by
      have := Nat.lt_floor_add_one ((r₁ : ℝ) * n); linarith
    have h2lt : (r₂ : ℝ) * n - 1 < (k₂ : ℝ) := by
      have := Nat.lt_floor_add_one ((r₂ : ℝ) * n); linarith
    have hk_bound : (k : ℝ) ≤ (r' : ℝ) * n := Nat.floor_le (by positivity)
    have hNbig : 2 < (((r₁ : ℝ) + (r₂ : ℝ)) - (r' : ℝ)) * (n : ℝ) := by
      have h1' : 2 / (((r₁ : ℝ) + (r₂ : ℝ)) - (r' : ℝ)) < (n : ℝ) :=
        hN₀.trans_le (Nat.cast_le.mpr hn)
      rwa [div_lt_iff₀ hδ, mul_comm] at h1'
    have hlt : (k : ℝ) < ((k₁ + k₂ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hlt.le
  obtain ⟨Ψ₁, hLOCC₁, hΨ₁eq⟩ := hP1
  obtain ⟨C₁, hC₁TP, rfl⟩ := isFiniteRoundLOCC_iff.mp hLOCC₁
  obtain ⟨Ψ₂, hLOCC₂, hΨ₂eq⟩ := hP2
  obtain ⟨C₂, hC₂TP, rfl⟩ := isFiniteRoundLOCC_iff.mp hLOCC₂
  have hC₁map : (C₁.toSeparableOperation KrausGate.ev).map = Λ₁ n :=
    LinearMap.ext fun X ↦ (C₁.toSeparableOperation_map KrausGate.ev X).trans (hΨ₁eq X).symm
  have hC₂map : (C₂.toSeparableOperation KrausGate.ev).map = Λ₂ n :=
    LinearMap.ext fun X ↦ (C₂.toSeparableOperation_map KrausGate.ev X).trans (hΨ₂eq X).symm
  let cUnzip := bipartiteReindexCircuit
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ A) (fun _ ↦ C))
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ B) (fun _ ↦ D))
  let cLeft := bipartiteTensorRight C₁ (Fin n → C) (Fin n → D)
  let cSwap1 := bipartiteReindexCircuit
    (Equiv.prodComm (Fin k₁ → Fin 2) (Fin n → C)) (Equiv.prodComm (Fin k₁ → Fin 2) (Fin n → D))
  let cRight := bipartiteTensorRight C₂ (Fin k₁ → Fin 2) (Fin k₁ → Fin 2)
  let cSwap2 := bipartiteReindexCircuit
    (Equiv.prodComm (Fin k₂ → Fin 2) (Fin k₁ → Fin 2))
    (Equiv.prodComm (Fin k₂ → Fin 2) (Fin k₁ → Fin 2))
  let cJoin := bipartiteReindexCircuit
    (splitAddCopiesEquiv k₁ k₂ (Fin 2)).symm (splitAddCopiesEquiv k₁ k₂ (Fin 2)).symm
  let cKeep := keepPrefixCopiesCircuit (Fin 2) (Fin 2) hk_le
  let Dcirc := (((((cUnzip.comp cLeft).comp cSwap1).comp cRight).comp cSwap2).comp cJoin).comp cKeep
  have hDTP : Dcirc.Forall KrausGate.ev KrausFamily.IsTP :=
    ((((((forall_isTP_bipartiteReindexCircuit _ _).comp _
      (forall_isTP_bipartiteTensorRight hC₁TP)).comp _
      (forall_isTP_bipartiteReindexCircuit _ _)).comp _
      (forall_isTP_bipartiteTensorRight hC₂TP)).comp _
      (forall_isTP_bipartiteReindexCircuit _ _)).comp _
      (forall_isTP_bipartiteReindexCircuit _ _)).comp _
      (forall_isTP_keepPrefixCopiesCircuit (Fin 2) (Fin 2) hk_le)
  have hunzip :
      (cUnzip.toSeparableOperation KrausGate.ev).map (bipartiteCopies n (bipartiteTensor ρ σ)) =
        bipartiteTensor (bipartiteCopies n ρ) (bipartiteCopies n σ) := by
    rw [toSeparableOperation_map_bipartiteReindexCircuit]
    ext ⟨⟨xA, xC⟩, ⟨xB, xD⟩⟩ ⟨⟨yA, yC⟩, ⟨yB, yD⟩⟩
    simp [Matrix.submatrix_apply, bipartiteCopies_apply, bipartiteTensor_apply,
      Finset.prod_mul_distrib]
  have hswap : ∀ {X₁ Y₁ X₂ Y₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype Y₁] [DecidableEq Y₁]
      [Fintype X₂] [DecidableEq X₂] [Fintype Y₂] [DecidableEq Y₂]
      (M : Matrix (X₁ × Y₁) (X₁ × Y₁) ℂ) (N : Matrix (X₂ × Y₂) (X₂ × Y₂) ℂ),
      ((bipartiteReindexCircuit (Equiv.prodComm X₁ X₂) (Equiv.prodComm Y₁ Y₂)).toSeparableOperation
          KrausGate.ev).map (bipartiteTensor M N) = bipartiteTensor N M := by
    intro X₁ Y₁ X₂ Y₂ _ _ _ _ _ _ _ _ M N
    rw [toSeparableOperation_map_bipartiteReindexCircuit]
    ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
    simp [Matrix.submatrix_apply, bipartiteTensor_apply, mul_comm]
  have hmid :
      (((((cUnzip.comp cLeft).comp cSwap1).comp cRight).comp cSwap2).toSeparableOperation
          KrausGate.ev).map (bipartiteCopies n (bipartiteTensor ρ σ)) =
        bipartiteTensor (Λ₁ n (bipartiteCopies n ρ)) (Λ₂ n (bipartiteCopies n σ)) := by
    rw [toSeparableOperation_map_comp, toSeparableOperation_map_comp,
      toSeparableOperation_map_comp, toSeparableOperation_map_comp, hunzip,
      toSeparableOperation_map_bipartiteTensorRight, hC₁map, hswap,
      toSeparableOperation_map_bipartiteTensorRight, hC₂map, hswap]
  have hpost_target :
      ((cJoin.comp cKeep).toSeparableOperation KrausGate.ev).map
          (bipartiteTensor (bellPairTarget k₁) (bellPairTarget k₂)) = bellPairTarget k := by
    rw [toSeparableOperation_map_comp, toSeparableOperation_map_bipartiteReindexCircuit]
    have hjoin :
        (bipartiteTensor (bellPairTarget k₁) (bellPairTarget k₂)).submatrix
          (Equiv.prodCongr (splitAddCopiesEquiv k₁ k₂ (Fin 2)).symm.symm
            (splitAddCopiesEquiv k₁ k₂ (Fin 2)).symm.symm)
          (Equiv.prodCongr (splitAddCopiesEquiv k₁ k₂ (Fin 2)).symm.symm
            (splitAddCopiesEquiv k₁ k₂ (Fin 2)).symm.symm) =
        bellPairTarget (k₁ + k₂) := by
      have h1 := bipartiteCopies_splitAdd k₁ k₂ (Matrix.omegaProj 2)
      simp only [bellPairTarget, Equiv.symm_symm]
      rw [← h1]
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply]
    rw [hjoin]
    exact toSeparableOperation_map_keepPrefixCopiesCircuit hk_le
      (Matrix.trace_omegaProj (d := 2) (by decide))
  have hpostTP : (cJoin.comp cKeep).Forall KrausGate.ev KrausFamily.IsTP :=
    (forall_isTP_bipartiteReindexCircuit _ _).comp _
      (forall_isTP_keepPrefixCopiesCircuit (Fin 2) (Fin 2) hk_le)
  have hΛ₁_psd : (Λ₁ n (bipartiteCopies n ρ)).PosSemidef := by
    rw [← hC₁map, SeparableOperation.map_apply]
    refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
      Matrix.PosSemidef.zero fun i _ ↦
        (bipartiteCopies_posSemidef n hρ).mul_mul_conjTranspose_same _
  have hΛ₁_tr : (Λ₁ n (bipartiteCopies n ρ)).trace = 1 := by
    rw [← hC₁map]
    exact (KrausFamily.trace_map (K := (C₁.toSeparableOperation KrausGate.ev).toKrausFamily)
      (C₁.isTP_toSeparableOperation KrausGate.ev hC₁TP) _).trans
      (trace_bipartiteCopies_eq_one n hρtr)
  have hbell₂_psd : (bellPairTarget k₂).PosSemidef :=
    bipartiteCopies_posSemidef k₂ (Matrix.omegaProj_posSemidef 2)
  have hbell₂_tr : (bellPairTarget k₂).trace = 1 :=
    trace_bipartiteCopies_eq_one k₂ (Matrix.trace_omegaProj (d := 2) (by decide))
  have hcontract :
      Matrix.rectangularTraceNorm
          ((Dcirc.toSeparableOperation KrausGate.ev).map
              (bipartiteCopies n (bipartiteTensor ρ σ)) - bellPairTarget k) ≤
        Matrix.rectangularTraceNorm
          (Λ₁ n (bipartiteCopies n ρ) - bellPairTarget k₁) +
        Matrix.rectangularTraceNorm
          (Λ₂ n (bipartiteCopies n σ) - bellPairTarget k₂) := by
    have hD_eq :
        (Dcirc.toSeparableOperation KrausGate.ev).map (bipartiteCopies n (bipartiteTensor ρ σ)) =
          ((cJoin.comp cKeep).toSeparableOperation KrausGate.ev).map
            (bipartiteTensor (Λ₁ n (bipartiteCopies n ρ)) (Λ₂ n (bipartiteCopies n σ))) := by
      dsimp only [Dcirc]
      rw [toSeparableOperation_map_comp, toSeparableOperation_map_comp, ← hmid,
        ← toSeparableOperation_map_comp]
    rw [hD_eq, ← hpost_target, ← map_sub]
    exact (((cJoin.comp cKeep).isTP_toSeparableOperation KrausGate.ev
      hpostTP).rectangularTraceNorm_map_le _).trans
      (rectangularTraceNorm_bipartiteTensor_sub_le hΛ₁_psd hΛ₁_tr hbell₂_psd hbell₂_tr)
  have hmin := minDistillationError_le_of_mem IsBipartiteFiniteRoundLOCC (bipartiteTensor ρ σ)
    (n := n) (k := k) (isBipartiteFiniteRoundLOCC_toSeparableOperation Dcirc hDTP)
  exact hmin.trans (ENNReal.ofReal_le_ofReal hcontract)

/-- Superadditivity of finite-round LOCC distillable entanglement:
`E_D(ρ) + E_D(σ) ≤ E_D(bipartiteTensor ρ σ)` for any density matrix `ρ` and unit-trace `σ`. -/
theorem add_le_distillableEntanglement_bipartiteTensor
    {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {ρ : Matrix (A × B) (A × B) ℂ} {σ : Matrix (C × D) (C × D) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    distillableEntanglement IsBipartiteFiniteRoundLOCC ρ +
        distillableEntanglement IsBipartiteFiniteRoundLOCC σ ≤
      distillableEntanglement IsBipartiteFiniteRoundLOCC (bipartiteTensor ρ σ) := by
  let S₁ : Set ℝ≥0∞ := {x | ∃ r : ℝ≥0, (r : ℝ≥0∞) = x ∧
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC ρ r}
  let S₂ : Set ℝ≥0∞ := {x | ∃ r : ℝ≥0, (r : ℝ≥0∞) = x ∧
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC σ r}
  have hS₁ : S₁.Nonempty := ⟨0, ⟨0, rfl,
    isAchievableDistillationRate_zero_isBipartiteFiniteRoundLOCC hρtr⟩⟩
  have hS₂ : S₂.Nonempty := ⟨0, ⟨0, rfl,
    isAchievableDistillationRate_zero_isBipartiteFiniteRoundLOCC hσtr⟩⟩
  change sSup S₁ + sSup S₂ ≤ _
  rw [ENNReal.sSup_add hS₁]
  refine iSup₂_le ?_
  rintro _ ⟨r₁, rfl, hr₁⟩
  rw [ENNReal.add_sSup hS₂]
  refine iSup₂_le ?_
  rintro _ ⟨r₂, rfl, hr₂⟩
  rw [← ENNReal.coe_add]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hsum : r₁ + r₂ = 0
  · rw [hsum, ENNReal.coe_zero]; exact zero_le
  · set δ : ℝ≥0 := min ((r₁ + r₂) / 2) (ε / 2)
    have hδpos : 0 < δ :=
      lt_min (half_pos (pos_iff_ne_zero.mpr hsum)) (half_pos hε)
    have hδlt : δ < r₁ + r₂ :=
      (min_le_left _ _).trans_lt (half_lt_self (pos_iff_ne_zero.mpr hsum))
    set r' : ℝ≥0 := r₁ + r₂ - δ
    have hr'lt : r' < r₁ + r₂ := tsub_lt_self (pos_iff_ne_zero.mpr hsum) hδpos
    have hach := isAchievableDistillationRate_bipartiteTensor_of_lt_add hρ hρtr hr'lt hr₁ hr₂
    have hle : (r' : ℝ≥0∞) ≤ distillableEntanglement IsBipartiteFiniteRoundLOCC
        (bipartiteTensor ρ σ) :=
      le_distillableEntanglement_of_achievable hach
    have hδle : (δ : ℝ≥0∞) ≤ (ε : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr ((min_le_right _ _).trans (half_le_self bot_le))
    have hadd : ((r₁ + r₂ : ℝ≥0) : ℝ≥0∞) = (r' : ℝ≥0∞) + (δ : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, tsub_add_cancel_of_le hδlt.le]
    rw [hadd]
    exact add_le_add hle hδle

/-- Rate `1` is achievable for the two-qubit Bell state `Matrix.omegaProj 2` under
`IsBipartiteFiniteRoundLOCC`. -/
theorem isAchievableDistillationRate_one_isBipartiteFiniteRoundLOCC_omegaProj_two :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC (Matrix.omegaProj 2) 1 := by
  let e : ∀ n : ℕ, (Fin n → Fin 2) ≃ (Fin (Nat.floor (((1 : ℝ≥0) : ℝ) * n)) → Fin 2) :=
    fun n ↦ Equiv.arrowCongr (finCongr (by simp)) (Equiv.refl (Fin 2))
  let C : ∀ n : ℕ, Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin n → Fin 2) (Fin n → Fin 2))
      (bipartiteBasis (Fin (Nat.floor (((1 : ℝ≥0) : ℝ) * n)) → Fin 2)
        (Fin (Nat.floor (((1 : ℝ≥0) : ℝ) * n)) → Fin 2)) :=
    fun n ↦ bipartiteReindexCircuit (e n) (e n)
  refine ⟨fun n ↦ ((C n).toSeparableOperation KrausGate.ev).map,
    Eventually.of_forall fun n ↦
      isBipartiteFiniteRoundLOCC_toSeparableOperation (C n)
        (forall_isTP_bipartiteReindexCircuit (e n) (e n)), ?_⟩
  have hzero : ∀ n : ℕ,
      Matrix.rectangularTraceNorm
        (((C n).toSeparableOperation KrausGate.ev).map (bipartiteCopies n (Matrix.omegaProj 2)) -
          bellPairTarget (Nat.floor (((1 : ℝ≥0) : ℝ) * n))) = 0 := by
    intro n
    have hEq :
        ((C n).toSeparableOperation KrausGate.ev).map (bipartiteCopies n (Matrix.omegaProj 2)) =
          bellPairTarget (Nat.floor (((1 : ℝ≥0) : ℝ) * n)) := by
      rw [toSeparableOperation_map_bipartiteReindexCircuit]
      ext ⟨xA, xB⟩ ⟨yA, yB⟩
      simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, bellPairTarget,
        bipartiteCopies_apply]
      let f : Fin n ≃ Fin (Nat.floor (((1 : ℝ≥0) : ℝ) * n)) := finCongr (by simp)
      refine Fintype.prod_equiv f _ _ fun i ↦ ?_
      change Matrix.omegaProj 2 (xA (f i), xB (f i)) (yA (f i), yB (f i)) =
        Matrix.omegaProj 2 (xA (f i), xB (f i)) (yA (f i), yB (f i))
      rfl
    rw [hEq, sub_self, Matrix.rectangularTraceNorm_zero]
  simp_rw [hzero]
  exact tendsto_const_nhds

/-- Concrete unconditional instance: the tensor product of two Bell pairs achieves every
rate `r < 2` under `IsBipartiteFiniteRoundLOCC`. -/
theorem isAchievableDistillationRate_bipartiteTensor_omegaProj_two {r : ℝ≥0} (hr : r < 2) :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
      (bipartiteTensor (Matrix.omegaProj 2) (Matrix.omegaProj 2)) r := by
  have hr' : r < 1 + 1 := by norm_num; exact hr
  exact isAchievableDistillationRate_bipartiteTensor_of_lt_add
    (Matrix.omegaProj_posSemidef 2) (Matrix.trace_omegaProj (d := 2) (by decide)) hr'
    isAchievableDistillationRate_one_isBipartiteFiniteRoundLOCC_omegaProj_two
    isAchievableDistillationRate_one_isBipartiteFiniteRoundLOCC_omegaProj_two

end ParallelRateTransfer

end QuantumCircuit
