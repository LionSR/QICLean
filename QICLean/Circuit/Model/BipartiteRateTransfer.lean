/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
public import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
public import QICLean.Circuit.Model.DistillationNonadditivity
public import QICLean.Circuit.Model.FlagSelectionCircuit

/-!
# Parallel finite-round LOCC distillation rate transfer

This module builds the finite-round LOCC circuit `keepPrefixCopiesCircuit`, which
keeps some of the copies of a state, and proves parallel rate transfer under
`IsBipartiteFiniteRoundLOCC`:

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

* `QuantumCircuit.splitAddCopiesEquiv` — equivalence splitting `Fin (k + rem) → X`
  into `(Fin k → X) × (Fin rem → X)`.
* `QuantumCircuit.keepPrefixCopiesCircuit` — finite-round LOCC circuit keeping
  the first `k ≤ n` party-major copies and tracing out the rest.

## Main results

* `QuantumCircuit.toSeparableOperation_map_discardRightBipartiteCircuit`,
  `QuantumCircuit.forall_isTP_keepPrefixCopiesCircuit`,
  `QuantumCircuit.toSeparableOperation_map_keepPrefixCopiesCircuit` — trace
  preservation and channel identities for the circuits discarding registers or copies.
* `QuantumCircuit.isAchievableDistillationRate_zero_isBipartiteFiniteRoundLOCC`,
  `QuantumCircuit.isAchievableDistillationRate_bipartiteTensor_of_lt_add`,
  `QuantumCircuit.add_le_distillableEntanglement_bipartiteTensor` — general
  parallel rate transfer and superadditivity under `IsBipartiteFiniteRoundLOCC`.
* `QuantumCircuit.isAchievableDistillationRate_one_isBipartiteFiniteRoundLOCC_omegaProj_two`,
  `QuantumCircuit.isAchievableDistillationRate_bipartiteTensor_omegaProj_two` —
  concrete unconditional finite-round LOCC instances on two-qubit Bell pairs.
-/

@[expose] public section

open Filter Matrix ManyBody QuantumInfo Topology
open scoped BigOperators ComplexOrder MatrixOrder Kronecker NNReal ENNReal

namespace QuantumCircuit

section CopyCombinators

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

/-- Discarding surplus Bell pairs does not increase the error of a finite-round LOCC protocol. -/
theorem IsBipartiteFiniteRoundLOCC.exists_fewer_pairs {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {k l : ℕ} (hk : k ≤ l)
    {Φ : BipartiteSuperoperator A B (Fin l → Fin 2) (Fin l → Fin 2)}
    (hΦ : IsBipartiteFiniteRoundLOCC Φ) :
    ∃ Φ' : BipartiteSuperoperator A B (Fin k → Fin 2) (Fin k → Fin 2),
      IsBipartiteFiniteRoundLOCC Φ' ∧
        ∀ X, (Φ' X - bellPairTarget k).traceNorm ≤ (Φ X - bellPairTarget l).traceNorm := by
  have hkeep := isBipartiteFiniteRoundLOCC_toSeparableOperation _
    (forall_isTP_keepPrefixCopiesCircuit (Fin 2) (Fin 2) hk)
  refine ⟨_, hkeep.comp hΦ, fun X ↦ ?_⟩
  rw [LinearMap.comp_apply, bellPairTarget, ← toSeparableOperation_map_keepPrefixCopiesCircuit hk
    (Matrix.trace_omegaProj (d := 2) (by decide)), ← map_sub]
  exact hkeep.traceNorm_map_le _

/-- Grouping `n ≥ q * M` copies of `ρ` into `q` blocks of `M` copies, and discarding the
remaining ones, is a finite-round LOCC map. -/
theorem exists_isBipartiteFiniteRoundLOCC_blocks {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.trace = 1) {q M n : ℕ} (h : q * M ≤ n) :
    ∃ Φ : BipartiteSuperoperator (Fin n → A) (Fin n → B) (Fin q → Fin M → A) (Fin q → Fin M → B),
      IsBipartiteFiniteRoundLOCC Φ ∧
        Φ (bipartiteCopies n ρ) = bipartiteCopies q (bipartiteCopies M ρ) := by
  obtain ⟨F, hF, hFmap⟩ := IsBipartiteFiniteRoundLOCC.exists_submatrix
    (flattenCopiesEquiv q M A) (flattenCopiesEquiv q M B)
  refine ⟨_, hF.comp (isBipartiteFiniteRoundLOCC_toSeparableOperation _
    (forall_isTP_keepPrefixCopiesCircuit A B h)), ?_⟩
  rw [LinearMap.comp_apply, toSeparableOperation_map_keepPrefixCopiesCircuit h hρ, hFmap,
    bipartiteCopies_mul_eq_submatrix]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp

end CopyCombinators

section ParallelRateTransfer

/-- Rate `0` is achievable for every unit-trace bipartite matrix under
`IsBipartiteFiniteRoundLOCC`. -/
theorem isAchievableDistillationRate_zero_isBipartiteFiniteRoundLOCC
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρtr : ρ.trace = 1) :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC ρ 0 := by
  refine isAchievableDistillationRate_of_tendsto tendsto_const_nhds
    (Eventually.of_forall fun n k hk ↦ ?_)
  obtain rfl : k = 0 := by simpa using hk
  let C : Circuit (Geometry.sites Bool) KrausGate (bipartiteBasis (Fin n → A) (Fin n → B))
      (bipartiteBasis (Fin 0 → Fin 2) (Fin 0 → Fin 2)) :=
    Circuit.ofLayer (bipartiteOnsiteLayer (constPrepKraus (Fin n → A) _ (fun _ ↦ 0))
      (constPrepKraus (Fin n → B) _ (fun _ ↦ 0)))
  suffices h : (C.toSeparableOperation KrausGate.ev).map (bipartiteCopies n ρ) =
      bellPairTarget 0 from
    ⟨_, isBipartiteFiniteRoundLOCC_toSeparableOperation C ⟨forall_isTP_bipartiteOnsiteLayer
      (isTP_constPrepKraus _ _ _) (isTP_constPrepKraus _ _ _), fun _ ↦ trivial⟩, by simp [h]⟩
  rw [toSeparableOperation_map_bipartiteConstPrep, trace_bipartiteCopies_eq_one n hρtr, one_smul]
  ext x y
  rw [Subsingleton.elim x ((fun _ ↦ 0), fun _ ↦ 0), Subsingleton.elim y ((fun _ ↦ 0), fun _ ↦ 0)]
  simp [bellPairTarget, bipartiteCopies_apply]

private theorem traceNorm_bipartiteTensor_sub_le
    {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {X₁ Y₁ : Matrix (A × B) (A × B) ℂ} {X₂ Y₂ : Matrix (C × D) (C × D) ℂ}
    (hX₁ : X₁.PosSemidef) (hX₁tr : X₁.trace = 1) (hY₂ : Y₂.PosSemidef) (hY₂tr : Y₂.trace = 1) :
    Matrix.traceNorm (bipartiteTensor X₁ X₂ - bipartiteTensor Y₁ Y₂) ≤
      Matrix.traceNorm (X₁ - Y₁) + Matrix.traceNorm (X₂ - Y₂) := by
  have hsplit : bipartiteTensor X₁ X₂ - bipartiteTensor Y₁ Y₂ =
      bipartiteTensor X₁ (X₂ - Y₂) + bipartiteTensor (X₁ - Y₁) Y₂ := by
    ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
    simp [bipartiteTensor_apply]; ring
  have hnorm_bt : ∀ (U : Matrix (A × B) (A × B) ℂ) (V : Matrix (C × D) (C × D) ℂ),
      Matrix.traceNorm (bipartiteTensor U V) =
        Matrix.traceNorm U * Matrix.traceNorm V := fun U V ↦ by
    have hre : bipartiteTensor U V =
        Matrix.reindex (bipartiteTensorEquiv A B C D).symm (bipartiteTensorEquiv A B C D).symm
          (U ⊗ₖ V) := by
      rw [bipartiteTensor_eq_submatrix_kronecker]; rfl
    rw [hre, Matrix.traceNorm_reindex, Matrix.traceNorm_kronecker]
  have htrX₁ : Matrix.traceNorm X₁ = 1 := by
    rw [Matrix.traceNorm_eq_re_trace_of_posSemidef hX₁, hX₁tr, Complex.one_re]
  have htrY₂ : Matrix.traceNorm Y₂ = 1 := by
    rw [Matrix.traceNorm_eq_re_trace_of_posSemidef hY₂, hY₂tr, Complex.one_re]
  rw [hsplit]
  calc Matrix.traceNorm (bipartiteTensor X₁ (X₂ - Y₂) + bipartiteTensor (X₁ - Y₁) Y₂)
      ≤ Matrix.traceNorm (bipartiteTensor X₁ (X₂ - Y₂)) +
          Matrix.traceNorm (bipartiteTensor (X₁ - Y₁) Y₂) :=
        Matrix.traceNorm_add_le _ _
    _ = Matrix.traceNorm (X₁ - Y₁) + Matrix.traceNorm (X₂ - Y₂) := by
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
  obtain ⟨Λ₁, hΛ₁, herr₁⟩ := h1
  obtain ⟨Λ₂, hΛ₂, herr₂⟩ := h2
  have herr := herr₁.add herr₂
  rw [add_zero] at herr
  refine isAchievableDistillationRate_of_tendsto herr ?_
  have hδ : (0 : ℝ) < ((r₁ : ℝ) + (r₂ : ℝ)) - (r' : ℝ) := by
    have : (r' : ℝ) < (r₁ : ℝ) + (r₂ : ℝ) := by exact_mod_cast hr'
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (((r₁ : ℝ) + (r₂ : ℝ)) - (r' : ℝ)))
  filter_upwards [hΛ₁, hΛ₂, eventually_ge_atTop N₀] with n hP₁ hP₂ hn k hk
  set k₁ := Nat.floor ((r₁ : ℝ) * n)
  set k₂ := Nat.floor ((r₂ : ℝ) * n)
  have hk_le : k ≤ k₁ + k₂ := by
    have h1lt : (r₁ : ℝ) * n - 1 < (k₁ : ℝ) := by
      have := Nat.lt_floor_add_one ((r₁ : ℝ) * n); linarith
    have h2lt : (r₂ : ℝ) * n - 1 < (k₂ : ℝ) := by
      have := Nat.lt_floor_add_one ((r₂ : ℝ) * n); linarith
    have hk_bound : (k : ℝ) ≤ (r' : ℝ) * n := hk ▸ Nat.floor_le (by positivity)
    have hNbig : 2 < (((r₁ : ℝ) + (r₂ : ℝ)) - (r' : ℝ)) * (n : ℝ) := by
      have h1' : 2 / (((r₁ : ℝ) + (r₂ : ℝ)) - (r' : ℝ)) < (n : ℝ) :=
        hN₀.trans_le (Nat.cast_le.mpr hn)
      rwa [div_lt_iff₀ hδ, mul_comm] at h1'
    have hlt : (k : ℝ) < ((k₁ + k₂ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hlt.le
  obtain ⟨U, hU, hUmap⟩ := IsBipartiteFiniteRoundLOCC.exists_submatrix
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ A) (fun _ ↦ C))
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ B) (fun _ ↦ D))
  obtain ⟨Θ, hΘ, hΘmap⟩ := hP₁.exists_bipartiteTensor hP₂
  obtain ⟨J, hJ, hJmap⟩ := IsBipartiteFiniteRoundLOCC.exists_submatrix
    (splitAddCopiesEquiv k₁ k₂ (Fin 2)).symm (splitAddCopiesEquiv k₁ k₂ (Fin 2)).symm
  obtain ⟨Φ, hΦ, hle⟩ := (hJ.comp (hΘ.comp hU)).exists_fewer_pairs hk_le
  have hunzip : U (bipartiteCopies n (bipartiteTensor ρ σ)) =
      bipartiteTensor (bipartiteCopies n ρ) (bipartiteCopies n σ) := by
    rw [hUmap]
    ext ⟨⟨xA, xC⟩, ⟨xB, xD⟩⟩ ⟨⟨yA, yC⟩, ⟨yB, yD⟩⟩
    simp [Matrix.submatrix_apply, bipartiteCopies_apply, bipartiteTensor_apply,
      Finset.prod_mul_distrib]
  have hjoin : J (bipartiteTensor (bellPairTarget k₁) (bellPairTarget k₂)) =
      bellPairTarget (k₁ + k₂) := by
    rw [hJmap, bellPairTarget, bellPairTarget, ← bipartiteCopies_splitAdd]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [bellPairTarget]
  refine ⟨Φ, hΦ, (hle _).trans ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hunzip, hΘmap, ← hjoin, ← map_sub]
  exact (hJ.traceNorm_map_le _).trans (traceNorm_bipartiteTensor_sub_le
    (hP₁.posSemidef_map (bipartiteCopies_posSemidef n hρ))
    ((hP₁.trace_map _).trans (trace_bipartiteCopies_eq_one n hρtr))
    (bipartiteCopies_posSemidef k₂ (Matrix.omegaProj_posSemidef 2))
    (trace_bipartiteCopies_eq_one k₂ (Matrix.trace_omegaProj (d := 2) (by decide))))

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
  exact ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ le_distillableEntanglement_of_achievable
    (isAchievableDistillationRate_bipartiteTensor_of_lt_add hρ hρtr (ENNReal.coe_lt_coe.mp hr')
      hr₁ hr₂)

/-- Rate `1` is achievable for the two-qubit Bell state `Matrix.omegaProj 2` under
`IsBipartiteFiniteRoundLOCC`. -/
theorem isAchievableDistillationRate_one_isBipartiteFiniteRoundLOCC_omegaProj_two :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC (Matrix.omegaProj 2) 1 := by
  refine isAchievableDistillationRate_of_tendsto tendsto_const_nhds
    (Eventually.of_forall fun n k hk ↦ ?_)
  obtain rfl : k = n := by simpa using hk
  obtain ⟨Φ, hΦ, hmap⟩ := IsBipartiteFiniteRoundLOCC.exists_submatrix
    (Equiv.refl (Fin k → Fin 2)) (Equiv.refl (Fin k → Fin 2))
  exact ⟨Φ, hΦ, by rw [hmap]; simp [bellPairTarget]⟩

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
