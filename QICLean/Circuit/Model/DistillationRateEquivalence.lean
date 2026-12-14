/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Entanglement.Superactivation
import QICLean.Circuit.Model.HashingDistillation
import QICLean.Circuit.Model.OperationalDistillability

/-!
# Positive-rate distillability equivalence and Shor–Smolin–Terhal nonadditivity / nonconvexity

Combining the constructive two-qubit purification protocol of
`QICLean.Circuit.Model.OperationalDistillability` with the one-way bilateral Bell hashing
protocol of `QICLean.Circuit.Model.HashingDistillation` (Bennett, DiVincenzo, Smolin, and
Wootters, Phys. Rev. A 54, 3824, 1996) establishes the full asymptotic equivalence of
distillability across every protocol class `P` between finite-round LOCC and the closure of
separable trace-preserving channels:

`0 < distillableEntanglement P ρ ↔ IsFiniteCopyDistillable ρ ↔ IsOperationallyDistillable P ρ`.

Paired with the KLC/EVWW PPT-entangled superactivation theorem of
`QICLean.Channel.Entanglement.Superactivation`, this yields the unconditional
Shor–Smolin–Terhal theorem (Phys. Rev. Lett. 86, 2681, 2001): any bipartite NPT finite-copy
undistillable density matrix implies both strict superadditivity (nonadditivity) and strict
nonconvexity of `distillableEntanglement P` for every protocol class `P` with
`IsBipartiteFiniteRoundLOCC ≤ P ≤ IsSeparableTPChannelClosure` (in particular finite-round LOCC,
`cl(LOCC)`, separable TP channels, and `cl(SEP)`).

## Main results

* `QuantumCircuit.distillableEntanglement_pos_isBipartiteFiniteRoundLOCC_of_isFiniteCopyDistillable`
  — every finite-copy distillable density matrix has strictly positive asymptotic finite-round
  LOCC distillable entanglement.
* `QuantumCircuit.distillableEntanglement_pos_iff_isFiniteCopyDistillable_of_sandwiched` and
  `QuantumCircuit.distillableEntanglement_pos_iff_isOperationallyDistillable_of_sandwiched` —
  master positive-rate equivalence for any protocol class between `IsBipartiteFiniteRoundLOCC`
  and `IsSeparableTPChannelClosure`.
* `QuantumCircuit.exists_ppt_entangled_distillableEntanglement_superadditive_of_npt_undistillable`
  — **Shor–Smolin–Terhal nonadditivity**: any NPT finite-copy undistillable density matrix `ρ`
  and any `N > 0` admit a PPT entangled state `σ` with `E_D^P(ρ^{⊗ N}) = 0`, `E_D^P(σ) = 0`,
  and `0 < E_D^P(ρ^{⊗ N} ⊠ σ)` across all `LOCC_ℕ ≤ P ≤ cl(SEP)`.
* `QuantumCircuit.exists_sameSpace_distillableEntanglement_nonconvex_of_npt_undistillable` —
  **Shor–Smolin–Terhal nonconvexity**: any NPT finite-copy undistillable density matrix `ρ`
  yields two zero-rate states `ρ₁, ρ₂` on the same bipartite Hilbert space (`ρ₁` NPT
  undistillable, `ρ₂` PPT entangled) whose equal mixture `(1 / 2) • ρ₁ + (1 / 2) • ρ₂` has
  strictly positive `E_D^P` across all `LOCC_ℕ ≤ P ≤ cl(SEP)`.
-/

open Filter Matrix ManyBody QuantumInfo Topology
open scoped BigOperators ComplexOrder MatrixOrder Kronecker NNReal ENNReal

namespace QuantumCircuit

/-! ## Section 1: Block-rate transfer under finite-round bipartite LOCC -/

section BlockRateTransfer

private def discardRightBipartiteCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (A × C) (B × D)) (bipartiteBasis A B) :=
  Circuit.ofLayer (bipartiteOnsiteLayer (KrausFamily.traceRight A C) (KrausFamily.traceRight B D))

private theorem forall_isTP_discardRightBipartiteCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    (discardRightBipartiteCircuit A B C D).Forall KrausGate.ev KrausFamily.IsTP :=
  ⟨forall_isTP_bipartiteOnsiteLayer KrausFamily.isTP_traceRight KrausFamily.isTP_traceRight,
    fun _ ↦ trivial⟩

private theorem toSeparableOperation_map_discardRightBipartiteCircuit {A B C D : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (σ : Matrix (A × B) (A × B) ℂ) (τ : Matrix (C × D) (C × D) ℂ) :
    ((discardRightBipartiteCircuit A B C D).toSeparableOperation KrausGate.ev).map
        (bipartiteTensor σ τ) = τ.trace • σ := by
  let L := bipartiteOnsiteLayer (KrausFamily.traceRight A C) (KrausFamily.traceRight B D)
  let e := bipartiteOnsiteIndexEquiv (KrausFamily.traceRight A C) (KrausFamily.traceRight B D)
  change ((discardRightBipartiteCircuit A B C D).toSeparableOperation KrausGate.ev :
    SeparableOperation (A × C) (B × D) A B).map (bipartiteTensor σ τ) = _
  rw [SeparableOperation.map_apply]
  change (∑ q : Σ i : L.Index, Unit, _) = _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_unique]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  have hA : ((discardRightBipartiteCircuit A B C D).partyKraus KrausGate.ev
      ⟨e.symm (c, d), ()⟩ false : Matrix A (A × C) ℂ) = (KrausFamily.traceRight A C).op c := by
    change (1 : Matrix A A ℂ) *
      (L.siteKraus KrausGate.ev (e.symm (c, d)) false : Matrix A (A × C) ℂ) = _
    rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_false]
    simp [e]
  have hB : ((discardRightBipartiteCircuit A B C D).partyKraus KrausGate.ev
      ⟨e.symm (c, d), ()⟩ true : Matrix B (B × D) ℂ) = (KrausFamily.traceRight B D).op d := by
    change (1 : Matrix B B ℂ) *
      (L.siteKraus KrausGate.ev (e.symm (c, d)) true : Matrix B (B × D) ℂ) = _
    rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_true]
    simp [e]
  change ((((discardRightBipartiteCircuit A B C D).partyKraus KrausGate.ev
        ⟨e.symm (c, d), ()⟩ false : Matrix A (A × C) ℂ) ⊗ₖ
      ((discardRightBipartiteCircuit A B C D).partyKraus KrausGate.ev
        ⟨e.symm (c, d), ()⟩ true : Matrix B (B × D) ℂ)) *
      bipartiteTensor σ τ *
      (((discardRightBipartiteCircuit A B C D).partyKraus KrausGate.ev
        ⟨e.symm (c, d), ()⟩ false : Matrix A (A × C) ℂ) ⊗ₖ
      ((discardRightBipartiteCircuit A B C D).partyKraus KrausGate.ev
        ⟨e.symm (c, d), ()⟩ true : Matrix B (B × D) ℂ))ᴴ)
      (a, b) (a', b') = _
  rw [hA, hB]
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

private def splitAddCopiesEquiv (k rem : ℕ) (X : Type) :
    (Fin (k + rem) → X) ≃ (Fin k → X) × (Fin rem → X) where
  toFun f := (fun i ↦ f (Fin.castAdd rem i), fun j ↦ f (Fin.natAdd k j))
  invFun p i :=
    if h : (i : ℕ) < k then p.1 ⟨i, h⟩
    else p.2 ⟨i - k, by omega⟩
  left_inv f := by
    funext i
    by_cases h : (i : ℕ) < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      ext
      dsimp
      omega
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · simp [i.isLt]
    · have hnot : ¬ (k + (j : ℕ) < k) := by omega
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
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [splitAddCopiesEquiv, i.isLt]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (k + (j : ℕ) < k) := by omega
    simp [splitAddCopiesEquiv, hnot]

/-- Finite-round LOCC circuit discarding the trailing `n - k` copies (`k ≤ n`) in party-major
order. -/
private def keepPrefixCopiesCircuit (A B : Type)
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

private theorem forall_isTP_keepPrefixCopiesCircuit (A B : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {k n : ℕ} (hkn : k ≤ n) :
    (keepPrefixCopiesCircuit A B hkn).Forall KrausGate.ev KrausFamily.IsTP :=
  ((forall_isTP_bipartiteReindexCircuit _ _).comp _
    (forall_isTP_bipartiteReindexCircuit _ _)).comp _
    (forall_isTP_discardRightBipartiteCircuit _ _ _ _)

private theorem toSeparableOperation_map_keepPrefixCopiesCircuit {A B : Type}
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
    toSeparableOperation_map_discardRightBipartiteCircuit,
    trace_bipartiteCopies_eq_one _ hρtr, one_smul]

private lemma floor_div_nat (n : ℕ) {k : ℕ} (hk : 0 < k) :
    Nat.floor ((n : ℝ) / (k : ℝ)) = n / k := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg n) hkR.le)]
  constructor
  · rw [le_div_iff₀ hkR]
    exact_mod_cast Nat.div_mul_le_self n k
  · rw [div_lt_iff₀ hkR]
    have hlt : n < (n / k + 1) * k := by
      have hmod := Nat.mod_lt n hk
      have hdm := Nat.div_add_mod n k
      linarith
    exact_mod_cast hlt

/-- Block-rate transfer: if a TP finite-round LOCC circuit maps `M > 0` copies of a unit-trace
state `ρ` to a two-qubit state `τ` achieving distillation rate `1 / 2` under
`IsBipartiteFiniteRoundLOCC`, then `ρ` achieves rate `(4 * M)⁻¹` under
`IsBipartiteFiniteRoundLOCC`. -/
private theorem isAchievableDistillationRate_inv_four_mul_of_prep
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρtr : ρ.trace = 1)
    {M : ℕ} (hM : 0 < M)
    (C : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin M → A) (Fin M → B)) (bipartiteBasis (Fin 2) (Fin 2)))
    (hCTP : C.Forall KrausGate.ev KrausFamily.IsTP)
    (hτ_rate : IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
      ((C.toSeparableOperation KrausGate.ev).map (bipartiteCopies M ρ)) (1 / 2 : ℝ≥0)) :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC ρ (((4 * M : ℕ) : ℝ≥0)⁻¹) := by
  set τ := (C.toSeparableOperation KrausGate.ev).map (bipartiteCopies M ρ)
  obtain ⟨Λ, hΛP, hΛerr⟩ := hτ_rate
  rw [isAchievableDistillationRate_iff_tendsto_minDistillationError]
  have hfloor_rho : ∀ n : ℕ,
      Nat.floor (((((4 * M : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n : ℝ)) = n / (4 * M) := by
    intro n
    have hmul : (((((4 * M : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n : ℝ)) =
        (n : ℝ) / ((4 * M : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hmul, floor_div_nat n (by positivity)]
  have hfloor_tau : ∀ q : ℕ, Nat.floor (((1 / 2 : ℝ≥0) : ℝ) * (q : ℝ)) = q / 2 := by
    intro q
    have hmul : (((1 / 2 : ℝ≥0) : ℝ) * (q : ℝ)) = (q : ℝ) / ((2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hmul, floor_div_nat q (by norm_num)]
  simp_rw [hfloor_rho]
  have hdiv_tendsto : Tendsto (fun n : ℕ ↦ n / M) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * M, fun n hn ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le hM).mpr hn
  have herr_comp :
      Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (Matrix.rectangularTraceNorm
          (Λ (n / M) (bipartiteCopies (n / M) τ) -
            bellPairTarget (Nat.floor (((1 / 2 : ℝ≥0) : ℝ) * ((n / M : ℕ) : ℝ))))))
        atTop (𝓝 0) := by
    have h1 := hΛerr.comp hdiv_tendsto
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_comp
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hdiv_tendsto.eventually hΛP] with n hPq
  set q := n / M
  have hqM_le : q * M ≤ n := Nat.div_mul_le_self n M
  have hk_le : n / (4 * M) ≤ q / 2 := by
    have hdiv : n / (4 * M) = q / 4 := by
      rw [mul_comm 4 M, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    exact Nat.div_le_div_left (by decide : 2 ≤ 4) (by decide : 0 < 2)
  obtain ⟨Ψ, hLOCC, hΨeq⟩ := hPq
  obtain ⟨H, hHTP, rfl⟩ := isFiniteRoundLOCC_iff.mp hLOCC
  have hHmap : (H.toSeparableOperation KrausGate.ev).map = Λ q := by
    apply LinearMap.ext
    intro X
    exact (H.toSeparableOperation_map KrausGate.ev X).trans (hΨeq X).symm
  have hH_out : Nat.floor (((1 / 2 : ℝ≥0) : ℝ) * (q : ℝ)) = q / 2 := hfloor_tau q
  let cPre := keepPrefixCopiesCircuit A B hqM_le
  let cUnflat := bipartiteReindexCircuit
    (flattenCopiesEquiv q M A) (flattenCopiesEquiv q M B)
  let cPrep := bipartiteTensorCopies C q
  let cCastOut := bipartiteReindexCircuit
    (castCopiesEquiv hH_out (Fin 2)) (castCopiesEquiv hH_out (Fin 2))
  let cKeep := keepPrefixCopiesCircuit (Fin 2) (Fin 2) hk_le
  let D := (((cPre.comp cUnflat).comp cPrep).comp H).comp (cCastOut.comp cKeep)
  have hDTP : D.Forall KrausGate.ev KrausFamily.IsTP :=
    ((((forall_isTP_keepPrefixCopiesCircuit A B hqM_le).comp _
      (forall_isTP_bipartiteReindexCircuit _ _)).comp _
      (forall_isTP_bipartiteTensorCopies hCTP q)).comp _ hHTP).comp _
      ((forall_isTP_bipartiteReindexCircuit _ _).comp _
        (forall_isTP_keepPrefixCopiesCircuit (Fin 2) (Fin 2) hk_le))
  have hpre :
      ((cPre.comp cUnflat).toSeparableOperation KrausGate.ev).map (bipartiteCopies n ρ) =
        bipartiteCopies q (bipartiteCopies M ρ) := by
    rw [toSeparableOperation_map_comp, toSeparableOperation_map_keepPrefixCopiesCircuit hqM_le hρtr,
      toSeparableOperation_map_bipartiteReindexCircuit, bipartiteCopies_mul_eq_submatrix]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply]
  have hD_mid :
      ((((cPre.comp cUnflat).comp cPrep).comp H).toSeparableOperation KrausGate.ev).map
          (bipartiteCopies n ρ) =
        Λ q (bipartiteCopies q τ) := by
    rw [toSeparableOperation_map_comp, toSeparableOperation_map_comp, hpre,
      toSeparableOperation_map_bipartiteTensorCopies, hHmap]
  have hpost_target :
      ((cCastOut.comp cKeep).toSeparableOperation KrausGate.ev).map
          (bellPairTarget (Nat.floor (((1 / 2 : ℝ≥0) : ℝ) * (q : ℝ)))) =
        bellPairTarget (n / (4 * M)) := by
    rw [toSeparableOperation_map_comp, toSeparableOperation_map_bipartiteReindexCircuit]
    have hcast :
        (bellPairTarget (Nat.floor (((1 / 2 : ℝ≥0) : ℝ) * (q : ℝ)))).submatrix
          (Equiv.prodCongr (castCopiesEquiv hH_out (Fin 2)).symm
            (castCopiesEquiv hH_out (Fin 2)).symm)
          (Equiv.prodCongr (castCopiesEquiv hH_out (Fin 2)).symm
            (castCopiesEquiv hH_out (Fin 2)).symm) =
        bellPairTarget (q / 2) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, bellPairTarget,
        bipartiteCopies_apply, castCopiesEquiv]
      exact (finCongr hH_out).prod_comp fun i : Fin (q / 2) ↦
        Matrix.omegaProj 2 (a i, b i) (a' i, b' i)
    rw [hcast]
    exact toSeparableOperation_map_keepPrefixCopiesCircuit hk_le
      (Matrix.trace_omegaProj (d := 2) (by decide))
  have hpost_TP : (cCastOut.comp cKeep).Forall KrausGate.ev KrausFamily.IsTP :=
    (forall_isTP_bipartiteReindexCircuit _ _).comp _
      (forall_isTP_keepPrefixCopiesCircuit (Fin 2) (Fin 2) hk_le)
  have hcontract :
      Matrix.rectangularTraceNorm
          ((D.toSeparableOperation KrausGate.ev).map (bipartiteCopies n ρ) -
            bellPairTarget (n / (4 * M))) ≤
        Matrix.rectangularTraceNorm
          (Λ q (bipartiteCopies q τ) -
            bellPairTarget (Nat.floor (((1 / 2 : ℝ≥0) : ℝ) * (q : ℝ)))) := by
    dsimp only [D]
    rw [toSeparableOperation_map_comp, hD_mid, ← hpost_target, ← map_sub]
    exact ((cCastOut.comp cKeep).isTP_toSeparableOperation KrausGate.ev
      hpost_TP).rectangularTraceNorm_map_le _
  have hmin := minDistillationError_le_of_mem IsBipartiteFiniteRoundLOCC ρ
    (n := n) (k := n / (4 * M)) (isBipartiteFiniteRoundLOCC_toSeparableOperation D hDTP)
  exact hmin.trans (ENNReal.ofReal_le_ofReal hcontract)

end BlockRateTransfer

/-! ## Section 2: Master positive-rate equivalence for distillable entanglement -/

section PositiveRateEquivalence

/-- **Positive finite-round LOCC distillation rate from finite-copy distillability (BDSW 1996;
DCLB 2000; Lewenstein et al. 2000; Piroli–Styliaris–Cirac 2021):**
every finite-copy distillable density matrix achieves a strictly positive asymptotic distillation
rate under `IsBipartiteFiniteRoundLOCC`, hence satisfies
`0 < distillableEntanglement IsBipartiteFiniteRoundLOCC ρ`. -/
theorem distillableEntanglement_pos_isBipartiteFiniteRoundLOCC_of_isFiniteCopyDistillable
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hdist : IsFiniteCopyDistillable ρ) :
    0 < distillableEntanglement IsBipartiteFiniteRoundLOCC ρ := by
  have hop := isOperationallyDistillable_isBipartiteFiniteRoundLOCC_of_isFiniteCopyDistillable
    hρ hρtr hdist
  have htwo := (isOperationallyDistillable_iff_exists_twoQubit_traceNorm_lt_of_sandwiched
    (fun h ↦ h)
    (fun h ↦ classLe_isBipartiteLOCCClosure_isSeparableTPChannelClosure
      (classLe_isBipartiteFiniteRoundLOCC_isBipartiteLOCCClosure h))
    hρ hρtr).mp hop
  obtain ⟨M, hM, Φ, hΦ, herr⟩ := htwo (1 / 100) (by norm_num)
  obtain ⟨Ψ, hLOCC, hΨeq⟩ := hΦ
  obtain ⟨C, hCTP, rfl⟩ := isFiniteRoundLOCC_iff.mp hLOCC
  have hCmap : (C.toSeparableOperation KrausGate.ev).map = Φ := by
    apply LinearMap.ext
    intro X
    exact (C.toSeparableOperation_map KrausGate.ev X).trans (hΨeq X).symm
  set τ := (C.toSeparableOperation KrausGate.ev).map (bipartiteCopies M ρ)
  have hτ_psd : τ.PosSemidef := by
    change ((C.toSeparableOperation KrausGate.ev).map (bipartiteCopies M ρ)).PosSemidef
    rw [SeparableOperation.map_apply]
    refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
      Matrix.PosSemidef.zero fun i _ ↦ ?_
    exact (bipartiteCopies_posSemidef M hρ).mul_mul_conjTranspose_same _
  have hτ_tr : τ.trace = 1 := by
    have htp := C.isTP_toSeparableOperation KrausGate.ev hCTP
    change ((C.toSeparableOperation KrausGate.ev).toKrausFamily.map (bipartiteCopies M ρ)).trace = 1
    rw [KrausFamily.trace_map htp, trace_bipartiteCopies_eq_one M hρtr]
  have hov : 99 / 100 ≤ Matrix.maxEntangledOverlap 2 τ := by
    have hge := Matrix.one_sub_rectangularTraceNorm_le_maxEntangledOverlap (d := 2) (by decide) τ
    have hτ_eq : τ = Φ (bipartiteCopies M ρ) := by
      dsimp only [τ]
      rw [hCmap]
    rw [hτ_eq] at hge
    rw [← hτ_eq] at hge
    have hnorm : Matrix.rectangularTraceNorm (τ - Matrix.omegaProj 2) < 1 / 100 := by
      rwa [hτ_eq]
    linarith
  have hτ_rate := isAchievableDistillationRate_half_of_maxEntangledOverlap_ge hτ_psd hτ_tr hov
  have hρ_rate := isAchievableDistillationRate_inv_four_mul_of_prep hρtr hM C hCTP hτ_rate
  have hr_pos : (0 : ℝ≥0) < ((4 * M : ℕ) : ℝ≥0)⁻¹ := by
    have h4M : 0 < 4 * M := by omega
    exact inv_pos.mpr (by exact_mod_cast h4M)
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hr_pos)
    (le_distillableEntanglement_of_achievable hρ_rate)

/-- **Master positive-rate equivalence across all protocol classes `LOCC_ℕ ≤ P ≤ cl(SEP)`:**
a bipartite density matrix has strictly positive asymptotic distillable entanglement `E_D^P(ρ) > 0`
if and only if it is finite-copy distillable (`IsFiniteCopyDistillable ρ`). -/
theorem distillableEntanglement_pos_iff_isFiniteCopyDistillable_of_sandwiched
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {P : BipartiteProtocolClass}
    (hlo : ClassLe IsBipartiteFiniteRoundLOCC P)
    (hhi : ClassLe P IsSeparableTPChannelClosure)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    0 < distillableEntanglement P ρ ↔ IsFiniteCopyDistillable ρ := by
  constructor
  · intro hpos
    by_contra hnot
    have hundist : IsFiniteCopyUndistillable ρ :=
      (isFiniteCopyUndistillable_iff_not_isFiniteCopyDistillable ρ).mpr hnot
    have hzero := distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable hhi hρ hρtr hundist
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  · intro hdist
    exact lt_of_lt_of_le
      (distillableEntanglement_pos_isBipartiteFiniteRoundLOCC_of_isFiniteCopyDistillable
        hρ hρtr hdist)
      (distillableEntanglement_mono hlo ρ)

/-- **Equivalence of positive asymptotic rate and single-pair operational distillability across
all protocol classes `LOCC_ℕ ≤ P ≤ cl(SEP)`:**
`0 < distillableEntanglement P ρ ↔ IsOperationallyDistillable P ρ`. -/
theorem distillableEntanglement_pos_iff_isOperationallyDistillable_of_sandwiched
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {P : BipartiteProtocolClass}
    (hlo : ClassLe IsBipartiteFiniteRoundLOCC P)
    (hhi : ClassLe P IsSeparableTPChannelClosure)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    0 < distillableEntanglement P ρ ↔ IsOperationallyDistillable P ρ :=
  (distillableEntanglement_pos_iff_isFiniteCopyDistillable_of_sandwiched hlo hhi hρ hρtr).trans
    (isOperationallyDistillable_iff_isFiniteCopyDistillable_of_sandwiched hlo hhi hρ hρtr).symm

end PositiveRateEquivalence

/-! ## Section 3: Unconditional Shor–Smolin–Terhal nonadditivity and nonconvexity -/

section ShorSmolinTerhal

/-- Blocking `N` copies preserves finite-copy undistillability. -/
theorem isFiniteCopyUndistillable_bipartiteCopies {A B : Type} [Fintype A] [Fintype B]
    (N : ℕ) {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef)
    (hundist : IsFiniteCopyUndistillable ρ) :
    IsFiniteCopyUndistillable (bipartiteCopies N ρ) := by
  cases N with
  | zero =>
      apply isFiniteCopyUndistillable_of_partialTransposeLeft_posSemidef
      have h1 : Matrix.partialTransposeLeft (bipartiteCopies 0 ρ) = bipartiteCopies 0 ρ := by
        ext ⟨a, b⟩ ⟨a', b'⟩
        simp [Matrix.partialTransposeLeft_apply, bipartiteCopies_apply]
      rw [h1]
      exact bipartiteCopies_posSemidef 0 hρ
  | succ N =>
      rw [isFiniteCopyUndistillable_iff_not_isFiniteCopyDistillable]
      rintro ⟨m, hm_dist⟩
      have hm_pos : 0 < m := hm_dist.1
      have hprod_pos : 0 < m * (N + 1) := Nat.mul_pos hm_pos (Nat.succ_pos N)
      have hρN_psd : (bipartiteCopies (N + 1) ρ).PosSemidef := bipartiteCopies_posSemidef (N + 1) hρ
      obtain ⟨_, KA, KB, hgt⟩ :=
        (isNDistillable_iff_exists_localFilter_bellOverlap_gt_half_trace m hρN_psd.1).mp hm_dist
      let S := (SeparableOperation.single KA KB).reindex
        (flattenCopiesEquiv m (N + 1) A) (flattenCopiesEquiv m (N + 1) B)
        (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2))
      have hSmap : S.map (bipartiteCopies (m * (N + 1)) ρ) =
          (KA ⊗ₖ KB) * bipartiteCopies m (bipartiteCopies (N + 1) ρ) * (KA ⊗ₖ KB)ᴴ := by
        rw [bipartiteCopies_mul_eq_submatrix]
        simpa [S, SeparableOperation.map_single] using
          SeparableOperation.map_reindex_submatrix (SeparableOperation.single KA KB)
            (flattenCopiesEquiv m (N + 1) A) (flattenCopiesEquiv m (N + 1) B)
            (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2))
            (bipartiteCopies m (bipartiteCopies (N + 1) ρ))
      have hSmap_eq :
          (S.left () ⊗ₖ S.right ()) * bipartiteCopies (m * (N + 1)) ρ *
              (S.left () ⊗ₖ S.right ())ᴴ =
            S.map (bipartiteCopies (m * (N + 1)) ρ) := by
        rw [SeparableOperation.map_apply]
        change _ = ∑ _ : Unit, _
        simp
      have hdist_prod : IsNDistillable (m * (N + 1)) ρ := by
        rw [isNDistillable_iff_exists_localFilter_bellOverlap_gt_half_trace (m * (N + 1)) hρ.1]
        refine ⟨hprod_pos, S.left (), S.right (), ?_⟩
        rw [hSmap_eq, hSmap]
        exact hgt
      exact (isNUndistillable_iff_not_isNDistillable (m * (N + 1)) ρ).mp (hundist (m * (N + 1)))
        hdist_prod

/-- **Shor–Smolin–Terhal nonadditivity (PRL 86, 2681, 2001):**
given ANY NPT finite-copy undistillable density matrix `ρ` and any `N > 0`, there exists a
normalized PPT entangled state `σ` such that for every protocol class `P` with
`IsBipartiteFiniteRoundLOCC ≤ P ≤ IsSeparableTPChannelClosure`:
`E_D^P(ρ^{⊗ N}) = 0`, `E_D^P(σ) = 0`, and `0 < E_D^P(ρ^{⊗ N} ⊠ σ)`
(hence `E_D^P(ρ^{⊗ N}) + E_D^P(σ) < E_D^P(ρ^{⊗ N} ⊠ σ)`). -/
theorem exists_ppt_entangled_distillableEntanglement_superadditive_of_npt_undistillable
    {dA dB N : ℕ} (hN : 0 < N)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hnppt : ¬ Matrix.IsPPT ρ) (hundist : IsFiniteCopyUndistillable ρ) :
    ∃ (dC dD : ℕ) (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ),
      σ.PosSemidef ∧ σ.trace = 1 ∧ Matrix.IsPPT σ ∧ ¬ Matrix.IsSeparable σ ∧
      ∀ {P : BipartiteProtocolClass},
        ClassLe IsBipartiteFiniteRoundLOCC P →
        ClassLe P IsSeparableTPChannelClosure →
        distillableEntanglement P (bipartiteCopies N ρ) = 0 ∧
        distillableEntanglement P σ = 0 ∧
        0 < distillableEntanglement P (bipartiteTensor (bipartiteCopies N ρ) σ) ∧
        distillableEntanglement P (bipartiteCopies N ρ) + distillableEntanglement P σ <
          distillableEntanglement P (bipartiteTensor (bipartiteCopies N ρ) σ) := by
  obtain ⟨_, dC, dD, σ, hσpsd, hσtr, hσppt, hσent, hdist1⟩ :=
    klcWitnessCopies_nonDecomposable_and_exists_ppt_entangled_superactivation hN hρ hρtr hnppt
      (hundist N)
  refine ⟨dC, dD, σ, hσpsd, hσtr, hσppt, hσent, fun {P} hlo hhi ↦ ?_⟩
  have hρN_psd : (bipartiteCopies N ρ).PosSemidef := bipartiteCopies_posSemidef N hρ
  have hρN_tr : (bipartiteCopies N ρ).trace = 1 := trace_bipartiteCopies_eq_one N hρtr
  have h0_ρN : distillableEntanglement P (bipartiteCopies N ρ) = 0 :=
    distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable hhi hρN_psd hρN_tr
      (isFiniteCopyUndistillable_bipartiteCopies N hρ hundist)
  have h0_σ : distillableEntanglement P σ = 0 :=
    distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable hhi hσpsd hσtr
      (isFiniteCopyUndistillable_of_partialTransposeLeft_posSemidef hσppt)
  have hten_psd : (bipartiteTensor (bipartiteCopies N ρ) σ).PosSemidef :=
    bipartiteTensor_posSemidef hρN_psd hσpsd
  have hten_tr : (bipartiteTensor (bipartiteCopies N ρ) σ).trace = 1 := by
    rw [trace_bipartiteTensor, hρN_tr, hσtr, mul_one]
  have hpos : 0 < distillableEntanglement P (bipartiteTensor (bipartiteCopies N ρ) σ) :=
    (distillableEntanglement_pos_iff_isFiniteCopyDistillable_of_sandwiched hlo hhi
      hten_psd hten_tr).mpr ⟨1, hdist1⟩
  refine ⟨h0_ρN, h0_σ, hpos, ?_⟩
  rwa [h0_ρN, h0_σ, zero_add]

/-! ### Local orthogonal block embeddings for nonconvexity -/

private def embedLeftMat (dA dC : ℕ) : Matrix (Fin (dA + dC)) (Fin dA) ℂ :=
  Matrix.of fun i a ↦ if i = Fin.castAdd dC a then 1 else 0

private def embedRightMat (dA dC : ℕ) : Matrix (Fin (dA + dC)) (Fin dC) ℂ :=
  Matrix.of fun i c ↦ if i = Fin.natAdd dA c then 1 else 0

private theorem embedLeftMat_conjTranspose_mul_self (dA dC : ℕ) :
    (embedLeftMat dA dC)ᴴ * embedLeftMat dA dC = 1 := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedLeftMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castAdd dC a)]
  · by_cases h : a = a'
    · subst h; simp
    · have hne : Fin.castAdd dC a ≠ Fin.castAdd dC a' := fun heq ↦
        h (Fin.castAdd_injective dA dC heq)
      simp [h, hne]
  · intro i _ hi; simp [hi]
  · simp

private theorem embedRightMat_conjTranspose_mul_self (dA dC : ℕ) :
    (embedRightMat dA dC)ᴴ * embedRightMat dA dC = 1 := by
  ext c c'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedRightMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.natAdd dA c)]
  · by_cases h : c = c'
    · subst h; simp
    · have hne : Fin.natAdd dA c ≠ Fin.natAdd dA c' := fun heq ↦
        h (Fin.natAdd_injective dC dA heq)
      simp [h, hne]
  · intro i _ hi; simp [hi]
  · simp

private theorem embedLeftMat_conjTranspose_mul_embedRightMat (dA dC : ℕ) :
    (embedLeftMat dA dC)ᴴ * embedRightMat dA dC = 0 := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedLeftMat, embedRightMat,
    Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h1 : i = Fin.castAdd dC a
  · subst h1
    have hne : Fin.castAdd dC a ≠ Fin.natAdd dA c := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    simp [hne]
  · simp [h1]

private theorem embedRightMat_conjTranspose_mul_embedLeftMat (dA dC : ℕ) :
    (embedRightMat dA dC)ᴴ * embedLeftMat dA dC = 0 := by
  have h := congrArg Matrix.conjTranspose (embedLeftMat_conjTranspose_mul_embedRightMat dA dC)
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h

private def blockLeft {dA dB dC dD : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix (Fin (dA + dC) × Fin (dB + dD)) (Fin (dA + dC) × Fin (dB + dD)) ℂ :=
  (embedLeftMat dA dC ⊗ₖ embedLeftMat dB dD) * ρ * (embedLeftMat dA dC ⊗ₖ embedLeftMat dB dD)ᴴ

private def blockRight {dA dB dC dD : ℕ}
    (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ) :
    Matrix (Fin (dA + dC) × Fin (dB + dD)) (Fin (dA + dC) × Fin (dB + dD)) ℂ :=
  (embedRightMat dA dC ⊗ₖ embedRightMat dB dD) * σ * (embedRightMat dA dC ⊗ₖ embedRightMat dB dD)ᴴ

private theorem trace_blockLeft {dA dB dC dD : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (blockLeft (dC := dC) (dD := dD) ρ).trace = ρ.trace := by
  rw [blockLeft, Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, embedLeftMat_conjTranspose_mul_self,
    embedLeftMat_conjTranspose_mul_self, Matrix.one_kronecker_one, Matrix.one_mul]

private theorem trace_blockRight {dA dB dC dD : ℕ}
    (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ) :
    (blockRight (dA := dA) (dB := dB) σ).trace = σ.trace := by
  rw [blockRight, Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, embedRightMat_conjTranspose_mul_self,
    embedRightMat_conjTranspose_mul_self, Matrix.one_kronecker_one, Matrix.one_mul]

private theorem project_blockLeft {dA dB dC dD : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    ((embedLeftMat dA dC)ᴴ ⊗ₖ (embedLeftMat dB dD)ᴴ) * blockLeft (dC := dC) (dD := dD) ρ *
      ((embedLeftMat dA dC)ᴴ ⊗ₖ (embedLeftMat dB dD)ᴴ)ᴴ = ρ := by
  rw [blockLeft, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, embedLeftMat_conjTranspose_mul_self,
    embedLeftMat_conjTranspose_mul_self, Matrix.one_kronecker_one, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, embedLeftMat_conjTranspose_mul_self,
    embedLeftMat_conjTranspose_mul_self, Matrix.one_kronecker_one, Matrix.mul_one]

private theorem project_blockRight {dA dB dC dD : ℕ}
    (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ) :
    ((embedRightMat dA dC)ᴴ ⊗ₖ (embedRightMat dB dD)ᴴ) * blockRight (dA := dA) (dB := dB) σ *
      ((embedRightMat dA dC)ᴴ ⊗ₖ (embedRightMat dB dD)ᴴ)ᴴ = σ := by
  rw [blockRight, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, embedRightMat_conjTranspose_mul_self,
    embedRightMat_conjTranspose_mul_self, Matrix.one_kronecker_one, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, embedRightMat_conjTranspose_mul_self,
    embedRightMat_conjTranspose_mul_self, Matrix.one_kronecker_one, Matrix.mul_one]

private theorem isFiniteCopyUndistillable_blockLeft {dA dB dC dD : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hundist : IsFiniteCopyUndistillable ρ) :
    IsFiniteCopyUndistillable (blockLeft (dC := dC) (dD := dD) ρ) := by
  rw [isFiniteCopyUndistillable_iff_not_isFiniteCopyDistillable]
  rintro ⟨K, hKdist⟩
  have hKpos : 0 < K := hKdist.1
  have hLpsd : (blockLeft (dC := dC) (dD := dD) ρ).PosSemidef := hρ.mul_mul_conjTranspose_same _
  obtain ⟨_, KA, KB, hgt⟩ :=
    (isNDistillable_iff_exists_localFilter_bellOverlap_gt_half_trace K hLpsd.1).mp hKdist
  let EA : Matrix (Fin K → Fin (dA + dC)) (Fin K → Fin dA) ℂ :=
    Matrix.piKronecker fun _ ↦ embedLeftMat dA dC
  let EB : Matrix (Fin K → Fin (dB + dD)) (Fin K → Fin dB) ℂ :=
    Matrix.piKronecker fun _ ↦ embedLeftMat dB dD
  have hcopy : bipartiteCopies K (blockLeft (dC := dC) (dD := dD) ρ) =
      (EA ⊗ₖ EB) * bipartiteCopies K ρ * (EA ⊗ₖ EB)ᴴ := by
    have h1 := SeparableOperation.map_tensorCopies_bipartiteCopies K
      (SeparableOperation.single (embedLeftMat dA dC) (embedLeftMat dB dD)) ρ
    simpa only [EA, EB, blockLeft, SeparableOperation.map_apply, SeparableOperation.tensorCopies,
      SeparableOperation.single, Finset.univ_unique, Finset.sum_singleton] using h1.symm
  have hdistK : IsNDistillable K ρ := by
    rw [isNDistillable_iff_exists_localFilter_bellOverlap_gt_half_trace K hρ.1]
    refine ⟨hKpos, KA * EA, KB * EB, ?_⟩
    have hmul : ((KA * EA) ⊗ₖ (KB * EB)) * bipartiteCopies K ρ * ((KA * EA) ⊗ₖ (KB * EB))ᴴ =
        (KA ⊗ₖ KB) * bipartiteCopies K (blockLeft (dC := dC) (dD := dD) ρ) * (KA ⊗ₖ KB)ᴴ := by
      rw [hcopy, Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rwa [hmul]
  exact (isNUndistillable_iff_not_isNDistillable K ρ).mp (hundist K) hdistK

private theorem bipartiteCopies_two_factor_sandwich
    {A1 A2 B1 B2 A B : Type} [Fintype A] [Fintype B]
    (LA : Matrix A1 A ℂ) (RA : Matrix A2 A ℂ) (LB : Matrix B1 B ℂ) (RB : Matrix B2 B ℂ)
    (X Y : Matrix (A × B) (A × B) ℂ) :
    ((Matrix.of fun (x : A1 × A2) (f : Fin 2 → A) ↦ LA x.1 (f 0) * RA x.2 (f 1)) ⊗ₖ
      (Matrix.of fun (y : B1 × B2) (g : Fin 2 → B) ↦ LB y.1 (g 0) * RB y.2 (g 1))) *
      (Matrix.of fun (p q : (Fin 2 → A) × (Fin 2 → B)) ↦
        X (p.1 0, p.2 0) (q.1 0, q.2 0) * Y (p.1 1, p.2 1) (q.1 1, q.2 1)) *
      ((Matrix.of fun (x : A1 × A2) (f : Fin 2 → A) ↦ LA x.1 (f 0) * RA x.2 (f 1)) ⊗ₖ
        (Matrix.of fun (y : B1 × B2) (g : Fin 2 → B) ↦ LB y.1 (g 0) * RB y.2 (g 1)))ᴴ =
    bipartiteTensor ((LA ⊗ₖ LB) * X * (LA ⊗ₖ LB)ᴴ) ((RA ⊗ₖ RB) * Y * (RA ⊗ₖ RB)ᴴ) := by
  ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
  let e2 : ((Fin 2 → A) × (Fin 2 → B)) ≃ ((A × B) × (A × B)) :=
    { toFun := fun p ↦ ((p.1 0, p.2 0), (p.1 1, p.2 1))
      invFun := fun r ↦ (![r.1.1, r.2.1], ![r.1.2, r.2.2])
      left_inv := fun ⟨f, g⟩ ↦ by ext i <;> fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    bipartiteTensor_apply, Matrix.of_apply]
  rw [← e2.symm.sum_comp]
  have hinner : ∀ q : (A × B) × (A × B),
      (∑ p : (Fin 2 → A) × (Fin 2 → B),
        LA a (p.1 0) * RA c (p.1 1) * (LB b (p.2 0) * RB d (p.2 1)) *
          (X (p.1 0, p.2 0) ((e2.symm q).1 0, (e2.symm q).2 0) *
            Y (p.1 1, p.2 1) ((e2.symm q).1 1, (e2.symm q).2 1))) =
      (∑ p0 : A × B, LA a p0.1 * LB b p0.2 * X p0 q.1) *
      (∑ p1 : A × B, RA c p1.1 * RB d p1.2 * Y p1 q.2) := by
    intro q
    rw [← e2.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p0 _ ↦ Finset.sum_congr rfl fun p1 _ ↦ ?_
    dsimp only [e2, Equiv.coe_fn_symm_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [hinner]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun q0 _ ↦ Finset.sum_congr rfl fun q1 _ ↦ ?_
  dsimp only [e2, Equiv.coe_fn_symm_mk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul']
  ring

private theorem mix_two_copies_extract {dA dB dC dD : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ) :
    let mix := (1 / 2 : ℂ) • blockLeft (dC := dC) (dD := dD) ρ +
      (1 / 2 : ℂ) • blockRight (dA := dA) (dB := dB) σ
    let PA : Matrix (Fin dA × Fin dC) (Fin 2 → Fin (dA + dC)) ℂ :=
      Matrix.of fun x f ↦ (embedLeftMat dA dC)ᴴ x.1 (f 0) * (embedRightMat dA dC)ᴴ x.2 (f 1)
    let PB : Matrix (Fin dB × Fin dD) (Fin 2 → Fin (dB + dD)) ℂ :=
      Matrix.of fun y g ↦ (embedLeftMat dB dD)ᴴ y.1 (g 0) * (embedRightMat dB dD)ᴴ y.2 (g 1)
    (PA ⊗ₖ PB) * bipartiteCopies 2 mix * (PA ⊗ₖ PB)ᴴ =
      ((1 / 4 : ℝ) : ℂ) • bipartiteTensor ρ σ := by
  intro mix PA PB
  have hcopy2 : bipartiteCopies 2 mix =
      Matrix.of fun (p q : (Fin 2 → Fin (dA + dC)) × (Fin 2 → Fin (dB + dD))) ↦
        mix (p.1 0, p.2 0) (q.1 0, q.2 0) * mix (p.1 1, p.2 1) (q.1 1, q.2 1) := by
    ext ⟨pA, pB⟩ ⟨qA, qB⟩
    simp [bipartiteCopies_apply, Fin.prod_univ_two]
  rw [hcopy2]
  dsimp only [PA, PB]
  rw [bipartiteCopies_two_factor_sandwich]
  have hLmix :
      ((embedLeftMat dA dC)ᴴ ⊗ₖ (embedLeftMat dB dD)ᴴ) * mix *
        ((embedLeftMat dA dC)ᴴ ⊗ₖ (embedLeftMat dB dD)ᴴ)ᴴ = (1 / 2 : ℂ) • ρ := by
    have hzero :
        ((embedLeftMat dA dC)ᴴ ⊗ₖ (embedLeftMat dB dD)ᴴ) *
            blockRight (dA := dA) (dB := dB) σ *
          ((embedLeftMat dA dC)ᴴ ⊗ₖ (embedLeftMat dB dD)ᴴ)ᴴ = 0 := by
      simp only [blockRight, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
        embedLeftMat_conjTranspose_mul_embedRightMat, Matrix.zero_kronecker, Matrix.zero_mul]
    simp only [mix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hzero, smul_zero, add_zero, project_blockLeft]
  have hRmix :
      ((embedRightMat dA dC)ᴴ ⊗ₖ (embedRightMat dB dD)ᴴ) * mix *
        ((embedRightMat dA dC)ᴴ ⊗ₖ (embedRightMat dB dD)ᴴ)ᴴ = (1 / 2 : ℂ) • σ := by
    have hzero :
        ((embedRightMat dA dC)ᴴ ⊗ₖ (embedRightMat dB dD)ᴴ) *
            blockLeft (dC := dC) (dD := dD) ρ *
          ((embedRightMat dA dC)ᴴ ⊗ₖ (embedRightMat dB dD)ᴴ)ᴴ = 0 := by
      simp only [blockLeft, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
        embedRightMat_conjTranspose_mul_embedLeftMat, Matrix.zero_kronecker, Matrix.zero_mul]
    simp only [mix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hzero, smul_zero, zero_add, project_blockRight]
  rw [hLmix, hRmix]
  ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
  simp only [bipartiteTensor_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

private theorem isNDistillable_two_half_mix {dA dB dC dD : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hdist1 : IsNDistillable 1 (bipartiteTensor (bipartiteCopies 1 ρ) σ)) :
    IsNDistillable 2 ((1 / 2 : ℂ) • blockLeft (dC := dC) (dD := dD) ρ +
      (1 / 2 : ℂ) • blockRight (dA := dA) (dB := dB) σ) := by
  let mix := (1 / 2 : ℂ) • blockLeft (dC := dC) (dD := dD) ρ +
    (1 / 2 : ℂ) • blockRight (dA := dA) (dB := dB) σ
  have hmix_psd : mix.PosSemidef :=
    ((hρ.mul_mul_conjTranspose_same _).smul
      (by rw [Complex.le_def]; norm_num : (0 : ℂ) ≤ 1 / 2)).add
    ((hσ.mul_mul_conjTranspose_same _).smul
      (by rw [Complex.le_def]; norm_num : (0 : ℂ) ≤ 1 / 2))
  have hten_psd : (bipartiteTensor (bipartiteCopies 1 ρ) σ).PosSemidef :=
    bipartiteTensor_posSemidef (bipartiteCopies_posSemidef 1 hρ) hσ
  obtain ⟨_, LA, LB, hgt⟩ :=
    (isNDistillable_iff_exists_localFilter_bellOverlap_gt_half_trace 1 hten_psd.1).mp hdist1
  let eA1 : (Fin dA × Fin dC) ≃ (Fin 1 → (Fin 1 → Fin dA) × Fin dC) :=
    (Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin dA)).symm (Equiv.refl (Fin dC))).trans
      (Equiv.funUnique (Fin 1) _).symm
  let eB1 : (Fin dB × Fin dD) ≃ (Fin 1 → (Fin 1 → Fin dB) × Fin dD) :=
    (Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin dB)).symm (Equiv.refl (Fin dD))).trans
      (Equiv.funUnique (Fin 1) _).symm
  let LA' : Matrix (Fin 2) (Fin dA × Fin dC) ℂ := LA.submatrix id eA1
  let LB' : Matrix (Fin 2) (Fin dB × Fin dD) ℂ := LB.submatrix id eB1
  have hten_eq :
      (LA' ⊗ₖ LB') * bipartiteTensor ρ σ * (LA' ⊗ₖ LB')ᴴ =
        (LA ⊗ₖ LB) * bipartiteCopies 1 (bipartiteTensor (bipartiteCopies 1 ρ) σ) *
          (LA ⊗ₖ LB)ᴴ := by
    have hsub : bipartiteTensor ρ σ =
        (bipartiteCopies 1 (bipartiteTensor (bipartiteCopies 1 ρ) σ)).submatrix
          (Equiv.prodCongr eA1 eB1) (Equiv.prodCongr eA1 eB1) := by
      ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
      simp [bipartiteTensor_apply, bipartiteCopies_apply, eA1, eB1]
    rw [hsub]
    have hrew := SeparableOperation.map_reindex_submatrix (SeparableOperation.single LA LB)
      eA1 eB1 (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2))
      (bipartiteCopies 1 (bipartiteTensor (bipartiteCopies 1 ρ) σ))
    rw [SeparableOperation.map_apply, SeparableOperation.map_single] at hrew
    change (∑ _ : Unit, _) = _ at hrew
    simpa [LA', LB', SeparableOperation.reindex, SeparableOperation.single] using hrew
  let PA : Matrix (Fin dA × Fin dC) (Fin 2 → Fin (dA + dC)) ℂ :=
    Matrix.of fun x f ↦
      (embedLeftMat dA dC)ᴴ x.1 (f 0) * (embedRightMat dA dC)ᴴ x.2 (f 1)
  let PB : Matrix (Fin dB × Fin dD) (Fin 2 → Fin (dB + dD)) ℂ :=
    Matrix.of fun y g ↦
      (embedLeftMat dB dD)ᴴ y.1 (g 0) * (embedRightMat dB dD)ᴴ y.2 (g 1)
  have hP_extract :
      (PA ⊗ₖ PB) * bipartiteCopies 2 mix * (PA ⊗ₖ PB)ᴴ =
        ((1 / 4 : ℝ) : ℂ) • bipartiteTensor ρ σ :=
    mix_two_copies_extract ρ σ
  rw [isNDistillable_iff_exists_localFilter_bellOverlap_gt_half_trace 2 hmix_psd.1]
  refine ⟨by decide, LA' * PA, LB' * PB, ?_⟩
  have hcomp :
      ((LA' * PA) ⊗ₖ (LB' * PB)) * bipartiteCopies 2 mix * ((LA' * PA) ⊗ₖ (LB' * PB))ᴴ =
        ((1 / 4 : ℝ) : ℂ) •
          ((LA ⊗ₖ LB) * bipartiteCopies 1 (bipartiteTensor (bipartiteCopies 1 ρ) σ) *
            (LA ⊗ₖ LB)ᴴ) := by
    rw [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
    calc (LA' ⊗ₖ LB') * (PA ⊗ₖ PB) * bipartiteCopies 2 mix * ((PA ⊗ₖ PB)ᴴ * (LA' ⊗ₖ LB')ᴴ)
        = (LA' ⊗ₖ LB') * ((PA ⊗ₖ PB) * bipartiteCopies 2 mix * (PA ⊗ₖ PB)ᴴ) *
            (LA' ⊗ₖ LB')ᴴ := by simp only [Matrix.mul_assoc]
      _ = ((1 / 4 : ℝ) : ℂ) • ((LA' ⊗ₖ LB') * bipartiteTensor ρ σ * (LA' ⊗ₖ LB')ᴴ) := by
            rw [hP_extract, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [hten_eq]
  dsimp only
  rw [hcomp, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hsmul_eq :
      (((1 / 4 : ℝ) : ℂ) •
        ((LA ⊗ₖ LB) * bipartiteCopies 1 (bipartiteTensor (bipartiteCopies 1 ρ) σ) *
          (LA ⊗ₖ LB)ᴴ)) =
        (1 / 4 : ℝ) •
          ((LA ⊗ₖ LB) * bipartiteCopies 1 (bipartiteTensor (bipartiteCopies 1 ρ) σ) *
            (LA ⊗ₖ LB)ᴴ) := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul_eq, Matrix.maxEntangledOverlap_smul_real]
  linarith

/-- **Shor–Smolin–Terhal nonconvexity (PRL 86, 2681, 2001, eqs. (3)–(5)):**
given ANY NPT finite-copy undistillable density matrix `ρ`, there exist dimensions `d₁, d₂` and
two density matrices `ρ₁, ρ₂` on the same bipartite Hilbert space `Fin d₁ × Fin d₂`
(`ρ₁` NPT finite-copy undistillable, `ρ₂` PPT entangled) such that for every protocol class `P`
with `IsBipartiteFiniteRoundLOCC ≤ P ≤ IsSeparableTPChannelClosure`:
`E_D^P(ρ₁) = 0`, `E_D^P(ρ₂) = 0`, and `0 < E_D^P((1 / 2) • ρ₁ + (1 / 2) • ρ₂)`
(violating convexity of `E_D^P`). -/
theorem exists_sameSpace_distillableEntanglement_nonconvex_of_npt_undistillable
    {dA dB : ℕ} {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hnppt : ¬ Matrix.IsPPT ρ) (hundist : IsFiniteCopyUndistillable ρ) :
    ∃ (d₁ d₂ : ℕ) (ρ₁ ρ₂ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ),
      (ρ₁.PosSemidef ∧ ρ₁.trace = 1 ∧ ¬ Matrix.IsPPT ρ₁ ∧ IsFiniteCopyUndistillable ρ₁) ∧
      (ρ₂.PosSemidef ∧ ρ₂.trace = 1 ∧ Matrix.IsPPT ρ₂ ∧ ¬ Matrix.IsSeparable ρ₂) ∧
      (((1 / 2 : ℂ) • ρ₁ + (1 / 2 : ℂ) • ρ₂).PosSemidef ∧
        ((1 / 2 : ℂ) • ρ₁ + (1 / 2 : ℂ) • ρ₂).trace = 1) ∧
      ∀ {P : BipartiteProtocolClass},
        ClassLe IsBipartiteFiniteRoundLOCC P →
        ClassLe P IsSeparableTPChannelClosure →
        distillableEntanglement P ρ₁ = 0 ∧
        distillableEntanglement P ρ₂ = 0 ∧
        0 < distillableEntanglement P ((1 / 2 : ℂ) • ρ₁ + (1 / 2 : ℂ) • ρ₂) ∧
        (1 / 2 : ℝ≥0∞) * distillableEntanglement P ρ₁ +
            (1 / 2 : ℝ≥0∞) * distillableEntanglement P ρ₂ <
          distillableEntanglement P ((1 / 2 : ℂ) • ρ₁ + (1 / 2 : ℂ) • ρ₂) := by
  obtain ⟨_, dC, dD, σ, hσpsd, hσtr, hσppt, hσent, hdist1⟩ :=
    klcWitnessCopies_nonDecomposable_and_exists_ppt_entangled_superactivation (N := 1) one_pos
      hρ hρtr hnppt (hundist 1)
  let ρ₁ : Matrix (Fin (dA + dC) × Fin (dB + dD)) (Fin (dA + dC) × Fin (dB + dD)) ℂ :=
    blockLeft ρ
  let ρ₂ : Matrix (Fin (dA + dC) × Fin (dB + dD)) (Fin (dA + dC) × Fin (dB + dD)) ℂ :=
    blockRight σ
  let mix := (1 / 2 : ℂ) • ρ₁ + (1 / 2 : ℂ) • ρ₂
  have hρ₁_psd : ρ₁.PosSemidef := hρ.mul_mul_conjTranspose_same _
  have hρ₁_tr : ρ₁.trace = 1 := (trace_blockLeft ρ).trans hρtr
  have hρ₁_nppt : ¬ Matrix.IsPPT ρ₁ := by
    intro hppt
    apply hnppt
    rw [Matrix.IsPPT]
    have hproj := project_blockLeft (dC := dC) (dD := dD) ρ
    have hpt_proj :
        Matrix.partialTransposeLeft ρ =
          (((embedLeftMat dA dC)ᴴ.map star) ⊗ₖ (embedLeftMat dB dD)ᴴ) *
            Matrix.partialTransposeLeft ρ₁ *
            (((embedLeftMat dA dC)ᴴ.map star) ⊗ₖ (embedLeftMat dB dD)ᴴ)ᴴ := by
      rw [← Matrix.partialTransposeLeft_product_sandwich, hproj]
    rw [hpt_proj]
    exact hppt.mul_mul_conjTranspose_same _
  have hρ₁_undist : IsFiniteCopyUndistillable ρ₁ := isFiniteCopyUndistillable_blockLeft hρ hundist
  have hρ₂_psd : ρ₂.PosSemidef := hσpsd.mul_mul_conjTranspose_same _
  have hρ₂_tr : ρ₂.trace = 1 := (trace_blockRight σ).trans hσtr
  have hρ₂_ppt : Matrix.IsPPT ρ₂ := by
    rw [Matrix.IsPPT]
    dsimp only [ρ₂]
    rw [blockRight, Matrix.partialTransposeLeft_product_sandwich]
    exact hσppt.mul_mul_conjTranspose_same _
  have hρ₂_ent : ¬ Matrix.IsSeparable ρ₂ := by
    intro hsep
    apply hσent
    obtain ⟨ι, hι, A, B, hAB, hsum⟩ := hsep
    refine ⟨ι, hι,
      fun i ↦ (embedRightMat dA dC)ᴴ * A i * ((embedRightMat dA dC)ᴴ)ᴴ,
      fun i ↦ (embedRightMat dB dD)ᴴ * B i * ((embedRightMat dB dD)ᴴ)ᴴ,
      fun i ↦ ⟨(hAB i).1.mul_mul_conjTranspose_same _, (hAB i).2.mul_mul_conjTranspose_same _⟩,
      ?_⟩
    have hproj := project_blockRight (dA := dA) (dB := dB) σ
    rw [← hproj]
    dsimp only [ρ₂] at hsum
    rw [hsum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  have hmix_psd : mix.PosSemidef :=
    (hρ₁_psd.smul (by rw [Complex.le_def]; norm_num : (0 : ℂ) ≤ 1 / 2)).add
      (hρ₂_psd.smul (by rw [Complex.le_def]; norm_num : (0 : ℂ) ≤ 1 / 2))
  have hmix_tr : mix.trace = 1 := by
    simp only [mix, Matrix.trace_add, Matrix.trace_smul, hρ₁_tr, hρ₂_tr, smul_eq_mul, mul_one]
    norm_num
  have hmix_dist2 : IsNDistillable 2 mix := isNDistillable_two_half_mix hρ hσpsd hdist1
  refine ⟨dA + dC, dB + dD, ρ₁, ρ₂,
    ⟨hρ₁_psd, hρ₁_tr, hρ₁_nppt, hρ₁_undist⟩,
    ⟨hρ₂_psd, hρ₂_tr, hρ₂_ppt, hρ₂_ent⟩,
    ⟨hmix_psd, hmix_tr⟩,
    fun {P} hlo hhi ↦ ?_⟩
  have h0_1 : distillableEntanglement P ρ₁ = 0 :=
    distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable hhi hρ₁_psd hρ₁_tr hρ₁_undist
  have h0_2 : distillableEntanglement P ρ₂ = 0 :=
    distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable hhi hρ₂_psd hρ₂_tr
      (isFiniteCopyUndistillable_of_partialTransposeLeft_posSemidef hρ₂_ppt)
  have hpos : 0 < distillableEntanglement P mix :=
    (distillableEntanglement_pos_iff_isFiniteCopyDistillable_of_sandwiched hlo hhi
      hmix_psd hmix_tr).mpr ⟨2, hmix_dist2⟩
  refine ⟨h0_1, h0_2, hpos, ?_⟩
  rw [h0_1, h0_2, mul_zero, add_zero]
  exact hpos

end ShorSmolinTerhal

end QuantumCircuit
