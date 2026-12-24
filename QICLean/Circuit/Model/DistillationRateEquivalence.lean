/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.BipartiteChoi
public import QICLean.Channel.Entanglement.FiniteCopyDistillability
public import QICLean.Channel.Entanglement.Separable
public import QICLean.Channel.Entanglement.SeparableOperationTensor
public import QICLean.Circuit.Model.Distillation
import QICLean.Channel.Entanglement.Superactivation
import QICLean.Circuit.Model.BipartiteRateTransfer
import QICLean.Circuit.Model.HashingDistillation
import QICLean.Channel.Dilation.Stinespring
import QICLean.Channel.Entanglement.TwoQubitDistillability
public import QICLean.Channel.Entanglement.DistillationNonadditivity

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

@[expose] public section

open Filter Matrix ManyBody QuantumInfo Topology
open scoped BigOperators ComplexOrder MatrixOrder Kronecker NNReal ENNReal

namespace QuantumCircuit

/-! ## Section 1: Block-rate transfer under finite-round bipartite LOCC -/

section BlockRateTransfer

/-- Block-rate transfer: if a finite-round LOCC map turns `M > 0` copies of a unit-trace state `ρ`
into a two-qubit state achieving distillation rate `1 / 2` under `IsBipartiteFiniteRoundLOCC`,
then `ρ` achieves rate `(4 * M)⁻¹`. The factor `4` in place of `2` absorbs the rounding. -/
private theorem isAchievableDistillationRate_inv_four_mul_of_prep
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρtr : ρ.trace = 1) {M : ℕ} (hM : 0 < M)
    {Φ : BipartiteSuperoperator (Fin M → A) (Fin M → B) (Fin 2) (Fin 2)}
    (hΦ : IsBipartiteFiniteRoundLOCC Φ)
    (hτ : IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC
      (Φ (bipartiteCopies M ρ)) (1 / 2 : ℝ≥0)) :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC ρ (((4 * M : ℕ) : ℝ≥0)⁻¹) := by
  obtain ⟨Λ, hΛ, herr⟩ := hτ
  obtain ⟨C, hC, rfl⟩ := hΦ.exists_circuit
  have hdiv : Tendsto (fun n : ℕ ↦ n / M) atTop atTop := Nat.tendsto_div_const_atTop hM.ne'
  refine isAchievableDistillationRate_of_tendsto (herr.comp hdiv)
    ((hdiv.eventually hΛ).mono fun n hq k hk ↦ ?_)
  have hk_le : k ≤ Nat.floor (((1 / 2 : ℝ≥0) : ℝ) * ((n / M : ℕ) : ℝ)) := by
    have h₁ : k = n / (4 * M) := by
      rw [hk, ← Nat.floor_div_eq_div (K := ℝ)]; congr 1; push_cast; ring
    have h₂ : Nat.floor (((1 / 2 : ℝ≥0) : ℝ) * ((n / M : ℕ) : ℝ)) = n / M / 2 := by
      generalize n / M = q
      rw [← Nat.floor_div_eq_div (K := ℝ)]; congr 1; push_cast; ring
    rw [h₁, h₂, mul_comm 4 M, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_left (by decide) (by decide)
  obtain ⟨F, hF, hFmap⟩ := exists_isBipartiteFiniteRoundLOCC_blocks hρtr (Nat.div_mul_le_self n M)
  obtain ⟨Φ', hΦ', hle⟩ := (hq.comp ((isBipartiteFiniteRoundLOCC_toSeparableOperation _
    (forall_isTP_bipartiteTensorCopies hC (n / M))).comp hF)).exists_fewer_pairs hk_le
  refine ⟨Φ', hΦ', (hle _).trans_eq ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hFmap,
    toSeparableOperation_map_bipartiteTensorCopies]
  rfl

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
  have hov : 99 / 100 ≤ Matrix.maxEntangledOverlap 2 (Φ (bipartiteCopies M ρ)) := by
    linarith [Matrix.one_sub_traceNorm_le_maxEntangledOverlap (d := 2) (by decide)
      (Φ (bipartiteCopies M ρ))]
  have hτ := isAchievableDistillationRate_half_of_maxEntangledOverlap_ge
    (hΦ.posSemidef_map (bipartiteCopies_posSemidef M hρ))
    ((hΦ.trace_map _).trans (trace_bipartiteCopies_eq_one M hρtr)) hov
  have hr_pos : (0 : ℝ≥0) < ((4 * M : ℕ) : ℝ≥0)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast (by omega : 0 < 4 * M))
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hr_pos) (le_distillableEntanglement_of_achievable
    (isAchievableDistillationRate_inv_four_mul_of_prep hρtr hM hΦ hτ))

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

/-- **A local filter cannot create distillability.** If local operators turn `N` copies of `ρ`
into a positive multiple of `K` copies of `ρ'` and `ρ'` is `K`-distillable, then `ρ` is
`N`-distillable: compose the filters. -/
theorem _root_.QuantumInfo.IsNDistillable.of_localFilter {A B A' B' : Type} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] {N K : ℕ} (hN : 0 < N) {ρ : Matrix (A × B) (A × B) ℂ}
    {ρ' : Matrix (A' × B') (A' × B') ℂ} (hρ : ρ.IsHermitian) (hρ' : ρ'.IsHermitian) {c : ℝ}
    (hc : 0 < c) (VA : Matrix (Fin K → A') (Fin N → A) ℂ) (VB : Matrix (Fin K → B') (Fin N → B) ℂ)
    (h : (VA ⊗ₖ VB) * bipartiteCopies N ρ * (VA ⊗ₖ VB)ᴴ = (c : ℂ) • bipartiteCopies K ρ')
    (hd : IsNDistillable K ρ') : IsNDistillable N ρ := by
  obtain ⟨_, KA, KB, hgt⟩ :=
    (isNDistillable_iff_exists_localFilter_bellOverlap_gt_half_trace K hρ').mp hd
  refine (isNDistillable_iff_exists_localFilter_bellOverlap_gt_half_trace N hρ).mpr
    ⟨hN, KA * VA, KB * VB, ?_⟩
  have hmul : ((KA * VA) ⊗ₖ (KB * VB)) * bipartiteCopies N ρ * ((KA * VA) ⊗ₖ (KB * VB))ᴴ =
      c • ((KA ⊗ₖ KB) * bipartiteCopies K ρ' * (KA ⊗ₖ KB)ᴴ) := by
    calc _ = (KA ⊗ₖ KB) * ((VA ⊗ₖ VB) * bipartiteCopies N ρ * (VA ⊗ₖ VB)ᴴ) * (KA ⊗ₖ KB)ᴴ := by
          rw [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h, Matrix.mul_smul, Matrix.smul_mul]
          exact Complex.coe_smul c _
  dsimp only
  rw [hmul, Matrix.maxEntangledOverlap_smul_real, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  nlinarith

/-- The filter `A' → A` reading the coordinates of an inclusion of local bases: if `N` copies of
`ρ` restrict to a positive multiple of `K` copies of a `K`-distillable `ρ'`, then `ρ` is
`N`-distillable. -/
theorem _root_.QuantumInfo.IsNDistillable.of_submatrix {A B A' B' : Type} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] {N K : ℕ} (hN : 0 < N) {ρ : Matrix (A × B) (A × B) ℂ}
    {ρ' : Matrix (A' × B') (A' × B') ℂ} (hρ : ρ.IsHermitian) (hρ' : ρ'.IsHermitian) {c : ℝ}
    (hc : 0 < c) (f : (Fin K → A') → Fin N → A) (g : (Fin K → B') → Fin N → B)
    (h : (bipartiteCopies N ρ).submatrix (Prod.map f g) (Prod.map f g) =
      (c : ℂ) • bipartiteCopies K ρ')
    (hd : IsNDistillable K ρ') : IsNDistillable N ρ := by
  classical
  refine hd.of_localFilter hN hρ hρ' hc ((1 : Matrix _ _ ℂ).submatrix f id)
    ((1 : Matrix _ _ ℂ).submatrix g id) (.trans ?_ h)
  have hV : ((1 : Matrix (Fin N → A) (Fin N → A) ℂ).submatrix f id) ⊗ₖ
      ((1 : Matrix (Fin N → B) (Fin N → B) ℂ).submatrix g id) =
      (1 : Matrix ((Fin N → A) × (Fin N → B)) _ ℂ).submatrix (Prod.map f g) id := by
    rw [← Matrix.one_kronecker_one]
    rfl
  rw [hV]
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Blocking `N` copies preserves finite-copy undistillability. -/
theorem isFiniteCopyUndistillable_bipartiteCopies {A B : Type} [Fintype A] [Fintype B]
    (N : ℕ) {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef)
    (hundist : IsFiniteCopyUndistillable ρ) :
    IsFiniteCopyUndistillable (bipartiteCopies N ρ) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · apply isFiniteCopyUndistillable_of_partialTransposeLeft_posSemidef
    have h1 : Matrix.partialTransposeLeft (bipartiteCopies 0 ρ) = bipartiteCopies 0 ρ := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp [Matrix.partialTransposeLeft_apply, bipartiteCopies_apply]
    rw [h1]
    exact bipartiteCopies_posSemidef 0 hρ
  · rw [isFiniteCopyUndistillable_iff_not_isFiniteCopyDistillable] at hundist ⊢
    rintro ⟨m, hm⟩
    refine hundist ⟨m * N, hm.of_submatrix (Nat.mul_pos hm.1 hN) hρ.1
      (bipartiteCopies_posSemidef N hρ).1 one_pos (flattenCopiesEquiv m N A).symm
      (flattenCopiesEquiv m N B).symm ?_⟩
    rw [bipartiteCopies_mul_eq_submatrix, Complex.ofReal_one, one_smul, Matrix.submatrix_submatrix]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.submatrix_apply, Function.comp_apply, Prod.map_apply,
      Equiv.prodCongr_apply, Equiv.apply_symm_apply]

/-- The left flag sector of an undistillable matrix is undistillable: the flag is a local
isometry. -/
theorem isFiniteCopyUndistillable_flagLeft {A B C D : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef)
    (hundist : IsFiniteCopyUndistillable ρ) :
    IsFiniteCopyUndistillable (flagLeft (C := C) (D := D) ρ) := by
  classical
  rw [isFiniteCopyUndistillable_iff_not_isFiniteCopyDistillable] at hundist ⊢
  rintro ⟨K, hK⟩
  let VA : Matrix (A ⊕ C) A ℂ := (1 : Matrix (A ⊕ C) (A ⊕ C) ℂ).submatrix id Sum.inl
  let VB : Matrix (B ⊕ D) B ℂ := (1 : Matrix (B ⊕ D) (B ⊕ D) ℂ).submatrix id Sum.inl
  have hflag : (VA ⊗ₖ VB) * ρ * (VA ⊗ₖ VB)ᴴ = flagLeft (C := C) (D := D) ρ := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    rcases x with x | x <;> rcases y with y | y <;> rcases x' with x' | x' <;>
      rcases y' with y' | y' <;>
      simp [flagLeft, VA, VB, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
        apply_ite (starRingEnd ℂ)]
  refine hundist ⟨K, hK.of_localFilter hK.1 hρ.1 (flagLeft_posSemidef hρ).1 one_pos
    (Matrix.piKronecker fun _ ↦ VA) (Matrix.piKronecker fun _ ↦ VB) ?_⟩
  simpa only [hflag, SeparableOperation.map_apply, SeparableOperation.tensorCopies,
    SeparableOperation.single, Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_one,
    one_smul] using
    SeparableOperation.map_tensorCopies_bipartiteCopies K (SeparableOperation.single VA VB) ρ

/-- The partial transpose of the right flag sector is the right flag sector of the partial
transpose, so the sector of a PPT matrix is PPT. -/
theorem partialTransposeLeft_flagRight_posSemidef {A B C D : Type}
    [Finite A] [Finite B] [Finite C] [Finite D]
    {σ : Matrix (C × D) (C × D) ℂ} (hppt : (Matrix.partialTransposeLeft σ).PosSemidef) :
    (Matrix.partialTransposeLeft (flagRight (A := A) (B := B) σ)).PosSemidef := by
  have heq : Matrix.partialTransposeLeft (flagRight (A := A) (B := B) σ) =
      flagRight (A := A) (B := B) (Matrix.partialTransposeLeft σ) := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    cases x <;> cases y <;> cases x' <;> cases y' <;>
      simp [Matrix.partialTransposeLeft_apply, flagRight]
  rw [heq]
  exact flagRight_posSemidef hppt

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
  let e : Fin (dA + dC) × Fin (dB + dD) ≃ (Fin dA ⊕ Fin dC) × (Fin dB ⊕ Fin dD) :=
    finSumFinEquiv.symm.prodCongr finSumFinEquiv.symm
  let ρ₁ := (flagLeft (C := Fin dC) (D := Fin dD) ρ).submatrix e e
  let ρ₂ := (flagRight (A := Fin dA) (B := Fin dB) σ).submatrix e e
  let mix := (1 / 2 : ℂ) • ρ₁ + (1 / 2 : ℂ) • ρ₂
  have hρ₁_psd : ρ₁.PosSemidef := (flagLeft_posSemidef hρ).submatrix e
  have hρ₁_tr : ρ₁.trace = 1 := by
    rw [Matrix.trace_submatrix_equiv, trace_flagLeft, hρtr]
  have hρ₁_nppt : ¬ Matrix.IsPPT ρ₁ := fun hppt ↦ hnppt <| by
    have h := Matrix.PosSemidef.submatrix hppt
      (Prod.map (Fin.castAdd dC) (Fin.castAdd dD) : Fin dA × Fin dB → _)
    rw [Matrix.IsPPT]
    convert h using 1
    ext p q
    simp [Matrix.partialTransposeLeft_apply, ρ₁, e, flagLeft]
  have hρ₁_undist : IsFiniteCopyUndistillable ρ₁ := by
    have h := isFiniteCopyUndistillable_flagLeft (C := Fin dC) (D := Fin dD) hρ hundist
    rw [isFiniteCopyUndistillable_iff_not_isFiniteCopyDistillable] at h ⊢
    rintro ⟨K, hK⟩
    refine h ⟨K, hK.of_submatrix hK.1 (flagLeft_posSemidef hρ).1 hρ₁_psd.1 one_pos
      (finSumFinEquiv.symm ∘ ·) (finSumFinEquiv.symm ∘ ·) ?_⟩
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [bipartiteCopies_apply, ρ₁, e]
  have hρ₂_psd : ρ₂.PosSemidef := (flagRight_posSemidef hσpsd).submatrix e
  have hρ₂_tr : ρ₂.trace = 1 := by
    rw [Matrix.trace_submatrix_equiv, trace_flagRight, hσtr]
  have hρ₂_ppt : Matrix.IsPPT ρ₂ := (partialTransposeLeft_flagRight_posSemidef hσppt).submatrix e
  have hρ₂_ent : ¬ Matrix.IsSeparable ρ₂ := fun ⟨ι, hι, X, Y, hXY, hsum⟩ ↦ hσent
    ⟨ι, hι, fun i ↦ (X i).submatrix (Fin.natAdd dA) (Fin.natAdd dA),
      fun i ↦ (Y i).submatrix (Fin.natAdd dB) (Fin.natAdd dB),
      fun i ↦ ⟨(hXY i).1.submatrix _, (hXY i).2.submatrix _⟩, by
        ext p q
        have h := congrFun₂ hsum (Fin.natAdd dA p.1, Fin.natAdd dB p.2)
          (Fin.natAdd dA q.1, Fin.natAdd dB q.2)
        simpa [ρ₂, e, flagRight, Matrix.sum_apply] using h⟩
  have hmix_psd : mix.PosSemidef :=
    (hρ₁_psd.smul (by rw [Complex.le_def]; norm_num : (0 : ℂ) ≤ 1 / 2)).add
      (hρ₂_psd.smul (by rw [Complex.le_def]; norm_num : (0 : ℂ) ≤ 1 / 2))
  have hmix_tr : mix.trace = 1 := by
    simp only [mix, Matrix.trace_add, Matrix.trace_smul, hρ₁_tr, hρ₂_tr, smul_eq_mul, mul_one]
    norm_num
  -- The first copy in the left sector and the second in the right one is a quarter of `ρ ⊠ σ`.
  have hmix_dist2 : IsNDistillable 2 mix := by
    refine hdist1.of_submatrix two_pos hmix_psd.1
      (bipartiteTensor_posSemidef (bipartiteCopies_posSemidef 1 hρ) hσpsd).1
      (c := 1 / 4) (by norm_num)
      (fun x ↦ finSumFinEquiv ∘ flag01 ((x 0).1 0, (x 0).2))
      (fun y ↦ finSumFinEquiv ∘ flag01 ((y 0).1 0, (y 0).2)) ?_
    ext ⟨a, b⟩ ⟨a', b'⟩
    have h := congrFun₂ (flaggedHalf_twoCopies_extract01 ρ σ)
      (((a 0).1 0, (a 0).2), ((b 0).1 0, (b 0).2)) (((a' 0).1 0, (a' 0).2), ((b' 0).1 0, (b' 0).2))
    have hmix : mix = (flaggedHalf ρ σ).submatrix e e := rfl
    have hone : bipartiteTensor (bipartiteCopies 1 ρ) σ (a 0, b 0) (a' 0, b' 0) =
        ρ ((a 0).1 0, (b 0).1 0) ((a' 0).1 0, (b' 0).1 0) *
          σ ((a 0).2, (b 0).2) ((a' 0).2, (b' 0).2) := by
      change bipartiteCopies 1 ρ ((a 0).1, (b 0).1) ((a' 0).1, (b' 0).1) * _ = _
      rw [bipartiteCopies_apply, Fin.prod_univ_one]
    simpa [hmix, hone, e, bipartiteCopies_apply, bipartiteTensor_apply] using h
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
