/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Model.LOCCRecurrence

/-!
# Operational LOCC distillability and equivalence with finite-copy distillability

This module formalizes the operational distillability equivalence of:

* Dür, Cirac, Lewenstein, and Bruß, *Distillability and partial transposition in bipartite
  systems*, Phys. Rev. A 61, 062313 (2000) (`arXiv:quant-ph/9910022`),
* Lewenstein, Bruß, Cirac, Kraus, Kuś, Samsonowicz, Sanpera, and Tarrach, *Separability and
  distillability in composite quantum systems — a primer*, J. Mod. Opt. 47, 2481 (2000)
  (`arXiv:quant-ph/0006064`, Definition 6 and Theorem 6),
* Cirac, Dür, Kraus, and Lewenstein, Phys. Rev. Lett. 86, 544 (2001) (`arXiv:quant-ph/0007057`),
* Kraus, Lewenstein, and Cirac, Phys. Rev. A 65, 042327 (2002) (`arXiv:quant-ph/0110174`),
* Piroli, Styliaris, and Cirac, Phys. Rev. Lett. 127, 220503 (2021) (`arXiv:2103.13367`).

Combining the constructive postselected finite-round LOCC purification protocol of
`QICLean.Circuit.Model.LOCCRecurrence` with an adaptive repeat-until-success circuit on
`Circuit (Geometry.sites Bool) KrausGate`, the pure-target Fuchs–van de Graaf bound
(`Matrix.traceNorm_sub_omegaProj_le_two_sqrt`), and topological closure
(`IsBipartiteLOCCClosure`, `IsSeparableTPChannelClosure`), we prove that for every bipartite
density matrix, finite-copy distillability (`QuantumInfo.IsFiniteCopyDistillable`) is equivalent
to operational distillability (`QuantumCircuit.IsOperationallyDistillable`) across all four
protocol classes: finite-round LOCC, its closure, separable TP channels, and their closure.

## Main results

* `QuantumCircuit.isOperationallyDistillable_isBipartiteFiniteRoundLOCC_of_isFiniteCopyDistillable`
  — constructive finite-round LOCC distillation from finite-copy distillability.
* `QuantumCircuit.isOperationallyDistillable_iff_isFiniteCopyDistillable_of_sandwiched` and
  `QuantumCircuit.isOperationallyDistillable_iff_forall_maxEntangledOverlap_gt_of_sandwiched` —
  master operational equivalence and Bell-fidelity characterization for any protocol class between
  `IsBipartiteFiniteRoundLOCC` and `IsSeparableTPChannelClosure`.
* `isOperationallyDistillable_isBipartiteFiniteRoundLOCC_iff_isFiniteCopyDistillable`,
  `isOperationallyDistillable_isBipartiteLOCCClosure_iff_isFiniteCopyDistillable`,
  `isOperationallyDistillable_isSeparableTPChannel_iff_isFiniteCopyDistillable`,
  `isOperationallyDistillable_isSeparableTPChannelClosure_iff_isFiniteCopyDistillable` —
  the four concrete protocol-class equivalences (all in namespace `QuantumCircuit`).
* `QuantumCircuit.not_isOperationallyDistillable_of_isFiniteCopyUndistillable`,
  `QuantumCircuit.not_isOperationallyDistillable_isSeparableTPChannelClosure_of_isPPT`,
  `QuantumCircuit.not_isOperationallyDistillable_isBipartiteLOCCClosure_of_isPPT`, and
  `QuantumCircuit.distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable` —
  undistillability and zero asymptotic rate consequences.
-/

open Filter Matrix ManyBody QuantumInfo Topology
open scoped BigOperators ComplexOrder MatrixOrder Kronecker NNReal ENNReal

namespace QuantumCircuit

/-! ## Section 1: Converse from Bell overlap under `IsSeparableTPChannelClosure` -/

section BellOverlapConverse

private theorem isFiniteCopyDistillable_of_exists_closure_bellOverlap_gt_half
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.IsHermitian) (hρtr : ρ.trace = 1)
    {N : ℕ} (hN : 0 < N)
    {Φ : BipartiteSuperoperator (Fin N → A) (Fin N → B) (Fin 2) (Fin 2)}
    (hΦ : IsSeparableTPChannelClosure Φ)
    (hgt : (1 / 2 : ℝ) < Matrix.maxEntangledOverlap 2 (Φ (bipartiteCopies N ρ))) :
    IsFiniteCopyDistillable ρ := by
  obtain ⟨Ψ, hΨsep, htend⟩ := hΦ
  have htend_ov :
      Tendsto (fun m ↦ Matrix.maxEntangledOverlap 2 (Ψ m (bipartiteCopies N ρ)))
        atTop (𝓝 (Matrix.maxEntangledOverlap 2 (Φ (bipartiteCopies N ρ)))) :=
    ((Matrix.continuous_maxEntangledOverlap 2).tendsto _).comp (htend (bipartiteCopies N ρ))
  obtain ⟨m, hm⟩ := (htend_ov.eventually (lt_mem_nhds hgt)).exists
  obtain ⟨S, hSTP, hSmap⟩ := hΨsep m
  rw [← hSmap] at hm
  have hStr : (S.map (bipartiteCopies N ρ)).trace.re = 1 := by
    have htr1 : (S.map (bipartiteCopies N ρ)).trace = 1 := by
      rw [SeparableOperation.map, KrausFamily.trace_map (K := S.toKrausFamily) hSTP,
        trace_bipartiteCopies_eq_one N hρtr]
    rw [htr1, Complex.one_re]
  have hsum_gt :
      ∑ i : S.Index,
          ((S.left i ⊗ₖ S.right i) * bipartiteCopies N ρ *
            (S.left i ⊗ₖ S.right i)ᴴ).trace.re / 2 <
        ∑ i : S.Index,
          Matrix.maxEntangledOverlap 2
            ((S.left i ⊗ₖ S.right i) * bipartiteCopies N ρ * (S.left i ⊗ₖ S.right i)ᴴ) := by
    rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.maxEntangledOverlap_sum]
    change (S.map (bipartiteCopies N ρ)).trace.re / 2 <
      Matrix.maxEntangledOverlap 2 (S.map (bipartiteCopies N ρ))
    rw [hStr]
    linarith
  have hex : ∃ i : S.Index,
      ((S.left i ⊗ₖ S.right i) * bipartiteCopies N ρ *
        (S.left i ⊗ₖ S.right i)ᴴ).trace.re / 2 <
        Matrix.maxEntangledOverlap 2
          ((S.left i ⊗ₖ S.right i) * bipartiteCopies N ρ * (S.left i ⊗ₖ S.right i)ᴴ) := by
    by_contra hno
    push Not at hno
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset S.Index)) fun i _ ↦ hno i
    linarith
  obtain ⟨i, hi⟩ := hex
  exact ⟨N, (isNDistillable_iff_exists_localFilter_bellOverlap_gt_half_trace N hρ).mpr
    ⟨hN, S.left i, S.right i, hi⟩⟩

end BellOverlapConverse

/-! ## Section 2: Adaptive repeat-until-success amplification circuit -/

section RepeatUntilSuccess

private def zeroTwoQubitState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.single ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) 1

private theorem zeroTwoQubitState_posSemidef : zeroTwoQubitState.PosSemidef := by
  have h : zeroTwoQubitState =
      Matrix.vecMulVec (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ))
        (star (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ))) := by
    ext p q
    by_cases hp : p = ((0 : Fin 2), (0 : Fin 2)) <;>
      by_cases hq : q = ((0 : Fin 2), (0 : Fin 2)) <;>
      simp [zeroTwoQubitState, Matrix.vecMulVec_apply, hp, hq, eq_comm]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

private theorem trace_zeroTwoQubitState : zeroTwoQubitState.trace = 1 := by
  simp [zeroTwoQubitState]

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

private theorem toSeparableOperation_map_discardRightCircuit {A B C D : Type}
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
  have hA : ((discardRightBipartiteCircuit A B C D).partyKraus KrausGate.ev ⟨e.symm (c, d), ()⟩
      false :
      Matrix A (A × C) ℂ) = (KrausFamily.traceRight A C).op c := by
    change (1 : Matrix A A ℂ) *
      (L.siteKraus KrausGate.ev (e.symm (c, d)) false : Matrix A (A × C) ℂ) = _
    rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_false]
    simp [e]
  have hB : ((discardRightBipartiteCircuit A B C D).partyKraus KrausGate.ev ⟨e.symm (c, d),
      ()⟩ true :
      Matrix B (B × D) ℂ) = (KrausFamily.traceRight B D).op d := by
    change (1 : Matrix B B ℂ) *
      (L.siteKraus KrausGate.ev (e.symm (c, d)) true : Matrix B (B × D) ℂ) = _
    rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_true]
    simp [e]
  change ((((discardRightBipartiteCircuit A B C D).partyKraus KrausGate.ev ⟨e.symm (c, d), ()⟩
    false :
        Matrix A (A × C) ℂ) ⊗ₖ
      ((discardRightBipartiteCircuit A B C D).partyKraus KrausGate.ev ⟨e.symm (c, d), ()⟩ true :
        Matrix B (B × D) ℂ)) *
      bipartiteTensor σ τ *
      (((discardRightBipartiteCircuit A B C D).partyKraus KrausGate.ev ⟨e.symm (c, d), ()⟩ false :
        Matrix A (A × C) ℂ) ⊗ₖ
      ((discardRightBipartiteCircuit A B C D).partyKraus KrausGate.ev ⟨e.symm (c, d), ()⟩ true :
        Matrix B (B × D) ℂ))ᴴ)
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

private def discardLeftCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (A × C) (B × D)) (bipartiteBasis C D) :=
  (bipartiteReindexCircuit (Equiv.prodComm A C) (Equiv.prodComm B D)).comp
    (discardRightBipartiteCircuit C D A B)

private theorem forall_isTP_discardLeftCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    (discardLeftCircuit A B C D).Forall KrausGate.ev KrausFamily.IsTP :=
  (forall_isTP_bipartiteReindexCircuit _ _).comp _ (forall_isTP_discardRightBipartiteCircuit
    C D A B)

private theorem toSeparableOperation_map_discardLeftCircuit {A B C D : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (σ : Matrix (A × B) (A × B) ℂ) (τ : Matrix (C × D) (C × D) ℂ) :
    ((discardLeftCircuit A B C D).toSeparableOperation KrausGate.ev).map
        (bipartiteTensor σ τ) = σ.trace • τ := by
  rw [discardLeftCircuit, toSeparableOperation_map_comp,
    toSeparableOperation_map_bipartiteReindexCircuit]
  have hsub :
      (bipartiteTensor σ τ).submatrix
        (Equiv.prodCongr (Equiv.prodComm A C).symm (Equiv.prodComm B D).symm)
        (Equiv.prodCongr (Equiv.prodComm A C).symm (Equiv.prodComm B D).symm) =
      bipartiteTensor τ σ := by
    ext ⟨⟨c, a⟩, ⟨d, b⟩⟩ ⟨⟨c', a'⟩, ⟨d', b'⟩⟩
    simp [bipartiteTensor_apply, mul_comm]
  rw [hsub, toSeparableOperation_map_discardRightCircuit]

private def prepareZeroFromEmpty (A B : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin 0 → A) (Fin 0 → B)) (bipartiteBasis (Fin 2) (Fin 2)) :=
  let eA : (Fin 0 → A) ≃ PUnit :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun _ ↦ rfl }
  let eB : (Fin 0 → B) ≃ PUnit :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun _ ↦ rfl }
  Circuit.ofLayer (bipartiteOnsiteLayer
    ((KrausFamily.prepare (0 : Fin 2)).reindex eA (Equiv.refl _))
    ((KrausFamily.prepare (0 : Fin 2)).reindex eB (Equiv.refl _)))

private theorem forall_isTP_prepareZeroFromEmpty (A B : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    (prepareZeroFromEmpty A B).Forall KrausGate.ev KrausFamily.IsTP :=
  ⟨forall_isTP_bipartiteOnsiteLayer
    ((KrausFamily.isTP_prepare (0 : Fin 2)).reindex _ _)
    ((KrausFamily.isTP_prepare (0 : Fin 2)).reindex _ _), fun _ ↦ trivial⟩

private theorem toSeparableOperation_map_prepareZeroFromEmpty {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    ((prepareZeroFromEmpty A B).toSeparableOperation KrausGate.ev).map (bipartiteCopies 0 ρ) =
      zeroTwoQubitState := by
  let eA : (Fin 0 → A) ≃ PUnit :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun _ ↦ rfl }
  let eB : (Fin 0 → B) ≃ PUnit :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun _ ↦ rfl }
  let L := bipartiteOnsiteLayer
    ((KrausFamily.prepare (0 : Fin 2)).reindex eA (Equiv.refl _))
    ((KrausFamily.prepare (0 : Fin 2)).reindex eB (Equiv.refl _))
  let e : (prepareZeroFromEmpty A B).Index ≃ Unit :=
    ((Equiv.sigmaEquivProd L.Index PUnit).trans (Equiv.prodPUnit L.Index)).trans
      ((bipartiteOnsiteIndexEquiv
        ((KrausFamily.prepare (0 : Fin 2)).reindex eA (Equiv.refl _))
        ((KrausFamily.prepare (0 : Fin 2)).reindex eB (Equiv.refl _))).trans
        (Equiv.prodPUnit Unit))
  let q0 : (prepareZeroFromEmpty A B).Index := e.symm ()
  change ((prepareZeroFromEmpty A B).toSeparableOperation KrausGate.ev :
    SeparableOperation (Fin 0 → A) (Fin 0 → B) (Fin 2) (Fin 2)).map (bipartiteCopies 0 ρ) = _
  rw [SeparableOperation.map_apply]
  change ∑ q : (prepareZeroFromEmpty A B).Index, _ = _
  rw [Finset.sum_eq_single q0]
  · ext ⟨i, j⟩ ⟨k, l⟩
    have hA : ((prepareZeroFromEmpty A B).partyKraus KrausGate.ev q0 false :
        Matrix (Fin 2) (Fin 0 → A) ℂ) =
        Matrix.of fun r (_ : Fin 0 → A) ↦ if r = 0 then 1 else 0 := by
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        (L.siteKraus KrausGate.ev q0.1 false : Matrix (Fin 2) (Fin 0 → A) ℂ) = _
      rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_false]
      ext r x
      simp [KrausFamily.prepare, KrausFamily.single, KrausFamily.reindex, Matrix.single_apply,
        Matrix.submatrix_apply, eq_comm]
    have hB : ((prepareZeroFromEmpty A B).partyKraus KrausGate.ev q0 true :
        Matrix (Fin 2) (Fin 0 → B) ℂ) =
        Matrix.of fun r (_ : Fin 0 → B) ↦ if r = 0 then 1 else 0 := by
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        (L.siteKraus KrausGate.ev q0.1 true : Matrix (Fin 2) (Fin 0 → B) ℂ) = _
      rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_true]
      ext r x
      simp [KrausFamily.prepare, KrausFamily.single, KrausFamily.reindex, Matrix.single_apply,
        Matrix.submatrix_apply, eq_comm]
    change ((((prepareZeroFromEmpty A B).partyKraus KrausGate.ev q0 false :
          Matrix (Fin 2) (Fin 0 → A) ℂ) ⊗ₖ
        ((prepareZeroFromEmpty A B).partyKraus KrausGate.ev q0 true :
          Matrix (Fin 2) (Fin 0 → B) ℂ)) * bipartiteCopies 0 ρ *
        (((prepareZeroFromEmpty A B).partyKraus KrausGate.ev q0 false :
          Matrix (Fin 2) (Fin 0 → A) ℂ) ⊗ₖ
        ((prepareZeroFromEmpty A B).partyKraus KrausGate.ev q0 true :
          Matrix (Fin 2) (Fin 0 → B) ℂ))ᴴ) (i, j) (k, l) = _
    rw [hA, hB]
    let u0 : (Fin 0 → A) × (Fin 0 → B) := (Fin.elim0, Fin.elim0)
    have huniq_u : ∀ u : (Fin 0 → A) × (Fin 0 → B), u = u0 := fun ⟨f, g⟩ ↦
      Prod.ext (funext fun x ↦ Fin.elim0 x) (funext fun x ↦ Fin.elim0 x)
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single u0 (fun u _ hu ↦ absurd (huniq_u u) hu) (by simp)]
    rw [Finset.sum_eq_single u0 (fun u _ hu ↦ absurd (huniq_u u) hu) (by simp)]
    have hcopy0 : bipartiteCopies 0 ρ u0 u0 = 1 := by
      change bipartiteCopies 0 ρ (Fin.elim0, Fin.elim0) (Fin.elim0, Fin.elim0) = 1
      simp [bipartiteCopies_apply]
    rw [hcopy0]
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
      zeroTwoQubitState, Matrix.single_apply, Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
  · intro q _ hq
    exact absurd (e.injective (Subsingleton.elim (e q) (e q0))) hq
  · simp

private def splitFirstBlockEquiv (R M : ℕ) (X : Type) :
    (Fin ((R + 1) * M) → X) ≃ (Fin M → X) × (Fin (R * M) → X) :=
  let h : (R + 1) * M = M + R * M := by ring
  (castCopiesEquiv h X).trans
    { toFun := fun f ↦ (fun i ↦ f (Fin.castAdd (R * M) i), fun j ↦ f (Fin.natAdd M j))
      invFun := fun p k ↦
        if hk : (k : ℕ) < M then p.1 ⟨k, hk⟩
        else p.2 ⟨k - M, by omega⟩
      left_inv := fun f ↦ by
        funext k
        by_cases hk : (k : ℕ) < M
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          congr 1
          ext
          dsimp
          omega
      right_inv := fun ⟨p1, p2⟩ ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · simp [i.isLt]
        · have hnot : ¬ (M + (j : ℕ) < M) := by omega
          simp [hnot] }

private theorem bipartiteCopies_splitFirstBlock {A B : Type} (R M : ℕ)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (bipartiteCopies ((R + 1) * M) ρ).submatrix
        (Equiv.prodCongr (splitFirstBlockEquiv R M A).symm (splitFirstBlockEquiv R M B).symm)
        (Equiv.prodCongr (splitFirstBlockEquiv R M A).symm (splitFirstBlockEquiv R M B).symm) =
      bipartiteTensor (bipartiteCopies M ρ) (bipartiteCopies (R * M) ρ) := by
  have h : (R + 1) * M = M + R * M := by ring
  ext ⟨⟨x1A, x2A⟩, ⟨x1B, x2B⟩⟩ ⟨⟨y1A, y2A⟩, ⟨y1B, y2B⟩⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
    bipartiteCopies_apply, bipartiteTensor_apply]
  rw [← (finCongr h).symm.prod_comp, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [splitFirstBlockEquiv, castCopiesEquiv, i.isLt]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (M + (j : ℕ) < M) := by omega
    simp [splitFirstBlockEquiv, castCopiesEquiv, hnot]

/-- Adaptive repeat-until-success finite-round LOCC circuit running `circ` up to `R` times on
independent blocks of `M` copies, halting upon the first outcome satisfying `succ`. -/
private noncomputable def repeatUntilSuccess {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {M : ℕ}
    (circ : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin M → A) (Fin M → B)) (bipartiteBasis (Fin 2) (Fin 2)))
    (succ : circ.Index → Prop) [DecidablePred succ] :
    (R : ℕ) → Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin (R * M) → A) (Fin (R * M) → B)) (bipartiteBasis (Fin 2) (Fin 2))
  | 0 =>
    (bipartiteReindexCircuit (castCopiesEquiv (zero_mul M) A)
      (castCopiesEquiv (zero_mul M) B)).comp (prepareZeroFromEmpty A B)
  | R + 1 =>
    let split := bipartiteReindexCircuit (splitFirstBlockEquiv R M A) (splitFirstBlockEquiv R M B)
    let firstBlock := bipartiteTensorRight circ (Fin (R * M) → A) (Fin (R * M) → B)
    let cont : firstBlock.Index →
        Circuit (Geometry.sites Bool) KrausGate
          (bipartiteBasis (Fin 2 × (Fin (R * M) → A)) (Fin 2 × (Fin (R * M) → B)))
          (bipartiteBasis (Fin 2) (Fin 2)) :=
      fun q ↦
        if succ (bipartiteTensorRightIndexEquiv circ (Fin (R * M) → A) (Fin (R * M) → B) q) then
          discardRightBipartiteCircuit (Fin 2) (Fin 2) (Fin (R * M) → A) (Fin (R * M) → B)
        else
          (discardLeftCircuit (Fin 2) (Fin 2) (Fin (R * M) → A) (Fin (R * M) → B)).comp
            (repeatUntilSuccess circ succ R)
    split.comp (firstBlock.append cont)

private theorem forall_isTP_repeatUntilSuccess {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {M : ℕ}
    {circ : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin M → A) (Fin M → B)) (bipartiteBasis (Fin 2) (Fin 2))}
    (hTP : circ.Forall KrausGate.ev KrausFamily.IsTP)
    (succ : circ.Index → Prop) [DecidablePred succ] (R : ℕ) :
    (repeatUntilSuccess circ succ R).Forall KrausGate.ev KrausFamily.IsTP := by
  induction R with
  | zero =>
    exact (forall_isTP_bipartiteReindexCircuit _ _).comp _ (forall_isTP_prepareZeroFromEmpty A B)
  | succ R ih =>
    refine (forall_isTP_bipartiteReindexCircuit _ _).comp _
      ((forall_isTP_bipartiteTensorRight hTP).append KrausGate.ev fun q ↦ ?_)
    split_ifs
    · exact forall_isTP_discardRightBipartiteCircuit _ _ _ _
    · exact (forall_isTP_discardLeftCircuit _ _ _ _).comp _ ih

private theorem toSeparableOperation_map_repeatUntilSuccess {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {M : ℕ}
    {circ : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin M → A) (Fin M → B)) (bipartiteBasis (Fin 2) (Fin 2))}
    (hTP : circ.Forall KrausGate.ev KrausFamily.IsTP)
    (succ : circ.Index → Prop) [DecidablePred succ]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρtr : ρ.trace = 1)
    {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hσtr : σ.trace = 1)
    {p : ℝ}
    (hsucc :
      (∑ q with succ q,
        ((circ.partyKraus KrausGate.ev q false : Matrix (Fin 2) (Fin M → A) ℂ) ⊗ₖ
            (circ.partyKraus KrausGate.ev q true : Matrix (Fin 2) (Fin M → B) ℂ)) *
          bipartiteCopies M ρ *
          ((circ.partyKraus KrausGate.ev q false : Matrix (Fin 2) (Fin M → A) ℂ) ⊗ₖ
            (circ.partyKraus KrausGate.ev q true : Matrix (Fin 2) (Fin M → B) ℂ))ᴴ) =
        (p : ℂ) • σ)
    (R : ℕ) :
    ((repeatUntilSuccess circ succ R).toSeparableOperation KrausGate.ev).map
        (bipartiteCopies (R * M) ρ) =
      (((1 - (1 - p) ^ R : ℝ) : ℂ) • σ) + (((1 - p) ^ R : ℝ) : ℂ) • zeroTwoQubitState := by
  let br : circ.Index → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun q ↦
    ((circ.partyKraus KrausGate.ev q false : Matrix (Fin 2) (Fin M → A) ℂ) ⊗ₖ
        (circ.partyKraus KrausGate.ev q true : Matrix (Fin 2) (Fin M → B) ℂ)) *
      bipartiteCopies M ρ *
      ((circ.partyKraus KrausGate.ev q false : Matrix (Fin 2) (Fin M → A) ℂ) ⊗ₖ
        (circ.partyKraus KrausGate.ev q true : Matrix (Fin 2) (Fin M → B) ℂ))ᴴ
  induction R with
  | zero =>
    dsimp only [repeatUntilSuccess]
    rw [toSeparableOperation_map_comp, toSeparableOperation_map_bipartiteReindexCircuit]
    have hsub :
        (bipartiteCopies (0 * M) ρ).submatrix
          (Equiv.prodCongr (castCopiesEquiv (zero_mul M) A).symm
            (castCopiesEquiv (zero_mul M) B).symm)
          (Equiv.prodCongr (castCopiesEquiv (zero_mul M) A).symm
            (castCopiesEquiv (zero_mul M) B).symm) = bipartiteCopies 0 ρ := by
      rw [bipartiteCopies_cast_eq_submatrix (zero_mul M) ρ]
      ext ⟨xA, xB⟩ ⟨yA, yB⟩; simp
    rw [hsub, toSeparableOperation_map_prepareZeroFromEmpty]
    simp
  | succ R ih =>
    dsimp only [repeatUntilSuccess]
    rw [toSeparableOperation_map_comp, toSeparableOperation_map_bipartiteReindexCircuit,
      bipartiteCopies_splitFirstBlock, toSeparableOperation_map_append]
    set firstBlock := bipartiteTensorRight circ (Fin (R * M) → A) (Fin (R * M) → B)
    let eIdx := bipartiteTensorRightIndexEquiv circ (Fin (R * M) → A) (Fin (R * M) → B)
    have hbranch : ∀ q : firstBlock.Index,
        ((if succ (eIdx q) then
              discardRightBipartiteCircuit (Fin 2) (Fin 2) (Fin (R * M) → A) (Fin (R * M) → B)
            else
              (discardLeftCircuit (Fin 2) (Fin 2) (Fin (R * M) → A) (Fin (R * M) → B)).comp
                (repeatUntilSuccess circ succ R)).toSeparableOperation KrausGate.ev).map
          (((firstBlock.partyKraus KrausGate.ev q false :
                Matrix (Fin 2 × (Fin (R * M) → A)) ((Fin M → A) × (Fin (R * M) → A)) ℂ) ⊗ₖ
              (firstBlock.partyKraus KrausGate.ev q true :
                Matrix (Fin 2 × (Fin (R * M) → B)) ((Fin M → B) × (Fin (R * M) → B)) ℂ)) *
            bipartiteTensor (bipartiteCopies M ρ) (bipartiteCopies (R * M) ρ) *
            ((firstBlock.partyKraus KrausGate.ev q false :
                Matrix (Fin 2 × (Fin (R * M) → A)) ((Fin M → A) × (Fin (R * M) → A)) ℂ) ⊗ₖ
              (firstBlock.partyKraus KrausGate.ev q true :
                Matrix (Fin 2 × (Fin (R * M) → B)) ((Fin M → B) × (Fin (R * M) → B)) ℂ))ᴴ) =
        if succ (eIdx q) then
          br (eIdx q)
        else
          (br (eIdx q)).trace •
            ((repeatUntilSuccess circ succ R).toSeparableOperation KrausGate.ev).map
              (bipartiteCopies (R * M) ρ) := by
      intro q
      rw [branchMap_bipartiteTensorRight]
      by_cases hq : succ (eIdx q)
      · simp only [hq, ↓reduceIte]
        rw [toSeparableOperation_map_discardRightCircuit, trace_bipartiteCopies_eq_one _ hρtr,
          one_smul]
      · simp only [hq, ↓reduceIte]
        rw [toSeparableOperation_map_comp, toSeparableOperation_map_discardLeftCircuit,
          LinearMap.map_smul]
    refine Eq.trans (Finset.sum_congr rfl fun q _ ↦ hbranch q) ?_
    rw [← eIdx.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ succ]
    have hsucc_sum :
        (∑ x ∈ Finset.univ.filter succ,
          if succ x then br x
          else (br x).trace •
            ((repeatUntilSuccess circ succ R).toSeparableOperation KrausGate.ev).map
              (bipartiteCopies (R * M) ρ)) =
        ∑ x with succ x, br x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [(Finset.mem_filter.mp hx).2, ↓reduceIte]
    have hfail_sum :
        (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ succ x),
          if succ x then br x
          else (br x).trace •
            ((repeatUntilSuccess circ succ R).toSeparableOperation KrausGate.ev).map
              (bipartiteCopies (R * M) ρ)) =
        (∑ x with ¬ succ x, br x).trace •
          ((repeatUntilSuccess circ succ R).toSeparableOperation KrausGate.ev).map
            (bipartiteCopies (R * M) ρ) := by
      rw [Matrix.trace_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [(Finset.mem_filter.mp hx).2, ↓reduceIte]
    rw [hsucc_sum, hfail_sum]
    have hfail_tr : (∑ x with ¬ succ x, br x).trace = ((1 - p : ℝ) : ℂ) := by
      have hsum_all : (∑ x with succ x, br x) + (∑ x with ¬ succ x, br x) =
          (circ.toSeparableOperation KrausGate.ev :
            SeparableOperation (Fin M → A) (Fin M → B) (Fin 2) (Fin 2)).map
            (bipartiteCopies M ρ) := by
        rw [Finset.sum_filter_add_sum_filter_not]
        rfl
      have htot : (∑ x with succ x, br x).trace + (∑ x with ¬ succ x, br x).trace = 1 := by
        rw [← Matrix.trace_add, hsum_all, SeparableOperation.map]
        rw [KrausFamily.trace_map
          (K := (circ.toSeparableOperation KrausGate.ev :
            SeparableOperation (Fin M → A) (Fin M → B) (Fin 2) (Fin 2)).toKrausFamily)
          (circ.isTP_toSeparableOperation KrausGate.ev hTP),
          trace_bipartiteCopies_eq_one M hρtr]
      have hsucc' : (∑ x with succ x, br x) = (p : ℂ) • σ := hsucc
      rw [hsucc', Matrix.trace_smul, hσtr, smul_eq_mul, mul_one] at htot
      push_cast
      linear_combination htot
    have hsucc' : (∑ x with succ x, br x) = (p : ℂ) • σ := hsucc
    rw [hsucc', hfail_tr, ih, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    congr 1
    · congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring

end RepeatUntilSuccess

/-! ## Section 3: Full Cirac operational equivalence across LOCC, cl(LOCC), SEP, cl(SEP) -/

section MainEquivalence

/-- **Constructive finite-round LOCC two-qubit approximation from finite-copy distillability.** -/
private theorem exists_twoQubit_finiteRoundLOCC_traceNorm_lt_of_isFiniteCopyDistillable
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hdist : IsFiniteCopyDistillable ρ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (M : ℕ) (_ : 0 < M)
        (C : Circuit (Geometry.sites Bool) KrausGate
          (bipartiteBasis (Fin M → A) (Fin M → B)) (bipartiteBasis (Fin 2) (Fin 2))),
        C.Forall KrausGate.ev KrausFamily.IsTP ∧
        Matrix.traceNorm
          ((C.toSeparableOperation KrausGate.ev).map (bipartiteCopies M ρ) -
            Matrix.omegaProj 2) < ε := by
  obtain ⟨N, hN_dist⟩ := hdist
  intro ε hε
  set δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  set c : ℝ := 1 - δ ^ 2
  have hc : c < 1 := by nlinarith [sq_pos_of_pos hδ_pos]
  obtain ⟨M, hM, circ, succ, decSucc, p, f, hTP, hp_pos, hp_le, hf_gt, hf_le, hsucc⟩ :=
    exists_finiteRoundLOCC_isotropic_gt_of_isNDistillable hρ hρtr hN_dist hc
  have hf_pos : 0 < f := by
    have : (0 : ℝ) < 1 - δ ^ 2 := by nlinarith
    linarith
  have hq_nonneg : 0 ≤ 1 - p := by linarith
  have hq_lt_one : 1 - p < 1 := by linarith
  have htend : Tendsto (fun R : ℕ ↦ (1 - (1 - p) ^ R) * f) atTop (𝓝 ((1 - 0) * f)) :=
    (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one)).mul_const f
  rw [sub_zero, one_mul] at htend
  have hev : ∀ᶠ R : ℕ in atTop, c < (1 - (1 - p) ^ R) * f ∧ 1 ≤ R :=
    (htend.eventually (lt_mem_nhds hf_gt)).and (eventually_ge_atTop 1)
  obtain ⟨R, hRf, hR1⟩ := hev.exists
  have hRM : 0 < R * M := Nat.mul_pos (by omega) hM
  let C := repeatUntilSuccess circ succ R
  have hCTP := forall_isTP_repeatUntilSuccess hTP succ R
  refine ⟨R * M, hRM, C, hCTP, ?_⟩
  set out := (C.toSeparableOperation KrausGate.ev).map (bipartiteCopies (R * M) ρ)
  have hout_eq : out =
      (((1 - (1 - p) ^ R : ℝ) : ℂ) • isotropicState2 f) +
        (((1 - p) ^ R : ℝ) : ℂ) • zeroTwoQubitState :=
    toSeparableOperation_map_repeatUntilSuccess hTP succ hρtr (trace_isotropicState2 f) hsucc R
  have hout_psd : out.PosSemidef := by
    rw [hout_eq]
    have hqR_nonneg : 0 ≤ (1 - p) ^ R := pow_nonneg hq_nonneg R
    have hqR_le : (1 - p) ^ R ≤ 1 := pow_le_one₀ hq_nonneg hq_lt_one.le
    exact ((isotropicState2_posSemidef hf_pos.le hf_le).smul (by
        have h1 : (0 : ℝ) ≤ 1 - (1 - p) ^ R := by linarith
        exact_mod_cast h1)).add
      (zeroTwoQubitState_posSemidef.smul (by exact_mod_cast hqR_nonneg))
  have hout_tr : out.trace = 1 := by
    rw [hout_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_isotropicState2,
      trace_zeroTwoQubitState]
    simp only [smul_eq_mul, mul_one]
    push_cast
    ring
  have hov_ge : c < Matrix.maxEntangledOverlap 2 out := by
    rw [hout_eq, Matrix.maxEntangledOverlap_add]
    have h1 : Matrix.maxEntangledOverlap 2 (((1 - (1 - p) ^ R : ℝ) : ℂ) • isotropicState2 f) =
        (1 - (1 - p) ^ R) * f := by
      change Matrix.maxEntangledOverlap 2 ((1 - (1 - p) ^ R) • isotropicState2 f) = _
      rw [Matrix.maxEntangledOverlap_smul_real, maxEntangledOverlap_isotropicState2]
    have h2 :
        0 ≤ Matrix.maxEntangledOverlap 2 ((((1 - p) ^ R : ℝ) : ℂ) • zeroTwoQubitState) :=
      Matrix.maxEntangledOverlap_nonneg_of_posSemidef
        (zeroTwoQubitState_posSemidef.smul (by exact_mod_cast pow_nonneg hq_nonneg R))
    linarith
  have h1sub_lt : 1 - Matrix.maxEntangledOverlap 2 out < δ ^ 2 := by
    dsimp only [c] at hov_ge
    linarith
  have hsqrt_le : Real.sqrt (1 - Matrix.maxEntangledOverlap 2 out) ≤ δ := by
    rw [← Real.sqrt_sq hδ_pos.le]
    exact Real.sqrt_le_sqrt h1sub_lt.le
  have hfvg := Matrix.traceNorm_sub_omegaProj_le_two_sqrt (d := 2) (by decide)
    hout_psd hout_tr
  linarith

private theorem isSeparableTPChannelClosure_comp_separableOperation
    {A B Am Bm Aout Bout : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Am] [DecidableEq Am] [Fintype Bm] [DecidableEq Bm]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    {Φ : BipartiteSuperoperator A B Am Bm} (hΦ : IsSeparableTPChannelClosure Φ)
    {D : SeparableOperation Am Bm Aout Bout} (hD : D.IsTP) :
    IsSeparableTPChannelClosure (D.map.comp Φ) := by
  obtain ⟨Ψ, hΨsep, htend⟩ := hΦ
  have hcontD : Continuous (D.map :
      Matrix (Am × Bm) (Am × Bm) ℂ → Matrix (Aout × Bout) (Aout × Bout) ℂ) := by
    refine continuous_matrix fun p q ↦ ?_
    have hentry : ∀ X, D.map X p q = ∑ i : D.Index, ∑ u, ∑ v,
        (D.left i ⊗ₖ D.right i) p u * X u v * (D.left i ⊗ₖ D.right i)ᴴ v q := by
      intro X
      simp only [SeparableOperation.map_apply, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    simp_rw [hentry]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun u _ ↦ ?_
    refine continuous_finsetSum _ fun v _ ↦ ?_
    have hentry_cont : Continuous (fun X : Matrix (Am × Bm) (Am × Bm) ℂ ↦ X u v) :=
      continuous_apply_apply u v
    exact (continuous_const.mul hentry_cont).mul continuous_const
  refine ⟨fun m ↦ D.map.comp (Ψ m), fun m ↦ ?_, fun X ↦ (hcontD.tendsto _).comp (htend X)⟩
  obtain ⟨S, hSTP, hSmap⟩ := hΨsep m
  have hcompTP : (D.comp S).IsTP := by
    rw [SeparableOperation.IsTP, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
    change (∑ ij : D.Index × S.Index,
      ((D.left ij.1 * S.left ij.2) ⊗ₖ (D.right ij.1 * S.right ij.2))ᴴ *
        ((D.left ij.1 * S.left ij.2) ⊗ₖ (D.right ij.1 * S.right ij.2))) = 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hD' : ∑ i : D.Index, (D.left i ⊗ₖ D.right i)ᴴ * (D.left i ⊗ₖ D.right i) = 1 := hD
    have hS' : ∑ j : S.Index, (S.left j ⊗ₖ S.right j)ᴴ * (S.left j ⊗ₖ S.right j) = 1 := hSTP
    have hsum : ∀ j : S.Index,
        (∑ i : D.Index,
          ((D.left i * S.left j) ⊗ₖ (D.right i * S.right j))ᴴ *
            ((D.left i * S.left j) ⊗ₖ (D.right i * S.right j))) =
          (S.left j ⊗ₖ S.right j)ᴴ * (S.left j ⊗ₖ S.right j) := by
      intro j
      simp_rw [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_sum]
      have hmid :
          (∑ i : D.Index,
            (D.left i ⊗ₖ D.right i)ᴴ * ((D.left i ⊗ₖ D.right i) * (S.left j ⊗ₖ S.right j))) =
            (∑ i : D.Index, (D.left i ⊗ₖ D.right i)ᴴ * (D.left i ⊗ₖ D.right i)) *
              (S.left j ⊗ₖ S.right j) := by
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ (Matrix.mul_assoc _ _ _).symm
      rw [hmid, hD', Matrix.one_mul]
    simp_rw [hsum]
    exact hS'
  refine ⟨D.comp S, hcompTP, ?_⟩
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply, ← hSmap, SeparableOperation.map_comp]

/-- **Constructive finite-round LOCC distillability from finite-copy distillability
(DCLB 2000; Lewenstein et al. 2000, Thm. 6; Piroli–Styliaris–Cirac 2021).**
Every finite-copy distillable density matrix is operationally distillable under
`IsBipartiteFiniteRoundLOCC`. -/
theorem isOperationallyDistillable_isBipartiteFiniteRoundLOCC_of_isFiniteCopyDistillable
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hdist : IsFiniteCopyDistillable ρ) :
    IsOperationallyDistillable IsBipartiteFiniteRoundLOCC ρ := by
  intro ε hε
  obtain ⟨M, hM, C, hCTP, herr⟩ :=
    exists_twoQubit_finiteRoundLOCC_traceNorm_lt_of_isFiniteCopyDistillable hρ hρtr hdist ε hε
  let R1 := bipartiteReindexCircuit
    (Equiv.funUnique (Fin 1) (Fin 2)).symm (Equiv.funUnique (Fin 1) (Fin 2)).symm
  have hR1TP : R1.Forall KrausGate.ev KrausFamily.IsTP := forall_isTP_bipartiteReindexCircuit _ _
  have hR1_omega : (R1.toSeparableOperation KrausGate.ev).map (Matrix.omegaProj 2) =
      bellPairTarget 1 := by
    rw [toSeparableOperation_map_bipartiteReindexCircuit, bellPairTarget,
      bipartiteCopies_one_eq_submatrix]
    ext ⟨xA, xB⟩ ⟨yA, yB⟩
    simp
  have hC1_err :
      Matrix.traceNorm
          (((C.comp R1).toSeparableOperation KrausGate.ev).map (bipartiteCopies M ρ) -
            bellPairTarget 1) < ε := by
    rw [toSeparableOperation_map_comp, ← hR1_omega, ← map_sub]
    have hle := (R1.isTP_toSeparableOperation KrausGate.ev hR1TP).traceNorm_map_le
      ((C.toSeparableOperation KrausGate.ev).map (bipartiteCopies M ρ) - Matrix.omegaProj 2)
    exact hle.trans_lt herr
  refine ⟨M, hM, ?_⟩
  have hle_min := minDistillationError_le_of_mem IsBipartiteFiniteRoundLOCC ρ (n := M) (k := 1)
    (isBipartiteFiniteRoundLOCC_toSeparableOperation (C.comp R1) (hCTP.comp _ hR1TP))
  exact hle_min.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hC1_err)

/-- **Master Cirac equivalence across protocol classes between finite-round LOCC and the closure
of separable channels (DCLB 2000; Lewenstein et al. 2000, Thm. 6; CDKL 2001;
Piroli–Styliaris–Cirac 2021).** -/
theorem isOperationallyDistillable_iff_isFiniteCopyDistillable_of_sandwiched
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {P : BipartiteProtocolClass}
    (hlo : ClassLe IsBipartiteFiniteRoundLOCC P)
    (hhi : ClassLe P IsSeparableTPChannelClosure)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    IsOperationallyDistillable P ρ ↔ IsFiniteCopyDistillable ρ := by
  constructor
  · intro h
    obtain ⟨N, hN, hlt⟩ := h (1 / 2) (by norm_num)
    rw [minDistillationError, sInf_lt_iff] at hlt
    rcases hlt with ⟨_, ⟨Φ, hP, rfl⟩, herr_en⟩
    have herr : Matrix.traceNorm (Φ (bipartiteCopies N ρ) - bellPairTarget 1) < 1 / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp herr_en
    let D := keepFirstBellPair (le_refl 1)
    have hD_err :=
      traceNorm_keepFirstBellPair_sub_omegaProj_le (le_refl 1) (Φ (bipartiteCopies N ρ))
    have hge := Matrix.one_sub_traceNorm_le_maxEntangledOverlap (d := 2) (by decide)
      (D.map (Φ (bipartiteCopies N ρ)))
    exact isFiniteCopyDistillable_of_exists_closure_bellOverlap_gt_half hρ.1 hρtr hN
      (isSeparableTPChannelClosure_comp_separableOperation (hhi hP) (isTP_keepFirstBellPair _))
      (by simpa [LinearMap.comp_apply] using (by linarith :
        (1 / 2 : ℝ) < Matrix.maxEntangledOverlap 2 (D.map (Φ (bipartiteCopies N ρ)))))
  · intro h
    exact (isOperationallyDistillable_isBipartiteFiniteRoundLOCC_of_isFiniteCopyDistillable
      hρ hρtr h).mono hlo

/-- **Two-qubit single-pair trace-norm characterization of operational distillability:** for any
bipartite density matrix and any protocol class sandwiched between `IsBipartiteFiniteRoundLOCC`
and `IsSeparableTPChannelClosure`, `IsOperationallyDistillable P ρ` is equivalent to direct
two-qubit (`Fin 2 × Fin 2`) approximation of `Matrix.omegaProj 2` in trace norm. -/
theorem isOperationallyDistillable_iff_exists_twoQubit_traceNorm_lt_of_sandwiched
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {P : BipartiteProtocolClass}
    (hlo : ClassLe IsBipartiteFiniteRoundLOCC P)
    (hhi : ClassLe P IsSeparableTPChannelClosure)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    IsOperationallyDistillable P ρ ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (N : ℕ) (_ : 0 < N)
          (Φ : BipartiteSuperoperator (Fin N → A) (Fin N → B) (Fin 2) (Fin 2)),
          P Φ ∧ Matrix.traceNorm (Φ (bipartiteCopies N ρ) - Matrix.omegaProj 2) < ε := by
  constructor
  · intro h ε hε
    have hfin :=
      (isOperationallyDistillable_iff_isFiniteCopyDistillable_of_sandwiched hlo hhi hρ hρtr).mp h
    obtain ⟨M, hM, C, hCTP, herr⟩ :=
      exists_twoQubit_finiteRoundLOCC_traceNorm_lt_of_isFiniteCopyDistillable hρ hρtr hfin ε hε
    exact ⟨M, hM, (C.toSeparableOperation KrausGate.ev).map,
      hlo (isBipartiteFiniteRoundLOCC_toSeparableOperation C hCTP), herr⟩
  · intro h
    obtain ⟨N, hN, Φ, hP, herr⟩ := h (1 / 2) (by norm_num)
    have hge := Matrix.one_sub_traceNorm_le_maxEntangledOverlap (d := 2) (by decide)
      (Φ (bipartiteCopies N ρ))
    exact (isOperationallyDistillable_iff_isFiniteCopyDistillable_of_sandwiched
      hlo hhi hρ hρtr).mpr
      (isFiniteCopyDistillable_of_exists_closure_bellOverlap_gt_half hρ.1 hρtr hN (hhi hP)
        (by linarith))

/-- **Bell-fidelity characterization of operational distillability:** for any bipartite density
matrix and any protocol class sandwiched between `IsBipartiteFiniteRoundLOCC` and
`IsSeparableTPChannelClosure`, operational distillability is equivalent to achieving Bell overlap
arbitrarily close to `1` on finitely many copies. -/
theorem isOperationallyDistillable_iff_forall_maxEntangledOverlap_gt_of_sandwiched
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {P : BipartiteProtocolClass}
    (hlo : ClassLe IsBipartiteFiniteRoundLOCC P)
    (hhi : ClassLe P IsSeparableTPChannelClosure)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    IsOperationallyDistillable P ρ ↔
      ∀ c : ℝ, c < 1 →
        ∃ (N : ℕ) (_ : 0 < N)
          (Φ : BipartiteSuperoperator (Fin N → A) (Fin N → B) (Fin 2) (Fin 2)),
          P Φ ∧ c < Matrix.maxEntangledOverlap 2 (Φ (bipartiteCopies N ρ)) := by
  constructor
  · intro h c hc
    have h2 :=
      (isOperationallyDistillable_iff_exists_twoQubit_traceNorm_lt_of_sandwiched
        hlo hhi hρ hρtr).mp h
    obtain ⟨N, hN, Φ, hP, herr⟩ := h2 (1 - c) (sub_pos.mpr hc)
    have hge :=
      Matrix.one_sub_traceNorm_le_maxEntangledOverlap (d := 2) (by decide)
        (Φ (bipartiteCopies N ρ))
    exact ⟨N, hN, Φ, hP, by linarith⟩
  · intro h
    obtain ⟨N, hN, Φ, hP, hgt⟩ := h (1 / 2) (by norm_num)
    exact (isOperationallyDistillable_iff_isFiniteCopyDistillable_of_sandwiched
      hlo hhi hρ hρtr).mpr
      (isFiniteCopyDistillable_of_exists_closure_bellOverlap_gt_half hρ.1 hρtr hN (hhi hP) hgt)

/-- Finite-round LOCC operational equivalence. -/
theorem isOperationallyDistillable_isBipartiteFiniteRoundLOCC_iff_isFiniteCopyDistillable
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    IsOperationallyDistillable IsBipartiteFiniteRoundLOCC ρ ↔ IsFiniteCopyDistillable ρ :=
  isOperationallyDistillable_iff_isFiniteCopyDistillable_of_sandwiched
    (fun h ↦ h)
    (fun h ↦ classLe_isBipartiteLOCCClosure_isSeparableTPChannelClosure
      (classLe_isBipartiteFiniteRoundLOCC_isBipartiteLOCCClosure h))
    hρ hρtr

/-- Topological-closure LOCC operational equivalence (covering limits of finite-round LOCC). -/
theorem isOperationallyDistillable_isBipartiteLOCCClosure_iff_isFiniteCopyDistillable
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    IsOperationallyDistillable IsBipartiteLOCCClosure ρ ↔ IsFiniteCopyDistillable ρ :=
  isOperationallyDistillable_iff_isFiniteCopyDistillable_of_sandwiched
    classLe_isBipartiteFiniteRoundLOCC_isBipartiteLOCCClosure
    classLe_isBipartiteLOCCClosure_isSeparableTPChannelClosure
    hρ hρtr

/-- Separable TP channel operational equivalence. -/
theorem isOperationallyDistillable_isSeparableTPChannel_iff_isFiniteCopyDistillable
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    IsOperationallyDistillable IsSeparableTPChannel ρ ↔ IsFiniteCopyDistillable ρ :=
  isOperationallyDistillable_iff_isFiniteCopyDistillable_of_sandwiched
    classLe_isBipartiteFiniteRoundLOCC_isSeparableTPChannel
    classLe_isSeparableTPChannel_isSeparableTPChannelClosure
    hρ hρtr

/-- Topological-closure separable TP channel operational equivalence. -/
theorem isOperationallyDistillable_isSeparableTPChannelClosure_iff_isFiniteCopyDistillable
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    IsOperationallyDistillable IsSeparableTPChannelClosure ρ ↔ IsFiniteCopyDistillable ρ :=
  isOperationallyDistillable_iff_isFiniteCopyDistillable_of_sandwiched
    (fun h ↦ classLe_isSeparableTPChannel_isSeparableTPChannelClosure
      (classLe_isBipartiteFiniteRoundLOCC_isSeparableTPChannel h))
    (fun h ↦ h)
    hρ hρtr

/-- Finite-copy undistillability implies operational undistillability under any protocol class
contained in `IsSeparableTPChannelClosure`. -/
theorem not_isOperationallyDistillable_of_isFiniteCopyUndistillable
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {P : BipartiteProtocolClass}
    (hhi : ClassLe P IsSeparableTPChannelClosure)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hundist : IsFiniteCopyUndistillable ρ) :
    ¬ IsOperationallyDistillable P ρ := by
  intro hdist
  have hfin : IsFiniteCopyDistillable ρ :=
    (isOperationallyDistillable_isSeparableTPChannelClosure_iff_isFiniteCopyDistillable
      hρ hρtr).mp (hdist.mono hhi)
  exact ((isFiniteCopyUndistillable_iff_not_isFiniteCopyDistillable ρ).mp hundist) hfin

/-- Every PPT density matrix is operationally undistillable under `IsSeparableTPChannelClosure`
(Horodecki–Horodecki–Horodecki 1998; DCLB 2000; Lewenstein et al. 2000). -/
theorem not_isOperationallyDistillable_isSeparableTPChannelClosure_of_isPPT
    {dA dB : ℕ} {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) (hppt : Matrix.IsPPT ρ) :
    ¬ IsOperationallyDistillable IsSeparableTPChannelClosure ρ :=
  not_isOperationallyDistillable_of_isFiniteCopyUndistillable (fun h ↦ h) hρ hρtr
    (isFiniteCopyUndistillable_of_partialTransposeLeft_posSemidef hppt)

/-- Every PPT density matrix is operationally undistillable under `IsBipartiteLOCCClosure`. -/
theorem not_isOperationallyDistillable_isBipartiteLOCCClosure_of_isPPT
    {dA dB : ℕ} {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) (hppt : Matrix.IsPPT ρ) :
    ¬ IsOperationallyDistillable IsBipartiteLOCCClosure ρ :=
  not_isOperationallyDistillable_of_isFiniteCopyUndistillable
    classLe_isBipartiteLOCCClosure_isSeparableTPChannelClosure hρ hρtr
    (isFiniteCopyUndistillable_of_partialTransposeLeft_posSemidef hppt)

/-- Finite-copy undistillability implies zero asymptotic distillation rate under any protocol
class contained in `IsSeparableTPChannelClosure`. -/
theorem distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {P : BipartiteProtocolClass}
    (hhi : ClassLe P IsSeparableTPChannelClosure)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hundist : IsFiniteCopyUndistillable ρ) :
    distillableEntanglement P ρ = 0 := by
  rw [distillableEntanglement_eq_zero_iff]
  rintro r hr ⟨Λ, hP_ev, herr⟩
  have hsmall : ∀ᶠ n : ℕ in atTop,
      Matrix.traceNorm
        (Λ n (bipartiteCopies n ρ) - bellPairTarget (Nat.floor ((r : ℝ) * n))) < 1 / 4 :=
    herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hfloor_ge : ∀ᶠ n : ℕ in atTop, 1 ≤ Nat.floor ((r : ℝ) * n) := by
    rw [eventually_atTop]
    refine ⟨Nat.ceil ((r : ℝ)⁻¹) + 1, fun n hn ↦ ?_⟩
    apply Nat.le_floor
    have hn1 : (r : ℝ)⁻¹ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hn))
    have hmul : (r : ℝ) * (r : ℝ)⁻¹ ≤ (r : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hn1 hr_pos.le
    rw [mul_inv_cancel₀ hr_pos.ne'] at hmul
    simpa using hmul
  have hpos_n : ∀ᶠ n : ℕ in atTop, 0 < n := by
    rw [eventually_atTop]; exact ⟨1, fun n hn ↦ hn⟩
  obtain ⟨n, hPn, hε, hk, hn⟩ := (hP_ev.and (hsmall.and (hfloor_ge.and hpos_n))).exists
  let D := keepFirstBellPair hk
  have hD_err :=
    traceNorm_keepFirstBellPair_sub_omegaProj_le hk (Λ n (bipartiteCopies n ρ))
  have hov_ge : 3 / 4 < Matrix.maxEntangledOverlap 2 (D.map (Λ n (bipartiteCopies n ρ))) := by
    have h1 := Matrix.one_sub_traceNorm_le_maxEntangledOverlap (d := 2) (by decide)
      (D.map (Λ n (bipartiteCopies n ρ)))
    linarith
  have hdist : IsFiniteCopyDistillable ρ :=
    isFiniteCopyDistillable_of_exists_closure_bellOverlap_gt_half hρ.1 hρtr hn
      (isSeparableTPChannelClosure_comp_separableOperation (hhi hPn) (isTP_keepFirstBellPair hk))
      (by simpa [LinearMap.comp_apply] using (by linarith :
        (1 / 2 : ℝ) < Matrix.maxEntangledOverlap 2 (D.map (Λ n (bipartiteCopies n ρ)))))
  exact ((isFiniteCopyUndistillable_iff_not_isFiniteCopyDistillable ρ).mp hundist) hdist

end MainEquivalence

end QuantumCircuit
