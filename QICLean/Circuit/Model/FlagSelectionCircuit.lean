/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Entanglement.DistillationNonadditivity
import QICLean.Circuit.Model.BipartiteCircuit

/-!
# Two-copy flag-01 local measurement and heralded LOCC extraction circuit

This module realizes the orthogonal local-flag extraction identity
`QuantumInfo.flaggedHalf_twoCopies_extract01` of
`QICLean.Channel.Entanglement.DistillationNonadditivity` as an explicit
trace-preserving two-round adaptive bipartite LOCC circuit on
`Circuit (Geometry.sites Bool) KrausGate`:

1. **Round 1 (local flag measurements):** Given two copies of `flaggedHalf ρ σ`
   on `(A ⊕ C) × (B ⊕ D)`, Alice and Bob each locally perform a four-outcome
   projective measurement (`twoCopyFlagMeasureKraus`) of their two flag bits
   (`.inl` vs. `.inr`).
2. **Classical communication:** The two parties exchange their two-bit outcomes.
3. **Round 2 (adaptive postselection):** If both parties observed flag `01`,
   they locally apply the co-isometry `flag01ExtractMat` onto the heralded
   output sector `some (a, c)` and `some (b, d)` (`flag01HeraldedExtractKraus`),
   recovering `(1 / 4) • (ρ ⊠ σ)` by `QuantumInfo.flaggedHalf_twoCopies_extract01`.
   On all other outcomes they discard their local registers and prepare the
   abort flag `(none, none)` (`constPrepKraus`), occurring with total
   probability `3 / 4`.

The module also provides the multi-pair parallel flag measurement
`multiPairFlagMeasureKraus` and fallback extractor `flag01ExtractOrFallbackKraus`
used for asymptotic rate transfer in
`QICLean.Circuit.Model.FlagSelectionDistillation`.

## Main definitions

* `QuantumCircuit.twoCopyFlagProj`, `QuantumCircuit.twoCopyFlagMeasureKraus` —
  four-outcome local projective flag measurement on `Fin 2 → A ⊕ C`.
* `QuantumCircuit.flag01ExtractMat` — local `flag01` subspace extraction
  co-isometry from `Fin 2 → A ⊕ C` onto `A × C`.
* `QuantumCircuit.constPrepKraus` — trace-preserving local constant-state
  preparation Kraus family.
* `QuantumCircuit.flag01HeraldedExtractKraus`,
  `QuantumCircuit.embedSomeBipartite`,
  `QuantumCircuit.flag01HeraldedCircuit` — two-round adaptive finite-round LOCC
  circuit performing heralded flag-01 extraction onto `Option (A × C)` and
  `Option (B × D)`.
* `QuantumCircuit.multiPairFlagProj`,
  `QuantumCircuit.multiPairFlagMeasureKraus`,
  `QuantumCircuit.flag01ExtractOrFallbackKraus` — parallel `M`-pair flag
  measurement and local fallback extraction Kraus families.

## Main results

* `QuantumCircuit.isTP_twoCopyFlagMeasureKraus`,
  `QuantumCircuit.isTP_constPrepKraus`,
  `QuantumCircuit.isTP_flag01HeraldedExtractKraus`,
  `QuantumCircuit.forall_isTP_flag01HeraldedCircuit`,
  `QuantumCircuit.isBipartiteFiniteRoundLOCC_flag01HeraldedCircuit` — local
  trace preservation and finite-round LOCC membership.
* `QuantumCircuit.flag01ExtractMat_sandwich_flaggedHalf` — exact action of
  `flag01ExtractMat A C ⊗ₖ flag01ExtractMat B D` via
  `QuantumInfo.flaggedHalf_twoCopies_extract01`.
* `QuantumCircuit.toSeparableOperation_map_flag01HeraldedCircuit_flaggedHalf` —
  exact `1 / 4` probability heralded extraction of `bipartiteTensor ρ σ` and
  `3 / 4` abort probability on `bipartiteCopies 2 (flaggedHalf ρ σ)`.
* `QuantumCircuit.toSeparableOperation_map_bipartiteOnsiteLayer`,
  `QuantumCircuit.toSeparableOperation_map_bipartiteConstPrep`,
  `QuantumCircuit.twoCopyFlagProj_sandwich_flaggedHalf_eq_zero_of_ne`,
  `QuantumCircuit.trace_twoCopyFlagProj_sandwich_flaggedHalf`,
  `QuantumCircuit.isTP_multiPairFlagMeasureKraus`,
  `QuantumCircuit.isTP_flag01ExtractOrFallbackKraus`,
  `QuantumCircuit.toSeparableOperation_map_flag01ExtractOrFallback_branch01` —
  branchwise channel identities for multi-pair flag selection.
-/

open Matrix ManyBody QuantumInfo
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace QuantumCircuit

section Flag01Circuit

variable {A B C D : Type}

/-- Diagonal projector on two local copies `Fin 2 → A ⊕ C` selecting flag bits `b = (b₀, b₁)`,
where `false` denotes `.inl` and `true` denotes `.inr`. -/
def twoCopyFlagProj (A C : Type) [DecidableEq A] [DecidableEq C] (b : Bool × Bool) :
    Matrix (Fin 2 → A ⊕ C) (Fin 2 → A ⊕ C) ℂ :=
  Matrix.diagonal fun f ↦ if (f 0).isRight = b.1 ∧ (f 1).isRight = b.2 then 1 else 0

/-- Four-outcome local projective measurement of the two-copy flag bits on `Fin 2 → A ⊕ C`. -/
def twoCopyFlagMeasureKraus (A C : Type) [DecidableEq A] [DecidableEq C] :
    KrausFamily (Fin 2 → A ⊕ C) (Fin 2 → A ⊕ C) where
  Index := Bool × Bool
  op := twoCopyFlagProj A C

theorem isTP_twoCopyFlagMeasureKraus (A C : Type)
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] :
    (twoCopyFlagMeasureKraus A C).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change (∑ b : Bool × Bool, (twoCopyFlagProj A C b)ᴴ * twoCopyFlagProj A C b) = 1
  have hterm : ∀ b : Bool × Bool,
      (twoCopyFlagProj A C b)ᴴ * twoCopyFlagProj A C b = twoCopyFlagProj A C b := fun b ↦ by
    simp only [twoCopyFlagProj, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; funext f
    by_cases h : (f 0).isRight = b.1 ∧ (f 1).isRight = b.2 <;> simp [h]
  simp_rw [hterm]
  ext f g
  simp only [Matrix.sum_apply, twoCopyFlagProj, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hfg : f = g
  · subst hfg
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single ((f 0).isRight, (f 1).isRight)]
    · simp
    · intro b _ hb
      have hnot : ¬((f 0).isRight = b.1 ∧ (f 1).isRight = b.2) := by
        rintro ⟨h1, h2⟩; exact hb (Prod.ext h1.symm h2.symm)
      simp [hnot]
    · simp
  · simp [hfg]

/-- Local co-isometry extracting the flag-`01` subspace `QuantumInfo.flag01` from
`Fin 2 → A ⊕ C` onto `A × C`. -/
def flag01ExtractMat (A C : Type) [DecidableEq A] [DecidableEq C] :
    Matrix (A × C) (Fin 2 → A ⊕ C) ℂ :=
  Matrix.of fun p f ↦ if f = flag01 p then 1 else 0

private theorem exists_eq_flag01_iff {f : Fin 2 → A ⊕ C} :
    (∃ p : A × C, f = flag01 p) ↔ (f 0).isRight = false ∧ (f 1).isRight = true := by
  constructor
  · rintro ⟨⟨a, c⟩, rfl⟩; simp [flag01]
  · rintro ⟨h0, h1⟩
    cases hf0 : f 0 with
    | inr c => simp [hf0] at h0
    | inl a =>
      cases hf1 : f 1 with
      | inl a' => simp [hf1] at h1
      | inr c =>
        refine ⟨(a, c), funext fun i ↦ ?_⟩
        fin_cases i
        · simpa [flag01] using hf0
        · simpa [flag01] using hf1

private theorem flag01ExtractMat_conjTranspose_mul_self (A C : Type)
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] :
    (flag01ExtractMat A C)ᴴ * flag01ExtractMat A C = twoCopyFlagProj A C (false, true) := by
  ext f g
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flag01ExtractMat, Matrix.of_apply,
    twoCopyFlagProj, Matrix.diagonal_apply]
  by_cases hfg : f = g
  · subst hfg
    simp only [↓reduceIte]
    by_cases h01 : (f 0).isRight = false ∧ (f 1).isRight = true
    · obtain ⟨p, rfl⟩ := exists_eq_flag01_iff.mpr h01
      simp only [h01, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        have hne : flag01 p ≠ flag01 q := fun h ↦ hqp (flag01_injective h).symm
        simp [hne]
      · simp
    · simp only [h01, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : f ≠ flag01 p := fun h ↦ h01 (exists_eq_flag01_iff.mp ⟨p, h⟩)
      simp [hne]
  · simp only [hfg, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hf : f = flag01 p
    · have hg : g ≠ flag01 p := fun h ↦ hfg (hf.trans h.symm)
      simp [hf, hg]
    · simp [hf]

/-- Sandwiching `bipartiteCopies 2 (flaggedHalf ρ σ)` by
`flag01ExtractMat A C ⊗ₖ flag01ExtractMat B D` extracts `(1 / 4) • bipartiteTensor ρ σ` via
`QuantumInfo.flaggedHalf_twoCopies_extract01`. -/
theorem flag01ExtractMat_sandwich_flaggedHalf
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (C × D) (C × D) ℂ) :
    (flag01ExtractMat A C ⊗ₖ flag01ExtractMat B D) *
        bipartiteCopies 2 (flaggedHalf ρ σ) *
      (flag01ExtractMat A C ⊗ₖ flag01ExtractMat B D)ᴴ =
      (1 / 4 : ℂ) • bipartiteTensor ρ σ := by
  rw [← flaggedHalf_twoCopies_extract01 ρ σ]
  ext ⟨pA, pB⟩ ⟨qA, qB⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    flag01ExtractMat, Matrix.of_apply, Matrix.submatrix_apply, Prod.map_apply]
  rw [Finset.sum_eq_single (flag01 qA, flag01 qB)]
  · rw [Finset.sum_eq_single (flag01 pA, flag01 pB)]
    · simp
    · rintro ⟨fA, fB⟩ _ hne
      by_cases h1 : fA = flag01 pA
      · by_cases h2 : fB = flag01 pB
        · exact absurd (Prod.ext h1 h2) hne
        · simp [h2]
      · simp [h1]
    · simp
  · rintro ⟨gA, gB⟩ _ hne
    by_cases h1 : gA = flag01 qA
    · by_cases h2 : gB = flag01 qB
      · exact absurd (Prod.ext h1 h2) hne
      · simp [h2]
    · simp [h1]
  · simp

/-- Trace-preserving local Kraus family discarding an input register `X` and preparing the
computational basis state `|y₀⟩⟨y₀|` on `Y`. -/
def constPrepKraus (X Y : Type) [Fintype X] [DecidableEq X] [DecidableEq Y] (y₀ : Y) :
    KrausFamily X Y where
  Index := X
  op x := Matrix.single y₀ x 1

theorem isTP_constPrepKraus (X Y : Type)
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (y₀ : Y) :
    (constPrepKraus X Y y₀).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change (∑ x : X, (Matrix.single y₀ x (1 : ℂ))ᴴ * Matrix.single y₀ x (1 : ℂ)) = 1
  have hterm : ∀ x : X,
      (Matrix.single y₀ x (1 : ℂ))ᴴ * Matrix.single y₀ x (1 : ℂ) =
        Matrix.single x x (1 : ℂ) := fun x ↦ by
    rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
  simp_rw [hterm]
  ext x x'
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases h : x = x'
  · subst h; simp
  · simp [h]

/-- Trace-preserving local Round-2 Kraus family mapping the flag-`01` subspace onto
`some (a, c) : Option (A × C)` and sending the orthogonal complement to the abort flag `none`. -/
def flag01HeraldedExtractKraus (A C : Type)
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] :
    KrausFamily (Fin 2 → A ⊕ C) (Option (A × C)) where
  Index := Option (Fin 2 → A ⊕ C)
  op
    | none => Matrix.of fun o f ↦
        match o with
        | some p => flag01ExtractMat A C p f
        | none => 0
    | some f₀ =>
        if (f₀ 0).isRight = false ∧ (f₀ 1).isRight = true then 0
        else Matrix.single none f₀ 1

theorem isTP_flag01HeraldedExtractKraus (A C : Type)
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] :
    (flag01HeraldedExtractKraus A C).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change (∑ i : Option (Fin 2 → A ⊕ C),
      ((flag01HeraldedExtractKraus A C).op i)ᴴ * (flag01HeraldedExtractKraus A C).op i) = 1
  rw [Fintype.sum_option]
  have hnone :
      ((flag01HeraldedExtractKraus A C).op none)ᴴ * (flag01HeraldedExtractKraus A C).op none =
        twoCopyFlagProj A C (false, true) := by
    rw [← flag01ExtractMat_conjTranspose_mul_self A C]
    ext f g
    simp [flag01HeraldedExtractKraus, Matrix.mul_apply, Fintype.sum_option]
  have hsome : ∀ f₀ : Fin 2 → A ⊕ C,
      ((flag01HeraldedExtractKraus A C).op (some f₀))ᴴ *
          (flag01HeraldedExtractKraus A C).op (some f₀) =
        if (f₀ 0).isRight = false ∧ (f₀ 1).isRight = true then 0
        else Matrix.single f₀ f₀ 1 := fun f₀ ↦ by
    simp only [flag01HeraldedExtractKraus]
    split_ifs
    · simp
    · rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
  rw [hnone]
  simp_rw [hsome]
  ext f g
  simp only [Matrix.add_apply, Matrix.sum_apply, twoCopyFlagProj, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases hfg : f = g
  · subst hfg
    simp only [↓reduceIte]
    by_cases h01 : (f 0).isRight = false ∧ (f 1).isRight = true
    · simp only [h01, and_self, ↓reduceIte]
      have hz : (∑ f₀ : Fin 2 → A ⊕ C,
          (if (f₀ 0).isRight = false ∧ (f₀ 1).isRight = true then
            (0 : Matrix (Fin 2 → A ⊕ C) (Fin 2 → A ⊕ C) ℂ)
          else Matrix.single f₀ f₀ 1) f f) = 0 := by
        refine Finset.sum_eq_zero fun f₀ _ ↦ ?_
        split_ifs with hf₀
        · simp
        · have hne : f₀ ≠ f := fun h ↦ hf₀ (h ▸ h01)
          simp [hne]
      rw [hz, add_zero]
    · simp only [h01, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single f]
      · split_ifs
        simp
      · intro f₀ _ hf₀
        split_ifs <;> simp [hf₀]
      · simp
  · simp only [hfg, ↓reduceIte, zero_add]
    refine Finset.sum_eq_zero fun f₀ _ ↦ ?_
    split_ifs
    · simp
    · simp only [Matrix.single_apply]
      by_cases hf : f₀ = f
      · subst hf; simp [hfg]
      · simp [hf]

/-- Embed a bipartite matrix on `(A × C) × (B × D)` into the heralded `some`-sector of
`Option (A × C) × Option (B × D)`. -/
def embedSomeBipartite (X : Matrix ((A × C) × (B × D)) ((A × C) × (B × D)) ℂ) :
    Matrix (Option (A × C) × Option (B × D)) (Option (A × C) × Option (B × D)) ℂ :=
  fun p q ↦ match p, q with
    | (some a, some b), (some a', some b') => X (a, b) (a', b')
    | _, _ => 0

/-- **Two-round adaptive finite-round LOCC heralded flag-01 extraction circuit.**
In Round 1, Alice and Bob each locally measure the flag bits of their two copies
(`twoCopyFlagMeasureKraus`). After exchanging the classical two-bit outcomes, in Round 2
they extract the `flag01` subspace onto `some (a, c), some (b, d)` if both observed
`(false, true)`, and otherwise discard and prepare the abort flag `(none, none)`. -/
def flag01HeraldedCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin 2 → A ⊕ C) (Fin 2 → B ⊕ D))
      (bipartiteBasis (Option (A × C)) (Option (B × D))) :=
  let L1 := bipartiteOnsiteLayer (twoCopyFlagMeasureKraus A C) (twoCopyFlagMeasureKraus B D)
  Circuit.step L1 fun i ↦
    let b : (Bool × Bool) × (Bool × Bool) :=
      bipartiteOnsiteIndexEquiv (twoCopyFlagMeasureKraus A C) (twoCopyFlagMeasureKraus B D) i
    if b.1 = (false, true) ∧ b.2 = (false, true) then
      Circuit.ofLayer (bipartiteOnsiteLayer
        (flag01HeraldedExtractKraus A C) (flag01HeraldedExtractKraus B D))
    else
      Circuit.ofLayer (bipartiteOnsiteLayer
        (constPrepKraus (Fin 2 → A ⊕ C) (Option (A × C)) none)
        (constPrepKraus (Fin 2 → B ⊕ D) (Option (B × D)) none))

theorem forall_isTP_flag01HeraldedCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    (flag01HeraldedCircuit A B C D).Forall KrausGate.ev KrausFamily.IsTP := by
  refine ⟨forall_isTP_bipartiteOnsiteLayer (isTP_twoCopyFlagMeasureKraus A C)
    (isTP_twoCopyFlagMeasureKraus B D), fun i ↦ ?_⟩
  dsimp only
  split_ifs
  · exact ⟨forall_isTP_bipartiteOnsiteLayer (isTP_flag01HeraldedExtractKraus A C)
      (isTP_flag01HeraldedExtractKraus B D), fun _ ↦ trivial⟩
  · exact ⟨forall_isTP_bipartiteOnsiteLayer (isTP_constPrepKraus _ _ none)
      (isTP_constPrepKraus _ _ none), fun _ ↦ trivial⟩

theorem isBipartiteFiniteRoundLOCC_flag01HeraldedCircuit (A B C D : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    IsBipartiteFiniteRoundLOCC
      ((flag01HeraldedCircuit A B C D).toSeparableOperation KrausGate.ev).map :=
  isBipartiteFiniteRoundLOCC_toSeparableOperation _ (forall_isTP_flag01HeraldedCircuit A B C D)

/-- Channel action of a single onsite bipartite layer `bipartiteOnsiteLayer KA KB`. -/
theorem toSeparableOperation_map_bipartiteOnsiteLayer {X Y Xout Yout : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Xout] [DecidableEq Xout] [Fintype Yout] [DecidableEq Yout]
    (KA : KrausFamily X Xout) (KB : KrausFamily Y Yout) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    ((Circuit.ofLayer (bipartiteOnsiteLayer KA KB)).toSeparableOperation KrausGate.ev).map ρ =
      ∑ i : KA.Index, ∑ j : KB.Index,
        (KA.op i ⊗ₖ KB.op j) * ρ * (KA.op i ⊗ₖ KB.op j)ᴴ := by
  let L := bipartiteOnsiteLayer KA KB
  let e := bipartiteOnsiteIndexEquiv KA KB
  change ((Circuit.ofLayer L).toSeparableOperation KrausGate.ev :
    SeparableOperation X Y Xout Yout).map ρ = _
  rw [SeparableOperation.map_apply]
  change (∑ q : Σ r : L.Index, Unit, _) = _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_unique]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hA : ((Circuit.ofLayer L).partyKraus KrausGate.ev ⟨e.symm (i, j), ()⟩ false :
      Matrix Xout X ℂ) = KA.op i := by
    change (1 : Matrix Xout Xout ℂ) * (L.siteKraus KrausGate.ev (e.symm (i, j)) false) = _
    rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_false]
    simp [e]
  have hB : ((Circuit.ofLayer L).partyKraus KrausGate.ev ⟨e.symm (i, j), ()⟩ true :
      Matrix Yout Y ℂ) = KB.op j := by
    change (1 : Matrix Yout Yout ℂ) * (L.siteKraus KrausGate.ev (e.symm (i, j)) true) = _
    rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_true]
    simp [e]
  change (((Circuit.ofLayer L).partyKraus KrausGate.ev ⟨e.symm (i, j), ()⟩ false :
        Matrix Xout X ℂ) ⊗ₖ
      ((Circuit.ofLayer L).partyKraus KrausGate.ev ⟨e.symm (i, j), ()⟩ true :
        Matrix Yout Y ℂ)) * ρ *
    (((Circuit.ofLayer L).partyKraus KrausGate.ev ⟨e.symm (i, j), ()⟩ false :
        Matrix Xout X ℂ) ⊗ₖ
      ((Circuit.ofLayer L).partyKraus KrausGate.ev ⟨e.symm (i, j), ()⟩ true :
        Matrix Yout Y ℂ))ᴴ = _
  rw [hA, hB]

/-- Channel action of a bipartite constant-state preparation layer. -/
theorem toSeparableOperation_map_bipartiteConstPrep {X Y Xout Yout : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Xout] [DecidableEq Xout] [Fintype Yout] [DecidableEq Yout]
    (x₀ : Xout) (y₀ : Yout) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    ((Circuit.ofLayer (bipartiteOnsiteLayer
        (constPrepKraus X Xout x₀) (constPrepKraus Y Yout y₀))).toSeparableOperation
          KrausGate.ev).map ρ =
      ρ.trace • Matrix.single (x₀, y₀) (x₀, y₀) 1 := by
  rw [toSeparableOperation_map_bipartiteOnsiteLayer]
  change (∑ x : X, ∑ y : Y,
      (Matrix.single x₀ x (1 : ℂ) ⊗ₖ Matrix.single y₀ y (1 : ℂ)) * ρ *
        (Matrix.single x₀ x (1 : ℂ) ⊗ₖ Matrix.single y₀ y (1 : ℂ))ᴴ) = _
  have hterm : ∀ (x : X) (y : Y),
      (Matrix.single x₀ x (1 : ℂ) ⊗ₖ Matrix.single y₀ y (1 : ℂ)) * ρ *
        (Matrix.single x₀ x (1 : ℂ) ⊗ₖ Matrix.single y₀ y (1 : ℂ))ᴴ =
      ρ (x, y) (x, y) • Matrix.single (x₀, y₀) (x₀, y₀) 1 := by
    intro x y
    have hkron : Matrix.single x₀ x (1 : ℂ) ⊗ₖ Matrix.single y₀ y (1 : ℂ) =
        Matrix.single (x₀, y₀) (x, y) (1 : ℂ) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [Matrix.kroneckerMap_apply, Matrix.single_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [hkron, Matrix.conjTranspose_single, star_one]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (x, y)]
    · rw [Finset.sum_eq_single (x, y)]
      · by_cases h1 : (x₀, y₀) = (a, b) <;> by_cases h2 : (x₀, y₀) = (a', b') <;>
          simp [h1, h2]
      · intro p _ hp; simp [Ne.symm hp]
      · simp
    · intro q _ hq; simp [Ne.symm hq]
    · simp
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

private theorem flaggedHalf_apply_eq_zero_of_isRight_ne
    (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (C × D) (C × D) ℂ)
    {x : A ⊕ C} {y : B ⊕ D} {x' : A ⊕ C} {y' : B ⊕ D}
    (h : x.isRight ≠ y.isRight ∨ x'.isRight ≠ y'.isRight ∨ x.isRight ≠ x'.isRight) :
    flaggedHalf ρ σ (x, y) (x', y') = 0 := by
  cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [flaggedHalf, flagLeft, flagRight] at h ⊢

private theorem diagonal_kronecker_sandwich_apply {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (dA : X → ℂ) (dB : Y → ℂ) (M : Matrix (X × Y) (X × Y) ℂ)
    (p q : X × Y) :
    ((Matrix.diagonal dA ⊗ₖ Matrix.diagonal dB) * M *
        (Matrix.diagonal dA ⊗ₖ Matrix.diagonal dB)ᴴ) p q =
      dA p.1 * dB p.2 * M p q * star (dA q.1 * dB q.2) := by
  have hk : Matrix.diagonal dA ⊗ₖ Matrix.diagonal dB =
      Matrix.diagonal fun r : X × Y ↦ dA r.1 * dB r.2 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hk, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

/-- On `bipartiteCopies 2 (flaggedHalf ρ σ)`, every mismatched flag outcome `bA ≠ bB` produces
the zero branch matrix. -/
theorem twoCopyFlagProj_sandwich_flaggedHalf_eq_zero_of_ne
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (C × D) (C × D) ℂ)
    {bA bB : Bool × Bool} (hne : bA ≠ bB) :
    (twoCopyFlagProj A C bA ⊗ₖ twoCopyFlagProj B D bB) *
        bipartiteCopies 2 (flaggedHalf ρ σ) *
      (twoCopyFlagProj A C bA ⊗ₖ twoCopyFlagProj B D bB)ᴴ = 0 := by
  ext ⟨fA, fB⟩ ⟨gA, gB⟩
  rw [twoCopyFlagProj, twoCopyFlagProj, diagonal_kronecker_sandwich_apply, Matrix.zero_apply]
  by_cases hA : (fA 0).isRight = bA.1 ∧ (fA 1).isRight = bA.2
  · by_cases hB : (fB 0).isRight = bB.1 ∧ (fB 1).isRight = bB.2
    · have hdiff : (fA 0).isRight ≠ (fB 0).isRight ∨ (fA 1).isRight ≠ (fB 1).isRight := by
        by_contra h
        push Not at h
        exact hne (Prod.ext (hA.1.symm.trans (h.1.trans hB.1))
          (hA.2.symm.trans (h.2.trans hB.2)))
      simp only [bipartiteCopies_apply, Fin.prod_univ_two]
      rcases hdiff with h0 | h1
      · rw [flaggedHalf_apply_eq_zero_of_isRight_ne ρ σ (Or.inl h0)]; simp
      · rw [flaggedHalf_apply_eq_zero_of_isRight_ne ρ σ (Or.inl h1)]; simp
    · simp [hB]
  · simp [hA]

/-- On `bipartiteCopies 2 (flaggedHalf ρ σ)` with unit-trace `ρ, σ`, each of the four matched
flag outcomes `(b, b)` occurs with exact probability `1 / 4`. -/
theorem trace_twoCopyFlagProj_sandwich_flaggedHalf
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {ρ : Matrix (A × B) (A × B) ℂ} {σ : Matrix (C × D) (C × D) ℂ}
    (hρ : ρ.trace = 1) (hσ : σ.trace = 1) (b : Bool × Bool) :
    ((twoCopyFlagProj A C b ⊗ₖ twoCopyFlagProj B D b) *
        bipartiteCopies 2 (flaggedHalf ρ σ) *
      (twoCopyFlagProj A C b ⊗ₖ twoCopyFlagProj B D b)ᴴ).trace = (1 / 4 : ℂ) := by
  have hsingle : ∀ bit : Bool,
      ∑ r : (A ⊕ C) × (B ⊕ D),
        (if r.1.isRight = bit ∧ r.2.isRight = bit then flaggedHalf ρ σ r r else 0) =
      (1 / 2 : ℂ) := by
    intro bit
    rw [Fintype.sum_prod_type]
    cases bit
    · simp only [Fintype.sum_sum_type, Sum.isRight_inl, Sum.isRight_inr, true_and, false_and,
        ↓reduceIte, Bool.true_eq_false, Finset.sum_const_zero, add_zero,
        flaggedHalf, flagLeft, flagRight, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        mul_zero]
      have hsum : (∑ a : A, ∑ b' : B, (1 / 2 : ℂ) * ρ (a, b') (a, b')) =
          (1 / 2 : ℂ) * ρ.trace := by
        simp only [← Finset.mul_sum, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
      rw [hsum, hρ, mul_one]
    · simp only [Fintype.sum_sum_type, Sum.isRight_inl, Sum.isRight_inr, true_and, false_and,
        ↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, zero_add,
        flaggedHalf, flagLeft, flagRight, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        mul_zero]
      have hsum : (∑ c : C, ∑ d : D, (1 / 2 : ℂ) * σ (c, d) (c, d)) =
          (1 / 2 : ℂ) * σ.trace := by
        simp only [← Finset.mul_sum, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
      rw [hsum, hσ, mul_one]
  simp only [Matrix.trace, Matrix.diag, twoCopyFlagProj]
  have hdiag : ∀ p : (Fin 2 → A ⊕ C) × (Fin 2 → B ⊕ D),
      ((Matrix.diagonal (fun f : Fin 2 → A ⊕ C ↦
            if (f 0).isRight = b.1 ∧ (f 1).isRight = b.2 then (1 : ℂ) else 0) ⊗ₖ
          Matrix.diagonal (fun g : Fin 2 → B ⊕ D ↦
            if (g 0).isRight = b.1 ∧ (g 1).isRight = b.2 then (1 : ℂ) else 0)) *
          bipartiteCopies 2 (flaggedHalf ρ σ) *
        (Matrix.diagonal (fun f : Fin 2 → A ⊕ C ↦
            if (f 0).isRight = b.1 ∧ (f 1).isRight = b.2 then (1 : ℂ) else 0) ⊗ₖ
          Matrix.diagonal (fun g : Fin 2 → B ⊕ D ↦
            if (g 0).isRight = b.1 ∧ (g 1).isRight = b.2 then (1 : ℂ) else 0))ᴴ) p p =
      (if (p.1 0).isRight = b.1 ∧ (p.2 0).isRight = b.1 then
          flaggedHalf ρ σ (p.1 0, p.2 0) (p.1 0, p.2 0) else 0) *
        (if (p.1 1).isRight = b.2 ∧ (p.2 1).isRight = b.2 then
          flaggedHalf ρ σ (p.1 1, p.2 1) (p.1 1, p.2 1) else 0) := by
    intro ⟨fA, fB⟩
    rw [diagonal_kronecker_sandwich_apply, bipartiteCopies_apply, Fin.prod_univ_two]
    by_cases hA0 : (fA 0).isRight = b.1 <;> by_cases hA1 : (fA 1).isRight = b.2 <;>
      by_cases hB0 : (fB 0).isRight = b.1 <;> by_cases hB1 : (fB 1).isRight = b.2 <;>
      simp [hA0, hA1, hB0, hB1]
  simp_rw [hdiag]
  let e : ((Fin 2 → A ⊕ C) × (Fin 2 → B ⊕ D)) ≃ ((A ⊕ C) × (B ⊕ D)) × ((A ⊕ C) × (B ⊕ D)) :=
    { toFun := fun p ↦ ((p.1 0, p.2 0), (p.1 1, p.2 1))
      invFun := fun r ↦ (![r.1.1, r.2.1], ![r.1.2, r.2.2])
      left_inv := fun ⟨f, g⟩ ↦ by ext i <;> fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hprod :
      (∑ x : (A ⊕ C) × (B ⊕ D), ∑ y : (A ⊕ C) × (B ⊕ D),
        (if ((e.symm (x, y)).1 0).isRight = b.1 ∧ ((e.symm (x, y)).2 0).isRight = b.1 then
          flaggedHalf ρ σ ((e.symm (x, y)).1 0, (e.symm (x, y)).2 0)
            ((e.symm (x, y)).1 0, (e.symm (x, y)).2 0) else 0) *
        (if ((e.symm (x, y)).1 1).isRight = b.2 ∧ ((e.symm (x, y)).2 1).isRight = b.2 then
          flaggedHalf ρ σ ((e.symm (x, y)).1 1, (e.symm (x, y)).2 1)
            ((e.symm (x, y)).1 1, (e.symm (x, y)).2 1) else 0)) =
      (∑ x : (A ⊕ C) × (B ⊕ D),
        if x.1.isRight = b.1 ∧ x.2.isRight = b.1 then flaggedHalf ρ σ x x else 0) *
      (∑ y : (A ⊕ C) × (B ⊕ D),
        if y.1.isRight = b.2 ∧ y.2.isRight = b.2 then flaggedHalf ρ σ y y else 0) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp [e]
  rw [hprod, hsingle b.1, hsingle b.2]
  norm_num

/-- **Exact action of the heralded two-copy flag-01 LOCC circuit on `flaggedHalf ρ σ`.**
For unit-trace inputs `ρ, σ`, the two-round adaptive LOCC circuit `flag01HeraldedCircuit`
outputs `bipartiteTensor ρ σ` on the heralded `some` sector with exact probability `1 / 4`,
and aborts to `(none, none)` with exact probability `3 / 4`. -/
theorem toSeparableOperation_map_flag01HeraldedCircuit_flaggedHalf
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {ρ : Matrix (A × B) (A × B) ℂ} {σ : Matrix (C × D) (C × D) ℂ}
    (hρ : ρ.trace = 1) (hσ : σ.trace = 1) :
    ((flag01HeraldedCircuit A B C D).toSeparableOperation KrausGate.ev).map
        (bipartiteCopies 2 (flaggedHalf ρ σ)) =
      (1 / 4 : ℂ) • embedSomeBipartite (bipartiteTensor ρ σ) +
        (3 / 4 : ℂ) • Matrix.single (none, none) (none, none) 1 := by
  let L1 := bipartiteOnsiteLayer (twoCopyFlagMeasureKraus A C) (twoCopyFlagMeasureKraus B D)
  let e1 := bipartiteOnsiteIndexEquiv (twoCopyFlagMeasureKraus A C) (twoCopyFlagMeasureKraus B D)
  have hstep : flag01HeraldedCircuit A B C D =
      (Circuit.ofLayer L1).append fun q ↦
        let b : (Bool × Bool) × (Bool × Bool) := e1 q.1
        if b.1 = (false, true) ∧ b.2 = (false, true) then
          Circuit.ofLayer (bipartiteOnsiteLayer
            (flag01HeraldedExtractKraus A C) (flag01HeraldedExtractKraus B D))
        else
          Circuit.ofLayer (bipartiteOnsiteLayer
            (constPrepKraus (Fin 2 → A ⊕ C) (Option (A × C)) none)
            (constPrepKraus (Fin 2 → B ⊕ D) (Option (B × D)) none)) := rfl
  rw [hstep, toSeparableOperation_map_append]
  change (∑ q : Σ i : L1.Index, Unit, _) = _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_unique]
  rw [← e1.symm.sum_comp, Fintype.sum_prod_type]
  have hbranch : ∀ (bA bB : Bool × Bool),
      ((Circuit.ofLayer L1).partyKraus KrausGate.ev ⟨e1.symm (bA, bB), ()⟩ false :
          Matrix (Fin 2 → A ⊕ C) (Fin 2 → A ⊕ C) ℂ) = twoCopyFlagProj A C bA ∧
      ((Circuit.ofLayer L1).partyKraus KrausGate.ev ⟨e1.symm (bA, bB), ()⟩ true :
          Matrix (Fin 2 → B ⊕ D) (Fin 2 → B ⊕ D) ℂ) = twoCopyFlagProj B D bB := by
    intro bA bB
    constructor
    · change (1 : Matrix _ _ ℂ) * L1.siteKraus KrausGate.ev (e1.symm (bA, bB)) false = _
      rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_false]
      exact congrArg (twoCopyFlagMeasureKraus A C).op
        (congrArg Prod.fst (e1.apply_symm_apply (bA, bB)))
    · change (1 : Matrix _ _ ℂ) * L1.siteKraus KrausGate.ev (e1.symm (bA, bB)) true = _
      rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_true]
      exact congrArg (twoCopyFlagMeasureKraus B D).op
        (congrArg Prod.snd (e1.apply_symm_apply (bA, bB)))
  have h01_term :
      ((Circuit.ofLayer (bipartiteOnsiteLayer
          (flag01HeraldedExtractKraus A C) (flag01HeraldedExtractKraus B D))).toSeparableOperation
            KrausGate.ev).map
        ((twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true)) *
          bipartiteCopies 2 (flaggedHalf ρ σ) *
          (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))ᴴ) =
      (1 / 4 : ℂ) • embedSomeBipartite (bipartiteTensor ρ σ) := by
    rw [toSeparableOperation_map_bipartiteOnsiteLayer]
    have hmul_zero : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
        (f₀ : Fin 2 → X ⊕ Y),
        (flag01HeraldedExtractKraus X Y).op (some f₀) * twoCopyFlagProj X Y (false, true) = 0 := by
      intro X Y _ _ _ _ f₀
      simp only [flag01HeraldedExtractKraus]
      split_ifs with h01
      · simp
      · ext o g
        rw [twoCopyFlagProj, Matrix.mul_diagonal]
        simp only [Matrix.single_apply, Matrix.zero_apply]
        by_cases hg : g = f₀
        · subst hg
          have hite : (if (g 0).isRight = (false, true).1 ∧ (g 1).isRight = (false, true).2
              then (1 : ℂ) else 0) = 0 := by
            split_ifs with hc
            · exact absurd hc h01
            · rfl
          rw [hite, mul_zero]
        · simp [Ne.symm hg]
    have hmul_none : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y],
        (flag01HeraldedExtractKraus X Y).op none * twoCopyFlagProj X Y (false, true) =
          (flag01HeraldedExtractKraus X Y).op none := by
      intro X Y _ _ _ _
      ext o g
      rw [twoCopyFlagProj, Matrix.mul_diagonal]
      cases o with
      | none => simp [flag01HeraldedExtractKraus]
      | some p =>
        simp only [flag01HeraldedExtractKraus, flag01ExtractMat, Matrix.of_apply]
        by_cases hgp : g = flag01 p
        · subst hgp; simp [flag01]
        · simp [hgp]
    change (∑ i : Option (Fin 2 → A ⊕ C), ∑ j : Option (Fin 2 → B ⊕ D), _) = _
    rw [Fintype.sum_option]
    have htail :
        ∑ i : Fin 2 → A ⊕ C, ∑ j : Option (Fin 2 → B ⊕ D),
          ((flag01HeraldedExtractKraus A C).op (some i) ⊗ₖ
              (flag01HeraldedExtractKraus B D).op j) *
            ((twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true)) *
              bipartiteCopies 2 (flaggedHalf ρ σ) *
              (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))ᴴ) *
            ((flag01HeraldedExtractKraus A C).op (some i) ⊗ₖ
              (flag01HeraldedExtractKraus B D).op j)ᴴ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hmul_zero,
        Matrix.zero_kronecker, Matrix.zero_mul]
    rw [htail, add_zero, Fintype.sum_option]
    have htail2 :
        ∑ j : Fin 2 → B ⊕ D,
          ((flag01HeraldedExtractKraus A C).op none ⊗ₖ
              (flag01HeraldedExtractKraus B D).op (some j)) *
            ((twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true)) *
              bipartiteCopies 2 (flaggedHalf ρ σ) *
              (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))ᴴ) *
            ((flag01HeraldedExtractKraus A C).op none ⊗ₖ
              (flag01HeraldedExtractKraus B D).op (some j))ᴴ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hmul_zero,
        Matrix.kronecker_zero, Matrix.zero_mul]
    rw [htail2, add_zero]
    have hL :
        ((flag01HeraldedExtractKraus A C).op none ⊗ₖ (flag01HeraldedExtractKraus B D).op none) *
          (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true)) =
        ((flag01HeraldedExtractKraus A C).op none ⊗ₖ
          (flag01HeraldedExtractKraus B D).op none) := by
      rw [← Matrix.mul_kronecker_mul, hmul_none, hmul_none]
    have hR :
        (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))ᴴ *
          ((flag01HeraldedExtractKraus A C).op none ⊗ₖ
            (flag01HeraldedExtractKraus B D).op none)ᴴ =
        ((flag01HeraldedExtractKraus A C).op none ⊗ₖ
          (flag01HeraldedExtractKraus B D).op none)ᴴ := by
      rw [← Matrix.conjTranspose_mul, hL]
    have hcollapse :
        ((flag01HeraldedExtractKraus A C).op none ⊗ₖ (flag01HeraldedExtractKraus B D).op none) *
          ((twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true)) *
            bipartiteCopies 2 (flaggedHalf ρ σ) *
            (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))ᴴ) *
          ((flag01HeraldedExtractKraus A C).op none ⊗ₖ (flag01HeraldedExtractKraus B D).op none)ᴴ =
        ((flag01HeraldedExtractKraus A C).op none ⊗ₖ (flag01HeraldedExtractKraus B D).op none) *
          bipartiteCopies 2 (flaggedHalf ρ σ) *
          ((flag01HeraldedExtractKraus A C).op none ⊗ₖ
            (flag01HeraldedExtractKraus B D).op none)ᴴ := by
      calc _ = (((flag01HeraldedExtractKraus A C).op none ⊗ₖ
                  (flag01HeraldedExtractKraus B D).op none) *
                (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))) *
                bipartiteCopies 2 (flaggedHalf ρ σ) *
                ((twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))ᴴ *
                  ((flag01HeraldedExtractKraus A C).op none ⊗ₖ
                    (flag01HeraldedExtractKraus B D).op none)ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL, hR]
    rw [hcollapse]
    ext ⟨oA, oB⟩ ⟨oA', oB'⟩
    cases oA with
    | none => simp [embedSomeBipartite, flag01HeraldedExtractKraus, Matrix.mul_apply,
        Matrix.kroneckerMap_apply]
    | some pA =>
      cases oB with
      | none => simp [embedSomeBipartite, flag01HeraldedExtractKraus, Matrix.mul_apply,
          Matrix.kroneckerMap_apply]
      | some pB =>
        cases oA' with
        | none => simp [embedSomeBipartite, flag01HeraldedExtractKraus, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
        | some qA =>
          cases oB' with
          | none => simp [embedSomeBipartite, flag01HeraldedExtractKraus, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
          | some qB =>
            have h := congrFun (congrFun (flag01ExtractMat_sandwich_flaggedHalf ρ σ)
              (pA, pB)) (qA, qB)
            simpa [embedSomeBipartite, flag01HeraldedExtractKraus, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply] using h
  have hsum_eval :
      ∀ (bA bB : Bool × Bool),
        ((let b : (Bool × Bool) × (Bool × Bool) := e1 (e1.symm (bA, bB))
          if b.1 = (false, true) ∧ b.2 = (false, true) then
            Circuit.ofLayer (bipartiteOnsiteLayer
              (flag01HeraldedExtractKraus A C) (flag01HeraldedExtractKraus B D))
          else
            Circuit.ofLayer (bipartiteOnsiteLayer
              (constPrepKraus (Fin 2 → A ⊕ C) (Option (A × C)) none)
              (constPrepKraus (Fin 2 → B ⊕ D) (Option (B × D)) none))).toSeparableOperation
            KrausGate.ev).map
          (((Circuit.ofLayer L1).partyKraus KrausGate.ev ⟨e1.symm (bA, bB), ()⟩ false ⊗ₖ
            (Circuit.ofLayer L1).partyKraus KrausGate.ev ⟨e1.symm (bA, bB), ()⟩ true) *
            bipartiteCopies 2 (flaggedHalf ρ σ) *
            ((Circuit.ofLayer L1).partyKraus KrausGate.ev ⟨e1.symm (bA, bB), ()⟩ false ⊗ₖ
              (Circuit.ofLayer L1).partyKraus KrausGate.ev ⟨e1.symm (bA, bB), ()⟩ true)ᴴ) =
        if bA = bB then
          if bA = (false, true) then
            (1 / 4 : ℂ) • embedSomeBipartite (bipartiteTensor ρ σ)
          else
            (1 / 4 : ℂ) • Matrix.single (none, none) (none, none) 1
        else 0 := by
    intro bA bB
    rw [(hbranch bA bB).1, (hbranch bA bB).2]
    dsimp only
    rw [e1.apply_symm_apply]
    by_cases hEq : bA = bB
    · subst hEq
      by_cases h01 : bA = (false, true)
      · subst h01
        simpa using h01_term
      · simp only [h01, and_self, ↓reduceIte]
        rw [toSeparableOperation_map_bipartiteConstPrep,
          trace_twoCopyFlagProj_sandwich_flaggedHalf hρ hσ bA]
    · have hzero := twoCopyFlagProj_sandwich_flaggedHalf_eq_zero_of_ne ρ σ hEq
      simp only [hEq, ↓reduceIte]
      have hnot : ¬(bA = (false, true) ∧ bB = (false, true)) := by
        rintro ⟨rfl, rfl⟩; exact hEq rfl
      simp only [hnot, ↓reduceIte, hzero, map_zero]
  refine (Finset.sum_congr rfl fun bA _ ↦
    Finset.sum_congr rfl fun bB _ ↦ hsum_eval bA bB).trans ?_
  change (∑ bA : Bool × Bool, ∑ bB : Bool × Bool,
      if bA = bB then
        if bA = (false, true) then
          (1 / 4 : ℂ) • embedSomeBipartite (bipartiteTensor ρ σ)
        else (1 / 4 : ℂ) • Matrix.single (none, none) (none, none) 1
      else 0) = _
  have hdiag_sum :
      (∑ bA : Bool × Bool, ∑ bB : Bool × Bool,
        if bA = bB then
          if bA = (false, true) then
            (1 / 4 : ℂ) • embedSomeBipartite (bipartiteTensor ρ σ)
          else (1 / 4 : ℂ) • Matrix.single (none, none) (none, none) 1
        else 0) =
      ∑ b : Bool × Bool,
        if b = (false, true) then
          (1 / 4 : ℂ) • embedSomeBipartite (bipartiteTensor ρ σ)
        else (1 / 4 : ℂ) • Matrix.single (none, none) (none, none) 1 := by
    refine Finset.sum_congr rfl fun b _ ↦ by simp
  rw [hdiag_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    and_self, and_false, false_and, ↓reduceIte]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### Parallel `M`-pair flag measurement and local fallback extraction -/

/-- Parallel `M`-pair local flag projector on `Fin M → Fin 2 → A ⊕ C`. -/
def multiPairFlagProj (A C : Type) [DecidableEq A] [DecidableEq C] (M : ℕ)
    (b : Fin M → Bool × Bool) :
    Matrix (Fin M → Fin 2 → A ⊕ C) (Fin M → Fin 2 → A ⊕ C) ℂ :=
  Matrix.piKronecker fun j ↦ twoCopyFlagProj A C (b j)

/-- Parallel `M`-pair local projective flag measurement Kraus family. -/
def multiPairFlagMeasureKraus (A C : Type) [DecidableEq A] [DecidableEq C] (M : ℕ) :
    KrausFamily (Fin M → Fin 2 → A ⊕ C) (Fin M → Fin 2 → A ⊕ C) where
  Index := Fin M → Bool × Bool
  op := multiPairFlagProj A C M

theorem isTP_multiPairFlagMeasureKraus (A C : Type)
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] (M : ℕ) :
    (multiPairFlagMeasureKraus A C M).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change (∑ b : Fin M → Bool × Bool,
      (multiPairFlagProj A C M b)ᴴ * multiPairFlagProj A C M b) = 1
  simp only [multiPairFlagProj, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  rw [Matrix.sum_piKronecker (fun (_ : Fin M) (b : Bool × Bool) ↦
    (twoCopyFlagProj A C b)ᴴ * twoCopyFlagProj A C b)]
  have h1 : (fun _ : Fin M ↦ ∑ b : Bool × Bool,
      (twoCopyFlagProj A C b)ᴴ * twoCopyFlagProj A C b) =
      fun _ : Fin M ↦ (1 : Matrix (Fin 2 → A ⊕ C) (Fin 2 → A ⊕ C) ℂ) :=
    funext fun _ ↦ isTP_twoCopyFlagMeasureKraus A C
  rw [h1, Matrix.piKronecker_one]

/-- Trace-preserving local Round-2 extraction Kraus family mapping the `flag01` subspace onto
`A × C` and sending the orthogonal complement to a fallback basis element `(a₀, c₀)`. -/
def flag01ExtractOrFallbackKraus (A C : Type)
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] (a₀ : A) (c₀ : C) :
    KrausFamily (Fin 2 → A ⊕ C) (A × C) where
  Index := Option (Fin 2 → A ⊕ C)
  op
    | none => flag01ExtractMat A C
    | some f₀ =>
        if (f₀ 0).isRight = false ∧ (f₀ 1).isRight = true then 0
        else Matrix.single (a₀, c₀) f₀ 1

theorem isTP_flag01ExtractOrFallbackKraus (A C : Type)
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] (a₀ : A) (c₀ : C) :
    (flag01ExtractOrFallbackKraus A C a₀ c₀).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change (∑ i : Option (Fin 2 → A ⊕ C),
      ((flag01ExtractOrFallbackKraus A C a₀ c₀).op i)ᴴ *
        (flag01ExtractOrFallbackKraus A C a₀ c₀).op i) = 1
  rw [Fintype.sum_option]
  have hnone : ((flag01ExtractOrFallbackKraus A C a₀ c₀).op none)ᴴ *
      (flag01ExtractOrFallbackKraus A C a₀ c₀).op none = twoCopyFlagProj A C (false, true) :=
    flag01ExtractMat_conjTranspose_mul_self A C
  have hsome : ∀ f₀ : Fin 2 → A ⊕ C,
      ((flag01ExtractOrFallbackKraus A C a₀ c₀).op (some f₀))ᴴ *
          (flag01ExtractOrFallbackKraus A C a₀ c₀).op (some f₀) =
        if (f₀ 0).isRight = false ∧ (f₀ 1).isRight = true then 0
        else Matrix.single f₀ f₀ 1 := fun f₀ ↦ by
    simp only [flag01ExtractOrFallbackKraus]
    split_ifs
    · simp
    · rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
  rw [hnone]
  simp_rw [hsome]
  ext f g
  simp only [Matrix.add_apply, Matrix.sum_apply, twoCopyFlagProj, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases hfg : f = g
  · subst hfg
    simp only [↓reduceIte]
    by_cases h01 : (f 0).isRight = false ∧ (f 1).isRight = true
    · simp only [h01, and_self, ↓reduceIte]
      have hz : (∑ f₀ : Fin 2 → A ⊕ C,
          (if (f₀ 0).isRight = false ∧ (f₀ 1).isRight = true then
            (0 : Matrix (Fin 2 → A ⊕ C) (Fin 2 → A ⊕ C) ℂ)
          else Matrix.single f₀ f₀ 1) f f) = 0 := by
        refine Finset.sum_eq_zero fun f₀ _ ↦ ?_
        split_ifs with hf₀
        · simp
        · have hne : f₀ ≠ f := fun h ↦ hf₀ (h ▸ h01)
          simp [hne]
      rw [hz, add_zero]
    · simp only [h01, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single f]
      · split_ifs
        simp
      · intro f₀ _ hf₀
        split_ifs <;> simp [hf₀]
      · simp
  · simp only [hfg, ↓reduceIte, zero_add]
    refine Finset.sum_eq_zero fun f₀ _ ↦ ?_
    split_ifs
    · simp
    · simp only [Matrix.single_apply]
      by_cases hf : f₀ = f
      · subst hf; simp [hfg]
      · simp [hf]

/-- On the flag-`01` post-measurement branch of `bipartiteCopies 2 (flaggedHalf ρ σ)`, applying
`flag01ExtractOrFallbackKraus` on both parties extracts `(1 / 4) • bipartiteTensor ρ σ`. -/
theorem toSeparableOperation_map_flag01ExtractOrFallback_branch01
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (a₀ : A) (b₀ : B) (c₀ : C) (d₀ : D)
    (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (C × D) (C × D) ℂ) :
    ((Circuit.ofLayer (bipartiteOnsiteLayer
        (flag01ExtractOrFallbackKraus A C a₀ c₀)
        (flag01ExtractOrFallbackKraus B D b₀ d₀))).toSeparableOperation KrausGate.ev).map
      ((twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true)) *
        bipartiteCopies 2 (flaggedHalf ρ σ) *
        (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))ᴴ) =
      (1 / 4 : ℂ) • bipartiteTensor ρ σ := by
  rw [toSeparableOperation_map_bipartiteOnsiteLayer]
  have hmul_zero : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (x₀ : X) (y₀ : Y) (f₀ : Fin 2 → X ⊕ Y),
      (flag01ExtractOrFallbackKraus X Y x₀ y₀).op (some f₀) *
        twoCopyFlagProj X Y (false, true) = 0 := by
    intro X Y _ _ _ _ x₀ y₀ f₀
    simp only [flag01ExtractOrFallbackKraus]
    split_ifs with h01
    · simp
    · ext p g
      rw [twoCopyFlagProj, Matrix.mul_diagonal]
      simp only [Matrix.single_apply, Matrix.zero_apply]
      by_cases hg : g = f₀
      · subst hg
        have hite : (if (g 0).isRight = (false, true).1 ∧ (g 1).isRight = (false, true).2
            then (1 : ℂ) else 0) = 0 := by
          split_ifs with hc
          · exact absurd hc h01
          · rfl
        rw [hite, mul_zero]
      · simp [Ne.symm hg]
  have hmul_none : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (x₀ : X) (y₀ : Y),
      (flag01ExtractOrFallbackKraus X Y x₀ y₀).op none * twoCopyFlagProj X Y (false, true) =
        flag01ExtractMat X Y := by
    intro X Y _ _ _ _ x₀ y₀
    ext p g
    rw [twoCopyFlagProj, Matrix.mul_diagonal]
    simp only [flag01ExtractOrFallbackKraus, flag01ExtractMat, Matrix.of_apply]
    by_cases hgp : g = flag01 p
    · subst hgp; simp [flag01]
    · simp [hgp]
  change (∑ i : Option (Fin 2 → A ⊕ C), ∑ j : Option (Fin 2 → B ⊕ D), _) = _
  rw [Fintype.sum_option]
  have htail1 :
      ∑ i : Fin 2 → A ⊕ C, ∑ j : Option (Fin 2 → B ⊕ D),
        ((flag01ExtractOrFallbackKraus A C a₀ c₀).op (some i) ⊗ₖ
            (flag01ExtractOrFallbackKraus B D b₀ d₀).op j) *
          ((twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true)) *
            bipartiteCopies 2 (flaggedHalf ρ σ) *
            (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))ᴴ) *
          ((flag01ExtractOrFallbackKraus A C a₀ c₀).op (some i) ⊗ₖ
            (flag01ExtractOrFallbackKraus B D b₀ d₀).op j)ᴴ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hmul_zero,
      Matrix.zero_kronecker, Matrix.zero_mul]
  rw [htail1, add_zero, Fintype.sum_option]
  have htail2 :
      ∑ j : Fin 2 → B ⊕ D,
        ((flag01ExtractOrFallbackKraus A C a₀ c₀).op none ⊗ₖ
            (flag01ExtractOrFallbackKraus B D b₀ d₀).op (some j)) *
          ((twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true)) *
            bipartiteCopies 2 (flaggedHalf ρ σ) *
            (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))ᴴ) *
          ((flag01ExtractOrFallbackKraus A C a₀ c₀).op none ⊗ₖ
            (flag01ExtractOrFallbackKraus B D b₀ d₀).op (some j))ᴴ = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hmul_zero,
      Matrix.kronecker_zero, Matrix.zero_mul]
  rw [htail2, add_zero]
  have hL :
      ((flag01ExtractOrFallbackKraus A C a₀ c₀).op none ⊗ₖ
          (flag01ExtractOrFallbackKraus B D b₀ d₀).op none) *
        (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true)) =
      flag01ExtractMat A C ⊗ₖ flag01ExtractMat B D := by
    rw [← Matrix.mul_kronecker_mul, hmul_none, hmul_none]
  have hR :
      (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))ᴴ *
        ((flag01ExtractOrFallbackKraus A C a₀ c₀).op none ⊗ₖ
          (flag01ExtractOrFallbackKraus B D b₀ d₀).op none)ᴴ =
      (flag01ExtractMat A C ⊗ₖ flag01ExtractMat B D)ᴴ := by
    rw [← Matrix.conjTranspose_mul, hL]
  calc _ = (((flag01ExtractOrFallbackKraus A C a₀ c₀).op none ⊗ₖ
              (flag01ExtractOrFallbackKraus B D b₀ d₀).op none) *
            (twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))) *
            bipartiteCopies 2 (flaggedHalf ρ σ) *
            ((twoCopyFlagProj A C (false, true) ⊗ₖ twoCopyFlagProj B D (false, true))ᴴ *
              ((flag01ExtractOrFallbackKraus A C a₀ c₀).op none ⊗ₖ
                (flag01ExtractOrFallbackKraus B D b₀ d₀).op none)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = (flag01ExtractMat A C ⊗ₖ flag01ExtractMat B D) *
          bipartiteCopies 2 (flaggedHalf ρ σ) *
          (flag01ExtractMat A C ⊗ₖ flag01ExtractMat B D)ᴴ := by rw [hL, hR]
    _ = (1 / 4 : ℂ) • bipartiteTensor ρ σ := flag01ExtractMat_sandwich_flaggedHalf ρ σ

end Flag01Circuit

end QuantumCircuit
