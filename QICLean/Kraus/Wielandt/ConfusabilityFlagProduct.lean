/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityBilinearFlag

/-!
# Positivity-improving flag-product bounds, universal flag obstructions, and \(D = 6\) ceilings

For a positivity-improving finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\)
(without trace preservation), this file develops **Engine F**:
1. **Positivity-improving flag-product bounds:** for any matrix subspace
   \(L \subseteq M_D(\mathbb{C})\) admitting a \(t\)-drop flag \((x_0, \dots, x_{t-1})\) in
   \(\mathbb{C}^D\) with trailing annihilator \(L_t = \{M \in L : \forall j < t,\, M x_j = 0\}\),
   \(\dim_{\mathbb{C}}(S_1(K) \cdot L) \ge t D + \dim_{\mathbb{C}}(S_1(K) \cdot L_t)\).
   When \(t \ge 1\) and a nonzero last witness \(M \in L_{t-1}\) has rank \(m\), the rank-nullity
   lower bound \(\dim_{\mathbb{C}}(S_1(K) \cdot M) \ge D + m - 1\) upgrades this to
   \(\dim_{\mathbb{C}}(S_1(K) \cdot L) \ge t D + m - 1\).
2. **Universal no-\((D - 2)\)-drop-flag obstruction:** since \(S_1(K) \cdot W \subseteq
   V = (S_1(K)^\dagger)^\perp\) and every nonzero matrix in \(W = S(K)^\perp\) has rank at least
   \(3\), any \(t\)-drop flag in \(W\) (\(t \ge 1\)) forces \(t D + 2 + r \le D^2\). In
   particular, since \(r \ge 2 D - 1\), \(W\) admits no \((D - 2)\)-drop flag in any dimension
   \(D \ge 3\) (and no \(4\)-drop flag at \(D = 6\)).
3. **\(D = 6\) rank-\(4\) right-slice ceiling and kernel-restriction rank-\(1\) avoidance:** when
   \(D = 6\) and \(S_1(K)\) avoids rank \(\le 2\), every orthogonal projection \(P\) of rank at
   least \(2\) satisfies \(\dim_{\mathbb{C}}\{Z \in W : Z P = 0\} \le 5\), and whenever
   \(\dim_{\mathbb{C}} W \ge 11\) and \(Z_3 \in W\) has rank \(3\), every nonzero restriction
   \(Z_2|_{\ker Z_3}\) (\(Z_2 \in W\)) has rank at least \(2\).
4. **Unconditional \(D = 6, r = 11\) right- and left-kernel ceilings:** at \(D = 6\) and
   \(\operatorname{krausRank}(K) = 11\), every rank-\(3\) Hermitian matrix \(P \in M_6(\mathbb{C})\)
   obeys \(\dim_{\mathbb{C}}\{A \in S_1(K) : A P = 0\} \le 3\) and
   \(\dim_{\mathbb{C}}\{A \in S_1(K) : P A = 0\} \le 3\).

**Scope restriction (general dimension \(D \ge 6\)):** these structural obstructions govern the
remaining \(D = 6, r \in \{11, 12\}\) frontier and arbitrary-dimension flag geometry of
\(S(K)^\perp\); see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.finrank_krausMul_span_ge_of_flag`,
  `Kraus.finrank_krausMul_span_ge_of_flag_lastRank`.
* `Kraus.not_exists_flag_of_orth_confusabilitySpan`,
  `Kraus.not_exists_sub_two_drop_flag_of_orth_confusabilitySpan`.
* `Kraus.finrank_rightAnn_le_five_of_eq_six_of_rank_ge_three`,
  `Kraus.one_lt_rank_restrict_ker_of_eq_six_of_eleven_le_codim`.
* `Kraus.finrank_rightKernel_le_three_of_eq_six_of_krausRank_eq_eleven`,
  `Kraus.finrank_leftKernel_le_three_of_eq_six_of_krausRank_eq_eleven`.

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Kernel and rank preliminaries -/

private lemma one_le_rank_of_ne_zero_fp {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot := Submodule.finrank_eq_zero.mp (show M.rank = 0 by omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma rank_one_mat_fp : (1 : Mat).rank = D := by
  change Module.finrank ℂ (LinearMap.range (1 : Mat).mulVecLin) = D
  rw [show LinearMap.range (1 : Mat).mulVecLin = ⊤ from
    eq_top_iff.mpr fun v _ ↦ ⟨v, by simp⟩, finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma rank_one_sub_idem_fp {P : Mat} (hPidem : P * P = P) :
    (1 - P).rank = D - P.rank := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v; exact ⟨by rintro ⟨w, rfl⟩; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPidem,
        sub_self, Matrix.zero_mulVec],
      fun hv ↦ ⟨v, by rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        show P *ᵥ v = 0 from hv, sub_zero]⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  change Module.finrank ℂ (LinearMap.range (1 - P).mulVecLin) =
    D - Module.finrank ℂ (LinearMap.range P.mulVecLin); rw [hrange]; omega

private lemma finrank_eq_of_conjTranspose_iff_fp {U V : Submodule ℂ Mat}
    (hUV : ∀ M, M ∈ U → Mᴴ ∈ V) (hVU : ∀ M, M ∈ V → Mᴴ ∈ U) :
    Module.finrank ℂ V = Module.finrank ℂ U := by
  let b := Module.finBasis ℂ U
  let f : Fin (Module.finrank ℂ U) → V := fun t ↦ ⟨(b t : Mat)ᴴ, hUV _ (b t).2⟩
  have hf_li : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc t
    have hval : (∑ s, c s • (b s : Mat)ᴴ) = 0 := by
      simpa [f, Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val hc
    have hconj : ∑ s, star (c s) • (b s : Mat) = 0 := by
      simpa [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul] using
        congrArg Matrix.conjTranspose hval
    exact star_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun s ↦ star (c s)) (Subtype.ext (by simpa using hconj)) t)
  have hf_span : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    rintro ⟨M, hM⟩ _
    let w : U := ⟨Mᴴ, hVU M hM⟩
    have hrepr : Mᴴ = ∑ s, b.repr w s • (b s : Mat) := by
      simpa only [w, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        (congrArg Subtype.val (b.sum_repr w)).symm
    have hMeq : (⟨M, hM⟩ : V) = ∑ s, star (b.repr w s) • f s := Subtype.ext <| by
      simpa [f, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul] using
        congrArg Matrix.conjTranspose hrepr
    rw [hMeq]
    exact Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hf_li hf_span), Fintype.card_fin]

private lemma conjTranspose_mem_orth_confSpan_fp {ι : Type*} (K : ι → Mat)
    {Z : Mat} (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    Zᴴ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hZ ⊢
  intro X hX; have hXh := hZ Xᴴ (conjTranspose_mem_confusabilitySpan K hX)
  rw [Matrix.traceBilinForm_apply] at hXh ⊢
  rw [show (X * Zᴴ).trace = star ((Xᴴ * Z).trace) by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm], hXh, star_zero]

private lemma exists_mulVec_ne_zero_fp {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ} (hM : M ≠ 0) :
    ∃ x : Fin n → ℂ, M *ᵥ x ≠ 0 := by
  by_contra hall; push Not at hall; apply hM; ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (hall (Pi.single j 1)) i

private def evalVecLM_fp (S : Submodule ℂ Mat) (x : Fin D → ℂ) : S →ₗ[ℂ] (Fin D → ℂ) :=
  { toFun := fun M ↦ M.1 *ᵥ x
    map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _
    map_smul' := fun _ _ ↦ Matrix.smul_mulVec _ _ _ }

/-! ### Positivity-improving flag-product bounds -/

/-- **Positivity-improving flag-product lower bound (Engine F1).** If \(E_K\) is
positivity-improving on \(M_D(\mathbb{C})\) and \(L \subseteq M_D(\mathbb{C})\) admits a
\(t\)-drop flag \((x_0, \dots, x_{t-1})\) in \(\mathbb{C}^D\), then
\(t D + \dim_{\mathbb{C}}(S_1(K) \cdot L_t) \le \dim_{\mathbb{C}}(S_1(K) \cdot L)\), where
\(L_t = \{M \in L : \forall j < t,\, M x_j = 0\}\). -/
theorem finrank_krausMul_span_ge_of_flag {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {L : Submodule ℂ Mat} {t : ℕ} {x : Fin t → (Fin D → ℂ)}
    (hflag : ∀ i : Fin t, ∃ M ∈ L, (∀ j : Fin t, j < i → M *ᵥ x j = 0) ∧ M *ᵥ x i ≠ 0) :
    t * D + Module.finrank ℂ (Submodule.span ℂ {X : Mat |
        ∃ A ∈ wordSpan K 1, ∃ M ∈ L, (∀ j : Fin t, M *ᵥ x j = 0) ∧ X = A * M}) ≤
      Module.finrank ℂ (Submodule.span ℂ {X : Mat | ∃ A ∈ wordSpan K 1, ∃ M ∈ L, X = A * M}) := by
  induction t generalizing L with
  | zero =>
      simp only [zero_mul, zero_add]
      refine le_of_eq (congrArg (fun S : Submodule ℂ Mat ↦ Module.finrank ℂ S)
        (congrArg (Submodule.span ℂ) ?_))
      ext X; simp
  | succ t ih =>
      set S_prod : Submodule ℂ Mat :=
        Submodule.span ℂ {X : Mat | ∃ A ∈ wordSpan K 1, ∃ M ∈ L, X = A * M}
      let evP := evalVecLM_fp S_prod (x 0)
      have hrnP := LinearMap.finrank_range_add_finrank_ker evP
      obtain ⟨M₀, hM₀L, _, hM₀x⟩ := hflag 0
      have hspread : vectorSpreadSpan K (M₀ *ᵥ x 0) 1 = ⊤ :=
        (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp
          (by simpa only [pow_one] using hPI) (M₀ *ᵥ x 0) hM₀x
      have hran_top : LinearMap.range evP = ⊤ := by
        rw [eq_top_iff, ← hspread, vectorSpreadSpan, Submodule.span_le]
        rintro _ ⟨σ, rfl⟩
        have hKi : K (σ 0) ∈ wordSpan K 1 := by
          rw [wordSpan_one]; exact Submodule.subset_span ⟨σ 0, rfl⟩
        refine ⟨⟨K (σ 0) * M₀, Submodule.subset_span ⟨K (σ 0), hKi, M₀, hM₀L, rfl⟩⟩, ?_⟩
        simp [evP, evalVecLM_fp, evalWord, List.ofFn_succ, Matrix.mulVec_mulVec]
      have hran_dim : Module.finrank ℂ (LinearMap.range evP) = D := by
        rw [hran_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
      let L₁ : Submodule ℂ Mat :=
        { carrier := {M | M ∈ L ∧ M *ᵥ x 0 = 0}
          zero_mem' := ⟨L.zero_mem, by simp⟩
          add_mem' := fun h1 h2 ↦ ⟨L.add_mem h1.1 h2.1, by
            rw [Matrix.add_mulVec, h1.2, h2.2, add_zero]⟩
          smul_mem' := fun c _ h ↦ ⟨L.smul_mem c h.1, by rw [Matrix.smul_mulVec, h.2, smul_zero]⟩ }
      have hih := ih (L := L₁) (x := fun i ↦ x i.succ) fun i ↦ by
        obtain ⟨M, hML, hprev, hne⟩ := hflag i.succ
        exact ⟨M, ⟨hML, hprev 0 (Fin.succ_pos i)⟩,
          fun j hj ↦ hprev j.succ (Fin.succ_lt_succ_iff.mpr hj), hne⟩
      have htail_eq :
          ({X : Mat | ∃ A ∈ wordSpan K 1, ∃ M ∈ L,
            (∀ j : Fin (t + 1), M *ᵥ x j = 0) ∧ X = A * M} : Set Mat) =
          {X : Mat | ∃ A ∈ wordSpan K 1, ∃ M ∈ L₁,
            (∀ j : Fin t, M *ᵥ x j.succ = 0) ∧ X = A * M} := by
        ext X; constructor
        · rintro ⟨A, hA, M, hML, hall, rfl⟩
          exact ⟨A, hA, M, ⟨hML, hall 0⟩, fun j ↦ hall j.succ, rfl⟩
        · rintro ⟨A, hA, M, ⟨hML, h0⟩, hsucc, rfl⟩
          exact ⟨A, hA, M, hML, Fin.forall_fin_succ.mpr ⟨h0, hsucc⟩, rfl⟩
      have hle_ker :
          Submodule.span ℂ {X : Mat | ∃ A ∈ wordSpan K 1, ∃ M ∈ L₁, X = A * M} ≤
            (LinearMap.ker evP).map S_prod.subtype := by
        rw [Submodule.span_le]; rintro _ ⟨A, hA, M, ⟨hML, hMx0⟩, rfl⟩
        refine ⟨⟨A * M, Submodule.subset_span ⟨A, hA, M, hML, rfl⟩⟩, ?_, rfl⟩
        change (A * M) *ᵥ x 0 = 0
        rw [← Matrix.mulVec_mulVec, hMx0, Matrix.mulVec_zero]
      have hker_ge := (Submodule.finrank_mono hle_ker).trans_eq
        (Submodule.finrank_map_subtype_eq S_prod (LinearMap.ker evP))
      rw [htail_eq, Nat.succ_mul]; omega

/-- **Last-step rank upgrade of the flag-product bound.** Under the hypotheses of
`finrank_krausMul_span_ge_of_flag` with \(t \ge 1\), if \(M \in L\) is nonzero and annihilates
\(x_0, \dots, x_{t-2}\), then
\(t D + \operatorname{rank}(M) - 1 \le \dim_{\mathbb{C}}(S_1(K) \cdot L)\). -/
theorem finrank_krausMul_span_ge_of_flag_lastRank {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {L : Submodule ℂ Mat} {t : ℕ} (ht : 1 ≤ t) {x : Fin t → (Fin D → ℂ)}
    (hflag : ∀ i : Fin t, ∃ M ∈ L, (∀ j : Fin t, j < i → M *ᵥ x j = 0) ∧ M *ᵥ x i ≠ 0)
    {M : Mat} (hML : M ∈ L) (hMvan : ∀ j : Fin t, j.1 + 1 < t → M *ᵥ x j = 0) (hMne : M ≠ 0) :
    t * D + M.rank - 1 ≤
      Module.finrank ℂ (Submodule.span ℂ {X : Mat | ∃ A ∈ wordSpan K 1, ∃ N ∈ L, X = A * N}) := by
  let x' : Fin (t - 1) → (Fin D → ℂ) := fun j ↦ x ⟨j.1, by omega⟩
  have hbase := finrank_krausMul_span_ge_of_flag K hPI (L := L) (x := x') fun i ↦ by
    obtain ⟨N, hNL, hprev, hne⟩ := hflag ⟨i.1, by omega⟩
    exact ⟨N, hNL, fun j hj ↦ hprev ⟨j.1, by omega⟩ (Fin.mk_lt_mk.mpr hj), hne⟩
  have hM_le : (wordSpan K 1).map (LinearMap.mulRight ℂ M) ≤
      Submodule.span ℂ {X : Mat | ∃ A ∈ wordSpan K 1, ∃ N ∈ L,
        (∀ j : Fin (t - 1), N *ᵥ x' j = 0) ∧ X = A * N} := by
    rintro _ ⟨A, hA, rfl⟩
    exact Submodule.subset_span ⟨A, hA, M, hML, fun j ↦ hMvan ⟨j.1, by omega⟩ (by
      dsimp only; omega), rfl⟩
  obtain ⟨P, hPh, _, hPrank, hPrange⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range M.mulVecLin)
  let gM := (LinearMap.mulRight ℂ M).domRestrict (wordSpan K 1)
  let gP := (LinearMap.mulRight ℂ P).domRestrict (wordSpan K 1)
  have hker_eq : LinearMap.ker gM = LinearMap.ker gP := by
    ext ⟨A, hA⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, LinearMap.mulRight_apply, gM, gP]
    have hiff : ∀ X : Mat, A * X = 0 ↔ ∀ w ∈ LinearMap.range X.mulVecLin, A *ᵥ w = 0 := fun X ↦ by
      constructor
      · rintro hAX _ ⟨v, rfl⟩; rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAX, zero_mulVec]
      · intro h; ext i j
        have hz : A *ᵥ X.col j = 0 := h _ ⟨Pi.single j 1, by ext a; simp⟩
        exact (show (A * X) i j = (A *ᵥ X.col j) i by
          rw [← Matrix.mulVec_single_one X j, Matrix.mulVec_mulVec,
            Matrix.mulVec_single_one]; rfl).trans (congrFun hz i)
    rw [hiff M, hiff P, hPrange]
  have hrnM := LinearMap.finrank_range_add_finrank_ker gM
  have hrnP := LinearMap.finrank_range_add_finrank_ker gP
  have hranM : LinearMap.range gM = (wordSpan K 1).map (LinearMap.mulRight ℂ M) := by
    ext X; simp [gM]
  have hranP : LinearMap.range gP = (wordSpan K 1).map (LinearMap.mulRight ℂ P) := by
    ext X; simp [gP]
  have hmap_eq : Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ M)) =
      Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) := by
    rw [hranM] at hrnM; rw [hranP, ← hker_eq] at hrnP; omega
  have hident := finrank_orth_conjKrausSpan_inf_range_mulRight_eq K P
  rw [hPh] at hident
  have hV_le : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ Mat) ≤ (D - 1) * (P.rank - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat)) (B := P) (t := 1)
      (U := (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulRight ℂ P))
      (by rintro _ ⟨_, C, rfl⟩; exact ⟨C, by simp [rectTwoSidedMul]⟩)
      (fun X hX hne ↦ one_lt_rank_of_mem_orth_conjKrausSpan K hPI hX.1 hne)
    rwa [rank_one_mat_fp] at h
  have hMpos : 1 ≤ M.rank := one_le_rank_of_ne_zero_fp hMne
  have hMD : M.rank ≤ D := Matrix.rank_le_height M
  have hDpos : 1 ≤ D := hMpos.trans hMD
  have hPeq : P.rank = M.rank := hPrank
  have hstep : D + M.rank - 1 ≤ Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ M)) := by
    rw [hmap_eq]; rw [hPeq] at hident hV_le
    zify [hDpos, hMpos, show 1 ≤ D + M.rank by omega] at hident hV_le ⊢; nlinarith
  have hmono := Submodule.finrank_mono hM_le
  have hmul : (t - 1) * D + D = t * D := by
    zify [ht]; ring
  omega

/-! ### Universal no-\((D - 2)\)-drop-flag obstruction -/

/-- **General flag-length obstruction on \(S(K)^\perp\).** If \(E_K\) is positivity-improving on
\(M_D(\mathbb{C})\) and \(t \ge 1\) satisfies \(D^2 < t D + 2 + \operatorname{krausRank}(K)\),
then \(W = S(K)^\perp\) admits no \(t\)-drop flag in \(\mathbb{C}^D\). -/
theorem not_exists_flag_of_orth_confusabilitySpan {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {t : ℕ} (ht : 1 ≤ t)
    (hcond : D ^ 2 < t * D + 2 + krausRank K) :
    ¬ ∃ x : Fin t → (Fin D → ℂ),
      ∀ i : Fin t, ∃ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
        (∀ j : Fin t, j < i → Z *ᵥ x j = 0) ∧ Z *ᵥ x i ≠ 0 := by
  rintro ⟨x, hflag⟩
  obtain ⟨M, hMW, hMprev, hMx⟩ := hflag ⟨t - 1, by omega⟩
  have hMne : M ≠ 0 := fun h0 ↦ hMx (by simp [h0])
  have hM3 : 3 ≤ M.rank := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hMne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hMW)
  have hlow := finrank_krausMul_span_ge_of_flag_lastRank K hPI ht hflag hMW
    (fun j hj ↦ hMprev j (Fin.mk_lt_mk.mpr (by omega))) hMne
  have hleV : Submodule.span ℂ {X : Mat | ∃ A ∈ wordSpan K 1,
      ∃ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K), X = A * Z} ≤
      (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) := by
    rw [Submodule.span_le]; rintro _ ⟨A, hA, Z, hZW, rfl⟩
    exact mul_mem_orth_conjKrausSpan K hA hZW
  have hVfin : Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K)) +
      krausRank K = D ^ 2 := by
    have hfin := LinearMap.BilinForm.finrank_orthogonal
      (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (conjKrausSpan K)
    have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
    have hconj : Module.finrank ℂ (conjKrausSpan K) = krausRank K :=
      finrank_eq_of_conjTranspose_iff_fp
        (fun M hM ↦ (mem_conjKrausSpan_iff K Mᴴ).mpr (by simpa using hM))
        (fun M hM ↦ (mem_conjKrausSpan_iff K M).mp hM)
    have hle : krausRank K ≤ D ^ 2 := htot ▸ hconj ▸ Submodule.finrank_le (conjKrausSpan K)
    omega
  have hmono := Submodule.finrank_mono hleV; omega

/-- **Universal no-\((D - 2)\)-drop-flag obstruction (Engine F2).** For every \(D \ge 3\) and every
positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) (without trace preservation),
\(S(K)^\perp\) admits no \((D - 2)\)-drop flag in \(\mathbb{C}^D\). In particular, at \(D = 6\),
\(S(K)^\perp\) admits no \(4\)-drop flag. -/
theorem not_exists_sub_two_drop_flag_of_orth_confusabilitySpan (hD : 3 ≤ D)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    ¬ ∃ x : Fin (D - 2) → (Fin D → ℂ),
      ∀ i : Fin (D - 2), ∃ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
        (∀ j : Fin (D - 2), j < i → Z *ᵥ x j = 0) ∧ Z *ᵥ x i ≠ 0 := by
  have hkr := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
  refine not_exists_flag_of_orth_confusabilitySpan K hPI (by omega) ?_
  zify [show 2 ≤ D by omega, show 1 ≤ 2 * D by omega] at hkr ⊢; nlinarith

/-! ### \(D = 6\) rank-\(4\) right-slice ceiling and kernel-restriction rank-\(1\) avoidance -/

/-- **\(D = 6\) right-annihilator slice ceiling (Engine F3).** If \(E_K\) is positivity-improving
on \(M_6(\mathbb{C})\), \(S_1(K)\) avoids rank \(\le 2\), and \(P \in M_6(\mathbb{C})\) is an
orthogonal projection of rank at least \(2\), then
\(\dim_{\mathbb{C}}\{Z \in S(K)^\perp : Z P = 0\} \le 5\). -/
theorem finrank_rightAnn_le_five_of_eq_six_of_rank_ge_three {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 6) (Fin 6) ℂ) (hPI : IsPositivityImproving (mapLM K))
    (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank)
    {P : Matrix (Fin 6) (Fin 6) ℂ} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP2 : 2 ≤ P.rank) :
    Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) ⊓
        LinearMap.ker (LinearMap.mulRight ℂ P) :
          Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ)) ≤ 5 := by
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set Q : Matrix (Fin 6) (Fin 6) ℂ := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQrank : Q.rank = 6 - P.rank := rank_one_sub_idem_fp hPidem
  have hle_ran : (W ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ _) ≤
      (W ⊓ LinearMap.range (rectTwoSidedMul (1 : Matrix (Fin 6) (Fin 6) ℂ) Qᴴ) :
        Submodule ℂ _) := by
    rintro Z ⟨hZW, hZP⟩
    refine ⟨hZW, Z, ?_⟩
    change 1 * Z * Qᴴ = Z; rw [Matrix.one_mul, hQh]
    simp [Q, Matrix.mul_sub, show Z * P = 0 from hZP]
  by_cases hP3 : 3 ≤ P.rank
  · have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (B := Qᴴ) (t := 2)
      (U := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ P))
      (hle_ran.trans inf_le_right) fun Z hZ hne ↦ by
        have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
          ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1); omega
    rw [rank_one_mat_fp, Matrix.rank_conjTranspose, hQrank] at h; omega
  · have hPeq2 : P.rank = 2 := by omega
    have hQ4 : Q.rank = 4 := by omega
    let gQ := (LinearMap.mulRight ℂ Q).domRestrict (wordSpan K 1)
    have hgQ_inj : Function.Injective gQ := by
      rw [injective_iff_map_eq_zero]; rintro ⟨A, hA⟩ hAQ; apply Subtype.ext; dsimp only
      by_contra hAne
      have hAP : A * P = A := by
        have h1 : A * (1 - P) = 0 := hAQ
        rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1; exact h1.symm
      have hAle : A.rank ≤ 2 := hAP ▸ (Matrix.rank_mul_le_right A P).trans_eq hPeq2
      have := hno2 A hA hAne; omega
    have hkr := two_mul_sub_one_le_krausRank_of_isPositivityImproving K hPI
    have hex : ∃ B ∈ wordSpan K 1, B * Q ≠ 0 ∧ (B * Q).rank ≤ 2 := by
      by_contra hall; push Not at hall
      have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
        (A := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (B := Q) (t := 2) (U := LinearMap.range gQ)
        (by rintro _ ⟨⟨A, _⟩, rfl⟩; exact ⟨A, by simp [gQ, rectTwoSidedMul]⟩)
        (by rintro _ ⟨⟨A, hA⟩, rfl⟩ hne; exact hall A hA hne)
      rw [LinearMap.finrank_range_of_inj hgQ_inj, rank_one_mat_fp, hQ4] at h
      change krausRank K ≤ _ at h; omega
    obtain ⟨B, hB, hBQne, hBQle2⟩ := hex
    have hBQpos := one_le_rank_of_ne_zero_fp hBQne
    have hbound := finrank_inf_range_rectTwoSidedMul_le_of_mem_wordSpan_one_right
      K hPI (1 : Matrix (Fin 6) (Fin 6) ℂ) Q hB
    rw [rank_one_mat_fp, hQ4] at hbound
    have hbound' : Module.finrank ℂ
        (W ⊓ LinearMap.range (rectTwoSidedMul (1 : Matrix (Fin 6) (Fin 6) ℂ) Qᴴ) :
          Submodule ℂ _) ≤ ((B * Q).rank - 1) * (6 - 1) + (4 - (B * Q).rank - 2) * (6 - 2) :=
      hbound
    exact (Submodule.finrank_mono hle_ran).trans (by omega)

/-- **Kernel-restriction rank-\(1\) avoidance at \(D = 6\) (Engine F4).** If \(E_K\) is
positivity-improving on \(M_6(\mathbb{C})\), \(S_1(K)\) avoids rank \(\le 2\),
\(\dim_{\mathbb{C}} S(K)^\perp \ge 11\), and \(Z_3 \in S(K)^\perp\) has rank \(3\), then for every
\(Z_2 \in S(K)^\perp\) whose restriction to \(\ker Z_3\) is nonzero,
\(\operatorname{rank}(Z_2|_{\ker Z_3}) \ge 2\). -/
theorem one_lt_rank_restrict_ker_of_eq_six_of_eleven_le_codim {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 6) (Fin 6) ℂ) (hPI : IsPositivityImproving (mapLM K))
    (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank)
    (hW11 : 11 ≤ Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)))
    {Z₃ Z₂ : Matrix (Fin 6) (Fin 6) ℂ}
    (hZ₃ : Z₃ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hZ₃3 : Z₃.rank = 3)
    (hZ₂ : Z₂ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hne : Z₂.mulVecLin.domRestrict (LinearMap.ker Z₃.mulVecLin) ≠ 0) :
    1 < Module.finrank ℂ
      (LinearMap.range (Z₂.mulVecLin.domRestrict (LinearMap.ker Z₃.mulVecLin))) := by
  by_contra hle
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  set K₃ := LinearMap.ker Z₃.mulVecLin
  have hK₃ : Module.finrank ℂ K₃ = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Z₃.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change Z₃.rank + Module.finrank ℂ K₃ = 6 at hrn; omega
  let g := Z₂.mulVecLin.domRestrict K₃
  have hgran_ne : LinearMap.range g ≠ ⊥ := fun h0 ↦ hne <| LinearMap.ext fun v ↦
    (Submodule.mem_bot ℂ).mp (h0 ▸ LinearMap.mem_range_self g v)
  have hgran_pos : 1 ≤ Module.finrank ℂ (LinearMap.range g) := by
    by_contra h0; exact hgran_ne (Submodule.finrank_eq_zero.mp (by omega))
  have hgran_eq1 : Module.finrank ℂ (LinearMap.range g) = 1 := by
    change ¬ 1 < Module.finrank ℂ (LinearMap.range g) at hle; omega
  obtain ⟨_, ⟨⟨x₂, hx₂⟩, rfl⟩, hZ₂x₂⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hgran_ne
  let U₂ : Submodule ℂ (Fin 6 → ℂ) := (LinearMap.ker g).map K₃.subtype
  have hU₂ : Module.finrank ℂ U₂ = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [Submodule.finrank_map_subtype_eq K₃]; omega
  obtain ⟨P, hPh, hPidem, hPrank, hPrange⟩ := exists_orthProj_onto_submodule U₂
  have hP2 : P.rank = 2 := hPrank.trans hU₂
  let bU := Module.finBasisOfFinrankEq ℂ U₂ hU₂
  let res : W →ₗ[ℂ] Matrix (Fin 6) (Fin 2) ℂ :=
    { toFun := fun Z ↦ Matrix.of fun i j ↦ (Z.1 *ᵥ (bU j).1) i
      map_add' := fun _ _ ↦ by ext i j; simp [Matrix.add_mulVec]
      map_smul' := fun _ _ ↦ by ext i j; simp [Matrix.smul_mulVec] }
  have hres_mulVec : ∀ (Z : W) (c : Fin 2 → ℂ),
      res Z *ᵥ c = Z.1 *ᵥ (∑ j : Fin 2, c j • (bU j).1) := fun Z c ↦ by
    funext i
    simp only [Matrix.mulVec, dotProduct, res, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hker_le5 : Module.finrank ℂ (LinearMap.ker res) ≤ 5 := by
    rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker res)]
    refine (Submodule.finrank_mono ?_).trans
      (finrank_rightAnn_le_five_of_eq_six_of_rank_ge_three K hPI hno2 hPh hPidem (by omega))
    rintro _ ⟨⟨Z, hZW⟩, hres0, rfl⟩
    refine ⟨hZW, ?_⟩; change Z * P = 0; ext i j
    have hcolU : P.col j ∈ U₂ := hPrange ▸ ⟨Pi.single j 1, by ext a; simp⟩
    have hrepr : P.col j = ∑ k : Fin 2, bU.repr ⟨P.col j, hcolU⟩ k • (bU k).1 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        (congrArg Subtype.val (bU.sum_repr ⟨P.col j, hcolU⟩)).symm
    have hZz : Z *ᵥ P.col j = 0 := by
      rw [hrepr, ← hres_mulVec ⟨Z, hZW⟩ (bU.repr ⟨P.col j, hcolU⟩),
        show res ⟨Z, hZW⟩ = 0 from hres0, Matrix.zero_mulVec]
    exact (show (Z * P) i j = (Z *ᵥ P.col j) i by
      rw [← Matrix.mulVec_single_one P j, Matrix.mulVec_mulVec,
        Matrix.mulVec_single_one]; rfl).trans (congrFun hZz i)
  have hres_rn := LinearMap.finrank_range_add_finrank_ker res
  have hex1 : ∃ Z₁ : W, res Z₁ ≠ 0 ∧ (res Z₁).rank ≤ 1 := by
    by_contra hall; push Not at hall
    have := finrank_le_mul_sub_of_forall_rank_gt (m := 6) (n := 2) (r := 1) (LinearMap.range res)
      (by rintro _ ⟨Z, rfl⟩ hne; exact hall Z hne)
    omega
  obtain ⟨⟨Z₁, hZ₁W⟩, hres1_ne, hres1_le1⟩ := hex1
  have hres1_eq1 : (res ⟨Z₁, hZ₁W⟩).rank = 1 :=
    le_antisymm hres1_le1 (one_le_rank_of_ne_zero_fp hres1_ne)
  have hker1_ne : LinearMap.ker (res ⟨Z₁, hZ₁W⟩).mulVecLin ≠ ⊥ := fun h0 ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker (res ⟨Z₁, hZ₁W⟩).mulVecLin
    rw [h0, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn
    change (res ⟨Z₁, hZ₁W⟩).rank = 2 at hrn; omega
  obtain ⟨c₀, hc₀ker, hc₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker1_ne
  obtain ⟨c₁, hc₁ne⟩ := exists_mulVec_ne_zero_fp hres1_ne
  let x₀ : Fin 6 → ℂ := ∑ j : Fin 2, c₀ j • (bU j).1
  let x₁ : Fin 6 → ℂ := ∑ j : Fin 2, c₁ j • (bU j).1
  have hx₀U : x₀ ∈ U₂ := Submodule.sum_mem _ fun j _ ↦ U₂.smul_mem _ (bU j).2
  have hx₁U : x₁ ∈ U₂ := Submodule.sum_mem _ fun j _ ↦ U₂.smul_mem _ (bU j).2
  have hx₀ne : x₀ ≠ 0 := fun h0 ↦ hc₀ne <| funext fun j ↦
    Fintype.linearIndependent_iff.mp bU.linearIndependent c₀
      (Subtype.ext (by simpa [x₀] using h0)) j
  have hZ₁x₀ : Z₁ *ᵥ x₀ = 0 := by rw [← hres_mulVec ⟨Z₁, hZ₁W⟩ c₀]; exact hc₀ker
  have hZ₁x₁ : Z₁ *ᵥ x₁ ≠ 0 := by rw [← hres_mulVec ⟨Z₁, hZ₁W⟩ c₁]; exact hc₁ne
  have hex0 : ∃ Z₀ ∈ W, Z₀ *ᵥ x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨P₁, hP₁h, hP₁idem, hP₁rank, hP₁range⟩ :=
      exists_orthProj_onto_submodule (Submodule.span ℂ ({x₀} : Set (Fin 6 → ℂ)))
    have hP₁1 : P₁.rank = 1 := hP₁rank.trans (finrank_span_singleton hx₀ne)
    set Q₅ : Matrix (Fin 6) (Fin 6) ℂ := 1 - P₁
    have hQ₅h : Q₅ᴴ = Q₅ := by simp [Q₅, hP₁h]
    have hQ₅5 : Q₅.rank = 5 := by rw [rank_one_sub_idem_fp hP₁idem, hP₁1]
    have hW_le : W ≤ projSupportedSubmodule W Q₅ := fun Z hZW ↦ by
      have hmul0 : ∀ Z' ∈ W, Z' * P₁ = 0 := fun Z' hZ' ↦ by
        ext i j
        have hcol : P₁.col j ∈ Submodule.span ℂ ({x₀} : Set (Fin 6 → ℂ)) :=
          hP₁range ▸ ⟨Pi.single j 1, by ext a; simp⟩
        obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hcol
        have hZz : Z' *ᵥ P₁.col j = 0 := by
          rw [← hα, Matrix.mulVec_smul, hall Z' hZ', smul_zero]
        exact (show (Z' * P₁) i j = (Z' *ᵥ P₁.col j) i by
          rw [← Matrix.mulVec_single_one P₁ j, Matrix.mulVec_mulVec,
            Matrix.mulVec_single_one]; rfl).trans (congrFun hZz i)
      have hZQ : Z * Q₅ = Z := by simp [Q₅, Matrix.mul_sub, hmul0 Z hZW]
      have hZhQ : Zᴴ * Q₅ = Zᴴ := by
        simp [Q₅, Matrix.mul_sub, hmul0 Zᴴ (conjTranspose_mem_orth_confSpan_fp K hZW)]
      have hQZ : Q₅ * Z = Z := by
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ₅h] using
          congrArg Matrix.conjTranspose hZhQ
      exact ⟨hZW, hQZ, hZQ⟩
    have hle8 := (Submodule.finrank_mono hW_le).trans
      (finrank_projSupportedSubmodule_le_eight_of_rank_eq_five (by omega) K hPI hQ₅5)
    omega
  obtain ⟨Z₀, hZ₀W, hZ₀x₀⟩ := hex0
  obtain ⟨x₃, hZ₃x₃⟩ := exists_mulVec_ne_zero_fp (show Z₃ ≠ 0 from fun h0 ↦ by
    rw [h0, Matrix.rank_zero] at hZ₃3; omega)
  have hx₀_ker : Z₃ *ᵥ x₀ = 0 ∧ Z₂ *ᵥ x₀ = 0 := by
    obtain ⟨⟨v, hvK₃⟩, hvZ₂, rfl⟩ := hx₀U; exact ⟨hvK₃, hvZ₂⟩
  have hx₁_ker : Z₃ *ᵥ x₁ = 0 ∧ Z₂ *ᵥ x₁ = 0 := by
    obtain ⟨⟨v, hvK₃⟩, hvZ₂, rfl⟩ := hx₁U; exact ⟨hvK₃, hvZ₂⟩
  refine not_exists_sub_two_drop_flag_of_orth_confusabilitySpan (D := 6) (by omega) K hPI
    ⟨![x₀, x₁, x₂, x₃], fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨Z₀, hZ₀W, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hZ₀x₀⟩
  · exact ⟨Z₁, hZ₁W, fun j hj ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | exact hZ₁x₀, hZ₁x₁⟩
  · exact ⟨Z₂, hZ₂, fun j hj ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | exact hx₀_ker.2 | exact hx₁_ker.2,
      hZ₂x₂⟩
  · refine ⟨Z₃, hZ₃, fun j hj ↦ ?_, hZ₃x₃⟩
    fin_cases j <;> first
      | exact absurd hj (by decide) | exact hx₀_ker.1 | exact hx₁_ker.1 | exact hx₂

/-! ### Unconditional \(D = 6, r = 11\) right- and left-kernel ceilings -/

/-- **Unconditional \(D = 6, r = 11\) right-kernel ceiling (Engine F5, right form).** If \(E_K\) is
positivity-improving on \(M_6(\mathbb{C})\) with \(\operatorname{krausRank}(K) = 11\), then every
rank-\(3\) Hermitian matrix \(P \in M_6(\mathbb{C})\) satisfies
\(\dim_{\mathbb{C}}\{A \in S_1(K) : A P = 0\} \le 3\). -/
theorem finrank_rightKernel_le_three_of_eq_six_of_krausRank_eq_eleven {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 6) (Fin 6) ℂ) (hPI : IsPositivityImproving (mapLM K))
    (hr : krausRank K = 11)
    {P : Matrix (Fin 6) (Fin 6) ℂ} (hPh : Pᴴ = P) (hP3 : P.rank = 3) :
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) :
        Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ)) ≤ 3 := by
  have hident := finrank_orth_conjKrausSpan_inf_range_mulRight_eq K P
  rw [hPh, hP3] at hident
  let g := (LinearMap.mulRight ℂ P).domRestrict (wordSpan K 1)
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  have hran : LinearMap.range g = (wordSpan K 1).map (LinearMap.mulRight ℂ P) := by ext M; simp [g]
  have hker : (LinearMap.ker g).map (wordSpan K 1).subtype =
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ _) := by
    ext A; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, g, LinearMap.mulRight_apply, Submodule.mem_inf]
    exact ⟨by rintro ⟨⟨A, hA⟩, hAP, rfl⟩; exact ⟨hA, hAP⟩, fun ⟨hA, hAP⟩ ↦ ⟨⟨A, hA⟩, hAP, rfl⟩⟩
  have hV_le : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulRight ℂ P) : Submodule ℂ _) ≤ 10 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (B := P) (t := 1)
      (U := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulRight ℂ P))
      (by rintro _ ⟨_, C, rfl⟩; exact ⟨C, by simp [rectTwoSidedMul]⟩)
      (fun X hX hne ↦ one_lt_rank_of_mem_orth_conjKrausSpan K hPI hX.1 hne)
    rw [rank_one_mat_fp, hP3] at h; omega
  rw [hran, ← Submodule.finrank_map_subtype_eq (wordSpan K 1) (LinearMap.ker g), hker] at hrn
  change Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ P)) + _ = krausRank K at hrn
  omega

/-- **Unconditional \(D = 6, r = 11\) left-kernel ceiling (Engine F5, left form).** If \(E_K\) is
positivity-improving on \(M_6(\mathbb{C})\) with \(\operatorname{krausRank}(K) = 11\), then every
rank-\(3\) Hermitian matrix \(P \in M_6(\mathbb{C})\) satisfies
\(\dim_{\mathbb{C}}\{A \in S_1(K) : P A = 0\} \le 3\). -/
theorem finrank_leftKernel_le_three_of_eq_six_of_krausRank_eq_eleven {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 6) (Fin 6) ℂ) (hPI : IsPositivityImproving (mapLM K))
    (hr : krausRank K = 11)
    {P : Matrix (Fin 6) (Fin 6) ℂ} (hPh : Pᴴ = P) (hP3 : P.rank = 3) :
    Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P) :
        Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ)) ≤ 3 := by
  have hsum := finrank_map_add_finrank_inf_range_eq (conjKrausSpan K) P
    (1 : Matrix (Fin 6) (Fin 6) ℂ)
  dsimp only at hsum
  rw [show (LinearMap.mulLeft ℂ (1 : Matrix (Fin 6) (Fin 6) ℂ)ᴴ).comp (LinearMap.mulRight ℂ P) =
        LinearMap.mulRight ℂ P by ext M i j; simp,
      show (LinearMap.mulLeft ℂ P).comp (LinearMap.mulRight ℂ (1 : Matrix (Fin 6) (Fin 6) ℂ)ᴴ) =
        LinearMap.mulLeft ℂ P by ext M i j; simp, hP3, rank_one_mat_fp] at hsum
  let g := (LinearMap.mulRight ℂ P).domRestrict (conjKrausSpan K)
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  have hran : LinearMap.range g = (conjKrausSpan K).map (LinearMap.mulRight ℂ P) := by
    ext M; simp [g]
  have hfin_conj : Module.finrank ℂ (conjKrausSpan K) = krausRank K :=
    finrank_eq_of_conjTranspose_iff_fp
      (fun M hM ↦ (mem_conjKrausSpan_iff K Mᴴ).mpr (by simpa using hM))
      (fun M hM ↦ (mem_conjKrausSpan_iff K M).mp hM)
  let Ksub := (LinearMap.ker g).map (conjKrausSpan K).subtype
  have hKfin : Module.finrank ℂ Ksub = Module.finrank ℂ (LinearMap.ker g) :=
    Submodule.finrank_map_subtype_eq (conjKrausSpan K) (LinearMap.ker g)
  have hKeq : Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulLeft ℂ P) : Submodule ℂ _) =
      Module.finrank ℂ Ksub :=
    finrank_eq_of_conjTranspose_iff_fp
      (by rintro _ ⟨⟨M, hM⟩, hMP, rfl⟩; exact ⟨(mem_conjKrausSpan_iff K M).mp hM, by
            change P * Mᴴ = 0
            simpa [Matrix.conjTranspose_mul, hPh] using
              congrArg Matrix.conjTranspose (show M * P = 0 from hMP)⟩)
      (by rintro A ⟨hA, hPA⟩
          refine ⟨⟨Aᴴ, (mem_conjKrausSpan_iff K Aᴴ).mpr (by simpa using hA)⟩, ?_, rfl⟩
          change Aᴴ * P = 0
          simpa [Matrix.conjTranspose_mul, hPh] using
            congrArg Matrix.conjTranspose (show P * A = 0 from hPA))
  have hV_le : Module.finrank ℂ
      ((Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulLeft ℂ P) : Submodule ℂ _) ≤ 10 := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul
      (A := P) (B := (1 : Matrix (Fin 6) (Fin 6) ℂ)) (t := 1)
      (U := (Matrix.traceBilinForm (Fin 6)).orthogonal (conjKrausSpan K) ⊓
        LinearMap.range (LinearMap.mulLeft ℂ P))
      (by rintro _ ⟨_, C, rfl⟩; exact ⟨C, by simp [rectTwoSidedMul]⟩)
      (fun X hX hne ↦ one_lt_rank_of_mem_orth_conjKrausSpan K hPI hX.1 hne)
    rw [rank_one_mat_fp, hP3] at h; omega
  rw [hran, hfin_conj] at hrn; omega

end Kraus

end
