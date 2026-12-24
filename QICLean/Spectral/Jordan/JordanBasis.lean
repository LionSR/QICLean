/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Jordan.ConditionNumber
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Existence of complex Jordan normal form

Every finite-dimensional complex endomorphism admits a Jordan basis, so every
complex square matrix is similar to a normalized Jordan matrix in the sense of
`Matrix.IsJordanMatrix`.  In particular, the admissible family
`Matrix.jordanConditionFactors X` of Wolf's Jordan condition number is always
nonempty.

The proof proceeds in two stages:

1. For a nilpotent endomorphism `N` on a finite-dimensional complex space `V`,
   strong induction on `Module.finrank ℂ V` pulls a Jordan basis of `range N`
   back along `N` and extends the resulting basis of `ker N ∩ range N` to a
   basis of `ker N` by one-dimensional chains.
2. For an arbitrary complex endomorphism `f`, algebraic closure of `ℂ` yields
   the internal direct sum decomposition into maximal generalized eigenspaces,
   on each of which `f - λ • 1` is nilpotent.

## Main results

* `Module.End.exists_jordanBasis_of_isNilpotent` — Jordan basis for a nilpotent
  complex endomorphism.
* `Module.End.exists_jordanBasis` — Jordan basis for any finite-dimensional
  complex endomorphism.
* `Matrix.exists_jordanNormalForm` — every complex square matrix is similar to
  a normalized Jordan matrix (`Matrix.IsJordanMatrix`).
* `Matrix.jordanConditionFactors_nonempty` — Wolf's admissible Jordan-basis
  family is always nonempty.
* `Matrix.one_le_jordanConditionNumber_of_nonempty` — on a nonzero space,
  `1 ≤ Matrix.jordanConditionNumber X` unconditionally.

## References

* Michael M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 8,
  lines 1221--1224 (`Notes/WolfNoteTexSource/ch08_distance_measures.tex`).
-/

@[expose] public section

noncomputable section

open Matrix Module
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### Helper for dependent sigma-`Fin` equality -/

private theorem sigma_fin_ext {α : Type*} {D : α → ℕ} {a b : α} (hab : a = b)
    {x : Fin (D a)} {y : Fin (D b)} (hxy : (x : ℕ) = (y : ℕ)) :
    (⟨a, x⟩ : Σ i, Fin (D i)) = ⟨b, y⟩ := by
  subst hab
  exact congrArg (Sigma.mk a) (Fin.ext hxy)

/-! ### Existence of a Jordan basis for nilpotent endomorphisms -/

section NilpotentJordanBasis

private theorem range_ne_top_of_isNilpotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] {N : Module.End ℂ V} (hN : IsNilpotent N) :
    LinearMap.range N ≠ ⊤ := by
  intro htop
  obtain ⟨k, hk⟩ := hN
  have hsurj : Function.Surjective N := LinearMap.range_eq_top.mp htop
  have hsurj_pow : ∀ m : ℕ, Function.Surjective (N ^ m) := by
    intro m
    induction m with
    | zero => intro v; exact ⟨v, rfl⟩
    | succ m ih =>
      rw [pow_succ, Module.End.mul_eq_comp]
      exact ih.comp hsurj
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ := hsurj_pow k v
  rw [hk, LinearMap.zero_apply] at hw
  exact hv hw.symm

private theorem linearIndependent_jordanChainExtension
    {V : Type*} [AddCommGroup V] [Module ℂ V] (N : Module.End ℂ V)
    {K₀ S : ℕ} {D₀ : Fin K₀ → ℕ} {D : Fin (K₀ + S) → ℕ}
    (b₀ : Module.Basis (Σ i : Fin K₀, Fin (D₀ i)) ℂ (LinearMap.range N))
    (ker0 : Fin K₀ → LinearMap.ker N) (hker0_indep : LinearIndependent ℂ ker0)
    {Q : Submodule ℂ (LinearMap.ker N)} (qBasis : Module.Basis (Fin S) ℂ Q)
    (hPQ : IsCompl (Submodule.span ℂ (Set.range ker0)) Q)
    (v : (Σ i : Fin (K₀ + S), Fin (D i)) → V)
    (hD_left : ∀ i₀ : Fin K₀, D (Fin.castAdd S i₀) = D₀ i₀ + 1)
    (hD_right : ∀ s : Fin S, D (Fin.natAdd K₀ s) = 1)
    (hv_cast_lt : ∀ (i₀ : Fin K₀) (r : ℕ) (hr : r < D₀ i₀)
      (hr' : r < D (Fin.castAdd S i₀)),
      v ⟨Fin.castAdd S i₀, ⟨r, hr'⟩⟩ = (b₀ ⟨i₀, ⟨r, hr⟩⟩ : V))
    (hv_left_zero : ∀ i₀ : Fin K₀,
      v ⟨Fin.castAdd S i₀, ⟨0, by rw [hD_left]; omega⟩⟩ = (ker0 i₀ : V))
    (hv_nat : ∀ (s : Fin S) (j : Fin (D (Fin.natAdd K₀ s))),
      v ⟨Fin.natAdd K₀ s, j⟩ = ((qBasis s : LinearMap.ker N) : V))
    (hv_action : ∀ (i : Fin (K₀ + S)) (j : Fin (D i)),
      N (v ⟨i, j⟩) = if h : (j : ℕ) = 0 then 0 else v ⟨i, ⟨j - 1, by omega⟩⟩) :
    LinearIndependent ℂ v := by
  let P : Submodule ℂ (LinearMap.ker N) := Submodule.span ℂ (Set.range ker0)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Step 1: apply `N` to eliminate all positive-index coefficients.
  have hNc : ∑ x : (Σ i : Fin (K₀ + S), Fin (D i)), c x • N (v x) = 0 := by
    have h1 := congrArg N hc
    rw [map_sum, map_zero] at h1
    simpa only [map_smul] using h1
  have hN_sum :
      ∑ p : (Σ i₀ : Fin K₀, Fin (D₀ i₀)),
        c ⟨Fin.castAdd S p.1, ⟨p.2 + 1, by rw [hD_left]; omega⟩⟩ • (b₀ p : V) = 0 := by
    rw [← hNc, Fintype.sum_sigma, Fintype.sum_sigma, Fin.sum_univ_add]
    have hright_zero :
        ∑ s : Fin S, ∑ j : Fin (D (Fin.natAdd K₀ s)),
          c ⟨Fin.natAdd K₀ s, j⟩ • N (v ⟨Fin.natAdd K₀ s, j⟩) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hv_action]
      have hj0 : (j : ℕ) = 0 := by have := j.isLt; have := hD_right s; omega
      rw [dite_eq_left hj0, smul_zero]
    rw [hright_zero, add_zero]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    let eFin : Fin (D₀ i₀ + 1) ≃ Fin (D (Fin.castAdd S i₀)) :=
      finCongr (hD_left i₀).symm
    rw [← Equiv.sum_comp eFin, Fin.sum_univ_succ]
    have hzero_term :
        c ⟨Fin.castAdd S i₀, eFin 0⟩ • N (v ⟨Fin.castAdd S i₀, eFin 0⟩) = 0 := by
      rw [hv_action]
      have h0 : ((eFin 0 : Fin (D (Fin.castAdd S i₀))) : ℕ) = 0 := rfl
      rw [dite_eq_left h0, smul_zero]
    rw [hzero_term, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsucc_eq : eFin r.succ = ⟨r + 1, by rw [hD_left]; omega⟩ := by ext; simp [eFin]
    rw [hsucc_eq, hv_action, dite_eq_right (Nat.succ_ne_zero _)]
    have hv_back :
        v ⟨Fin.castAdd S i₀, ⟨(r : ℕ) + 1 - 1, by rw [hD_left]; omega⟩⟩ =
          (b₀ ⟨i₀, r⟩ : V) := by
      rw [← hv_cast_lt i₀ r r.isLt (by rw [hD_left]; omega)]
      have heq_idx : (⟨Fin.castAdd S i₀, ⟨(r : ℕ) + 1 - 1, by rw [hD_left]; omega⟩⟩ :
          Σ i, Fin (D i)) = ⟨Fin.castAdd S i₀, ⟨(r : ℕ), by rw [hD_left]; omega⟩⟩ :=
        sigma_fin_ext rfl (by simp)
      exact congrArg v heq_idx
    rw [hv_back]
  have hN_sum_W :
      ∑ p : (Σ i₀ : Fin K₀, Fin (D₀ i₀)),
        c ⟨Fin.castAdd S p.1, ⟨p.2 + 1, by rw [hD_left]; omega⟩⟩ • b₀ p = 0 := by
    apply Subtype.val_injective
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero]
      using hN_sum
  have hc_pos : ∀ (i₀ : Fin K₀) (r : Fin (D₀ i₀)),
      c ⟨Fin.castAdd S i₀, ⟨r + 1, by rw [hD_left]; omega⟩⟩ = 0 := fun i₀ r ↦
    Fintype.linearIndependent_iff.mp b₀.linearIndependent _ hN_sum_W ⟨i₀, r⟩
  -- Step 2: substitute back into `hc`, leaving only `ker N` basis vectors.
  have hker_sum_V :
      (∑ i₀ : Fin K₀,
        c ⟨Fin.castAdd S i₀, ⟨0, by rw [hD_left]; omega⟩⟩ • (ker0 i₀ : V)) +
      (∑ s : Fin S,
        c ⟨Fin.natAdd K₀ s, ⟨0, by rw [hD_right]; omega⟩⟩ •
          ((qBasis s : LinearMap.ker N) : V)) = 0 := by
    rw [← hc, Fintype.sum_sigma, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      let eFin : Fin (D₀ i₀ + 1) ≃ Fin (D (Fin.castAdd S i₀)) :=
        finCongr (hD_left i₀).symm
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_succ]
      have htail :
          ∑ r : Fin (D₀ i₀),
            c ⟨Fin.castAdd S i₀, eFin r.succ⟩ • v ⟨Fin.castAdd S i₀, eFin r.succ⟩ = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hsucc_eq : eFin r.succ = ⟨r + 1, by rw [hD_left]; omega⟩ := by
          ext; simp [eFin]
        rw [hsucc_eq, hc_pos i₀ r, zero_smul]
      rw [htail, add_zero]
      have h0_eq : eFin 0 = ⟨0, by rw [hD_left]; omega⟩ := by ext; rfl
      rw [h0_eq, hv_left_zero]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      let eFin : Fin 1 ≃ Fin (D (Fin.natAdd K₀ s)) := finCongr (hD_right s).symm
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_one]
      have h0_eq : eFin 0 = ⟨0, by rw [hD_right]; omega⟩ := by ext; rfl
      rw [h0_eq, hv_nat]
  let pVec : LinearMap.ker N :=
    ∑ i₀ : Fin K₀, c ⟨Fin.castAdd S i₀, ⟨0, by rw [hD_left]; omega⟩⟩ • ker0 i₀
  let qVec : LinearMap.ker N :=
    ∑ s : Fin S, c ⟨Fin.natAdd K₀ s, ⟨0, by rw [hD_right]; omega⟩⟩ •
      (qBasis s : LinearMap.ker N)
  have hpq_zero : pVec + qVec = 0 := by
    apply Subtype.val_injective
    simpa only [pVec, qVec, Submodule.coe_add, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using hker_sum_V
  have hp_mem : pVec ∈ P :=
    Submodule.sum_mem P fun i₀ _ ↦
      Submodule.smul_mem P _ (Submodule.subset_span (Set.mem_range_self i₀))
  have hq_mem : qVec ∈ Q :=
    Submodule.sum_mem Q fun s _ ↦ Submodule.smul_mem Q _ (qBasis s).property
  have hp_zero : pVec = 0 := by
    have hp_in_Q : pVec ∈ Q := by
      rw [eq_neg_of_add_eq_zero_left hpq_zero]
      exact Q.neg_mem hq_mem
    have hbot : pVec ∈ (⊥ : Submodule ℂ (LinearMap.ker N)) :=
      hPQ.disjoint.le_bot ⟨hp_mem, hp_in_Q⟩
    simpa using hbot
  have hq_zero : qVec = 0 := by
    rw [hp_zero, zero_add] at hpq_zero
    exact hpq_zero
  have hc_left_zero : ∀ i₀ : Fin K₀,
      c ⟨Fin.castAdd S i₀, ⟨0, by rw [hD_left]; omega⟩⟩ = 0 :=
    Fintype.linearIndependent_iff.mp hker0_indep _ hp_zero
  have hq_zero_Q :
      ∑ s : Fin S, c ⟨Fin.natAdd K₀ s, ⟨0, by rw [hD_right]; omega⟩⟩ • qBasis s = 0 := by
    apply Subtype.val_injective
    simpa only [qVec, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      ZeroMemClass.coe_zero] using hq_zero
  have hc_right_zero : ∀ s : Fin S,
      c ⟨Fin.natAdd K₀ s, ⟨0, by rw [hD_right]; omega⟩⟩ = 0 :=
    Fintype.linearIndependent_iff.mp qBasis.linearIndependent _ hq_zero_Q
  rintro ⟨i, j⟩
  by_cases hi : (i : ℕ) < K₀
  · let i₀ : Fin K₀ := ⟨i, hi⟩
    have hi_eq : i = Fin.castAdd S i₀ := Fin.ext rfl
    have hDi : D i = D₀ i₀ + 1 := by rw [hi_eq, hD_left]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
    · have hpair : (⟨i, j⟩ : Σ i, Fin (D i)) =
          ⟨Fin.castAdd S i₀, ⟨0, by rw [hD_left]; omega⟩⟩ :=
        sigma_fin_ext hi_eq hj0
      rw [hpair]
      exact hc_left_zero i₀
    · let r : Fin (D₀ i₀) := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
      have hpair : (⟨i, j⟩ : Σ i, Fin (D i)) =
          ⟨Fin.castAdd S i₀, ⟨(r : ℕ) + 1, by rw [hD_left]; omega⟩⟩ :=
        sigma_fin_ext hi_eq (by simp [r]; omega)
      rw [hpair]
      exact hc_pos i₀ r
  · let s : Fin S := ⟨(i : ℕ) - K₀, by omega⟩
    have hi_eq : i = Fin.natAdd K₀ s := Fin.ext (by simp [s]; omega)
    have hDi : D i = 1 := by rw [hi_eq, hD_right]
    have hj0 : (j : ℕ) = 0 := by have := j.isLt; omega
    have hpair : (⟨i, j⟩ : Σ i, Fin (D i)) =
        ⟨Fin.natAdd K₀ s, ⟨0, by rw [hD_right]; omega⟩⟩ :=
      sigma_fin_ext hi_eq hj0
    rw [hpair]
    exact hc_right_zero s

private theorem exists_nilpotent_jordanBasis_aux :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (_hn : Module.finrank ℂ V = n) (N : Module.End ℂ V) (_hN : IsNilpotent N),
      ∃ (K : ℕ) (D : Fin K → ℕ) (b : Module.Basis (Σ i : Fin K, Fin (D i)) ℂ V),
        (∀ i, 0 < D i) ∧
        (∀ (i : Fin K) (j : Fin (D i)),
          N (b ⟨i, j⟩) = if h : (j : ℕ) = 0 then 0 else b ⟨i, ⟨j - 1, by omega⟩⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hn N hN
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hn
      have hspan : ⊤ ≤ Submodule.span ℂ (Set.range (fun x : Σ i : Fin 0, Fin (Fin.elim0 i) ↦
          Fin.elim0 x.1 : (Σ i : Fin 0, Fin (Fin.elim0 i)) → V)) := by
        intro v _
        rw [Subsingleton.elim v 0]
        exact Submodule.zero_mem _
      let b0 : Module.Basis (Σ i : Fin 0, Fin (Fin.elim0 i)) ℂ V :=
        Module.Basis.mk linearIndependent_empty_type hspan
      exact ⟨0, Fin.elim0, b0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hn]; exact hn_pos)
      let W : Submodule ℂ V := LinearMap.range N
      have hW_lt : Module.finrank ℂ W < n := by
        rw [← hn]
        exact Submodule.finrank_lt (range_ne_top_of_isNilpotent hN)
      have hN_maps : Set.MapsTo N ↑W ↑W := fun x _ ↦ LinearMap.mem_range_self N x
      let NW : Module.End ℂ W := N.restrict hN_maps
      have hNW_nil : IsNilpotent NW := by
        obtain ⟨k, hk⟩ := hN
        refine ⟨k, ?_⟩
        ext ⟨w, hw⟩
        have hpow : ∀ m (x : W), ((NW ^ m) x : V) = (N ^ m) (x : V) := by
          intro m
          induction m with
          | zero => intro x; rfl
          | succ m ihm =>
            intro x
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
            exact congrArg N (ihm x)
        rw [hpow k ⟨w, hw⟩, hk]
        rfl
      obtain ⟨K₀, D₀, b₀, hD₀, hb₀⟩ := ih (Module.finrank ℂ W) hW_lt rfl NW hNW_nil
      have hb₀_apply : ∀ (i : Fin K₀) (j : Fin (D₀ i)),
          N (b₀ ⟨i, j⟩ : V) =
            if h : (j : ℕ) = 0 then 0 else (b₀ ⟨i, ⟨j - 1, by omega⟩⟩ : V) := by
        intro i j
        have h1 := congrArg Subtype.val (hb₀ i j)
        change N (b₀ ⟨i, j⟩ : V) = _ at h1
        rw [h1]
        split_ifs <;> rfl
      -- Pull back the top vector of each chain in `W = range N`.
      have hpre : ∀ i : Fin K₀,
          ∃ u : V, N u = (b₀ ⟨i, ⟨D₀ i - 1, by have := hD₀ i; omega⟩⟩ : V) :=
        fun i ↦ (b₀ ⟨i, ⟨D₀ i - 1, by have := hD₀ i; omega⟩⟩).property
      choose u hu using hpre
      -- The chain bottoms `b₀ ⟨i, 0⟩` lie in `ker N` and are linearly independent.
      let ker0 : Fin K₀ → LinearMap.ker N := fun i ↦
        ⟨(b₀ ⟨i, ⟨0, hD₀ i⟩⟩ : V), by
          rw [LinearMap.mem_ker]
          simpa using hb₀_apply i ⟨0, hD₀ i⟩⟩
      have hker0_indep : LinearIndependent ℂ ker0 := by
        have hinj : Function.Injective (fun i : Fin K₀ ↦ (⟨i, ⟨0, hD₀ i⟩⟩ : Σ i, Fin (D₀ i))) :=
          fun _ _ h ↦ congrArg Sigma.fst h
        have hind_W : LinearIndependent ℂ (fun i : Fin K₀ ↦ b₀ ⟨i, ⟨0, hD₀ i⟩⟩) :=
          b₀.linearIndependent.comp _ hinj
        have hind_V : LinearIndependent ℂ (fun i : Fin K₀ ↦ (ker0 i : V)) :=
          hind_W.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
        exact LinearIndependent.of_comp (LinearMap.ker N).subtype hind_V
      let P : Submodule ℂ (LinearMap.ker N) := Submodule.span ℂ (Set.range ker0)
      obtain ⟨Q, hPQ⟩ := Submodule.exists_isCompl P
      let S : ℕ := Module.finrank ℂ Q
      let qBasis : Module.Basis (Fin S) ℂ Q := Module.finBasis ℂ Q
      have hP_rank : Module.finrank ℂ P = K₀ := by
        simpa [P] using finrank_span_eq_card hker0_indep
      have hker_rank : K₀ + S = Module.finrank ℂ (LinearMap.ker N) := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hPQ
        omega
      -- Combine the extended chains of lengths `D₀ i + 1` with `S` chains of length `1`.
      let D : Fin (K₀ + S) → ℕ := Fin.addCases (fun i ↦ D₀ i + 1) (fun _ ↦ 1)
      have hD_pos : ∀ i : Fin (K₀ + S), 0 < D i := by
        intro i
        refine Fin.addCases (fun i₀ ↦ ?_) (fun s ↦ ?_) i
        · simp [D]
        · simp [D]
      have hD_left : ∀ i₀ : Fin K₀, D (Fin.castAdd S i₀) = D₀ i₀ + 1 := fun i₀ ↦ by simp [D]
      have hD_right : ∀ s : Fin S, D (Fin.natAdd K₀ s) = 1 := fun s ↦ by simp [D]
      let v : (Σ i : Fin (K₀ + S), Fin (D i)) → V := fun x ↦
        if hi : (x.1 : ℕ) < K₀ then
          let i₀ : Fin K₀ := ⟨x.1, hi⟩
          if hj : (x.2 : ℕ) < D₀ i₀ then
            (b₀ ⟨i₀, ⟨x.2, hj⟩⟩ : V)
          else
            u i₀
        else
          let s : Fin S := ⟨(x.1 : ℕ) - K₀, by omega⟩
          ((qBasis s : LinearMap.ker N) : V)
      have hv_cast_lt : ∀ (i₀ : Fin K₀) (r : ℕ) (hr : r < D₀ i₀) (hr' : r < D (Fin.castAdd S i₀)),
          v ⟨Fin.castAdd S i₀, ⟨r, hr'⟩⟩ = (b₀ ⟨i₀, ⟨r, hr⟩⟩ : V) := by
        intro i₀ r hr hr'
        simp [v, i₀.isLt, hr]
      have hv_nat : ∀ (s : Fin S) (j : Fin (D (Fin.natAdd K₀ s))),
          v ⟨Fin.natAdd K₀ s, j⟩ = ((qBasis s : LinearMap.ker N) : V) := by
        intro s j
        have hnot : ¬ ((Fin.natAdd K₀ s : Fin (K₀ + S)) : ℕ) < K₀ := by simp
        simp only [v, hnot, ↓reduceDIte]
        congr 2
        ext
        simp
      have hv_action : ∀ (i : Fin (K₀ + S)) (j : Fin (D i)),
          N (v ⟨i, j⟩) = if h : (j : ℕ) = 0 then 0 else v ⟨i, ⟨j - 1, by omega⟩⟩ := by
        intro i j
        by_cases hi : (i : ℕ) < K₀
        · let i₀ : Fin K₀ := ⟨i, hi⟩
          have hi_eq : i = Fin.castAdd S i₀ := Fin.ext rfl
          have hDi : D i = D₀ i₀ + 1 := by rw [hi_eq, hD_left]
          by_cases hj : (j : ℕ) < D₀ i₀
          · have hv_eq : v ⟨i, j⟩ = (b₀ ⟨i₀, ⟨j, hj⟩⟩ : V) := by simp [v, hi, i₀, hj]
            rw [hv_eq, hb₀_apply]
            split_ifs with hj0
            · rfl
            · have hj1 : (j : ℕ) - 1 < D₀ i₀ := by omega
              simp [v, hi, i₀, hj1]
          · have hj_eq : (j : ℕ) = D₀ i₀ := by have := j.isLt; omega
            have hj0 : (j : ℕ) ≠ 0 := by have := hD₀ i₀; omega
            have hv_eq : v ⟨i, j⟩ = u i₀ := by simp [v, hi, i₀, hj]
            rw [hv_eq, hu i₀, dite_eq_right hj0]
            have hj1 : (j : ℕ) - 1 < D₀ i₀ := by have := hD₀ i₀; omega
            simp only [v, hi, ↓reduceDIte]
            have hlt : (j : ℕ) - 1 < D₀ i₀ := hj1
            rw [dite_eq_left hlt]
            congr 1
            have heq_idx : (⟨i₀, ⟨D₀ i₀ - 1, by have := hD₀ i₀; omega⟩⟩ :
                Σ k : Fin K₀, Fin (D₀ k)) = ⟨i₀, ⟨(j : ℕ) - 1, hlt⟩⟩ :=
              sigma_fin_ext rfl (by dsimp; omega)
            exact congrArg b₀ heq_idx
        · have hDi : D i = 1 := by
            let s : Fin S := ⟨(i : ℕ) - K₀, by omega⟩
            have hi_eq : i = Fin.natAdd K₀ s := Fin.ext (by simp [s]; omega)
            rw [hi_eq, hD_right]
          have hj0 : (j : ℕ) = 0 := by have := j.isLt; omega
          rw [dite_eq_left hj0]
          simp only [v, hi, ↓reduceDIte]
          exact (qBasis ⟨(i : ℕ) - K₀, by omega⟩ : LinearMap.ker N).property
      -- Cardinality equals `finrank ℂ V` by Rank--Nullity.
      have hcard : Fintype.card (Σ i : Fin (K₀ + S), Fin (D i)) = Module.finrank ℂ V := by
        rw [Fintype.card_sigma]
        simp_rw [Fintype.card_fin]
        rw [Fin.sum_univ_add]
        have hleft_sum : ∑ i₀ : Fin K₀, D (Fin.castAdd S i₀) =
            (∑ i₀ : Fin K₀, D₀ i₀) + K₀ := by
          simp_rw [hD_left, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one]
        have hright_sum : ∑ s : Fin S, D (Fin.natAdd K₀ s) = S := by
          simp_rw [hD_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
        have hW_card : ∑ i₀ : Fin K₀, D₀ i₀ = Module.finrank ℂ W := by
          have hb₀_card := Module.finrank_eq_card_basis b₀
          rw [hb₀_card, Fintype.card_sigma]
          simp_rw [Fintype.card_fin]
        have hrn := LinearMap.finrank_range_add_finrank_ker N
        change Module.finrank ℂ W + Module.finrank ℂ (LinearMap.ker N) = Module.finrank ℂ V at hrn
        omega
      have hv_left_zero (i₀ : Fin K₀) :
          v ⟨Fin.castAdd S i₀, ⟨0, by rw [hD_left]; omega⟩⟩ = (ker0 i₀ : V) :=
        hv_cast_lt i₀ 0 (hD₀ i₀) (by rw [hD_left]; omega)
      have hv_indep : LinearIndependent ℂ v :=
        linearIndependent_jordanChainExtension N b₀ ker0 hker0_indep qBasis hPQ v
          hD_left hD_right hv_cast_lt hv_left_zero hv_nat hv_action
      have : Nonempty (Σ i : Fin (K₀ + S), Fin (D i)) :=
        Fintype.card_pos_iff.mp (by omega)
      let b : Module.Basis (Σ i : Fin (K₀ + S), Fin (D i)) ℂ V :=
        basisOfLinearIndependentOfCardEqFinrank hv_indep hcard
      refine ⟨K₀ + S, D, b, hD_pos, ?_⟩
      intro i j
      simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank] using hv_action i j

/-- Every nilpotent endomorphism of a finite-dimensional complex vector space
admits a Jordan basis, in which its matrix is a direct sum of zero-eigenvalue
Jordan blocks. -/
theorem Module.End.exists_jordanBasis_of_isNilpotent {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (N : Module.End ℂ V) (hN : IsNilpotent N) :
    ∃ (K : ℕ) (D : Fin K → ℕ) (b : Module.Basis (Σ i : Fin K, Fin (D i)) ℂ V),
      (∀ i, 0 < D i) ∧
      LinearMap.toMatrix b b N = Matrix.jordanBlockDirectSum D (fun _ ↦ 0) := by
  obtain ⟨K, D, b, hD, hb⟩ := exists_nilpotent_jordanBasis_aux (Module.finrank ℂ V) rfl N hN
  refine ⟨K, D, b, hD, ?_⟩
  ext ⟨pi, pj⟩ ⟨qi, qj⟩
  rw [LinearMap.toMatrix_apply, hb qi qj, jordanBlockDirectSum, blockDiagonal'_apply]
  by_cases hpq : pi = qi
  · subst hpq
    rw [dite_eq_left rfl]
    by_cases hq0 : (qj : ℕ) = 0
    · rw [dite_eq_left hq0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      simp [jordanBlock, nilpotentShift_apply, hq0]
    · rw [dite_eq_right hq0, b.repr_self, Finsupp.single_apply]
      simp only [jordanBlock, zero_smul, zero_add, nilpotentShift_apply, Sigma.mk.injEq,
        true_and, heq_eq_eq, Fin.ext_iff, cast_eq]
      by_cases h : (qj : ℕ) = (pj : ℕ) + 1
      · simp [h]
      · have h1 : ¬ (qj : ℕ) - 1 = (pj : ℕ) := by omega
        simp [h, h1]
  · rw [dite_eq_right hpq]
    by_cases hq0 : (qj : ℕ) = 0
    · rw [dite_eq_left hq0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    · rw [dite_eq_right hq0, b.repr_self, Finsupp.single_apply]
      have hne : (⟨qi, ⟨(qj : ℕ) - 1, by omega⟩⟩ : Σ i, Fin (D i)) ≠ ⟨pi, pj⟩ :=
        fun h ↦ hpq (congrArg Sigma.fst h).symm
      simp [hne]

end NilpotentJordanBasis

/-! ### Existence of a Jordan basis for any complex endomorphism -/

section ComplexJordanBasis

/-- The generalized eigenspaces over the eigenvalues already span the whole
space (over an algebraically closed field, non-eigenvalues contribute trivial
summands). -/
theorem _root_.Module.End.iSup_maxGenEigenspace_hasEigenvalue_eq_top {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) :
    ⨆ μ ∈ {μ | f.HasEigenvalue μ}, f.maxGenEigenspace μ = ⊤ := by
  apply top_unique
  rw [← f.iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun μ ↦ ?_
  by_cases hμ : f.HasEigenvalue μ
  · exact le_biSup f.maxGenEigenspace hμ
  · have hbot : f.maxGenEigenspace μ = ⊥ := by
      by_contra hne
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
      obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace μ x).mp hx
      apply hμ
      exact f.hasEigenvalue_of_hasGenEigenvalue <| (Submodule.ne_bot_iff _).mpr
        ⟨x, (Module.End.mem_genEigenspace).mpr ⟨k, le_rfl, LinearMap.mem_ker.mpr hk⟩, hx0⟩
    rw [hbot]
    exact bot_le

/-- Every linear endomorphism of a finite-dimensional complex vector space
admits a Jordan basis, in which its matrix is a finite direct sum of
positive-dimensional normalized Jordan blocks. -/
theorem Module.End.exists_jordanBasis {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) :
    ∃ (K : ℕ) (D : Fin K → ℕ) (a : Fin K → ℂ)
      (b : Module.Basis (Σ i : Fin K, Fin (D i)) ℂ V),
      (∀ i, 0 < D i) ∧ LinearMap.toMatrix b b f = Matrix.jordanBlockDirectSum D a := by
  classical
  let S : Finset ℂ := f.finite_hasEigenvalue.toFinset
  have hS_mem : ∀ μ : ℂ, μ ∈ S ↔ f.HasEigenvalue μ := fun μ ↦ Set.Finite.mem_toFinset _
  -- Build a nilpotent Jordan basis on each maximal generalized eigenspace `V_μ`.
  have hblock : ∀ μ : S,
      ∃ (Kμ : ℕ) (Dμ : Fin Kμ → ℕ)
        (bμ : Module.Basis (Σ i : Fin Kμ, Fin (Dμ i)) ℂ (f.maxGenEigenspace μ.val)),
        (∀ i, 0 < Dμ i) ∧
        (∀ (i : Fin Kμ) (j : Fin (Dμ i)),
          f (bμ ⟨i, j⟩ : V) = μ.val • (bμ ⟨i, j⟩ : V) +
            if h : (j : ℕ) = 0 then 0 else (bμ ⟨i, ⟨j - 1, by omega⟩⟩ : V)) := by
    intro μ
    have hmaps : Set.MapsTo (f - algebraMap ℂ (Module.End ℂ V) μ.val)
        ↑(f.maxGenEigenspace μ.val) ↑(f.maxGenEigenspace μ.val) :=
      f.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ.val) μ.val
    let Nμ : Module.End ℂ (f.maxGenEigenspace μ.val) :=
      (f - algebraMap ℂ (Module.End ℂ V) μ.val).restrict hmaps
    have hNμ : IsNilpotent Nμ :=
      f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ.val
    obtain ⟨Kμ, Dμ, bμ, hDμ, hbμ⟩ :=
      exists_nilpotent_jordanBasis_aux (Module.finrank ℂ (f.maxGenEigenspace μ.val)) rfl Nμ hNμ
    refine ⟨Kμ, Dμ, bμ, hDμ, fun i j ↦ ?_⟩
    have h1 := congrArg Subtype.val (hbμ i j)
    change (f - algebraMap ℂ (Module.End ℂ V) μ.val) (bμ ⟨i, j⟩ : V) = _ at h1
    rw [LinearMap.sub_apply, Module.algebraMap_end_eq_smul_id, LinearMap.smul_apply,
      LinearMap.id_apply] at h1
    have h2 : f (bμ ⟨i, j⟩ : V) = μ.val • (bμ ⟨i, j⟩ : V) +
        ((if h : (j : ℕ) = 0 then (0 : f.maxGenEigenspace μ.val)
          else bμ ⟨i, ⟨j - 1, by omega⟩⟩ : f.maxGenEigenspace μ.val) : V) :=
      eq_add_of_sub_eq' h1
    rw [h2]
    split_ifs <;> rfl
  choose Kμ Dμ bμ hDμ hbμ using hblock
  -- Reindex the disjoint union of blocks across eigenvalues by `Fin K`.
  let K : ℕ := Fintype.card (Σ μ : S, Fin (Kμ μ))
  let eK : (Σ μ : S, Fin (Kμ μ)) ≃ Fin K := Fintype.equivFin _
  let D : Fin K → ℕ := fun k ↦ Dμ (eK.symm k).1 (eK.symm k).2
  let a : Fin K → ℂ := fun k ↦ (eK.symm k).1.val
  have hD_pos : ∀ k : Fin K, 0 < D k := fun k ↦ hDμ (eK.symm k).1 (eK.symm k).2
  have hD_eK : ∀ (μ : S) (i : Fin (Kμ μ)), D (eK ⟨μ, i⟩) = Dμ μ i := by
    intro μ i
    change Dμ (eK.symm (eK ⟨μ, i⟩)).1 (eK.symm (eK ⟨μ, i⟩)).2 = Dμ μ i
    rw [eK.symm_apply_apply]
  let v : (Σ k : Fin K, Fin (D k)) → V := fun ⟨k, j⟩ ↦
    (bμ (eK.symm k).1 ⟨(eK.symm k).2, j⟩ : V)
  have hv_eK : ∀ (μ : S) (i : Fin (Kμ μ)) (j : Fin (Dμ μ i)),
      v ⟨eK ⟨μ, i⟩, finCongr (hD_eK μ i).symm j⟩ = (bμ μ ⟨i, j⟩ : V) := by
    intro μ i j
    have haux : ∀ (p q : Σ μ : S, Fin (Kμ μ)) (hpq : p = q) (r : Fin (Dμ q.1 q.2)),
        (bμ p.1 ⟨p.2, finCongr (by rw [hpq]) r⟩ : V) = (bμ q.1 ⟨q.2, r⟩ : V) := by
      rintro p _ rfl r
      rfl
    exact haux (eK.symm (eK ⟨μ, i⟩)) ⟨μ, i⟩ (eK.symm_apply_apply _) j
  -- Linear independence via independence of maximal generalized eigenspaces.
  have hv_indep : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let w : S → V := fun μ ↦
      ∑ i : Fin (Kμ μ), ∑ j : Fin (Dμ μ i),
        c ⟨eK ⟨μ, i⟩, finCongr (hD_eK μ i).symm j⟩ • (bμ μ ⟨i, j⟩ : V)
    have hw_mem : ∀ μ : S, w μ ∈ f.maxGenEigenspace μ.val := fun μ ↦
      Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (bμ μ ⟨i, j⟩).property
    have hw_sum : ∑ μ : S, w μ = 0 := by
      rw [← hc, Fintype.sum_sigma, ← Equiv.sum_comp eK, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Equiv.sum_comp (finCongr (hD_eK μ i).symm)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hv_eK]
    have hw_zero : ∀ μ : S, w μ = 0 := by
      intro μ
      have hdisj : Disjoint (f.maxGenEigenspace μ.val)
          ((S.erase μ.val).sup f.maxGenEigenspace) := by
        have hle : (S.erase μ.val).sup f.maxGenEigenspace ≤
            ⨆ (ν : ℂ) (_ : ν ≠ μ.val), f.maxGenEigenspace ν :=
          Finset.sup_le fun ν hν ↦ le_iSup₂_of_le ν (Finset.ne_of_mem_erase hν) le_rfl
        exact (f.independent_maxGenEigenspace μ.val).mono_right hle
      let g : ℂ → V := fun ν ↦ if hν : ν ∈ S then w ⟨ν, hν⟩ else 0
      have hg_sum : ∑ ν ∈ S, g ν = 0 := by
        have : ∑ ν ∈ S, g ν = ∑ ν : S, w ν := by
          rw [← Finset.sum_coe_sort S g]
          refine Finset.sum_congr rfl fun ν _ ↦ dite_eq_left ν.property
        rw [this, hw_sum]
      have hsplit : g μ.val + ∑ ν ∈ S.erase μ.val, g ν = 0 := by
        simpa [Finset.add_sum_erase S g μ.property] using hg_sum
      have hrest_mem : ∑ ν ∈ S.erase μ.val, g ν ∈ (S.erase μ.val).sup f.maxGenEigenspace := by
        refine Submodule.sum_mem _ fun ν hν ↦ ?_
        have hνS : ν ∈ S := Finset.mem_of_mem_erase hν
        simp only [g, dite_eq_left hνS]
        exact (Finset.le_sup (f := f.maxGenEigenspace) hν) (hw_mem ⟨ν, hνS⟩)
      have hw_in_rest : w μ ∈ (S.erase μ.val).sup f.maxGenEigenspace := by
        have h1 : w μ = -(∑ ν ∈ S.erase μ.val, g ν) := by
          have hgμ : g μ.val = w μ := dite_eq_left μ.property
          rw [← hgμ]
          exact eq_neg_of_add_eq_zero_left hsplit
        rw [h1]
        exact Submodule.neg_mem _ hrest_mem
      have hbot : w μ ∈ (⊥ : Submodule ℂ V) := hdisj.le_bot ⟨hw_mem μ, hw_in_rest⟩
      simpa using hbot
    rintro ⟨k, j⟩
    let μ : S := (eK.symm k).1
    let i : Fin (Kμ μ) := (eK.symm k).2
    have hki : eK ⟨μ, i⟩ = k := eK.apply_symm_apply k
    have hw_sub :
        ∑ p : (Σ i' : Fin (Kμ μ), Fin (Dμ μ i')),
          c ⟨eK ⟨μ, p.1⟩, finCongr (hD_eK μ p.1).symm p.2⟩ • bμ μ p = 0 := by
      apply Subtype.val_injective
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, Fintype.sum_sigma]
      simpa only [w, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hw_zero μ
    have hc_eq := Fintype.linearIndependent_iff.mp (bμ μ).linearIndependent _ hw_sub ⟨i, j⟩
    have hpair : (⟨eK ⟨μ, i⟩, finCongr (hD_eK μ i).symm j⟩ : Σ k', Fin (D k')) = ⟨k, j⟩ :=
      sigma_fin_ext hki rfl
    rwa [hpair] at hc_eq
  -- Spanning: every `f.maxGenEigenspace μ` (`μ ∈ S`) is spanned by `bμ`.
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← iSup_maxGenEigenspace_hasEigenvalue_eq_top f]
    refine iSup₂_le fun μ hμ ↦ ?_
    let μS : S := ⟨μ, (hS_mem μ).mpr hμ⟩
    intro x hx
    have hx_repr := (bμ μS).sum_repr ⟨x, hx⟩
    have hx_val : x = ∑ p : (Σ i : Fin (Kμ μS), Fin (Dμ μS i)),
        (bμ μS).repr ⟨x, hx⟩ p • (bμ μS p : V) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        (congrArg Subtype.val hx_repr).symm
    rw [hx_val]
    refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ?_
    exact ⟨⟨eK ⟨μS, p.1⟩, finCongr (hD_eK μS p.1).symm p.2⟩, hv_eK μS p.1 p.2⟩
  let b : Module.Basis (Σ k : Fin K, Fin (D k)) ℂ V := Module.Basis.mk hv_indep hv_span
  have hb_apply : ∀ (k : Fin K) (j : Fin (D k)),
      f (b ⟨k, j⟩) = a k • b ⟨k, j⟩ +
        if h : (j : ℕ) = 0 then 0 else b ⟨k, ⟨j - 1, by omega⟩⟩ := by
    intro k j
    simp only [b, Module.Basis.coe_mk, v, a]
    simpa only [D] using hbμ (eK.symm k).1 (eK.symm k).2 j
  refine ⟨K, D, a, b, hD_pos, ?_⟩
  ext ⟨pi, pj⟩ ⟨qi, qj⟩
  rw [LinearMap.toMatrix_apply, hb_apply qi qj, map_add, map_smul, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, b.repr_self,
    jordanBlockDirectSum, blockDiagonal'_apply]
  by_cases hpq : pi = qi
  · subst hpq
    rw [dite_eq_left rfl, Finsupp.single_apply]
    by_cases hq0 : (qj : ℕ) = 0
    · rw [dite_eq_left hq0, map_zero, Finsupp.coe_zero, Pi.zero_apply, add_zero]
      simp [jordanBlock, nilpotentShift_apply, hq0, Matrix.one_apply, Sigma.mk.injEq, eq_comm]
    · rw [dite_eq_right hq0, b.repr_self, Finsupp.single_apply]
      simp only [jordanBlock, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        nilpotentShift_apply, Sigma.mk.injEq, true_and, heq_eq_eq, Fin.ext_iff, cast_eq]
      by_cases h1 : (qj : ℕ) = (pj : ℕ)
      · have h3 : ¬ (pj : ℕ) - 1 = (pj : ℕ) := by omega
        simp [h1, h3]
      · by_cases h2 : (qj : ℕ) = (pj : ℕ) + 1
        · simp [h2]
        · have h3 : ¬ (qj : ℕ) - 1 = (pj : ℕ) := by omega
          simp [h1, Ne.symm h1, h2, h3]
  · rw [dite_eq_right hpq, Finsupp.single_apply]
    have hne1 : (⟨qi, qj⟩ : Σ i, Fin (D i)) ≠ ⟨pi, pj⟩ :=
      fun h ↦ hpq (congrArg Sigma.fst h).symm
    by_cases hq0 : (qj : ℕ) = 0
    · rw [dite_eq_left hq0, map_zero, Finsupp.coe_zero, Pi.zero_apply, add_zero]
      simp [hne1]
    · rw [dite_eq_right hq0, b.repr_self, Finsupp.single_apply]
      have hne2 : (⟨qi, ⟨(qj : ℕ) - 1, by omega⟩⟩ : Σ i, Fin (D i)) ≠ ⟨pi, pj⟩ :=
        fun h ↦ hpq (congrArg Sigma.fst h).symm
      simp [hne1, hne2]

end ComplexJordanBasis

/-! ### Matrix Jordan normal form existence -/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every complex square matrix is similar to a normalized Jordan matrix.
Source: Wolf (2012), Chapter 8, lines 1221--1224. -/
theorem exists_jordanNormalForm (X : Matrix ι ι ℂ) :
    ∃ P Q J : Matrix ι ι ℂ, P * Q = 1 ∧ Q * P = 1 ∧
      IsJordanMatrix J ∧ X = P * J * Q := by
  obtain ⟨K, D, a, b, hD, hb⟩ := Module.End.exists_jordanBasis X.toLin'
  have hcard : Fintype.card ι = Fintype.card (Σ i : Fin K, Fin (D i)) := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1
  let e : ι ≃ Σ i : Fin K, Fin (D i) := Fintype.equivOfCardEq hcard
  let b' : Module.Basis ι ℂ (ι → ℂ) := b.reindex e.symm
  let std : Module.Basis ι ℂ (ι → ℂ) := Pi.basisFun ℂ ι
  let P : Matrix ι ι ℂ := std.toMatrix b'
  let Q : Matrix ι ι ℂ := b'.toMatrix std
  let J : Matrix ι ι ℂ := (jordanBlockDirectSum D a).submatrix e e
  have hPQ : P * Q = 1 := std.toMatrix_mul_toMatrix_flip b'
  have hQP : Q * P = 1 := b'.toMatrix_mul_toMatrix_flip std
  have hJ_lin : LinearMap.toMatrix b' b' X.toLin' = J := by
    ext i j
    have h := congrFun (congrFun hb (e i)) (e j)
    simpa only [b', J, LinearMap.toMatrix_apply, Module.Basis.coe_reindex,
      Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
      Function.comp_apply, submatrix_apply] using h
  have hXP : X * P = P * J := by
    ext i j
    have hcol : ∀ k : ι, P k j = b' j k := fun k ↦ by
      simp [P, std, Module.Basis.toMatrix_apply]
    have hLHS : (X * P) i j = (X.toLin' (b' j)) i := by
      change (X * P) i j = (X *ᵥ b' j) i
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hcol]
    have hRHS : (P * J) i j = (X.toLin' (b' j)) i := by
      have hrepr := (b'.sum_repr (X.toLin' (b' j))).symm
      have hi := congrFun hrepr i
      rw [Finset.sum_apply] at hi
      rw [hi]
      simp only [Matrix.mul_apply, Pi.smul_apply, smul_eq_mul, ← hJ_lin,
        LinearMap.toMatrix_apply]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hLHS, hRHS]
  have hsim : X = P * J * Q := by
    calc
      X = X * (P * Q) := by rw [hPQ, Matrix.mul_one]
      _ = (X * P) * Q := by rw [Matrix.mul_assoc]
      _ = P * J * Q := by rw [hXP]
  exact ⟨P, Q, J, hPQ, hQP, ⟨K, D, a, e, hD, rfl⟩, hsim⟩

/-- Wolf's admissible family of Jordan-basis condition factors is nonempty for
every complex square matrix. -/
theorem jordanConditionFactors_nonempty (X : Matrix ι ι ℂ) :
    (jordanConditionFactors X).Nonempty := by
  obtain ⟨P, Q, J, hPQ, hQP, hJ, hX⟩ := exists_jordanNormalForm X
  exact ⟨‖P‖ * ‖Q‖, P, Q, J, hPQ, hQP, hJ, hX, rfl⟩

/-- On a nonzero finite-dimensional space, Wolf's Jordan condition number is
always at least one (no separate Jordan-form hypothesis required). -/
theorem one_le_jordanConditionNumber_of_nonempty [Nonempty ι] (X : Matrix ι ι ℂ) :
    1 ≤ jordanConditionNumber X :=
  one_le_jordanConditionNumber X (jordanConditionFactors_nonempty X)

end Matrix
