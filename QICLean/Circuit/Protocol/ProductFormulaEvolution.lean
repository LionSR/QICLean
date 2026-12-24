/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.LinearEvolution
public import QICLean.Analysis.Exponential.ProductFormula
public import QICLean.Circuit.Protocol.QubitAncillas
public import QICLean.Circuit.Protocol.SegmentSimulation

/-!
# Product formulas for a time-dependent sum of local terms

Let `H(s) = ∑_z g_z(s)`, `0 ≤ s ≤ 1`, be a sum of Hermitian terms with `∑_z ‖g_z(s)‖ ≤ b` and
`‖H(s) - H(s')‖ ≤ B |s - s'|`. Divide `[0, 1]` into `M` steps and replace the evolution
`x' = -i τ H x` on each step by the product of the exponentials `e^{-i τ g_z / M}` of the terms at
the beginning of the step. The error is at most `(τ B + 2 (τ b)²) / M`. Each factor acts on the
support of one term, so this is a circuit without ancillas.

## Main results

* `norm_list_prod_exp_sub_le` — the first-order product formula in a Banach algebra.
* `QuantumCircuit.exists_product_formula_circuit` — the circuit.
-/

@[expose] public section

open Matrix ManyBody NormedSpace Set

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

theorem norm_exp_sub_one_sub_le (x : A) :
    ‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1 ∧ ‖exp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have hr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  rw [← Real.exp_eq_exp_ℝ] at hr
  have hb (n : ℕ) : ‖((n.factorial : ℂ)⁻¹) • x ^ n‖ ≤ ((n.factorial : ℝ)⁻¹) • ‖x‖ ^ n := by
    rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
    gcongr
    exact norm_pow_le x n
  have hs1 := (hasSum_nat_add_iff' 1).mpr hs
  have hr1 := (hasSum_nat_add_iff' 1).mpr hr
  have hs2 := (hasSum_nat_add_iff' 2).mpr hs
  have hr2 := (hasSum_nat_add_iff' 2).mpr hr
  constructor
  · have h := hs1.norm_le_of_bounded hr1 fun n ↦ hb (n + 1)
    simpa using h
  · have h := hs2.norm_le_of_bounded hr2 fun n ↦ hb (n + 2)
    simpa [Finset.sum_range_succ, sub_sub] using h

/-- The product of the exponentials of the `x_i` is `1 + ∑ x_i` up to second order. -/
theorem norm_list_prod_exp_sub_one_sub_le : (l : List A) →
    ‖(l.map exp).prod - 1‖ ≤ Real.exp (l.map (‖·‖)).sum - 1 ∧
      ‖(l.map exp).prod - 1 - l.sum‖ ≤
        Real.exp (l.map (‖·‖)).sum - 1 - (l.map (‖·‖)).sum
  | [] => by simp
  | x :: l => by
    obtain ⟨h1, h2⟩ := norm_list_prod_exp_sub_one_sub_le l
    obtain ⟨h3, h4⟩ := norm_exp_sub_one_sub_le x
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    set p := (l.map exp).prod
    set σ := (l.map (‖·‖)).sum
    have h5 : ‖(exp x - 1) * (p - 1)‖ ≤ (Real.exp ‖x‖ - 1) * (Real.exp σ - 1) :=
      (norm_mul_le _ _).trans (mul_le_mul h3 h1 (norm_nonneg _) ((norm_nonneg _).trans h3))
    rw [Real.exp_add]
    constructor
    · rw [show exp x * p - 1 = (exp x - 1) + (exp x - 1) * (p - 1) + (p - 1) by noncomm_ring]
      refine (norm_add₃_le).trans ?_
      linarith
    · rw [show exp x * p - 1 - (x + l.sum) =
        (exp x - 1 - x) + (exp x - 1) * (p - 1) + (p - 1 - l.sum) by noncomm_ring]
      refine (norm_add₃_le).trans ?_
      linarith

/-- The first-order product formula: `‖∏ e^{x_i} - 1 - ∑ x_i‖ ≤ (∑ ‖x_i‖)²` if `∑ ‖x_i‖ ≤ 1`. -/
theorem norm_list_prod_exp_sub_le {l : List A} {σ : ℝ} (hl : (l.map (‖·‖)).sum ≤ σ) (hσ : σ ≤ 1) :
    ‖(l.map exp).prod - 1 - l.sum‖ ≤ σ ^ 2 := by
  have h0 : 0 ≤ (l.map (‖·‖)).sum := List.sum_nonneg fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := (l.map (‖·‖)).sum)
    (by rw [abs_of_nonneg h0]; exact hl.trans hσ)
  exact (norm_list_prod_exp_sub_one_sub_le l).2.trans ((le_abs_self _).trans (h1.trans
    (pow_le_pow_left₀ h0 hl 2)))

end Algebra

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The first-order Taylor expansion of a solution of `x' = c T x` on an interval of length `h`. -/
theorem norm_sub_sub_smul_le {T : ℝ → E →L[ℂ] E} {x : ℝ → E} {c : ℂ} {s h b B n : ℝ} (hh : 0 ≤ h)
    (hx : ∀ t ∈ Icc s (s + h), HasDerivWithinAt x (c • T t (x t)) (Icc s (s + h)) t)
    (hT : ∀ t ∈ Icc s (s + h), ‖T t‖ ≤ b)
    (hB : ∀ t ∈ Icc s (s + h), ‖T t - T s‖ ≤ B * (t - s)) (hn : ∀ t ∈ Icc s (s + h), ‖x t‖ ≤ n) :
    ‖x (s + h) - x s - h • c • T s (x s)‖ ≤ ‖c‖ * (B * h + b * (‖c‖ * b * h)) * n * h := by
  have hsI : s ∈ Icc s (s + h) := ⟨le_rfl, by linarith⟩
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hT s hsI)
  have hn0 : 0 ≤ n := (norm_nonneg _).trans (hn s hsI)
  have hrate : ∀ t ∈ Icc s (s + h), ‖x t - x s‖ ≤ ‖c‖ * b * n * (t - s) := fun t ht ↦ by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun t ↦ c • T t (x t))
      hx (fun u hu ↦ ?_) t ht
    have hu' := Ico_subset_Icc_self hu
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((T u).le_opNorm _).trans
      (mul_le_mul (hT u hu') (hn u hu') (norm_nonneg _) hb0)) (norm_nonneg _)
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := s) (b := s + h)
    (f := fun t ↦ x t - (t - s) • c • T s (x s))
    (f' := fun t ↦ c • T t (x t) - (1 : ℝ) • c • T s (x s))
    (C := ‖c‖ * (B * h + b * (‖c‖ * b * h)) * n)
    (fun u hu ↦ (hx u hu).sub
      ((((hasDerivAt_id u).sub_const s).smul_const _).hasDerivWithinAt))
    (fun u hu ↦ ?_) (s + h) ⟨by linarith, le_rfl⟩
  · simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero] at h2
    rwa [sub_right_comm]
  · have hu1 : u ∈ Icc s (s + h) := Ico_subset_Icc_self hu
    have hus : 0 ≤ u - s := sub_nonneg.mpr hu.1
    have huh : u - s < h := by linarith [hu.2]
    have hh0 : 0 < h := hus.trans_lt huh
    have hB0 : 0 ≤ B := by
      have h4 := (norm_nonneg _).trans (hB (s + h) ⟨by linarith, le_rfl⟩)
      rw [add_sub_cancel_left] at h4
      exact nonneg_of_mul_nonneg_left h4 hh0
    have h3 : c • T u (x u) - (1 : ℝ) • c • T s (x s) =
        c • ((T u - T s) (x u) + T s (x u - x s)) := by
      rw [one_smul, ← smul_sub, map_sub, sub_apply]
      congr 1; abel
    rw [h3, norm_smul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [add_mul]
    refine add_le_add (((T u - T s).le_opNorm _).trans ?_) (((T s).le_opNorm _).trans ?_)
    · exact mul_le_mul ((hB u hu1).trans (mul_le_mul_of_nonneg_left huh.le hB0)) (hn u hu1)
        (norm_nonneg _) (by positivity)
    · calc ‖T s‖ * ‖x u - x s‖ ≤ b * (‖c‖ * b * n * h) := by
            refine mul_le_mul (hT s hsI) ((hrate u hu1).trans ?_) (norm_nonneg _) hb0
            gcongr
        _ = _ := by ring

end Taylor

namespace QuantumCircuit

open scoped Matrix.Norms.L2Operator

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- **The product formula as a circuit.** See the module docstring. The term `g_z` acts on `D z`,
and a unitary on `D z` takes at most `K` pair gates. The circuit consists of `M |L| K` pair gates
and uses no ancilla. -/
theorem exists_product_formula_circuit (c₁ c₂ : ℕ) {Λ : Type*} {D : Λ → Finset S} (L : List Λ)
    (hD : ∀ z ∈ L, (D z).Nonempty) {g : Λ → ℝ → Matrix (Config X) (Config X) ℂ}
    (hg : ∀ z ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, g z s ∈ supportedOperators X (D z))
    (hgh : ∀ z ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, (g z s).IsHermitian) {b B τ : ℝ} (hτ : 0 ≤ τ)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, (L.map fun z ↦ ‖g z s‖).sum ≤ b)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      ‖(L.map (g · t)).sum - (L.map (g · s)).sum‖ ≤ B * (t - s))
    {M K : ℕ} (hM : 1 ≤ M) (hMb : τ * b ≤ M)
    (hK : ∀ z ∈ L, unitaryGateCount {s // s ∈ D z} (fun s ↦ X s.val) ≤ K) :
    ∃ U, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S c₁ c₂) Finset.univ
        (M * (L.length * (K * c₂))) (M * (L.length * (K * c₂))) U ∧
      ∀ x : ℝ → EuclideanSpace ℂ (Config X),
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (-Complex.I •
          toEuclideanCLM (𝕜 := ℂ) ((τ : ℂ) • (L.map (g · s)).sum) (x s)) (Icc 0 1) s) →
        ‖toEuclideanCLM (𝕜 := ℂ) U (x 0) - x 1‖ ≤ (τ * B + 2 * (τ * b) ^ 2) / M * ‖x 0‖ := by
  have h0J : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  by_cases hne : Nonempty (Config X)
  swap
  · have : IsEmpty (Config X) := not_nonempty_iff.mp hne
    refine ⟨1, .one _ X _ _ _, fun x _ ↦ ?_⟩
    rw [Subsingleton.elim (toEuclideanCLM (𝕜 := ℂ) 1 (x 0) - x 1) 0,
      Subsingleton.elim (x 0) 0, norm_zero, mul_zero]
  have : Nontrivial (Matrix (Config X) (Config X) ℂ) := inferInstance
  let _ : NormedAlgebra ℚ (Matrix (Config X) (Config X) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hb0 : 0 ≤ b := (List.sum_nonneg fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _).trans (hb 0 h0J)
  set H : ℝ → Matrix (Config X) (Config X) ℂ := fun s ↦ (L.map (g · s)).sum with hH
  have hHb : ∀ s ∈ Icc (0 : ℝ) 1, ‖H s‖ ≤ b := fun s hs ↦ by
    refine (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _).trans ?_
    rw [List.map_map]; exact hb s hs
  have hHs : ∀ s ∈ Icc (0 : ℝ) 1, ((toEuclideanCLM (𝕜 := ℂ) ((τ : ℂ) • H s) :
      EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X)) :
        EuclideanSpace ℂ (Config X) →ₗ[ℂ] EuclideanSpace ℂ (Config X)).IsSymmetric := fun s hs ↦ by
    have h1 : IsSelfAdjoint ((τ : ℂ) • H s) := by
      refine IsSelfAdjoint.smul (Complex.conj_ofReal τ) ?_
      exact list_sum_mem (S := selfAdjoint (Matrix (Config X) (Config X) ℂ)) fun y hy ↦ by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact hgh z hz s hs
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ?_
    change star _ = _
    rw [← map_star, h1.star_eq]
  set h : ℝ := 1 / M with hh
  have hh0 : 0 ≤ h := by positivity
  set e : ℝ := (τ * B + 2 * (τ * b) ^ 2) * h ^ 2 with he
  -- one step
  let V : ℕ → Matrix (Config X) (Config X) ℂ := fun k ↦
    ((L.map fun z ↦ (-Complex.I * (h * τ)) • g z (k * h)).map exp).prod
  have hnode : ∀ k < M, (k : ℝ) * h ∈ Icc (0 : ℝ) 1 ∧ (k : ℝ) * h + h ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    have h1 : ((k : ℝ) + 1) * h ≤ 1 := by
      rw [hh, mul_one_div, div_le_one hM0]; exact_mod_cast hk
    exact ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩
  have hVc : ∀ k < M, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S c₁ c₂) Finset.univ
      (L.length * (K * c₂)) (L.length * (K * c₂)) (V k) := by
    intro k hk
    have h1 := IsUnitaryCircuitWithin.list_prod (Γ := Geometry.sitesAndPairs S c₁ c₂)
      (R := Finset.univ) (T := K * c₂) (K := K * c₂)
      ((L.map fun z ↦ (-Complex.I * (h * τ)) • g z (k * h)).map exp) fun W hW ↦ by
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hW
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hY
        refine IsUnitaryCircuitWithin.sitesAndPairs_of_mem_supportedOperators c₁ c₂ (hD z hz)
          (Finset.subset_univ _) ?_ (exp_mem_supportedOperators
            (SMulMemClass.smul_mem _ (hg z hz _ (hnode k hk).1))) (hK z hz)
        refine exp_mem_unitary_of_mem_skewAdjoint ?_
        rw [skewAdjoint.mem_iff, star_smul, star_eq_conjTranspose, (hgh z hz _ (hnode k hk).1).eq]
        simp
    rwa [List.length_map, List.length_map] at h1
  have hstep : ∀ k < M, ∀ x : ℝ → EuclideanSpace ℂ (Config X),
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (-Complex.I •
          toEuclideanCLM (𝕜 := ℂ) ((τ : ℂ) • H s) (x s)) (Icc 0 1) s) →
      ‖toEuclideanCLM (𝕜 := ℂ) (V k) (x (k * h)) - x (k * h + h)‖ ≤ e * ‖x 0‖ := by
    intro k hk x hx
    obtain ⟨hk1, hk2⟩ := hnode k hk
    set s := (k : ℝ) * h
    set c : ℂ := -Complex.I * τ with hc
    have hcn : ‖c‖ = τ := by simp [c, abs_of_nonneg hτ]
    have hxn : ∀ t ∈ Icc (0 : ℝ) 1, ‖x t‖ = ‖x 0‖ := fun t ht ↦
      LinearEvolution.norm_eq_of_selfAdjoint hHs hx ht
    let T : ℝ → EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X) :=
      fun t ↦ toEuclideanCLM (𝕜 := ℂ) (H t)
    have hTn (Y : Matrix (Config X) (Config X) ℂ) (y : EuclideanSpace ℂ (Config X)) :
        ‖toEuclideanCLM (𝕜 := ℂ) Y y‖ ≤ ‖Y‖ * ‖y‖ :=
      ((toEuclideanCLM (𝕜 := ℂ) Y).le_opNorm y).trans_eq rfl
    have hx' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (c • T t (x t)) (Icc 0 1) t := fun t ht ↦ by
      refine (hx t ht).congr_deriv ?_
      rw [map_smul, smul_apply, smul_smul]
    have hsub : Icc s (s + h) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hk1.1 hk2.2
    -- the Taylor expansion of the solution
    have h1 : ‖x (s + h) - x s - h • c • T s (x s)‖ ≤
        (τ * (B * h + b * (τ * b * h))) * ‖x 0‖ * h := by
      have h2 := norm_sub_sub_smul_le (T := T) (c := c) (B := B) (n := ‖x 0‖) hh0
        (fun t ht ↦ (hx' t (hsub ht)).mono hsub) (fun t ht ↦ hHb t (hsub ht))
        (fun t ht ↦ ?_) fun t ht ↦ (hxn t (hsub ht)).le
      · rwa [hcn] at h2
      · have h3 : T t - T s = toEuclideanCLM (𝕜 := ℂ) (H t - H s) := (map_sub _ _ _).symm
        rw [h3]
        exact hB s hk1 t (hsub ht) ht.1
    -- the product of the exponentials
    have h4 : ‖V k - 1 - ((h * τ : ℝ) * -Complex.I : ℂ) • H s‖ ≤ (h * (τ * b)) ^ 2 := by
      have h5 : (L.map fun z ↦ (-Complex.I * (h * τ)) • g z (k * h)).sum =
          ((h * τ : ℝ) * -Complex.I : ℂ) • H s := by
        rw [hH, List.smul_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun z _ ↦ ?_
        simp only [Function.comp_apply]
        congr 1; push_cast; ring
      rw [← h5]
      refine norm_list_prod_exp_sub_le ?_ ?_
      · rw [List.map_map]
        have h6 : (L.map ((‖·‖) ∘ fun z ↦ (-Complex.I * (h * τ)) • g z (k * h))) =
            (L.map fun z ↦ ‖g z s‖).map ((h * τ) * ·) := by
          rw [List.map_map]
          refine List.map_congr_left fun z _ ↦ ?_
          simp only [Function.comp_apply, norm_smul]
          congr 1
          simp [abs_of_nonneg hτ, abs_of_nonneg hh0]
        rw [h6, List.sum_map_mul_left, List.map_id', ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb s hk1) (by positivity)
      · rw [hh, one_div, inv_mul_le_iff₀ hM0, mul_one]; exact hMb
    have h7 : toEuclideanCLM (𝕜 := ℂ) (V k) (x s) - x (s + h) =
        toEuclideanCLM (𝕜 := ℂ) (V k - 1 - ((h * τ : ℝ) * -Complex.I : ℂ) • H s) (x s) -
          (x (s + h) - x s - h • c • T s (x s)) := by
      rw [map_sub, map_sub, map_one, map_smul, sub_apply,
        sub_apply, smul_apply, ← Complex.coe_smul h,
        smul_smul]
      have : (h : ℂ) * c = ((h * τ : ℝ) * -Complex.I : ℂ) := by rw [hc]; push_cast; ring
      rw [this]
      simp only [T, one_apply_eq_self]
      abel
    rw [h7]
    refine (norm_sub_le _ _).trans ?_
    have h8 := (hTn (V k - 1 - ((h * τ : ℝ) * -Complex.I : ℂ) • H s) (x s)).trans
      (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
    rw [hxn s hk1] at h8
    calc _ ≤ (h * (τ * b)) ^ 2 * ‖x 0‖ + (τ * (B * h + b * (τ * b * h))) * ‖x 0‖ * h :=
          add_le_add h8 h1
      _ = _ := by rw [he]; ring
  -- all steps
  have hall : ∀ k ≤ M, ∃ U, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S c₁ c₂) Finset.univ
        (k * (L.length * (K * c₂))) (k * (L.length * (K * c₂))) U ∧
      ∀ x : ℝ → EuclideanSpace ℂ (Config X),
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (-Complex.I •
          toEuclideanCLM (𝕜 := ℂ) ((τ : ℂ) • H s) (x s)) (Icc 0 1) s) →
        ‖toEuclideanCLM (𝕜 := ℂ) U (x 0) - x (k * h)‖ ≤ k * (e * ‖x 0‖) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨1, .one _ X _ _ _, fun x _ ↦ by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨U, hU, hUx⟩ := ih (by omega)
      refine ⟨V k * U, ((hVc k hk).mul hU).mono subset_rfl (by ring_nf; rfl) (by ring_nf; rfl),
        fun x hx ↦ ?_⟩
      have hV := (hVc k hk).mem_unitaryGroup
      have h1 : toEuclideanCLM (𝕜 := ℂ) (V k * U) (x 0) - x ((k + 1 : ℕ) * h) =
          toEuclideanCLM (𝕜 := ℂ) (V k) (toEuclideanCLM (𝕜 := ℂ) U (x 0) - x (k * h)) +
          (toEuclideanCLM (𝕜 := ℂ) (V k) (x (k * h)) - x (k * h + h)) := by
        have h2 : ((k + 1 : ℕ) : ℝ) * h = k * h + h := by push_cast; ring
        rw [h2, map_mul, map_sub]
        change toEuclideanCLM (𝕜 := ℂ) (V k) (toEuclideanCLM (𝕜 := ℂ) U (x 0)) - _ = _
        abel
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      have h3 : ‖toEuclideanCLM (𝕜 := ℂ) (V k) (toEuclideanCLM (𝕜 := ℂ) U (x 0) - x (k * h))‖ ≤
          k * (e * ‖x 0‖) := by
        refine ((toEuclideanCLM (𝕜 := ℂ) (V k)).le_opNorm _).trans ?_
        have h4 : ‖toEuclideanCLM (𝕜 := ℂ) (V k)‖ ≤ 1 := by
          change ‖V k‖ ≤ 1
          exact (CStarRing.norm_of_mem_unitary hV).le
        exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans (hUx x hx)
      have h5 := hstep k hk x hx
      push_cast
      linarith
  obtain ⟨U, hU, hUx⟩ := hall M le_rfl
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  have h1 := hUx x hx
  have h2 : (M : ℝ) * h = 1 := by rw [hh]; field_simp
  rw [h2] at h1
  refine h1.trans_eq ?_
  rw [he, hh]; field_simp

/-- The circuit of `exists_product_formula_circuit` on a system with qubits that stay in the state
`|0 ⋯ 0⟩`. The qubits are not used. -/
theorem exists_product_formula_circuit_addZeros (A : Type) [Fintype A] [DecidableEq A] (c₁ c₂ : ℕ)
    {Λ : Type*} {D : Λ → Finset S} (L : List Λ)
    (hD : ∀ z ∈ L, (D z).Nonempty) {g : Λ → ℝ → Matrix (Config X) (Config X) ℂ}
    (hg : ∀ z ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, g z s ∈ supportedOperators X (D z))
    (hgh : ∀ z ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, (g z s).IsHermitian) {b B τ : ℝ} (hτ : 0 ≤ τ)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, (L.map fun z ↦ ‖g z s‖).sum ≤ b)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      ‖(L.map (g · t)).sum - (L.map (g · s)).sum‖ ≤ B * (t - s))
    {M K : ℕ} (hM : 1 ≤ M) (hMb : τ * b ≤ M)
    (hK : ∀ z ∈ L, unitaryGateCount {s // s ∈ (D z).disjSum (∅ : Finset A)}
      (fun s ↦ WithQubits X A s.val) ≤ K) :
    ∃ U, IsUnitaryCircuitWithin (Geometry.sitesAndPairs (S ⊕ A) c₁ c₂) Finset.univ
        (M * (L.length * (K * c₂))) (M * (L.length * (K * c₂))) U ∧
      ∀ x : ℝ → EuclideanSpace ℂ (Config X),
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (-Complex.I •
          toEuclideanCLM (𝕜 := ℂ) ((τ : ℂ) • (L.map (g · s)).sum) (x s)) (Icc 0 1) s) →
        ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X A (x 0)) - addZeros X A (x 1)‖ ≤
          (τ * B + 2 * (τ * b) ^ 2) / M * ‖x 0‖ := by
  have hsum : ∀ s, (L.map fun z ↦ withIdentity A (g z s)).sum =
      withIdentity A (L.map (g · s)).sum := fun s ↦ by
    have h := map_list_sum (withIdentityLM X A) (L.map (g · s))
    rw [List.map_map] at h
    exact h.symm
  have hsub (Y Z : Matrix (Config X) (Config X) ℂ) :
      withIdentity A Y - withIdentity A Z = withIdentity A (Y - Z) :=
    (map_sub (withIdentityLM X A) Y Z).symm
  obtain ⟨U, hU, h⟩ := exists_product_formula_circuit (X := WithQubits X A) c₁ c₂
    (D := fun z ↦ (D z).disjSum (∅ : Finset A)) L
    (fun z hz ↦ by simpa using hD z hz) (g := fun z s ↦ withIdentity A (g z s))
    (fun z hz s hs ↦ withIdentity_mem_supportedOperators (hg z hz s hs))
    (fun z hz s hs ↦ by rw [IsHermitian, conjTranspose_withIdentity, (hgh z hz s hs).eq]) hτ
    (fun s hs ↦ (List.sum_le_sum fun z _ ↦ norm_withIdentity_le _).trans (hb s hs))
    (fun s hs t ht hst ↦ by
      rw [hsum, hsum, hsub]; exact (norm_withIdentity_le _).trans (hB s hs t ht hst)) hM hMb hK
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  have h1 := h (fun s ↦ addZeros X A (x s)) fun s hs ↦ by
    let ι := (addZeros X A).toContinuousLinearMap.restrictScalars ℝ
    refine (ι.hasFDerivAt.comp_hasDerivWithinAt s (hx s hs)).congr_deriv ?_
    change addZeros X A _ = _
    rw [map_smul, hsum, ← withIdentity_addZeros]
    congr 3
    exact map_smul (withIdentityLM X A) (τ : ℂ) _
  rwa [LinearIsometry.norm_map] at h1

end QuantumCircuit
