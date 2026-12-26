/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import QICLean.Analysis.Gevrey.Jet
public import QICLean.Circuit.Protocol.SegmentSimulation

/-!
# A circuit for a smooth evolution on a time interval

Let `H(s) = ∑_ℓ g_ℓ + v(s)` on `[0, 1]`, with constant terms `g_ℓ` on small regions and one smooth
term `v` on a fixed region, and let `x' = -i τ H(s) x`. If `‖v^{(k)}(s)‖ ≤ B k! γ^k` for `k ≤ P`,
the interval is divided into `M` steps, `M ≥ 4 γ`, `M ≥ 16 P τ (B + ∑ ‖g_ℓ‖)`, and each step is
simulated by the circuit of `QuantumCircuit.exists_segment_circuit` with the Taylor polynomial of
`v`. The errors of the steps add up to at most `4 α (2 + P (P + 1)) 2^{-P}`,
`α = τ (B + ∑ ‖g_ℓ‖)`, independently of `M`.

## Main results

* `Gevrey.norm_taylor_sub_le` — the Taylor polynomial of a path with factorial bounds.
* `QuantumCircuit.exists_evolution_circuit` — the circuit, its gate count and its error.

## References

* Y. Ge, A. Molnár, J. I. Cirac, *Rapid adiabatic preparation of injective PEPS and Gibbs states*,
  arXiv:1508.00570v2: the simulation of one adiabatic path in the derivation of (1) and (2).
-/

@[expose] public section

open Matrix ManyBody PowerSeriesPropagator
open Set (Icc)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Nat

namespace Gevrey

/-- The Taylor polynomial of order `P` at `s`, on a step `t` with `4 γ t ≤ 1`, of a path whose
derivatives up to order `P` are at most `B k! γ^k`. -/
theorem norm_taylor_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℕ → ℝ → E}
    (hv : IsJet (Icc 0 1) v) {B γ : ℝ} (hB : 0 ≤ B) (hγ : 0 ≤ γ) {P : ℕ} (hP : 1 ≤ P)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖v P s‖ ≤ B * (P ! * γ ^ P)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1) (hγt : 4 * (γ * t) ≤ 1) :
    ‖∑ j ∈ Finset.range P, t ^ j • (((j ! : ℝ)⁻¹) • v j s) - v 0 (s + t)‖ ≤ B * (1 / 2) ^ P := by
  have hP2 : (P : ℝ) ≤ 2 ^ P := by exact_mod_cast Nat.lt_two_pow_self.le
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hP)
  rcases ht.eq_or_lt with rfl | ht0
  · rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ ↦ by simp]
    simpa using mul_nonneg hB (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (n + 1))
  have hsub : Icc s (s + t) ⊆ Icc 0 1 := Set.Icc_subset_Icc hs hst
  have hv' : IsJet (Icc s (s + t)) v := fun k u hu ↦ (hv k u (hsub hu)).mono hsub
  have hU : UniqueDiffOn ℝ (Icc s (s + t)) := uniqueDiffOn_Icc (by linarith)
  have hsm : s ∈ Icc s (s + t) := ⟨le_rfl, by linarith⟩
  have h := taylor_mean_remainder_bound (n := n) (x := s + t)
    ((hv'.contDiffOn hU).of_le (by exact_mod_cast le_top)) ⟨by linarith, le_rfl⟩
    (C := B * ((n + 1)! * γ ^ (n + 1))) (fun u hu ↦ by
      rw [← hv'.eq_iteratedDerivWithin hU (n + 1) hu]; exact hb u (hsub hu))
  have e : taylorWithinEval (v 0) n (Icc s (s + t)) s (s + t) =
      ∑ j ∈ Finset.range (n + 1), t ^ j • (((j ! : ℝ)⁻¹) • v j s) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hv'.eq_iteratedDerivWithin hU j hsm, smul_smul, add_sub_cancel_left, mul_comm]
  rw [e, norm_sub_rev, add_sub_cancel_left] at h
  refine h.trans ?_
  have hγt' : γ * t ≤ 1 / 4 := by linarith
  calc B * ((n + 1)! * γ ^ (n + 1)) * t ^ (n + 1) / n !
      = B * (((n + 1 : ℕ) : ℝ) * (γ * t) ^ (n + 1)) := by
        rw [Nat.factorial_succ, mul_pow]; push_cast; field_simp
    _ ≤ B * (2 ^ (n + 1) * (1 / 4) ^ (n + 1)) := by gcongr
    _ = B * (1 / 2) ^ (n + 1) := by rw [← mul_pow]; norm_num

end Gevrey

namespace QuantumCircuit

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- **The circuit of a smooth evolution.** See the module docstring. The terms `g_ℓ`, `ℓ ∈ L`, are
supported on `D ℓ`, the smooth term `v` on `D₀`. The registers `E`, `F` have at least `P + 1` and
`P + P² (|L| + 1) + 2` configurations, and one unitary on one of the regions and the registers takes
at most `K` pair gates. The circuit consists of `M (3 (P + P² (|L| + 1) + 1) + 2) K` pair gates. -/
theorem exists_evolution_circuit (c₁ c₂ : ℕ) {R E F : Finset S} (hEF : Disjoint E F) (hER : E ⊆ R)
    (hFR : F ⊆ R) (z : RegionConfig X E) (z' : RegionConfig X F) {Λ : Type*} {D : Λ → Finset S}
    {D₀ : Finset S} {L : List Λ} (hDE : ∀ ℓ, Disjoint (D ℓ) E) (hDF : ∀ ℓ, Disjoint (D ℓ) F)
    (hDR : ∀ ℓ, D ℓ ⊆ R) (h₀E : Disjoint D₀ E) (h₀F : Disjoint D₀ F) (h₀R : D₀ ⊆ R)
    {g : Λ → Matrix (Config X) (Config X) ℂ} (hg : ∀ ℓ, g ℓ ∈ supportedOperators X (D ℓ))
    {v : ℕ → ℝ → Matrix (Config X) (Config X) ℂ} (hv : Gevrey.IsJet (Icc 0 1) v)
    (hvs : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, v k s ∈ supportedOperators X D₀) {b : Λ → ℝ}
    {B τ α γ : ℝ} {P K M : ℕ} (hP : 1 ≤ P) (hb : ∀ ℓ, ‖g ℓ‖ ≤ b ℓ) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hγ : 0 ≤ γ) (hvb : ∀ k ≤ P, ∀ s ∈ Icc (0 : ℝ) 1, ‖v k s‖ ≤ B * (k ! * γ ^ k))
    (hα : τ * (B + (L.map b).sum) ≤ α) (hM : 1 ≤ M) (hMγ : 4 * γ ≤ M) (hMα : 16 * (P * α) ≤ M)
    (hE : P + 1 ≤ Fintype.card (RegionConfig X E))
    (hF : P + P * P * (L.length + 1) + 2 ≤ Fintype.card (RegionConfig X F))
    (hK : ∀ ℓ, unitaryGateCount {s // s ∈ D ℓ ∪ (E ∪ F)} (fun s ↦ X s.val) ≤ K)
    (h₀K : unitaryGateCount {s // s ∈ D₀ ∪ (E ∪ F)} (fun s ↦ X s.val) ≤ K)
    (hK' : unitaryGateCount {s // s ∈ E ∪ F} (fun s ↦ X s.val) ≤ K)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ((L.map g).sum + v 0 s).IsHermitian) :
    ∃ U, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S c₁ c₂) R
        (M * ((3 * (P + P * P * (L.length + 1) + 1) + 2) * (K * c₂)))
        (M * ((3 * (P + P * P * (L.length + 1) + 1) + 2) * (K * c₂))) U ∧
      ∀ x : ℝ → EuclideanSpace ℂ (Config X),
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (-Complex.I •
          toEuclideanCLM (𝕜 := ℂ) ((τ : ℂ) • ((L.map g).sum + v 0 s)) (x s)) (Icc 0 1) s) →
        (∀ s ∈ Icc (0 : ℝ) 1, toEuclideanCLM (𝕜 := ℂ)
          (place E (Matrix.single z z 1) * place F (Matrix.single z' z' 1)) (x s) = x s) →
        ‖toEuclideanCLM (𝕜 := ℂ) U (x 0) - x 1‖ ≤
          4 * (α * (2 + P * (P + 1)) * (1 / 2) ^ P) * ‖x 0‖ := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set h : ℝ := 1 / M with hh
  have hh0 : 0 ≤ h := by positivity
  have hb0 : ∀ ℓ, 0 ≤ b ℓ := fun ℓ ↦ (norm_nonneg _).trans (hb ℓ)
  have hbs : 0 ≤ (L.map b).sum := List.sum_nonneg fun x hx ↦ by
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hx; exact hb0 ℓ
  have hα0 : 0 ≤ α := (by positivity : 0 ≤ τ * (B + (L.map b).sum)).trans hα
  set c : ℂ := -Complex.I * τ
  have hc : ‖c‖ = τ := by simp [c, abs_of_nonneg hτ]
  set H : ℝ → Matrix (Config X) (Config X) ℂ := fun s ↦ (τ : ℂ) • ((L.map g).sum + v 0 s)
  have hstep : ∀ i < M, ∀ t ∈ Icc 0 h, (i : ℝ) * h + t ∈ Icc (0 : ℝ) 1 := by
    intro i hi t ht
    have h1 : ((i : ℝ) + 1) * h ≤ 1 := by
      rw [hh, mul_one_div, div_le_one hM0]; exact_mod_cast hi
    exact ⟨by have := ht.1; positivity, by linarith [ht.2]⟩
  -- one step
  have hseg : ∀ i < M, ∃ U, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S c₁ c₂) R
        ((3 * (P + P * P * (L.length + 1) + 1) + 2) * (K * c₂))
        ((3 * (P + P * P * (L.length + 1) + 1) + 2) * (K * c₂)) U ∧
      ∀ y : ℝ → EuclideanSpace ℂ (Config X),
        (∀ t ∈ Icc 0 h, HasDerivWithinAt y
          (-Complex.I • toEuclideanCLM (𝕜 := ℂ) (H (i * h + t)) (y t)) (Icc 0 h) t) →
        toEuclideanCLM (𝕜 := ℂ)
          (place E (Matrix.single z z 1) * place F (Matrix.single z' z' 1)) (y 0) = y 0 →
        ‖toEuclideanCLM (𝕜 := ℂ) U (y 0) - y h‖ ≤
          4 * ((2 * (α * (1 / 2) ^ P) + α * (P * (P + 1)) * (1 / 2) ^ P) * h) * ‖y 0‖ := by
    intro i hi
    have hi0 : (i : ℝ) * h ∈ Icc (0 : ℝ) 1 := by
      simpa using hstep i hi 0 ⟨le_rfl, hh0⟩
    let a : ℕ → Option Λ → Matrix (Config X) (Config X) ℂ := fun j o ↦ match o with
      | none => if j ≤ P then c • ((j ! : ℝ)⁻¹ • v j (i * h)) else 0
      | some ℓ => if j = 0 then c • g ℓ else 0
    have hreal : ∀ (T : Finset S) (r : ℝ) (Z : Matrix (Config X) (Config X) ℂ),
        Z ∈ supportedOperators X T → r • Z ∈ supportedOperators X T := fun T r Z hZ ↦ by
      rw [← Complex.coe_smul]; exact SMulMemClass.smul_mem _ hZ
    have hsum : ∀ j < P, ((none :: L.map some).map (a j)).sum =
        c • ((if j = 0 then (L.map g).sum else 0) + (j ! : ℝ)⁻¹ • v j (i * h)) := by
      intro j hj
      rw [List.map_cons, List.sum_cons, List.map_map]
      have h1 : (L.map (a j ∘ some)).sum = c • (if j = 0 then (L.map g).sum else 0) := by
        by_cases h0 : j = 0
        · simp only [Function.comp_def, a, h0, ite_true, List.smul_sum, List.map_map]
        · simp [Function.comp_def, a, h0]
      rw [h1, smul_add, add_comm]
      simp [a, hj.le]
    refine exists_segment_circuit c₁ c₂ hEF hER hFR z z'
      (D := fun o ↦ o.elim D₀ D) (L := none :: L.map some) (a := a)
      (b := fun o ↦ τ * o.elim B b) (α := α) (γ := γ) (ρ := α * (1 / 2) ^ P) ?_ ?_ ?_ ?_ hP ?_ ?_ hγ
      hh0 ?_ ?_ ?_ hE (by simpa using hF) ?_ hK' (H := fun t ↦ H (i * h + t)) ?_ ?_ ?_ |>.imp
        fun U hU ↦ by simpa using hU
    · rintro (_ | ℓ); exacts [h₀E, hDE ℓ]
    · rintro (_ | ℓ); exacts [h₀F, hDF ℓ]
    · rintro (_ | ℓ); exacts [h₀R, hDR ℓ]
    · rintro j (_ | ℓ)
      · simp only [a]
        split_ifs
        · exact SMulMemClass.smul_mem _ (hreal _ _ _ (hvs j _ hi0))
        · exact zero_mem _
      · simp only [a]
        split_ifs
        · exact SMulMemClass.smul_mem _ (hg ℓ)
        · exact zero_mem _
    · rintro (_ | ℓ)
      exacts [mul_nonneg hτ hB, mul_nonneg hτ (hb0 ℓ)]
    · refine le_trans (le_of_eq ?_) hα
      rw [List.map_cons, List.sum_cons, List.map_map, mul_add, ← List.sum_map_mul_left]
      rfl
    · rw [hh, mul_one_div, ← mul_div_assoc]; exact (div_le_one hM0).mpr hMγ
    · rw [hh, mul_one_div, ← mul_div_assoc, ← mul_div_assoc]; exact (div_le_one hM0).mpr hMα
    · rintro j (_ | ℓ)
      · simp only [a, Option.elim]
        split_ifs with hj
        · rw [norm_smul, hc, norm_smul, norm_inv, Real.norm_natCast, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hτ
          rw [inv_mul_le_iff₀ (by positivity)]
          exact (hvb j hj _ hi0).trans_eq (by ring)
        · rw [norm_zero]; positivity
      · have := hb0 ℓ
        simp only [a, Option.elim]
        split_ifs with hj
        · rw [norm_smul, hc, hj, pow_zero, mul_one]; gcongr; exact hb ℓ
        · rw [norm_zero]; positivity
    · rintro (_ | ℓ); exacts [h₀K, hK ℓ]
    · intro t ht
      have := hH _ (hstep i hi t ht)
      change ((τ : ℂ) • ((L.map g).sum + v 0 (i * h + t)))ᴴ = _
      rw [conjTranspose_smul, this.eq, Complex.star_def, Complex.conj_ofReal]
    · exact ((continuousOn_const.add ((hv.continuousOn 0).comp (by fun_prop) fun t ht ↦
        hstep i hi t ht)).const_smul (τ : ℂ))
    · intro t ht
      have e1 : generator (fun j ↦ ((none :: L.map some).map (a j)).sum) P t =
          c • ((L.map g).sum +
            ∑ j ∈ Finset.range P, t ^ j • (((j ! : ℝ)⁻¹) • v j (i * h))) := by
        rw [generator, Finset.sum_congr rfl fun j hj ↦ by rw [hsum j (Finset.mem_range.mp hj)]]
        simp only [smul_comm _ c, ← Finset.smul_sum, smul_add, Finset.sum_add_distrib]
        congr 2
        rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj])
          (fun h0 ↦ absurd (Finset.mem_range.mpr hP) h0)]
        simp
      have e2 : (-Complex.I) • H (i * h + t) = c • ((L.map g).sum + v 0 (i * h + t)) := by
        rw [smul_smul]
      have hst := hstep i hi t ht
      have h1 := Gevrey.norm_taylor_sub_le hv hB hγ hP (hvb P le_rfl) hi0.1 ht.1 hst.2
        (by
          have h2 : 4 * (γ * h) ≤ 1 := by
            rw [hh, mul_one_div, ← mul_div_assoc]; exact (div_le_one hM0).mpr hMγ
          have h3 := mul_le_mul_of_nonneg_left ht.2 hγ
          linarith)
      rw [e1, e2, ← smul_sub, add_sub_add_left_eq_sub, norm_smul, hc]
      calc _ ≤ τ * (B * (1 / 2) ^ P) := by gcongr
        _ = τ * B * (1 / 2) ^ P := by ring
        _ ≤ α * (1 / 2) ^ P := by
          gcongr
          exact le_trans (by gcongr; linarith) hα
  -- all steps
  set η := 4 * ((2 * (α * (1 / 2) ^ P) + α * (P * (P + 1)) * (1 / 2) ^ P) * h)
  set k := (3 * (P + P * P * (L.length + 1) + 1) + 2) * (K * c₂)
  have hall : ∀ i ≤ M, ∃ U, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S c₁ c₂) R
      (i * k) (i * k) U ∧ ∀ x : ℝ → EuclideanSpace ℂ (Config X),
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x
          (-Complex.I • toEuclideanCLM (𝕜 := ℂ) (H s) (x s)) (Icc 0 1) s) →
        (∀ s ∈ Icc (0 : ℝ) 1, toEuclideanCLM (𝕜 := ℂ)
          (place E (Matrix.single z z 1) * place F (Matrix.single z' z' 1)) (x s) = x s) →
        ‖toEuclideanCLM (𝕜 := ℂ) U (x 0) - x (i * h)‖ ≤ i * (η * ‖x 0‖) := by
    intro i hi
    induction i with
    | zero =>
      exact ⟨1, .one _ X _ _ _, fun x _ _ ↦ by simp⟩
    | succ i ih =>
      obtain ⟨U, hU, hUx⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨V, hV, hVx⟩ := hseg i hi
      refine ⟨V * U, (hV.mul hU).mono subset_rfl (by rw [Nat.succ_mul, add_comm])
        (by rw [Nat.succ_mul, add_comm]), fun x hx hQx ↦ ?_⟩
      have hi0 : (i : ℝ) * h ∈ Icc (0 : ℝ) 1 := by
        simpa using hstep i hi 0 ⟨le_rfl, hh0⟩
      have h1 := hUx x hx hQx
      have hsymm : ∀ s ∈ Icc (0 : ℝ) 1, (toEuclideanCLM (𝕜 := ℂ) (H s) :
          EuclideanSpace ℂ (Config X) →ₗ[ℂ] _).IsSymmetric := fun s hs ↦ by
        refine isSymmetric_toEuclideanLin_iff.mpr ?_
        change ((τ : ℂ) • ((L.map g).sum + v 0 s))ᴴ = _
        rw [conjTranspose_smul, (hH s hs).eq, Complex.star_def, Complex.conj_ofReal]
      have h2 := hVx (fun t ↦ x (i * h + t)) (fun t ht ↦ by
        have h3 := (hx _ (hstep i hi t ht)).scomp t
          (((hasDerivAt_id t).const_add ((i : ℝ) * h)).hasDerivWithinAt (s := Icc 0 h))
          fun u hu ↦ hstep i hi u hu
        rw [one_smul] at h3
        exact h3) (by simpa using hQx _ hi0)
      simp only [add_zero] at h2
      rw [LinearEvolution.norm_eq_of_selfAdjoint hsymm hx hi0] at h2
      have hVn : ∀ y, ‖toEuclideanCLM (𝕜 := ℂ) V y‖ ≤ ‖y‖ := fun y ↦ by
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) ?_)
        rw [l2_opNorm_toEuclideanCLM]
        cases isEmpty_or_nonempty (Config X)
        · rw [Subsingleton.elim V 0, norm_zero]; exact zero_le_one
        · exact (CStarRing.norm_of_mem_unitary hV.mem_unitaryGroup).le
      have e : toEuclideanCLM (𝕜 := ℂ) (V * U) (x 0) - x ((i + 1 : ℕ) * h) =
          toEuclideanCLM (𝕜 := ℂ) V (toEuclideanCLM (𝕜 := ℂ) U (x 0) - x (i * h)) +
            (toEuclideanCLM (𝕜 := ℂ) V (x (i * h)) - x (i * h + h)) := by
        rw [map_mul, map_sub, show ((i + 1 : ℕ) : ℝ) * h = i * h + h by push_cast; ring]
        change toEuclideanCLM (𝕜 := ℂ) V (toEuclideanCLM (𝕜 := ℂ) U (x 0)) - _ = _
        abel
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add ((hVn _).trans h1) h2).trans (le_of_eq ?_))
      push_cast; ring
  obtain ⟨U, hU, hUx⟩ := hall M le_rfl
  refine ⟨U, hU, fun x hx hQx ↦ ?_⟩
  have h1 := hUx x hx hQx
  have hMh : (M : ℝ) * h = 1 := by rw [hh]; field_simp
  rw [hMh] at h1
  refine h1.trans (le_of_eq ?_)
  calc _ = (M * h) * (4 * (α * (2 + P * (P + 1)) * (1 / 2) ^ P)) * ‖x 0‖ := by
        simp only [η]; ring
    _ = _ := by rw [hMh, one_mul]

end QuantumCircuit
