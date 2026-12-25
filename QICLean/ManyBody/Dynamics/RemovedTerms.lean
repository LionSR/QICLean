/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
import QICLean.ManyBody.Dynamics.DecayPropagation
import QICLean.ManyBody.Dynamics.TruncatedEvolution
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Removing the long-range terms of an interaction

The Heisenberg evolution of an interaction is compared with that of the interaction without some of
its terms. By Duhamel's formula the difference is a sum of commutators of the removed terms with the
evolution of the remaining interaction. A removed term that meets a region `D` around the support of
the observable is bounded by its norm; the others are bounded by the propagation bound of the
remaining interaction. If the removed terms at one site have a total norm at most `ε`, the
difference is at most `ε |t|` times a factor that does not depend on the size of the system.

## Main results

* `ManyBody.norm_heisenbergEvolution_sub_restrict_le_of_weight`: any commutator bound by weights of
  the sites.
* `ManyBody.norm_heisenbergEvolution_sub_restrict_le`: the propagation bound of a decay function.
* `ManyBody.norm_propagator_sub_restrict_le`: the propagator of a time-dependent interaction.
* `ManyBody.norm_conj_propagator_sub_le`: Duhamel's formula for two conjugations.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V}

/-- The removed terms, with weights of the sites in their supports. -/
private theorem sum_mul_sum_weight_le {p : κ → Prop} [DecidablePred p] {β : κ → ℝ} {ε : ℝ}
    (hε : ∀ y, ∑ k with y ∈ T k ∧ ¬ p k, β k ≤ ε) {w : V → ℝ} (hw0 : ∀ y, 0 ≤ w y) :
    ∑ k with ¬ p k, β k * ∑ y ∈ T k, w y ≤ ε * ∑ y, w y := by
  calc _ = ∑ y, (∑ k with y ∈ T k ∧ ¬ p k, β k) * w y := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm' fun k y ↦ by simp [and_comm]
    _ ≤ ∑ y, ε * w y := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_right (hε y) (hw0 y)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- A propagation bound on the regions disjoint from `D` as a bound by weights of the sites, for all
regions: a site of `D` has the weight `1`. -/
private theorem norm_commutator_le_sum_weight {G : SimpleGraph V} {F : ℕ∞ → ℝ}
    (hF : ∀ d, 0 ≤ F d) {S D T' : Finset V} {M B : Matrix (Config X) (Config X) ℂ} {a E : ℝ}
    (hE : 0 ≤ E) (hM : ‖M‖ ≤ a) (h : Disjoint D T' → ‖M * B - B * M‖ ≤
      2 * a * ‖B‖ * E * ∑ x ∈ S, ∑ y ∈ T', F (G.edist x y)) :
    ‖M * B - B * M‖ ≤
      2 * a * ‖B‖ * ∑ y ∈ T', if y ∈ D then 1 else E * ∑ x ∈ S, F (G.edist x y) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hM
  by_cases hD : Disjoint D T'
  · refine (h hD).trans_eq ?_
    rw [Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.disjoint_right.mp hD hy),
      ← Finset.mul_sum, Finset.sum_comm]
    ring
  · obtain ⟨y, hyD, hyT⟩ := Finset.not_disjoint_iff.mp hD
    have h1 : 1 ≤ ∑ y ∈ T', if y ∈ D then 1 else E * ∑ x ∈ S, F (G.edist x y) :=
      (ite_eq_left hyD).ge.trans (Finset.single_le_sum
        (f := fun y ↦ if y ∈ D then 1 else E * ∑ x ∈ S, F (G.edist x y)) (fun y _ ↦ by
          split_ifs
          exacts [zero_le_one, mul_nonneg hE (Finset.sum_nonneg fun _ _ ↦ hF _)]) hyT)
    calc _ ≤ 2 * ‖B‖ * ‖M‖ := norm_commutator_le _ _
      _ ≤ 2 * ‖B‖ * a := by gcongr
      _ = 2 * a * ‖B‖ * 1 := by ring
      _ ≤ _ := by gcongr

/-- The sum of the weights over all sites. -/
private theorem sum_weight_eq (G : SimpleGraph V) (F : ℕ∞ → ℝ) (S D : Finset V) (E : ℝ) :
    ∑ y, (if y ∈ D then 1 else E * ∑ x ∈ S, F (G.edist x y)) =
      D.card + E * ∑ x ∈ S, ∑ y ∈ Dᶜ, F (G.edist x y) := by
  rw [← Finset.sum_add_sum_compl D, Finset.sum_congr rfl fun y hy ↦ ite_eq_left hy,
    Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.mem_compl.mp hy), Finset.sum_const,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_comm]

/-- **Removing terms from an interaction, with weights of the sites.** Suppose that along the
evolution of the other terms the commutator of `A` with every removed term `h_k` is at most
`2 ‖A‖ ‖h_k‖ ∑_{y ∈ T k} w y`, and that the removed terms have a total norm at most `ε` at every
site. Then the two evolutions of `A` differ by at most `2 ‖A‖ ε |t| ∑_y w y`. -/
theorem norm_heisenbergEvolution_sub_restrict_le_of_weight (Φ : Interaction X T) (p : κ → Prop)
    [DecidablePred p] {ε : ℝ} (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (hε : ∀ y, ∑ k with y ∈ T k ∧ ¬ p k, ‖Φ.term k‖ ≤ ε) {w : V → ℝ} (hw0 : ∀ y, 0 ≤ w y)
    (A : Matrix (Config X) (Config X) ℂ) (t : ℝ)
    (hw : ∀ s ∈ Set.uIcc 0 t, ∀ k, ¬ p k →
      ‖heisenbergEvolution (Φ.restrict p).hamiltonian s A * Φ.term k -
        Φ.term k * heisenbergEvolution (Φ.restrict p).hamiltonian s A‖ ≤
      2 * ‖A‖ * ‖Φ.term k‖ * ∑ y ∈ T k, w y) :
    ‖heisenbergEvolution Φ.hamiltonian t A -
        heisenbergEvolution (Φ.restrict p).hamiltonian t A‖ ≤
      2 * ‖A‖ * ε * (∑ y, w y) * |t| := by
  have hdiff : (Φ.restrict p).hamiltonian - Φ.hamiltonian =
      ∑ k with ¬ p k, -Φ.term k := by
    rw [LocalInteraction.hamiltonian_restrict, LocalInteraction.hamiltonian,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ p, Finset.sum_neg_distrib]
    exact sub_add_cancel_left _ _
  rw [norm_sub_rev]
  refine (norm_heisenbergEvolution_sub_le_of_sum_commutator_bound _ _
    (Interaction.isHermitian_hamiltonian hHerm) hdiff A t
    (fun k ↦ 2 * ‖A‖ * (‖Φ.term k‖ * ∑ y ∈ T k, w y)) fun k hk s hs ↦ ?_).trans ?_
  · rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_sub', norm_neg, ← mul_assoc (2 * ‖A‖)]
    exact hw s hs k (Finset.mem_filter.mp hk).2
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
  rw [← Finset.mul_sum, mul_assoc (2 * ‖A‖)]
  exact mul_le_mul_of_nonneg_left (sum_mul_sum_weight_le hε hw0) (by positivity)

/-- **Removing terms from an interaction.** Let the terms without the property `p` have a total norm
at most `ε` at every site, and let the interaction of the other terms have an `F`-decay bound `b`.
For `A` supported on `S ⊆ D`, the two evolutions of `A` differ by at most
`2 ‖A‖ ε |t| (|D| + C⁻¹ (e^{2bC|t|} - 1) ∑_{x ∈ S} ∑_{y ∉ D} F(d(x, y)))`. -/
theorem norm_heisenbergEvolution_sub_restrict_le (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ : Interaction X T) (p : κ → Prop)
    [DecidablePred p] {b ε : ℝ} (hb0 : 0 ≤ b) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (hb : HasDecayBound G T (fun k ↦ ‖(Φ.restrict p).term k‖) F b)
    (hε : ∀ y, ∑ k with y ∈ T k ∧ ¬ p k, ‖Φ.term k‖ ≤ ε) {S D : Finset V} (hSD : S ⊆ D)
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X S) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A -
        heisenbergEvolution (Φ.restrict p).hamiltonian t A‖ ≤
      2 * ‖A‖ * ε * (D.card + (Real.exp (2 * b * C * |t|) - 1) / C *
        ∑ x ∈ S, ∑ y ∈ Dᶜ, F (G.edist x y)) * |t| := by
  set E := (Real.exp (2 * b * C * |t|) - 1) / C with hE
  have hE0 : 0 ≤ E :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hC.le
  have hrH (k : κ) : ((Φ.restrict p).term k).IsHermitian :=
    LocalInteraction.forall_restrict_term isHermitian_zero (hHerm k)
  rw [← sum_weight_eq]
  refine norm_heisenbergEvolution_sub_restrict_le_of_weight Φ p hHerm hε (fun y ↦ ?_) A t
    fun s hs k _ ↦ norm_commutator_le_sum_weight hF.nonneg hE0
      (norm_heisenbergEvolution (Interaction.isHermitian_hamiltonian hrH) s A).le fun hD ↦ ?_
  · split_ifs
    exacts [zero_le_one, mul_nonneg hE0 (Finset.sum_nonneg fun _ _ ↦ hF.nonneg _)]
  have hst : |s| ≤ |t| := by simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc hs
  refine (norm_commutator_heisenbergEvolution_le G hF hC (Φ.restrict p) hrH hb
    (hD.mono_left hSD) hA (Φ.mem k) s).trans ?_
  have h2 : 0 ≤ ∑ x ∈ S, ∑ y ∈ T k, F (G.edist x y) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hF.nonneg _
  rw [hE]
  gcongr

/-! ### Time-dependent interactions -/

/-- **The propagator between two times.** For the propagator `U` of `G`, the function
`r ↦ U(s + r (t - s)) W` solves the equation of the generator `(t - s) G(s + r (t - s))`. -/
theorem hasDerivWithinAt_propagator_between {n : Type*} [Fintype n]
    {H U : ℝ → Matrix n n ℂ} (W : Matrix n n ℂ) {s t : ℝ}
    (hmaps : Set.MapsTo (fun r : ℝ ↦ s + r * (t - s)) (Set.Icc 0 1) (Set.Icc 0 1))
    (hU : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • (H r * U r)) (Set.Icc 0 1) r) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r ↦ U (s + r * (t - s)) * W)
      (Complex.I • ((t - s) • H (s + r * (t - s)) * (U (s + r * (t - s)) * W)))
      (Set.Icc 0 1) r := by
  classical
  have h1 : HasDerivWithinAt (fun r : ℝ ↦ s + r * (t - s)) (t - s) (Set.Icc 0 1) r := by
    simpa using (((hasDerivAt_id r).mul_const (t - s)).const_add s).hasDerivWithinAt
  refine ((HasDerivWithinAt.scomp r (hU _ (hmaps hr)) h1 hmaps).mul_const W).congr_deriv ?_
  simp only [smul_mul_assoc, mul_assoc, smul_comm (t - s) Complex.I]

/-- **The propagation bound between two times**, for `(W(t) W(s)ᴴ)ᴴ A W(t) W(s)ᴴ`. -/
private theorem norm_commutator_propagator_between_le (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ : ℝ → Interaction X T) (β : κ → ℝ) {b : ℝ}
    (hHerm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1))
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) (hb : HasDecayBound G T β F b)
    {W : ℝ → Matrix (Config X) (Config X) ℂ} (hW0 : W 0 = 1)
    (hW : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt W (Complex.I • ((Φ t).hamiltonian * W t)) (Set.Icc 0 1) t) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {Y Z : Finset V} (hYZ : Disjoint Y Z) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X Y) (hB : B ∈ supportedOperators X Z) :
    ‖(W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ) * B - B * ((W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ))‖ ≤
      2 * ‖A‖ * ‖B‖ * ((Real.exp (2 * b * C) - 1) / C) *
        ∑ x ∈ Y, ∑ y ∈ Z, F (G.edist x y) := by
  have hmaps : Set.MapsTo (fun r : ℝ ↦ s + r * (t - s)) (Set.Icc 0 1)
      (Set.Icc 0 1) := fun r hr ↦ by
    have h1 := mul_nonneg hr.1 ht.1
    have h2 := mul_nonneg (sub_nonneg.mpr hr.2) hs.1
    have h3 := mul_le_mul_of_nonneg_left ht.2 hr.1
    have h4 := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hr.2)
    constructor <;> linarith
  have hts : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hWs : W s * (W s)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem
      (MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
        (fun s hs ↦ Interaction.isHermitian_hamiltonian (hHerm s hs)) hW0 hW hs)
  have h := norm_commutator_propagator_le G hF hC
    (fun r ↦ (t - s) • Φ (s + r * (t - s))) β (b := b)
    (fun r hr k ↦ LocalInteraction.isHermitian_smul_term _ (hHerm _ (hmaps hr) k))
    (fun k ↦ ((hcont k).comp (by fun_prop) hmaps).const_smul (t - s))
    (fun r hr k ↦ by
      rw [LocalInteraction.norm_smul_term]
      exact (mul_le_of_le_one_left (norm_nonneg _) hts).trans (hβ _ (hmaps hr) k)) hb
    (fun r ↦ W (s + r * (t - s)) * (W s)ᴴ) (by simpa using hWs)
    (fun r hr ↦ by
      rw [LocalInteraction.hamiltonian_smul]
      exact hasDerivWithinAt_propagator_between _ hmaps hW hr) hYZ hA hB
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [one_mul, add_sub_cancel, mul_one] using h

/-- The derivative of `W M Wᴴ` along the propagator `W` of `H`. -/
private theorem hasDerivWithinAt_mul_mul_conjTranspose {n : Type*} [Fintype n]
    {H W : ℝ → Matrix n n ℂ} {I : Set ℝ} {s : ℝ} (hH : (H s).IsHermitian)
    (hW : HasDerivWithinAt W (Complex.I • (H s * W s)) I s) (M : Matrix n n ℂ) :
    HasDerivWithinAt (fun s ↦ W s * M * (W s)ᴴ)
      (Complex.I • (H s * (W s * M * (W s)ᴴ) - W s * M * (W s)ᴴ * H s)) I s := by
  classical
  have h1 : HasDerivWithinAt (fun r ↦ (W r)ᴴ) (Complex.I • (H s * W s))ᴴ I s := by
    simpa only [star_eq_conjTranspose] using hW.star
  refine ((hW.mul_const M).mul h1).congr_deriv ?_
  simp only [conjTranspose_smul, conjTranspose_mul, hH.eq, Complex.star_def, Complex.conj_I,
    smul_mul_assoc, mul_smul_comm, neg_smul, mul_assoc, smul_sub, mul_neg, ← sub_eq_add_neg]

/-- **Duhamel's formula for two conjugations.** The conjugations of `A` with the propagators `U` and
`W` of `G` and `H` differ by at most the largest commutator of `G - H` with
`(W(t) W(s)ᴴ)ᴴ A W(t) W(s)ᴴ`. -/
theorem norm_conj_propagator_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {G H U W : ℝ → Matrix n n ℂ} (hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, (G s).IsHermitian)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian) (hU0 : U 0 = 1) (hW0 : W 0 = 1)
    (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • (G s * U s)) (Set.Icc 0 1) s)
    (hW : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt W (Complex.I • (H s * W s)) (Set.Icc 0 1) s) (A : Matrix n n ℂ) {t B : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ) * (G s - H s) -
        (G s - H s) * ((W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ))‖ ≤ B) :
    ‖(U t)ᴴ * A * U t - (W t)ᴴ * A * W t‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t ht)
  have hWt : W t * (W t)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem
      (MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc hH hW0 hW ht)
  set M := (W t)ᴴ * A * W t with hM
  have hK (s : ℝ) : (W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ) = W s * M * (W s)ᴴ := by
    simp only [hM, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [hK] at hB
  have hsub : Set.Icc 0 t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right ht.2
  have h := norm_sub_le_integral_of_hasDerivWithinAt_Icc
    (f := fun s ↦ (U s)ᴴ * (W s * M * (W s)ᴴ) * U s) (φ := fun _ ↦ B)
    (fun s hs ↦ (MatrixEvolution.hasDerivWithinAt_conjTranspose_mul_mul (hG s (hsub hs))
      (hU s (hsub hs)) (hasDerivWithinAt_mul_mul_conjTranspose (hH s (hsub hs)) (hW s (hsub hs)) M)
      (hU s (hsub hs))).mono hsub) continuous_const (fun s hs ↦ ?_) (Set.right_mem_Icc.mpr ht.1)
  · have h1 : (U t)ᴴ * (W t * M * (W t)ᴴ) * U t = (U t)ᴴ * A * U t := by
      rw [← hK, hWt, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have h0 : (U 0)ᴴ * (W 0 * M * (W 0)ᴴ) * U 0 = M := by simp [hU0, hW0]
    rw [h1, h0, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact h.trans (mul_le_of_le_one_left hB0 ht.2)
  · have hUu := MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU0 hU (hsub hs)
    rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq hUu hUu, ← smul_add, norm_smul,
      Complex.norm_I, one_mul]
    refine le_of_eq_of_le (congrArg norm ?_) (hB s (hsub hs))
    noncomm_ring

/-- **Removing terms from a time-dependent interaction.** Let `β k` bound the norms of the terms at
the times in `[0, 1]`. Let the terms without the property `p` have a total weight `β` at most `ε` at
every site, and let the other terms have an `F`-decay bound `b`. For `A` supported on `S`, the
conjugations of `A` with the propagators `U` and `W` of the two interactions differ by at most
`2 ‖A‖ ε (|S| + C⁻¹ (e^{2bC} - 1) ∑_{x ∈ S} ∑_{y ∉ S} F(d(x, y)))`. -/
theorem norm_propagator_sub_restrict_le (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ : ℝ → Interaction X T) (β : κ → ℝ)
    (p : κ → Prop) [DecidablePred p] {b ε : ℝ} (hb0 : 0 ≤ b)
    (hHerm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1))
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k)
    (hb : HasDecayBound G T (fun k ↦ if p k then β k else 0) F b)
    (hε : ∀ y, ∑ k with y ∈ T k ∧ ¬ p k, β k ≤ ε)
    {U W : ℝ → Matrix (Config X) (Config X) ℂ} (hU0 : U 0 = 1) (hW0 : W 0 = 1)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t)
    (hW : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt W
      (Complex.I • (((Φ t).restrict p).hamiltonian * W t)) (Set.Icc 0 1) t)
    {S : Finset V} {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X S) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - (W t)ᴴ * A * W t‖ ≤
      2 * ‖A‖ * ε * (S.card + (Real.exp (2 * b * C) - 1) / C *
        ∑ x ∈ S, ∑ y ∈ Sᶜ, F (G.edist x y)) := by
  set E := (Real.exp (2 * b * C) - 1) / C with hE
  have hE0 : 0 ≤ E := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hC.le
  have hrH (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (k : κ) : (((Φ s).restrict p).term k).IsHermitian :=
    LocalInteraction.isHermitian_restrict_term (hHerm s hs k)
  have hrc (k : κ) : ContinuousOn (fun t ↦ ((Φ t).restrict p).term k) (Set.Icc 0 1) := by
    by_cases hk : p k
    · simpa [hk] using hcont k
    · simpa [hk] using continuousOn_const
  have hrβ (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (k : κ) :
      ‖((Φ s).restrict p).term k‖ ≤ if p k then β k else 0 := by
    by_cases hk : p k
    · simpa [hk] using hβ s hs k
    · simp [hk]
  have hWu {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :=
    MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
      (fun s hs ↦ Interaction.isHermitian_hamiltonian (hrH s hs)) hW0 hW hs
  -- the observable, evolved by the truncated propagator from the time `s` to the time `t`
  set K : ℝ → Matrix (Config X) (Config X) ℂ :=
    fun s ↦ (W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ) with hK
  have hKn {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) : ‖K s‖ ≤ ‖A‖ := by
    have h1 : W t * (W s)ᴴ ∈ unitaryGroup (Config X) ℂ :=
      mul_mem (hWu ht) (Unitary.star_mem (hWu hs))
    rw [hK, MatrixEvolution.norm_conjTranspose_mul_mul_eq h1 h1]
  have hKcomm {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) (k : κ) :
      ‖K s * (Φ s).term k - (Φ s).term k * K s‖ ≤ 2 * ‖A‖ * ‖(Φ s).term k‖ *
        ∑ y ∈ T k, if y ∈ S then 1 else E * ∑ x ∈ S, F (G.edist x y) := by
    refine norm_commutator_le_sum_weight hF.nonneg hE0 (hKn hs) fun hD ↦ ?_
    exact norm_commutator_propagator_between_le G hF hC (fun s ↦ (Φ s).restrict p) _ hrH
      hrc hrβ hb hW0 hW hs ht hD hA ((Φ s).mem k)
  -- Duhamel's formula
  have hdiff (s : ℝ) : (Φ s).hamiltonian - ((Φ s).restrict p).hamiltonian =
      ∑ k with ¬ p k, (Φ s).term k := by
    rw [LocalInteraction.hamiltonian_restrict, LocalInteraction.hamiltonian,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ p]
    exact add_sub_cancel_left _ _
  refine norm_conj_propagator_sub_le
    (fun s hs ↦ Interaction.isHermitian_hamiltonian (hHerm s hs))
    (fun s hs ↦ Interaction.isHermitian_hamiltonian (hrH s hs)) hU0 hW0 hU hW A ht fun s hs ↦ ?_
  change ‖K s * _ - _ * K s‖ ≤ _
  rw [hdiff, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← sum_weight_eq]
  refine (norm_sum_le_of_le _ fun k _ ↦ hKcomm hs k).trans ?_
  have hw0 (y : V) : 0 ≤ if y ∈ S then 1 else E * ∑ x ∈ S, F (G.edist x y) := by
    split_ifs
    exacts [zero_le_one, mul_nonneg hE0 (Finset.sum_nonneg fun _ _ ↦ hF.nonneg _)]
  calc _ ≤ ∑ k with ¬ p k, 2 * ‖A‖ * (β k *
        ∑ y ∈ T k, if y ∈ S then 1 else E * ∑ x ∈ S, F (G.edist x y)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [mul_assoc (2 * ‖A‖)]
        gcongr
        · exact Finset.sum_nonneg fun y _ ↦ hw0 y
        · exact hβ s hs k
    _ ≤ 2 * ‖A‖ * (ε * _) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_mul_sum_weight_le hε hw0) (by positivity)
    _ = _ := by ring

end ManyBody
