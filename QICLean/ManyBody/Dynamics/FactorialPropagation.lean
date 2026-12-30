/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CommutatorRecursion
public import Mathlib.Combinatorics.SimpleGraph.Metric
import QICLean.Algebra.Combinatorics.GateIncidence
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Factorial decay of local influence

Iterate the local commutator equation only until a chain of overlapping
supports could first reach the perturbed region. At the last step use the
isometry of both evolutions. This keeps the time simplex factor `1 / m!`
without an exponential remainder or the size of a distant boundary.

The same argument controls a commutator and the difference between evolutions
whose generators agree locally. In the latter case the perturbation can have
arbitrarily large norm.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V n κ : Type*} [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype κ]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} {T : κ → Finset V}

namespace LocalInteraction

/-- Sum of the products of term norms over chains of `m` overlapping
interaction supports, starting at a support that meets `S`. -/
noncomputable def chainWeight (Φ : LocalInteraction 𝓡 T) : ℕ → Finset V → ℝ
  | 0, _ => 1
  | m + 1, S => ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ Disjoint (T j) S),
      ‖Φ.term j‖ * chainWeight Φ m (T j)

/-- Time reversal leaves every chain weight unchanged. -/
@[simp] theorem chainWeight_neg (Φ : LocalInteraction 𝓡 T) (m : ℕ) (S : Finset V) :
    (-Φ).chainWeight m S = Φ.chainWeight m S := by
  induction m generalizing S with
  | zero => rfl
  | succ m ih => simp only [chainWeight, neg_term, norm_neg, ih]

/-- Only the first step depends on the number of sites of `S`. -/
theorem chainWeight_succ_le (Φ : LocalInteraction 𝓡 T) (v : ℕ) (hv : ∀ j, (T j).card ≤ v)
    {b : ℝ} (hb : 0 ≤ b)
    (hbudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b)
    (m : ℕ) (S : Finset V) :
    Φ.chainWeight (m + 1) S ≤ b * S.card * (b * v) ^ m := by
  have hrow (Z : Finset V) := Finset.sum_filter_not_disjoint_le T
    (fun j ↦ norm_nonneg (Φ.term j)) hbudget Z
  induction m generalizing S with
  | zero => simpa [chainWeight] using hrow S
  | succ m ih =>
    rw [chainWeight]
    calc
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ Disjoint (T j) S),
            ‖Φ.term j‖ * (b * v) ^ (m + 1) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          ((ih (T j)).trans ?_) (norm_nonneg _)
        rw [pow_succ']
        gcongr
        exact hv j
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hrow S) (by positivity)

end LocalInteraction

private theorem heisenberg_mul (H A B : Matrix n n ℂ) (t : ℝ) :
    heisenbergEvolution H t (A * B) = heisenbergEvolution H t A * heisenbergEvolution H t B := by
  simp only [heisenbergEvolution, mul_assoc]
  rw [← mul_assoc (hermitianUnitaryPath H (-t)), SpectralFilter.hermitianUnitaryPath_neg_mul,
    one_mul]

private theorem hasDerivAt_of_local_generator {H A J : Matrix n n ℂ}
    (hJ : H * A - A * H = J * A - A * J) (s : ℝ) :
    HasDerivAt (fun t ↦ heisenbergEvolution H t A)
      (Complex.I • (heisenbergEvolution H s J * heisenbergEvolution H s A -
        heisenbergEvolution H s A * heisenbergEvolution H s J)) s := by
  rw [← heisenberg_mul, ← heisenberg_mul]
  refine (hasDerivAt_heisenbergEvolution_commutator H A s).congr_deriv ?_
  rw [hJ]
  simp only [heisenbergEvolution, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]

private theorem norm_le_integral_of_local_generator
    {H J : Matrix n n ℂ} (hH : H.IsHermitian) (hJ : J.IsHermitian)
    {C F P : ℝ → Matrix n n ℂ} (hC : C 0 = 0)
    (hd : ∀ s, HasDerivAt C
      (Complex.I • (heisenbergEvolution H s J * C s - C s * heisenbergEvolution H s J) +
        Complex.I • (F s * P s - P s * F s)) s)
    {a t : ℝ} (ha : ∀ s, ‖P s‖ = a) (ht : 0 ≤ t)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hF : ∀ s ∈ Set.Icc 0 t, ‖F s‖ ≤ φ s) :
    ‖C t‖ ≤ 2 * a * ∫ s in (0 : ℝ)..t, φ s := by
  have h := MatrixEvolution.norm_le_of_hasDerivWithinAt_commutator_add
    (G := fun s ↦ -heisenbergEvolution H s J) (C := C)
    (r := fun s ↦ Complex.I • (F s * P s - P s * F s)) (φ := fun s ↦ 2 * a * φ s)
    ((continuous_heisenbergEvolution H J).neg.continuousOn)
    (fun s _ ↦ by
      rw [heisenbergEvolution, ← SpectralFilter.hermitianUnitaryPath_conjTranspose hH]
      exact (isHermitian_mul_mul_conjTranspose _ hJ).neg)
    (fun s _ ↦ by simpa only [mul_neg, neg_mul, neg_sub_neg] using (hd s).hasDerivWithinAt)
    (continuous_const.mul hφ) (fun s hs ↦ by
      rw [norm_smul, Complex.norm_I, one_mul, ← ha s]
      exact (norm_commutator_le _ _).trans (mul_le_mul_of_nonneg_left (hF s hs) (by positivity)))
    (Set.right_mem_Icc.mpr ht)
  simpa only [hC, norm_zero, zero_add, intervalIntegral.integral_const_mul] using h

/-- In the local generator equation a step from `S` can only visit a term meeting `S`.
The last step uses the uniform norm bound, even for an arbitrarily large perturbation. -/
private theorem norm_le_chainWeight_of_local_bound [IsLocalNet 𝓡]
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
    (R : ℕ) (hDiam : ∀ j, ∀ x ∈ T j, ∀ y ∈ T j, G.edist x y ≤ R)
    (Y : Finset V) (F : ℝ → Matrix n n ℂ → Matrix n n ℂ)
    (hsum : ∀ s (D : Finset κ), F s (∑ j ∈ D, Φ.term j) = ∑ j ∈ D, F s (Φ.term j))
    (C : ℝ) (h0 : ∀ t A, ‖F t A‖ ≤ C * ‖A‖)
    (hstep : ∀ (S : Finset V) (A J : Matrix n n ℂ), A ∈ 𝓡 S → Disjoint S Y → J.IsHermitian →
      Φ.hamiltonian * A - A * Φ.hamiltonian = J * A - A * J →
      ∀ t : ℝ, 0 ≤ t → ∀ φ : ℝ → ℝ, Continuous φ →
      (∀ s ∈ Set.Icc 0 t, ‖F s J‖ ≤ φ s) → ‖F t A‖ ≤ 2 * ‖A‖ * ∫ s in (0 : ℝ)..t, φ s)
    (m : ℕ) (S : Finset V) {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S)
    (hd : ∀ x ∈ S, ∀ y ∈ Y, ∀ i < m, (↑(i * R) : ℕ∞) < G.edist x y)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖F t A‖ ≤ C * ‖A‖ * Φ.chainWeight m S * ((2 * t) ^ m / m.factorial) := by
  induction m generalizing A S t with
  | zero => simpa [LocalInteraction.chainWeight] using h0 t A
  | succ m ih =>
    let D := Finset.univ.filter (fun j ↦ ¬ Disjoint (T j) S)
    let J := ∑ j ∈ D, Φ.term j
    have hSY : Disjoint S Y := by
      refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
      simpa using hd x hx x hy 0 (Nat.succ_pos _)
    have hJ : J.IsHermitian := (isSelfAdjoint_sum _ fun j _ ↦ (hHerm j).isSelfAdjoint).isHermitian
    have hcomm : Φ.hamiltonian * A - A * Φ.hamiltonian = J * A - A * J := by
      simp only [LocalInteraction.hamiltonian, J, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      unfold D
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rw [(IsLocalNet.commute_of_disjoint h (Φ.mem j) hA).eq, sub_self]
      · rfl
    let c := C * Φ.chainWeight (m + 1) S * 2 ^ m / (m.factorial : ℝ)
    refine (hstep S A J hA hSY hJ hcomm t ht (fun s ↦ c * s ^ m) (by fun_prop) ?_).trans_eq ?_
    · intro s hs
      rw [show J = ∑ j ∈ D, Φ.term j from rfl, hsum]
      refine (norm_sum_le _ _).trans ?_
      dsimp only [c]
      rw [LocalInteraction.chainWeight, Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
        Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨x, hxj, hx⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj).2
      refine (ih (T j) (Φ.mem j) ?_ s hs.1).trans_eq (by rw [mul_pow]; ring)
      intro z hz y hy i hi
      by_contra! h
      have hxy := (G.edist_triangle (u := x) (v := z) (w := y)).trans
        (add_le_add (hDiam j x hxj z hz) h)
      apply (hd x hx y hy (i + 1) (Nat.succ_lt_succ hi)).not_ge
      simpa only [Nat.succ_mul, Nat.cast_add, add_comm] using hxy
    · rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
        sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow, pow_succ (2 : ℝ)]
      simp only [c, div_eq_mul_inv, _root_.mul_inv_rev]
      ring

private theorem norm_sub_le_chainWeight_nonneg [IsLocalNet 𝓡]
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
    (R : ℕ) (hDiam : ∀ j, ∀ x ∈ T j, ∀ y ∈ T j, G.edist x y ≤ R)
    {K : Matrix n n ℂ} (hK : K.IsHermitian) (Y : Finset V)
    (hagree : ∀ Z : Finset V, Disjoint Z Y → ∀ M ∈ 𝓡 Z, Commute (K - Φ.hamiltonian) M)
    (m : ℕ) (S : Finset V) {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S)
    (hd : ∀ x ∈ S, ∀ y ∈ Y, ∀ i < m, (↑(i * R) : ℕ∞) < G.edist x y)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖heisenbergEvolution Φ.hamiltonian t A - heisenbergEvolution K t A‖ ≤
      2 * ‖A‖ * Φ.chainWeight m S * ((2 * t) ^ m / m.factorial) := by
  have hH := LocalInteraction.isHermitian_hamiltonian hHerm
  refine norm_le_chainWeight_of_local_bound G Φ hHerm R hDiam Y
    (fun s M ↦ heisenbergEvolution Φ.hamiltonian s M - heisenbergEvolution K s M)
    ?_ 2 ?_ ?_ m S hA hd t ht
  · intro s D
    simp only [heisenbergEvolution, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  · intro s M
    exact (norm_sub_le _ _).trans_eq (by rw [norm_heisenbergEvolution hH,
      norm_heisenbergEvolution hK, two_mul])
  · intro Z M J hM hZY hJ hcomm u hu φ hφ hF
    have hcomm' : K * M - M * K = J * M - M * J := by
      have he := (hagree Z hZY M hM).eq
      rw [sub_mul, mul_sub] at he
      rw [← hcomm]
      rw [← sub_eq_zero]
      calc
        _ = (K * M - Φ.hamiltonian * M) - (M * K - M * Φ.hamiltonian) := by abel
        _ = 0 := sub_eq_zero.mpr he
    refine norm_le_integral_of_local_generator hH hJ
      (C := fun s ↦ heisenbergEvolution Φ.hamiltonian s M - heisenbergEvolution K s M)
      (F := fun s ↦ heisenbergEvolution Φ.hamiltonian s J - heisenbergEvolution K s J)
      (P := fun s ↦ heisenbergEvolution K s M)
      (by simp [heisenbergEvolution]) ?_ (fun s ↦ norm_heisenbergEvolution hK s M) hu hφ hF
    intro s
    refine ((hasDerivAt_of_local_generator hcomm s).sub
      (hasDerivAt_of_local_generator hcomm' s)).congr_deriv ?_
    rw [← smul_sub, ← smul_add]
    congr 1
    noncomm_ring

private theorem norm_commutator_le_chainWeight_nonneg [IsObservableNet 𝓡 𝓕]
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
    (R : ℕ) (hDiam : ∀ j, ∀ x ∈ T j, ∀ y ∈ T j, G.edist x y ≤ R)
    (Y : Finset V) {B : Matrix n n ℂ} (hB : B ∈ 𝓕 Y)
    (m : ℕ) (S : Finset V) {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S)
    (hd : ∀ x ∈ S, ∀ y ∈ Y, ∀ i < m, (↑(i * R) : ℕ∞) < G.edist x y)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * ‖B‖ * ‖A‖ * Φ.chainWeight m S * ((2 * t) ^ m / m.factorial) := by
  have hH := LocalInteraction.isHermitian_hamiltonian hHerm
  let E := heisenbergEvolution Φ.hamiltonian
  refine norm_le_chainWeight_of_local_bound G Φ hHerm R hDiam Y
    (fun s M ↦ E s M * B - B * E s M) ?_ (2 * ‖B‖) ?_ ?_ m S hA hd t ht
  · intro s D
    simp only [E, heisenbergEvolution, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  · intro s M
    simpa only [E, norm_heisenbergEvolution hH] using norm_commutator_le (E s M) B
  · intro Z M J hM hZY hJ hcomm u hu φ hφ hF
    refine norm_le_integral_of_local_generator hH hJ (C := fun s ↦ E s M * B - B * E s M)
      (F := fun s ↦ E s J * B - B * E s J) (P := fun s ↦ E s M)
      (by simp [E, heisenbergEvolution, (IsObservableNet.commute_field hZY hM hB).eq])
      ?_ (fun s ↦ norm_heisenbergEvolution hH s M) hu hφ hF
    intro s
    have h := hasDerivAt_of_local_generator hcomm s
    refine ((h.mul_const B).sub (h.const_mul B)).congr_deriv ?_
    simp only [E, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_add]
    congr 1
    noncomm_ring

omit [DecidableEq V] in
private theorem separated_steps {G : SimpleGraph V} {m R : ℕ} {S Y : Finset V}
    (hd : ∀ x ∈ S, ∀ y ∈ Y, (↑(m * R) : ℕ∞) < G.edist x y) :
    ∀ x ∈ S, ∀ y ∈ Y, ∀ i < m + 1, (↑(i * R) : ℕ∞) < G.edist x y :=
  fun x hx y hy _ hi ↦ lt_of_le_of_lt
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp hi))) (hd x hx y hy)

/-- **Local stability under a distant perturbation.** The generators need only have
the same commutators on observables disjoint from `Y`. At distance greater than
`m R`, disagreement has order at least `m + 1` in time, with the factorial from
the time-ordered simplex. No bound on the norm of the perturbation is needed. -/
theorem norm_heisenbergEvolution_sub_le_chainWeight [IsLocalNet 𝓡]
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
    (R : ℕ) (hDiam : ∀ j, ∀ x ∈ T j, ∀ y ∈ T j, G.edist x y ≤ R)
    {K : Matrix n n ℂ} (hK : K.IsHermitian) (Y : Finset V)
    (hagree : ∀ Z : Finset V, Disjoint Z Y → ∀ M ∈ 𝓡 Z, Commute (K - Φ.hamiltonian) M)
    (m : ℕ) (S : Finset V) {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S)
    (hd : ∀ x ∈ S, ∀ y ∈ Y, (↑(m * R) : ℕ∞) < G.edist x y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A - heisenbergEvolution K t A‖ ≤
      2 * ‖A‖ * Φ.chainWeight (m + 1) S * ((2 * |t|) ^ (m + 1) / (m + 1).factorial) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact norm_sub_le_chainWeight_nonneg G Φ hHerm R hDiam hK Y hagree _ S hA
      (separated_steps hd) t ht
  · have h := norm_sub_le_chainWeight_nonneg G (-Φ) (fun j ↦ (hHerm j).neg)
      R hDiam hK.neg Y (fun Z hZ M hM ↦ by
        rw [LocalInteraction.hamiltonian_neg, neg_sub_neg, ← neg_sub]
        exact (hagree Z hZ M hM).neg_left) _ S hA (separated_steps hd) (-t) (neg_nonneg.mpr ht.le)
    simpa only [LocalInteraction.chainWeight_neg, LocalInteraction.hamiltonian_neg,
      heisenbergEvolution_def, abs_of_neg ht, smul_neg, neg_smul, neg_neg] using h

/-- **Factorial Lieb–Robinson bound.** Keep the exact weight of the first
`m + 1` overlapping interaction supports. No sum over the distant support is needed. -/
theorem norm_heisenberg_commutator_le_chainWeight [IsObservableNet 𝓡 𝓕]
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
    (R : ℕ) (hDiam : ∀ j, ∀ x ∈ T j, ∀ y ∈ T j, G.edist x y ≤ R)
    (Y : Finset V) {B : Matrix n n ℂ} (hB : B ∈ 𝓕 Y)
    (m : ℕ) (S : Finset V) {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S)
    (hd : ∀ x ∈ S, ∀ y ∈ Y, (↑(m * R) : ℕ∞) < G.edist x y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * ‖B‖ * ‖A‖ * Φ.chainWeight (m + 1) S * ((2 * |t|) ^ (m + 1) / (m + 1).factorial) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact norm_commutator_le_chainWeight_nonneg G Φ hHerm R hDiam Y hB _ S hA
      (separated_steps hd) t ht
  · have h := norm_commutator_le_chainWeight_nonneg G (-Φ) (fun j ↦ (hHerm j).neg)
      R hDiam Y hB _ S hA (separated_steps hd) (-t) (neg_nonneg.mpr ht.le)
    simpa only [LocalInteraction.chainWeight_neg, LocalInteraction.hamiltonian_neg,
      heisenbergEvolution_def, abs_of_neg ht, smul_neg, neg_smul, neg_neg] using h

/-- With a budget per site and a bound on the number of sites in a term,
the factorial commutator estimate is independent of the total volume. -/
theorem norm_heisenberg_commutator_le_factorial [IsObservableNet 𝓡 𝓕]
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
    (R : ℕ) (hDiam : ∀ j, ∀ x ∈ T j, ∀ y ∈ T j, G.edist x y ≤ R)
    (v : ℕ) (hv : ∀ j, (T j).card ≤ v) (b : ℝ)
    (hbudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b)
    (Y : Finset V) {B : Matrix n n ℂ} (hB : B ∈ 𝓕 Y)
    (m : ℕ) (S : Finset V) {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S)
    (hd : ∀ x ∈ S, ∀ y ∈ Y, (↑(m * R) : ℕ∞) < G.edist x y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * ‖B‖ * ‖A‖ * (|b| * S.card * (|b| * v) ^ m) *
        ((2 * |t|) ^ (m + 1) / (m + 1).factorial) := by
  refine (norm_heisenberg_commutator_le_chainWeight G Φ hHerm R hDiam Y hB m S hA hd t).trans ?_
  gcongr
  exact Φ.chainWeight_succ_le v hv (abs_nonneg b) (fun x ↦ (hbudget x).trans (le_abs_self _)) m S

/-- **Spatial truncation without a boundary factor.** Keep only terms contained in
`L`, which contains the ball of radius `(m + 1) R` around the observable. Neither
the number nor the total norm of terms crossing the boundary enters the estimate. -/
theorem norm_heisenbergEvolution_sub_spatial_truncation_le_factorial [IsLocalNet 𝓡]
    (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
    (R : ℕ) (hDiam : ∀ j, ∀ x ∈ T j, ∀ y ∈ T j, G.edist x y ≤ R)
    (v : ℕ) (hv : ∀ j, (T j).card ≤ v) (b : ℝ)
    (hbudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b)
    (L S : Finset V) {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S) (m : ℕ)
    (hd : ∀ x ∈ S, ∀ z ∉ L, (↑((m + 1) * R) : ℕ∞) < G.edist x z) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A -
      heisenbergEvolution (∑ j ∈ Finset.univ.filter (fun j ↦ T j ⊆ L), Φ.term j) t A‖ ≤
      2 * ‖A‖ * (|b| * S.card * (|b| * v) ^ m) *
        ((2 * |t|) ^ (m + 1) / (m + 1).factorial) := by
  let D := Finset.univ.filter (fun j ↦ ¬ T j ⊆ L)
  let K := ∑ j ∈ Finset.univ.filter (fun j ↦ T j ⊆ L), Φ.term j
  have hK : K.IsHermitian := (isSelfAdjoint_sum _ fun j _ ↦ (hHerm j).isSelfAdjoint).isHermitian
  have heq : K - Φ.hamiltonian = -(∑ j ∈ D, Φ.term j) := by
    have h : K + ∑ j ∈ D, Φ.term j = Φ.hamiltonian :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ T j ⊆ L) Φ.term
    rw [← h, sub_add_eq_sub_sub, sub_self, zero_sub]
  have hagree : ∀ Z : Finset V, Disjoint Z (D.biUnion T) →
      ∀ M ∈ 𝓡 Z, Commute (K - Φ.hamiltonian) M := by
    intro Z hZ M hM
    rw [heq]
    refine Commute.neg_left (Commute.sum_left _ _ _ fun j hj ↦ ?_)
    exact (IsLocalNet.commute_of_disjoint (hZ.mono_right
      (Finset.subset_biUnion_of_mem T hj)) hM (Φ.mem j)).symm
  have hsep : ∀ x ∈ S, ∀ y ∈ D.biUnion T, (↑(m * R) : ℕ∞) < G.edist x y := by
    intro x hx y hy
    obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨z, hz, hzL⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hj).2
    by_contra! h
    apply (hd x hx z hzL).not_ge
    rw [Nat.succ_mul, Nat.cast_add]
    exact (G.edist_triangle (v := y)).trans (add_le_add h (hDiam j y hyj z hz))
  refine (norm_heisenbergEvolution_sub_le_chainWeight G Φ hHerm R hDiam hK
    _ hagree m S hA hsep t).trans ?_
  gcongr
  exact Φ.chainWeight_succ_le v hv (abs_nonneg b) (fun x ↦ (hbudget x).trans (le_abs_self _)) m S

end ManyBody
