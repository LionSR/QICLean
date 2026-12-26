/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.SpinCorrelation
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# Rotations of the spins

A rotation of all the spins by the angle `π/2` about one axis exchanges the two other spin
directions up to a sign, and a rotation by `π` of the spins of a sublattice changes the sign of
two of the couplings between the sublattices. Hence the two-point functions of a spin system
without magnetic field are those of the system with permuted couplings and signs.

## Main results

* `ManyBody.spinCorrelation_swap`: exchange of two spin directions.
* `ManyBody.spinCorrelation_sublattice`: rotation by `π` on a set of sites.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, Lemma `lem spin rotations` and Proposition `prop corr rotations`.
-/

@[expose] public section

open Matrix

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A similarity that maps `Sⁱₓ` to `εᵢ(x) S^{σ(i)}ₓ` transforms the correlations. -/
private theorem spinCorrelation_of_conj (n : ℕ) (β : ℝ)
    {W W' : Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ} (hW : W * W' = 1)
    (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → V → ℝ)
    (hS : ∀ i x, W * spinOp n i x * W' = (ε i x : ℂ) • spinOp n (σ i) x)
    {J J' : Fin 3 → V → V → ℝ} (hJ : ∀ i x y, J' (σ i) x y = ε i x * ε i y * J i x y)
    (i : Fin 3) (x y : V) :
    spinCorrelation n β J 0 i x y = ε i x * ε i y * spinCorrelation n β J' 0 (σ i) x y := by
  have hW' : W' * W = 1 := mul_eq_one_comm.mp hW
  have hmul : ∀ X Y : Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ,
      W * (X * Y) * W' = (W * X * W') * (W * Y * W') := fun X Y ↦ by
    calc _ = W * X * 1 * Y * W' := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [← hW']; simp only [Matrix.mul_assoc]
  have hpair : ∀ i x y, W * (spinOp n i x * spinOp n i y) * W' =
      ((ε i x * ε i y : ℝ) : ℂ) • (spinOp n (σ i) x * spinOp n (σ i) y) := fun i x y ↦ by
    rw [hmul, hS, hS, smul_mul_smul_comm, Complex.ofReal_mul]
  have hH : W * spinHamiltonian n J 0 * W' = spinHamiltonian n J' 0 := by
    rw [spinHamiltonian_eq, spinHamiltonian_eq, ← Equiv.sum_comp σ fun i ↦ ∑ x, ∑ y,
      (J' i x y : ℂ) • (spinOp n i x * spinOp n i y)]
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, sub_zero,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hpair, smul_smul, hJ,
      ← Complex.ofReal_mul]
    congr 2; ring
  have htr : ∀ X : Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ, (W * X * W').trace = X.trace :=
    fun X ↦ by rw [trace_mul_comm, ← Matrix.mul_assoc, hW', Matrix.one_mul]
  have hexp : W * NormedSpace.exp (-β • spinHamiltonian n J 0) * W' =
      NormedSpace.exp (-β • spinHamiltonian n J' 0) := by
    have hinv : W⁻¹ = W' := inv_eq_right_inv hW
    have h := exp_conj W (-β • spinHamiltonian n J 0) ⟨⟨W, W', hW, hW'⟩, rfl⟩
    rw [hinv] at h
    rw [← h, Matrix.mul_smul, Matrix.smul_mul, hH]
  have hG : W * GlobalMarkov.gibbsState β (spinHamiltonian n J 0) * W' =
      GlobalMarkov.gibbsState β (spinHamiltonian n J' 0) := by
    simp only [GlobalMarkov.gibbsState, Matrix.mul_smul, Matrix.smul_mul, ← hexp, htr]
  rw [spinCorrelation, ← htr, hmul, hG, hpair, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, spinCorrelation]

/-- The generator `∑_{x ∈ T} Sᵏₓ` of the rotations of the spins in `T`. -/
private noncomputable def spinSum (n : ℕ) (T : Finset V) (k : Fin 3) :
    Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ :=
  ∑ x ∈ T, spinOp n k x

private theorem spinSum_comm (n : ℕ) (T : Finset V) (k i : Fin 3) (u : V) :
    spinSum n T k * spinOp n i u - spinOp n i u * spinSum n T k =
      if u ∈ T then onSite (X := fun _ ↦ Fin (n + 1)) u
        (spinMatrix n k * spinMatrix n i - spinMatrix n i * spinMatrix n k) else 0 := by
  have h : ∀ x, x ≠ u → spinOp n k x * spinOp n i u - spinOp n i u * spinOp n k x = 0 :=
    fun x hx ↦ by rw [(commute_spinOp n k i hx).eq, sub_self]
  rw [spinSum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  split_ifs with hu
  · rw [Finset.sum_eq_single u (fun x _ hx ↦ h x hx) (fun h ↦ (h hu).elim), map_sub, map_mul,
      map_mul]
    rfl
  · exact Finset.sum_eq_zero fun x hx ↦ h x fun hxu ↦ hu (hxu ▸ hx)

/-- The rotation by the angle `θ` of the spins in `T` about the axis `k`. -/
private noncomputable def rotation (n : ℕ) (T : Finset V) (k : Fin 3) (θ : ℝ) :
    Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ :=
  NormedSpace.exp (θ • (-Complex.I • spinSum n T k))

private theorem rotation_mul (n : ℕ) (T : Finset V) (k : Fin 3) (θ : ℝ) :
    rotation n T k θ * NormedSpace.exp (θ • (Complex.I • spinSum n T k)) = 1 := by
  have h : Commute (θ • (-Complex.I • spinSum n T k)) (θ • (Complex.I • spinSum n T k)) :=
    ((((Commute.refl _).smul_left _).smul_left _).smul_right _).smul_right _
  rw [rotation, ← exp_add_of_commute _ _ h, neg_smul, smul_neg, neg_add_cancel,
    NormedSpace.exp_zero]

private theorem rotation_conj (n : ℕ) {T : Finset V} {k i j : Fin 3}
    (h1 : spinMatrix n k * spinMatrix n i - spinMatrix n i * spinMatrix n k =
      Complex.I • spinMatrix n j)
    (h2 : spinMatrix n k * spinMatrix n j - spinMatrix n j * spinMatrix n k =
      -Complex.I • spinMatrix n i) (θ : ℝ) {u : V} (hu : u ∈ T) :
    rotation n T k θ * spinOp n i u * NormedSpace.exp (θ • (Complex.I • spinSum n T k)) =
      Real.cos θ • spinOp n i u + Real.sin θ • spinOp n j u := by
  refine exp_conj_eq_cos_add_sin ?_ ?_ θ
  · rw [spinSum_comm, ite_eq_left hu, h1, map_smul, spinOp]
  · rw [spinSum_comm, ite_eq_left hu, h2, map_smul, spinOp]

private theorem rotation_conj' (n : ℕ) {T : Finset V} {k i j : Fin 3}
    (h1 : spinMatrix n k * spinMatrix n i - spinMatrix n i * spinMatrix n k =
      Complex.I • spinMatrix n j)
    (h2 : spinMatrix n k * spinMatrix n j - spinMatrix n j * spinMatrix n k =
      -Complex.I • spinMatrix n i) (θ : ℝ) {u : V} (hu : u ∈ T) :
    rotation n T k θ * spinOp n j u * NormedSpace.exp (θ • (Complex.I • spinSum n T k)) =
      Real.cos θ • spinOp n j u - Real.sin θ • spinOp n i u := by
  have h := exp_conj_eq_cos_add_sin (A := spinSum n T k) (B := spinOp n j u)
    (C := -spinOp n i u) (by rw [spinSum_comm, ite_eq_left hu, h2, map_smul, smul_neg, neg_smul,
      spinOp]) (by
      have := spinSum_comm n T k i u
      rw [ite_eq_left hu, h1, map_smul] at this
      rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_sub', this, neg_smul, spinOp]) θ
  rw [rotation, h, smul_neg, sub_eq_add_neg]

private theorem rotation_conj_self (n : ℕ) {T : Finset V} {k i : Fin 3} {u : V}
    (h : u ∉ T ∨ i = k) (θ : ℝ) :
    rotation n T k θ * spinOp n i u * NormedSpace.exp (θ • (Complex.I • spinSum n T k)) =
      spinOp n i u := by
  have hc : spinSum n T k * spinOp n i u - spinOp n i u * spinSum n T k = 0 := by
    rw [spinSum_comm]
    rcases h with h | h
    · rw [ite_eq_right h]
    · rw [h, sub_self, map_zero, ite_self]
  have hcomm : Commute (θ • (-Complex.I • spinSum n T k)) (spinOp n i u) :=
    ((show Commute (spinSum n T k) (spinOp n i u) from sub_eq_zero.mp hc).smul_left _).smul_left _
  have hexp : Commute (rotation n T k θ) (spinOp n i u) := by
    open scoped Matrix.Norms.Operator in
    let _ : NormedAlgebra ℚ (Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    exact hcomm.exp_left
  rw [hexp.eq, Matrix.mul_assoc, rotation_mul, Matrix.mul_one]

/-- The three cyclic commutation relations. -/
private theorem spinMatrix_comm_cyclic (n : ℕ) (k : Fin 3) :
    spinMatrix n k * spinMatrix n (k + 1) - spinMatrix n (k + 1) * spinMatrix n k =
      Complex.I • spinMatrix n (k + 2) ∧
    spinMatrix n k * spinMatrix n (k + 2) - spinMatrix n (k + 2) * spinMatrix n k =
      -Complex.I • spinMatrix n (k + 1) := by
  fin_cases k
  · exact ⟨spinMatrix_comm_zero_one n, by
      rw [neg_smul, ← neg_sub]; exact congrArg Neg.neg (spinMatrix_comm_two_zero n)⟩
  · exact ⟨spinMatrix_comm_one_two n, by
      rw [neg_smul, ← neg_sub]; exact congrArg Neg.neg (spinMatrix_comm_zero_one n)⟩
  · exact ⟨spinMatrix_comm_two_zero n, by
      rw [neg_smul, ← neg_sub]; exact congrArg Neg.neg (spinMatrix_comm_one_two n)⟩

/-- **Exchange of two spin directions.** The two-point functions of the system in which the
couplings `J^{k+1}` and `J^{k+2}` are exchanged are obtained by exchanging the spin directions
(arXiv:2204.12896, Proposition `prop corr rotations`, for a transposition). -/
theorem spinCorrelation_swap (n : ℕ) (β : ℝ) (J : Fin 3 → V → V → ℝ) (k i : Fin 3) (x y : V) :
    spinCorrelation n β J 0 i x y = spinCorrelation n β
      (fun i ↦ J (Equiv.swap (k + 1) (k + 2) i)) 0 (Equiv.swap (k + 1) (k + 2) i) x y := by
  obtain ⟨h1, h2⟩ := spinMatrix_comm_cyclic n k
  have hk1 : k ≠ k + 1 := by fin_cases k <;> decide
  have hk2 : k ≠ k + 2 := by fin_cases k <;> decide
  have h12 : k + 2 ≠ k + 1 := by fin_cases k <;> decide
  have hi : ∀ i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by fin_cases k <;> decide
  have h := spinCorrelation_of_conj n β (rotation_mul n Finset.univ k (Real.pi / 2))
    (Equiv.swap (k + 1) (k + 2)) (fun i _ ↦ if i = k + 2 then -1 else 1) (fun i u ↦ ?_)
    (J := J) (J' := fun i ↦ J (Equiv.swap (k + 1) (k + 2) i)) (fun i x y ↦ ?_) i x y
  · rw [h]; split_ifs <;> ring
  · rcases hi i with rfl | rfl | rfl
    · rw [rotation_conj_self n (.inr rfl), Equiv.swap_apply_of_ne_of_ne hk1 hk2, ite_eq_right hk2,
        Complex.ofReal_one, one_smul]
    · rw [rotation_conj n h1 h2 _ (Finset.mem_univ u), Equiv.swap_apply_left,
        ite_eq_right h12.symm, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add,
        Complex.ofReal_one, one_smul, one_smul]
    · rw [rotation_conj' n h1 h2 _ (Finset.mem_univ u), Equiv.swap_apply_right,
        ite_eq_left rfl, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_sub,
        one_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  · have hss : Equiv.swap (k + 1) (k + 2) (Equiv.swap (k + 1) (k + 2) i) = i :=
      (Equiv.swap (k + 1) (k + 2)).symm_apply_apply i
    rw [hss]
    split_ifs <;> ring

/-- **Rotation of a sublattice.** Rotate the spins in `T` by the angle `π` about the axis `k`. The
couplings of the two other directions between `T` and its complement change sign, and so do the
two-point functions (arXiv:2204.12896, Proposition `prop corr rotations`, for the identity
permutation). -/
theorem spinCorrelation_sublattice (n : ℕ) (β : ℝ) (J : Fin 3 → V → V → ℝ) (k : Fin 3)
    (T : Finset V) (i : Fin 3) (x y : V) :
    spinCorrelation n β J 0 i x y =
      (if i ≠ k ∧ x ∈ T then -1 else 1) * (if i ≠ k ∧ y ∈ T then -1 else 1) *
        spinCorrelation n β (fun i x y ↦ (if i ≠ k ∧ x ∈ T then -1 else 1) *
          (if i ≠ k ∧ y ∈ T then -1 else 1) * J i x y) 0 i x y := by
  obtain ⟨h1, h2⟩ := spinMatrix_comm_cyclic n k
  have hk1 : k + 1 ≠ k := by fin_cases k <;> decide
  have hk2 : k + 2 ≠ k := by fin_cases k <;> decide
  have hi : ∀ i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by fin_cases k <;> decide
  refine spinCorrelation_of_conj n β (rotation_mul n T k Real.pi) (Equiv.refl _)
    (fun i x ↦ if i ≠ k ∧ x ∈ T then -1 else 1) (fun i u ↦ ?_) (fun i x y ↦ rfl) i x y
  by_cases hu : u ∈ T
  · rcases hi i with rfl | rfl | rfl
    · rw [rotation_conj_self n (.inr rfl), ite_eq_right (by simp), Complex.ofReal_one, one_smul]
      rfl
    · rw [rotation_conj n h1 h2 _ hu, ite_eq_left ⟨hk1, hu⟩, Real.cos_pi, Real.sin_pi, zero_smul,
        add_zero, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_one_smul]
      rfl
    · rw [rotation_conj' n h1 h2 _ hu, ite_eq_left ⟨hk2, hu⟩, Real.cos_pi, Real.sin_pi, zero_smul,
        sub_zero, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_one_smul]
      rfl
  · rw [rotation_conj_self n (.inl hu), ite_eq_right fun h ↦ hu h.2, Complex.ofReal_one, one_smul]
    rfl

end ManyBody
