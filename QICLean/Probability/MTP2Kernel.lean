/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.MTP2
public import QICLean.Analysis.Exponential.ReflectionPositiveTrace
public import QICLean.Spectral.Projection.GroundProjection
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed

/-!
# Log-supermodular kernels and their semigroups

Composition sums out the shared intermediate index by the four-functions
inequality. Applying the exponential product formula shows that generators
are closed under addition, even when the matrices do not commute.
-/

@[expose] public section

open Filter Topology NormedSpace ProbabilityTheory

namespace Matrix

variable {α : Type*} [DistribLattice α] {M N : Matrix α α ℂ}

/-- A kernel with real entries whose joint weight is MTP₂ on the two copies
of the lattice. -/
def IsMTP2Kernel (M : Matrix α α ℂ) : Prop :=
  (∀ x y, (M x y).im = 0) ∧ IsMTP2 (fun z : α × α ↦ (M z.1 z.2).re)

/-- Restricting to the diagonal gives a log-supermodular weight. -/
theorem IsMTP2Kernel.diag (h : M.IsMTP2Kernel) : IsMTP2 (fun x ↦ (M x x).re) :=
  ⟨fun x ↦ h.2.1 (x, x), fun x y ↦ h.2.2 (x, x) (y, y)⟩

theorem IsMTP2Kernel.mul [Fintype α] (hM : M.IsMTP2Kernel) (hN : N.IsMTP2Kernel) :
    (M * N).IsMTP2Kernel := by
  have he (x y : α) : ((M * N) x y).re = ∑ z, (M x z).re * (N z y).re := by
    simp [Matrix.mul_apply, Complex.re_sum, Complex.mul_re, hM.1]
  have hn (x y z : α) : 0 ≤ (M x z).re * (N z y).re :=
    mul_nonneg (hM.2.1 (x, z)) (hN.2.1 (z, y))
  refine ⟨fun x y ↦ ?_, fun z ↦ ?_, fun x y ↦ ?_⟩
  · simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, hM.1, hN.1]
  · change 0 ≤ ((M * N) z.1 z.2).re
    rw [he]
    exact Finset.sum_nonneg fun _ _ ↦ hn _ _ _
  · simp only [he]
    refine four_functions_theorem_univ _ _ _ _ (hn _ _) (hn _ _) (hn _ _) (hn _ _) ?_
    intro u v
    rw [mul_mul_mul_comm, mul_mul_mul_comm (M _ _).re (N _ _).re]
    exact mul_le_mul (hM.2.2 (x.1, u) (y.1, v)) (hN.2.2 (u, x.2) (v, y.2))
      (mul_nonneg (hN.2.1 (u, x.2)) (hN.2.1 (v, y.2)))
      (mul_nonneg (hM.2.1 (x.1 ⊓ y.1, u ⊓ v)) (hM.2.1 (x.1 ⊔ y.1, u ⊔ v)))

variable [DecidableEq α]

theorem isMTP2Kernel_diagonal {d : α → ℝ} (hd : IsMTP2 d) :
    (diagonal (fun x ↦ (d x : ℂ))).IsMTP2Kernel := by
  have hn (x y : α) : 0 ≤ (diagonal (fun z ↦ (d z : ℂ)) x y).re := by
    by_cases h : x = y
    · simpa [h] using hd.1 y
    · simp [diagonal_apply_ne _ h]
  refine ⟨fun x y ↦ ?_, fun z ↦ hn _ _, ?_⟩
  · simp [diagonal_apply, apply_ite Complex.im]
  rintro ⟨x, y⟩ ⟨z, w⟩
  by_cases hx : x = y
  · subst y
    by_cases hz : z = w
    · subst w
      simpa using hd.2 x z
    · simp only [diagonal_apply_ne _ hz, Complex.zero_re, mul_zero]
      exact mul_nonneg (hn _ _) (hn _ _)
  · simp only [diagonal_apply_ne _ hx, Complex.zero_re, zero_mul]
    exact mul_nonneg (hn _ _) (hn _ _)

variable [Fintype α]

theorem IsMTP2Kernel.pow (hM : M.IsMTP2Kernel) (n : ℕ) : (M ^ n).IsMTP2Kernel := by
  induction n with
  | zero =>
    have h : IsMTP2 (fun _ : α ↦ (1 : ℝ)) := ⟨fun _ ↦ zero_le_one, fun _ _ ↦ le_rfl⟩
    simpa using isMTP2Kernel_diagonal h
  | succ n ih => rw [pow_succ]; exact ih.mul hM

omit [DecidableEq α] [Fintype α] in
theorem isMTP2Kernel_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → Matrix α α ℂ} (ht : Tendsto A l (𝓝 M))
    (h : ∀ᶠ i in l, (A i).IsMTP2Kernel) : M.IsMTP2Kernel := by
  have hh (x y : α) : Tendsto (fun i ↦ A i x y) l (𝓝 (M x y)) :=
    (show Continuous (fun X : Matrix α α ℂ ↦ X x y) by fun_prop).continuousAt.tendsto.comp ht
  have hr (x : α × α) : Tendsto (fun i ↦ (A i x.1 x.2).re) l (𝓝 (M x.1 x.2).re) :=
    (Complex.continuous_re.tendsto _).comp (hh _ _)
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((Complex.continuous_im.tendsto _).comp (hh x y)) tendsto_const_nhds
      (h.mono fun _ hi ↦ hi.1 x y)
  · exact ge_of_tendsto (hr x) (h.mono fun _ hi ↦ hi.2.1 x)
  · exact le_of_tendsto_of_tendsto ((hr x).mul (hr y)) ((hr (x ⊓ y)).mul (hr (x ⊔ y)))
      (h.mono fun _ hi ↦ hi.2.2 x y)

/-- Every nonnegative time gives an MTP₂ kernel. -/
def GeneratesMTP2 (L : Matrix α α ℂ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (exp (t • L)).IsMTP2Kernel

open scoped Matrix.Norms.Operator in
/-- A first-order product formula for MTP₂ semigroups. -/
theorem generatesMTP2_of_curve {G : ℝ → Matrix α α ℂ} (h0 : G 0 = 1)
    (hd : HasDerivAt G M 0)
    (h : ∀ᶠ s in 𝓝[≥] (0 : ℝ), (G s).IsMTP2Kernel) : M.GeneratesMTP2 := by
  intro t ht
  cases isEmpty_or_nonempty α with
  | inl he =>
    exact ⟨fun x ↦ isEmptyElim x, fun z ↦ isEmptyElim z.1, fun z ↦ isEmptyElim z.1⟩
  | inr he =>
    have hd' : HasDerivAt (fun s : ℝ ↦ G (s * t)) (t • M) 0 := by
      have hh := hd.scomp_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).mul_const t)
        (by simp)
      simpa [Function.comp_def] using! hh
    have H := NormedSpace.tendsto_pow_exp_of_hasDerivAt (by simpa using h0) hd'
    refine isMTP2Kernel_of_tendsto H ?_
    have ht' : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * t) atTop (𝓝[≥] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun _ ↦ ?_⟩
      · simpa using tendsto_one_div_atTop_nhds_zero_nat.mul_const t
      · exact mul_nonneg (by positivity) ht
    filter_upwards [ht'.eventually h] with n hn
    exact hn.pow n


open scoped Matrix.Norms.Operator in
/-- The Lie product limit gives closure under addition. -/
theorem GeneratesMTP2.add (hM : M.GeneratesMTP2) (hN : N.GeneratesMTP2) :
    (M + N).GeneratesMTP2 := by
  apply generatesMTP2_of_curve (G := fun s : ℝ ↦ exp (s • M) * exp (s • N)) (by simp)
  · simpa using! (hasDerivAt_exp_smul_const (𝕂 := ℝ) M (0 : ℝ)).mul
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) N (0 : ℝ))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hM s hs).mul (hN s hs)

/-- A supermodular potential generates diagonal log-supermodular kernels. -/
theorem generatesMTP2_diagonal {d : α → ℝ}
    (hd : ∀ x y, d x + d y ≤ d (x ⊓ y) + d (x ⊔ y)) :
    (diagonal (fun x ↦ (d x : ℂ))).GeneratesMTP2 := by
  intro t ht
  have he : exp (t • diagonal (fun x ↦ (d x : ℂ))) =
      diagonal (fun x ↦ (Real.exp (t * d x) : ℂ)) := by
    rw [← diagonal_smul, Matrix.exp_diagonal]
    apply congrArg diagonal
    funext x
    rw [Pi.coe_exp, Pi.smul_apply, Complex.real_smul, ← Complex.exp_eq_exp_ℂ,
      Complex.ofReal_exp, Complex.ofReal_mul]
  rw [he]
  refine isMTP2Kernel_diagonal ⟨fun _ ↦ (Real.exp_pos _).le, fun x y ↦ ?_⟩
  rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hd x y) ht)

theorem GeneratesMTP2.sum {ι : Type*} (s : Finset ι) (L : ι → Matrix α α ℂ)
    (h : ∀ i ∈ s, (L i).GeneratesMTP2) : (∑ i ∈ s, L i).GeneratesMTP2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using generatesMTP2_diagonal (d := fun _ : α ↦ 0) (fun _ _ ↦ le_rfl)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The kernel inequality persists at zero temperature, without any requirement
on the multiplicity of the ground energy. -/
theorem GeneratesMTP2.groundProjection (hM : (-M).GeneratesMTP2) (hm : M.IsHermitian) :
    (Matrix.groundProjection M).IsMTP2Kernel := by
  let e := sInf (spectrum ℝ M)
  have he : (e • (1 : Matrix α α ℂ)).GeneratesMTP2 := by
    have H := generatesMTP2_diagonal (d := fun _ : α ↦ e) (fun _ _ ↦ le_rfl)
    have h : e • (1 : Matrix α α ℂ) = diagonal fun _ ↦ (e : ℂ) := by
      apply Matrix.ext
      intro i j
      by_cases hij : i = j <;> simp [hij]
    rwa [h]
  refine isMTP2Kernel_of_tendsto hm.tendsto_exp_neg_smul ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h := hM.add he t ht
  rw [show -(t • (M - sInf (spectrum ℝ M) • 1)) = t • (-M + e • 1) by
    rw [← smul_neg, neg_sub, sub_eq_add_neg, add_comm]]
  exact h


open scoped Matrix.Norms.Operator in
/-- It suffices to check sufficiently short nonnegative Euler steps. -/
theorem generatesMTP2_of_euler
    (h : ∀ᶠ s in 𝓝[≥] (0 : ℝ), (1 + s • M).IsMTP2Kernel) : M.GeneratesMTP2 := by
  apply generatesMTP2_of_curve (G := fun s : ℝ ↦ 1 + s • M) (by simp) _ h
  simpa only [one_smul] using! (HasDerivAt.const_add (1 : Matrix α α ℂ)
    ((hasDerivAt_id' (0 : ℝ)).smul_const M))

omit [DecidableEq α] [Fintype α] in
/-- A lattice change of coordinates preserves the inequalities. -/
theorem IsMTP2Kernel.submatrix {β : Type*} [DistribLattice β] (h : M.IsMTP2Kernel)
    (e : β ≃o α) : (M.submatrix e e).IsMTP2Kernel := by
  refine ⟨fun _ _ ↦ h.1 _ _, fun z ↦ h.2.1 (e z.1, e z.2), fun x y ↦ ?_⟩
  simpa using h.2.2 (e x.1, e x.2) (e y.1, e y.2)

omit [DecidableEq α] [Fintype α] in
/-- Independent transition kernels on two registers. -/
theorem IsMTP2Kernel.kronecker {β : Type*} [DistribLattice β] {B : Matrix β β ℂ}
    (h : M.IsMTP2Kernel) (hB : B.IsMTP2Kernel) :
    (Matrix.kronecker M B).IsMTP2Kernel := by
  have he (x y : α × β) :
      (Matrix.kronecker M B x y).re = (M x.1 y.1).re * (B x.2 y.2).re := by
    simp [kroneckerMap_apply, Complex.mul_re, h.1]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simp [kroneckerMap_apply, Complex.mul_im, h.1, hB.1]
  · change 0 ≤ (Matrix.kronecker M B x.1 x.2).re
    rw [he]
    exact mul_nonneg (h.2.1 (x.1.1, x.2.1)) (hB.2.1 (x.1.2, x.2.2))
  · simp only [he]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (M _ _).re (B _ _).re]
    exact mul_le_mul (h.2.2 (x.1.1, x.2.1) (y.1.1, y.2.1))
      (hB.2.2 (x.1.2, x.2.2) (y.1.2, y.2.2))
      (mul_nonneg (hB.2.1 (x.1.2, x.2.2)) (hB.2.1 (y.1.2, y.2.2)))
      (mul_nonneg (h.2.1 ((x ⊓ y).1.1, (x ⊓ y).2.1))
        (h.2.1 ((x ⊔ y).1.1, (x ⊔ y).2.1)))

end Matrix
