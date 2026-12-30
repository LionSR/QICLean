/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.QueryFilter
public import QICLean.Circuit.Simulation.LocalQueries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import QICLean.Analysis.Isometry.FramePerturbation

/-!
# Time-dependent simulation with a factorial precision term

Represent each Hamiltonian slice as a signed positive sum of parity
characters. Successive public trajectories obey a differential recurrence.
The private trajectories enter the construction only by their cross Gram
matrices, integrated in time. Averaging outputs two apart cancels the
private input exactly from the derivative of the public trajectory.

For piecewise constant controls the total budget is the sum of pulse
durations times the corresponding positive encoding budgets. For
d-bit parities, order q costs at most (8q + 2)d queries, with uniform
block error 6 (2a)^q / q! at total budget a. For arbitrary two-record
terms this yields mean error 12 (4ΛT)^q / q! in 16q + 4 ordinary bit
calls at total edge strength Λ and time T.

Compare Chen, Gao, Wang and Zhou, arXiv:2608.06094, Appendix A,
Proposition 12 and Eq. (77). Their oracle supplies time-indexed
Hamiltonian blocks. Here the unitaries between queries are free,
and we count access to individual bits.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumCircuit.Oracle

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {d m n q i : ℕ} {T t a C : ℝ}

local notation "Str" => (ι → Bool)
local notation "Op" => Matrix α α ℂ
local notation "Seq" => Str → ℕ → Op
local notation "Reg" => Port ι d
local notation "Kern" => Kernel ι α

/-- The positive weights for a Hermitian family of signed parity sums.
Their total is twice the common norm budget. -/
structure Encoding (H : Str → Op) (d : ℕ) (C : ℝ) (G : Port ι d → Op) : Prop where
  nonneg : 0 ≤ C
  psd : ∀ l, (G l).PosSemidef
  total : ∑ l, G l = (2 * C) • (1 : Op)
  signed : ∀ b, ∑ l, portSign l b • G l = (2 : ℂ) • H b

variable {G : Port ι d → Matrix α α ℂ}
  {H : (ι → Bool) → Matrix α α ℂ} {U : (ι → Bool) → ℕ → Matrix α α ℂ}

private noncomputable def relax (C : ℝ) (A : Op) (f : ℝ → Op) (t : ℝ) :=
  Real.exp (-C * t) • (A + ∫ s in (0 : ℝ)..t, Real.exp (C * s) • f s)

private theorem relax_deriv (C : ℝ) (A : Op) {f : ℝ → Op} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (relax C A f) ((-C) • relax C A f t + f t) t := by
  let F := fun s ↦ Real.exp (C * s) • f s
  have hF : Continuous F := (continuous_const.mul continuous_id).rexp.smul hf
  have hd : HasDerivAt (fun t ↦ A + ∫ s in (0 : ℝ)..t, F s) (F t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      (hF.stronglyMeasurable.stronglyMeasurableAtFilter) hF.continuousAt).const_add A
  have he := ((hasDerivAt_id' t).const_mul (-C)).exp
  refine (he.fun_smul hd).congr_deriv ?_
  simp only [mul_one, F, relax, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
    one_smul]
  rw [add_comm, mul_comm, neg_mul]

private theorem relax_zero (C : ℝ) (A : Op) (f : ℝ → Op) : relax C A f 0 = A := by
  simp [relax]

private def kick (b : Str) (l : Reg) : ℂ := Complex.I * portSign l b

private def drive (G : Port ι d → Op) (b : Str) (X : Reg → Op) : Op :=
  ∑ l, kick b l • (G l * X l)

private noncomputable def memory (G : Port ι d → Op) (C : ℝ) (U : Seq)
    (b : Str) : ℕ → ℝ → Reg → Op
  | 0 => fun _ _ ↦ 0
  | i + 1 => fun t l ↦
    relax C (U b i) (fun s ↦ drive G b (memory G C U b i s)) t -
      kick b l • memory G C U b i t l

private noncomputable def output (G : Port ι d → Op) (C : ℝ) (U : Seq)
    (t : ℝ) (b : Str) (i : ℕ) :=
  relax C (U b i) (fun s ↦ drive G b (memory G C U b i s)) t

omit [DecidableEq ι] in
private theorem memory_step (G : Reg → Op) (C : ℝ) (U : Seq)
    (t : ℝ) (b : Str) (i : ℕ) (l : Reg) :
    memory G C U b (i + 1) t l = output G C U t b i - kick b l • memory G C U b i t l := by
  rw [memory, output]

omit [DecidableEq ι] in
private theorem memory_cont (G : Reg → Op) (C : ℝ) (U : Seq) (b : Str) (i : ℕ) :
    (∀ l, Continuous fun t ↦ memory G C U b i t l) ∧
      Continuous fun t ↦ drive G b (memory G C U b i t) := by
  induction i with
  | zero => simp [memory, drive, continuous_const]
  | succ i ih =>
    have hy : Continuous fun t ↦ output G C U t b i :=
      continuous_iff_continuousAt.mpr fun t ↦ (relax_deriv C (U b i) ih.2 t).continuousAt
    have hx (l : Reg) : Continuous fun t ↦ memory G C U b (i + 1) t l := by
      simp_rw [memory_step]
      exact hy.sub ((ih.1 l).const_smul (kick b l))
    exact ⟨hx, continuous_finsetSum _ fun l _ ↦
      ((continuous_const (y := G l)).mul (hx l)).const_smul (kick b l)⟩

omit [DecidableEq ι] in
private theorem output_deriv (G : Reg → Op) (C : ℝ) (U : Seq) (b : Str) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ output G C U s b i)
      ((-C) • output G C U t b i + drive G b (memory G C U b i t)) t :=
  relax_deriv C (U b i) (memory_cont G C U b i).2 t

omit [Fintype ι] [DecidableEq ι] in
private theorem kick_pair (b c : Str) (l : Reg) :
    star (kick b l) * kick c l = portSign l b * portSign l c := by
  rw [kick, kick, star_mul', star_portSign, mul_mul_mul_comm]
  simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
private theorem cross_term {M : Op} (h : M.IsHermitian) (b c : Str) (l : Reg)
    (A B X Y : Op) :
    (A - kick b l • X)ᴴ * M * (B - kick c l • Y) =
      Aᴴ * M * B - (kick b l • (M * X))ᴴ * B - Aᴴ * (kick c l • (M * Y)) +
        (portSign l b * portSign l c) • (Xᴴ * M * Y) := by
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, h.eq,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, smul_smul, Matrix.mul_assoc]
  rw [mul_comm (kick c l), kick_pair]
  abel

omit [DecidableEq ι] in
private theorem Encoding.balance (h : Encoding H d C G) (b c : Str)
    (A B : Op) (X Y : Reg → Op) :
    ((-C) • A + drive G b X)ᴴ * B + Aᴴ * ((-C) • B + drive G c Y) =
      (∑ l, (portSign l b * portSign l c) • ((X l)ᴴ * G l * Y l)) -
        ∑ l, (A - kick b l • X l)ᴴ * G l * (B - kick c l • Y l) := by
  simp_rw [cross_term (h.psd _).isHermitian]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum,
    ← conjTranspose_sum, h.total, drive]
  simp only [conjTranspose_add, conjTranspose_smul, star_trivial, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
  simp only [neg_smul, show 2 * C = C + C by ring, add_smul]
  abel

private def collect (A : Str → Op) : Matrix α (α × Str) ℂ := fun x y ↦ A y.2 x y.1

private noncomputable def stored (G : Reg → Op) (C : ℝ) (U : Seq)
    (i : ℕ) (l : Reg) (t : ℝ) : Kern :=
  let M := collect (fun b ↦ memory G C U b i t l)
  Mᴴ * G l * M

omit [DecidableEq ι] in
private theorem stored_block (G : Reg → Op) (C : ℝ) (U : Seq)
    (i : ℕ) (l : Reg) (t : ℝ) (b c : Str) :
    block b c (stored G C U i l t) =
      (memory G C U b i t l)ᴴ * G l * memory G C U c i t l := rfl

omit [DecidableEq ι] in
private theorem stored_cont (G : Reg → Op) (C : ℝ) (U : Seq) (i : ℕ) (l : Reg) :
    Continuous (stored G C U i l) := by
  have hc : Continuous (fun t ↦ collect (fun b ↦ memory G C U b i t l)) := by
    refine continuous_matrix fun x y ↦ ?_
    exact ((memory_cont G C U y.2 i).1 l).matrix_elem x y.1
  exact (hc.matrix_conjTranspose.matrix_mul (continuous_const (y := G l))).matrix_mul hc

omit [DecidableEq ι] in
private theorem Encoding.stored_deriv (h : Encoding H d C G)
    (U : Seq) (b c : Str) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ (output G C U s b i)ᴴ * output G C U s c i)
      ((∑ l, (portSign l b * portSign l c) • block b c (stored G C U i l t)) -
        ∑ l, block b c (stored G C U (i + 1) l t)) t := by
  refine ((output_deriv G C U b i t).star.mul (output_deriv G C U c i t)).congr_deriv ?_
  simp_rw [stored_block, memory_step]
  exact h.balance b c _ _ _ _

omit [DecidableEq ι] in
private theorem Encoding.passage (h : Encoding H d C G) (U : Seq) (ht : 0 ≤ T) :
    Passage d U (output G C U T) := by
  classical
  refine ⟨fun i l ↦ ∫ t in (0 : ℝ)..T, stored G C U i l t, ?_, ?_, ?_⟩
  · intro i l
    exact Witness.integral_psd (fun _ ↦ (h.psd l).conjTranspose_mul_mul_same _) ht
  · intro l
    have hz : collect (fun _ : Str ↦ (0 : Op)) = 0 := rfl
    simp [stored, memory, hz]
  intro i b c
  let F (k : ℕ) (l : Reg) (t : ℝ) := block b c (stored G C U k l t)
  let s (l : Reg) := portSign l b * portSign l c
  have hc (k : ℕ) (l : Reg) : Continuous (F k l) :=
    (block b c).continuous.comp (stored_cont G C U k l)
  have hs (l : Reg) : Continuous (fun t ↦ s l • F i l t) := (hc _ _).const_smul (s l)
  have h₁ : Continuous fun t ↦ ∑ l, s l • F i l t :=
    continuous_finsetSum _ fun l _ ↦ hs l
  have h₂ : Continuous fun t ↦ ∑ l, F (i + 1) l t :=
    continuous_finsetSum _ fun l _ ↦ hc _ l
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ h.stored_deriv U b c i t)
    ((h₁.sub h₂).intervalIntegrable (0 : ℝ) T (μ := volume))
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun l _ ↦ (hs l).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun l _ ↦ (hc (i + 1) l).intervalIntegrable _ _)] at hd
  simp only [intervalIntegral.integral_smul, F, s] at hd
  have h₀ (b : Str) : output G C U 0 b i = U b i := relax_zero _ _ _
  rw [h₀, h₀] at hd
  simp_rw [Witness.block_integral (stored_cont G C U _ _)]
  exact (sub_eq_sub_iff_add_eq_add.mp hd.symm).trans (add_comm _ _)

omit [Fintype ι] [DecidableEq ι] in
private theorem kick_sq (b : Str) (l : Reg) : kick b l * kick b l = -1 := by
  rw [kick, mul_mul_mul_comm, Complex.I_mul_I, portSign_mul_self, mul_one]

omit [DecidableEq ι] in
private theorem Encoding.cancel (h : Encoding H d C G)
    (U : Seq) (b : Str) (i : ℕ) (t : ℝ) :
    drive G b (memory G C U b i t) + drive G b (memory G C U b (i + 2) t) =
      (2 * C) • output G C U t b i + Complex.I • ((2 : ℂ) • (H b * output G C U t b (i + 1))) := by
  have ha : (2 * C) • output G C U t b i = (∑ l, G l) * output G C U t b i := by
    rw [h.total, Matrix.smul_mul, Matrix.one_mul]
  rw [ha, ← Matrix.smul_mul, ← h.signed, Matrix.sum_mul, Matrix.sum_mul, Finset.smul_sum,
    drive, drive, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [memory_step, memory_step]
  simp only [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, kick_sq,
    neg_one_smul, Matrix.mul_neg, smul_neg]
  rw [show Complex.I * portSign l b = kick b l from rfl]
  abel

private noncomputable def advance (C : ℝ) (M X Y Z : Op) : Op :=
  (C / 2) • (X - Z) + Complex.I • (M * Y)

omit [DecidableEq ι] in
private theorem Encoding.pair_deriv (h : Encoding H d C G)
    (U : Seq) (b : Str) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ (2 : ℝ)⁻¹ • (output G C U s b i + output G C U s b (i + 2)))
      (advance C (H b) (output G C U t b i) (output G C U t b (i + 1))
        (output G C U t b (i + 2))) t := by
  refine (((output_deriv G C U b i t).add (output_deriv G C U b (i + 2) t)).const_smul
    ((2 : ℝ)⁻¹)).congr_deriv ?_
  rw [add_add_add_comm, h.cancel, two_smul, smul_add, advance]
  module

omit [DecidableEq α] in
private theorem advance_mean (C s : ℝ) (M : Op) (X Y Z : ℕ → Op) (m : ℕ) :
    s • (∑ r ∈ Finset.range m, advance C M (X r) (Y r) (Z r)) =
      advance C M (s • ∑ r ∈ Finset.range m, X r) (s • ∑ r ∈ Finset.range m, Y r)
        (s • ∑ r ∈ Finset.range m, Z r) := by
  simp only [advance, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Matrix.mul_sum, Matrix.mul_smul, ← smul_sub, smul_add]
  rw [smul_comm s Complex.I, smul_comm s (C / 2)]

omit [DecidableEq α] in
private theorem advance_two (C : ℝ) (M A B D X Y Z : Op) :
    (2 : ℝ)⁻¹ • (advance C M A B D + advance C M X Y Z) =
      advance C M ((2 : ℝ)⁻¹ • (A + X)) ((2 : ℝ)⁻¹ • (B + Y)) ((2 : ℝ)⁻¹ • (D + Z)) := by
  simp only [advance, Matrix.mul_smul, Matrix.mul_add]
  module

omit [DecidableEq ι] in
private theorem Encoding.filter_deriv (h : Encoding H d C G)
    (U : Seq) (b : Str) (m q i : ℕ) (t : ℝ) :
    let F := fun s ↦ filtered (output G C U s b) m
    HasDerivAt (fun s ↦ F s (q + 1) i)
      (advance C (H b) (F t q i) (F t q (i + 1)) (F t q (i + 2))) t := by
  intro F
  induction q generalizing i with
  | zero =>
    have hd := HasDerivAt.fun_sum (u := Finset.range m)
      (fun r _ ↦ h.pair_deriv U b (i + r) t)
    have he : (fun s ↦ F s 1 i) = (fun s ↦ (m : ℝ)⁻¹ • ∑ r ∈ Finset.range m,
        (2 : ℝ)⁻¹ • (output G C U s b (i + r) + output G C U s b (i + r + 2))) := by
      funext s
      simp only [F, filtered, ← smul_add, ← Finset.smul_sum, Finset.sum_add_distrib]
      rw [smul_comm]
      simp only [add_right_comm i 2]
    rw [he]
    refine (hd.const_smul ((m : ℝ)⁻¹)).congr_deriv ?_
    simp only [advance_mean, F, filtered, add_right_comm i 1, add_right_comm i 2]
  | succ q ih =>
    refine ((ih i).add (ih (i + 2)) |>.const_smul ((2 : ℝ)⁻¹)).congr_deriv ?_
    rw [advance_two]
    simp only [F, filtered, show i + 2 + 1 = i + 1 + 2 by omega]

/-- Error estimate after q rounds of averaging with integrated
Hamiltonian budget a. -/
noncomputable def remainder (a : ℝ) (q : ℕ) : ℝ :=
  3 * (2 * a) ^ q / q.factorial

private theorem remainder_deriv (a C : ℝ) (q : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ remainder (a + C * s) (q + 1)) (2 * C * remainder (a + C * t) q) t := by
  have h := (((hasDerivAt_id' t).const_mul C).const_add a).const_mul 2
  refine (((h.pow (q + 1)).const_mul 3).div_const _).congr_deriv ?_
  rw [remainder, Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

private theorem norm_advance (hC : 0 ≤ C) {M A B D F : Op} (hM : ‖M‖ ≤ C)
    {e : ℝ} (ha : ‖A - F‖ ≤ e) (hb : ‖B - F‖ ≤ e) (hd : ‖D - F‖ ≤ e) :
    ‖advance C M A B D - (Complex.I • M) * F‖ ≤ 2 * C * e := by
  rw [advance, Matrix.smul_mul, add_sub_assoc, ← smul_sub, ← Matrix.mul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ C / 2),
    norm_smul, Complex.norm_I, one_mul]
  have ht : ‖A - D‖ ≤ e + e :=
    (norm_sub_le_norm_sub_add_norm_sub A F D).trans (add_le_add ha (by rwa [norm_sub_rev]))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
    ((norm_mul_le _ _).trans (mul_le_mul hM hb (by positivity) hC))) ?_
  exact le_of_eq (by ring)

variable {P : (ι → Bool) → Matrix α α ℂ}

/-- A unitary family realized by a passage with all window estimates
at once. This allows continuation through a new pulse without paying
a separate accuracy overhead. -/
def FilteredSimulation (d : ℕ) (P : Str → Op) (a : ℝ) : Prop :=
  0 ≤ a ∧ (∀ b, P b ∈ unitary _) ∧
    ∃ U : Seq, Passage d (fun _ _ ↦ 1) U ∧
      ∀ b m q i, 0 < m → i + m + 2 * q ≤ 4 * m →
        ‖filtered (U b) m q i - P b‖ ≤ remainder a q

omit [Fintype α] [DecidableEq α] in
private theorem filtered_const (A : Op) (hm : 0 < m) (q i : ℕ) :
    filtered (fun _ ↦ A) m q i = A := by
  induction q generalizing i with
  | zero =>
    rw [filtered, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (by positivity : (m : ℝ) ≠ 0)]
  | succ q ih =>
    rw [filtered, ih, ih, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

omit [DecidableEq ι] in
theorem FilteredSimulation.one (ι α : Type) [Fintype ι] [Fintype α] [DecidableEq α] (d : ℕ) :
    FilteredSimulation d (fun _ : ι → Bool ↦ (1 : Matrix α α ℂ)) 0 := by
  refine ⟨le_rfl, fun _ ↦ one_mem _, fun _ _ ↦ 1, .refl _ _, ?_⟩
  intro b m q i hm _
  rw [filtered_const _ hm, sub_self, norm_zero, remainder]
  positivity

omit [DecidableEq ι] in
private theorem Encoding.trajectory (h : Encoding H d C G)
    (hh : ∀ b, (H b).IsHermitian) (hb : ∀ b, ‖H b‖ ≤ C) (hd : 0 < d)
    (hp : ∀ b, P b ∈ unitary _) (hu : Passage d (fun _ _ ↦ 1) U)
    (he : ∀ b m q i, 0 < m → i + m + 2 * q ≤ 4 * m →
      ‖filtered (U b) m q i - P b‖ ≤ remainder a q)
    (b : Str) (hm : 0 < m) (hi : i + m + 2 * q ≤ 4 * m) (ht : 0 ≤ T) :
    ‖filtered (output G C U T b) m q i - (H b).hermitianUnitaryPath T * P b‖ ≤
      remainder (a + C * T) q := by
  induction q generalizing i T with
  | zero =>
    have hq := (hu.trans (h.passage U ht)).filter_norm hd hm hi b
    have hv : (H b).hermitianUnitaryPath T * P b ∈ unitary _ :=
      mul_mem (mem_unitaryGroup_iff.mpr
        (hermitianUnitaryPath_mul_conjTranspose _ (hh b) T)) (hp b)
    have hw := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
      (L := (H b).hermitianUnitaryPath T * P b) hv.1
    apply (norm_sub_le _ _).trans
    simp only [remainder, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    linarith
  | succ q ih =>
    let R (s : ℝ) := (H b).hermitianUnitaryPath s * P b
    let F (s : ℝ) := filtered (output G C U s b) m
    let D (s : ℝ) := F s (q + 1) i - R s
    let dD (s : ℝ) := advance C (H b) (F s q i) (F s q (i + 1)) (F s q (i + 2)) -
      (Complex.I • H b) * R s
    have hd' (s : ℝ) : HasDerivAt D (dD s) s := by
      have hR : HasDerivAt R ((Complex.I • H b) * R s) s := by
        have h₀ : HasDerivAt (H b).hermitianUnitaryPath
            ((Complex.I • H b) * (H b).hermitianUnitaryPath s) s :=
          hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H b) s
        simpa only [R, Matrix.mul_assoc] using h₀.mul_const (P b)
      exact (h.filter_deriv U b m q i s).sub hR
    have h₀ : ‖D 0‖ ≤ remainder (a + C * 0) (q + 1) := by
      have hu₀ : output G C U 0 b = U b := funext fun i ↦ relax_zero _ _ _
      simpa only [D, F, R, hu₀, hermitianUnitaryPath_zero, Matrix.one_mul, mul_zero, add_zero]
        using he b m (q + 1) i hm hi
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun s _ ↦ (hd' s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd' s).hasDerivWithinAt) h₀ (remainder_deriv a C q) ?_ (Set.right_mem_Icc.mpr ht)
    exact fun s hs ↦ norm_advance h.nonneg (hb b)
      (ih (i := i) (by omega) hs.1) (ih (i := i + 1) (by omega) hs.1)
      (ih (i := i + 2) (by omega) hs.1)

omit [DecidableEq ι] [Fintype α] in
private theorem Encoding.signed_hermitian (h : Encoding H d C G) (b : Str) :
    ((2 : ℂ) • H b).IsHermitian := by
  rw [← h.signed]
  unfold IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [conjTranspose_smul, star_portSign, (h.psd l).isHermitian.eq]

omit [DecidableEq ι] [Fintype α] in
/-- Signed positive sums represent Hermitian generators. -/
theorem Encoding.hermitian (h : Encoding H d C G) (b : Str) : (H b).IsHermitian := by
  have he := (h.signed_hermitian b).eq
  rw [conjTranspose_smul, star_ofNat] at he
  simpa only [IsHermitian, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] using
    congrArg (fun A : Op ↦ (2 : ℂ)⁻¹ • A) he

open scoped MatrixOrder

omit [DecidableEq ι] in
/-- The total positive weight controls the norm with no dimension factor. -/
theorem Encoding.norm_le (h : Encoding H d C G) (b : Str) : ‖H b‖ ≤ C := by
  have he (l : Reg) : -(G l) ≤ portSign l b • G l ∧ portSign l b • G l ≤ G l := by
    have hn : 0 ≤ G l := (h.psd l).nonneg
    have ht := (neg_nonpos.mpr hn).trans hn
    rcases mul_self_eq_one_iff.mp (portSign_mul_self l b) with hz | hz
    · rw [hz, one_smul]
      exact ⟨ht, le_rfl⟩
    rw [hz, neg_one_smul]
    exact ⟨le_rfl, ht⟩
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ (he l).1)
  have hr := Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ (he l).2)
  rw [Finset.sum_neg_distrib, h.total, h.signed] at hl
  rw [h.total, h.signed] at hr
  have hn := IsSelfAdjoint.norm_le_max_of_le_of_le hl hr (h.signed_hermitian b).isSelfAdjoint
  have hu : ‖(1 : Op)‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (by simp)
  rw [norm_neg, max_self, norm_smul, norm_smul, Complex.norm_ofNat, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) h.nonneg)] at hn
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
    (hn.trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) h.nonneg) hu))

omit [DecidableEq ι] in
/-- Each pulse adds its integrated budget, independently of the number
of switches. -/
theorem FilteredSimulation.pulse (p : FilteredSimulation d P a)
    (h : Encoding H d C G) (hd : 0 < d) (ht : 0 ≤ T) :
    FilteredSimulation d (fun b ↦ (H b).hermitianUnitaryPath T * P b) (a + C * T) := by
  obtain ⟨ha, hp, U, hu, he⟩ := p
  refine ⟨add_nonneg ha (mul_nonneg h.nonneg ht), fun b ↦ mul_mem ?_ (hp b), output G C U T,
    hu.trans (h.passage U ht), fun b m q i hm hi ↦ ?_⟩
  · exact mem_unitaryGroup_iff.mpr (hermitianUnitaryPath_mul_conjTranspose _ (h.hermitian b) T)
  exact h.trajectory h.hermitian h.norm_le hd hp hu he b hm hi ht

omit [DecidableEq ι] in
/-- A looser budget changes no other parameter. -/
theorem FilteredSimulation.mono (p : FilteredSimulation d P a) (ht : a ≤ t) :
    FilteredSimulation d P t := by
  obtain ⟨ha, hp, U, hu, he⟩ := p
  refine ⟨ha.trans ht, hp, U, hu, fun b m q i hm hi ↦ (he b m q i hm hi).trans ?_⟩
  unfold remainder
  gcongr

omit [DecidableEq ι] in
/-- Factorial precision from one word and its amplification. -/
theorem FilteredSimulation.query (p : FilteredSimulation d P a)
    (hd : 0 < d) (hq : 0 < q) :
    ∃ n ≤ (8 * q + 2) * d, BlockQuery P n (2 * remainder a q) := by
  let m := (2 * q + 2) / 3
  have hm : 0 < m := by unfold m; omega
  have hi : 0 + m + 2 * q ≤ 4 * m := by unfold m; omega
  obtain ⟨_, hp, U, hu, he⟩ := p
  refine ⟨_, ?_, hu.filter_query hd hm hi hp (fun b ↦ he b m q 0 hm hi)⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold m; omega)

omit [Fintype α] [DecidableEq α] in
private theorem walsh_hermitian (hh : ∀ b, (H b).IsHermitian) (S : Finset ι) :
    (walsh H S).IsHermitian := by
  unfold IsHermitian walsh
  rw [conjTranspose_smul, conjTranspose_sum, star_inv₀, star_natCast]
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ by rw [conjTranspose_smul, star_parityOn, (hh b).eq]

omit [Fintype α] [DecidableEq α] [DecidableEq ι] in
private theorem sum_supported {β : Type} [AddCommMonoid β] (f : Finset ι → β)
    (h : ∀ S, d < S.card → f S = 0) :
    (∑ S : {S : Finset ι // S.card ≤ d}, f S.val) = ∑ S, f S := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun S : Finset ι ↦ S.card ≤ d) f
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun S : {S : Finset ι // ¬ S.card ≤ d} ↦ f S.val)
    (fun S _ ↦ h _ (lt_of_not_ge S.property)), add_zero] at he
  exact he

omit [Fintype α] in
/-- An operator majorant for the positive and negative parts of each
Walsh coefficient suffices. The budget is the norm of the sum of
the majorants and may be smaller than the sum of coefficient norms. -/
theorem encoding_of_majorant [Finite α] {B : Finset ι → Op}
    (hw : ∀ S, d < S.card → walsh H S = 0)
    (hc : 0 ≤ C) (hu : ∑ S, B S ≤ C • (1 : Op))
    (hb : ∀ S, -(B S) ≤ walsh H S ∧ walsh H S ≤ B S) :
    ∃ G, Encoding H d C G := by
  let _ := Fintype.ofFinite α
  let R := C • (1 : Op) - ∑ S : {S : Finset ι // S.card ≤ d}, B S.val
  have hr : 0 ≤ R := by
    apply sub_nonneg.mpr
    refine le_trans ?_ hu
    have he := Fintype.sum_subtype_add_sum_subtype (fun S : Finset ι ↦ S.card ≤ d) B
    rw [← he]
    apply le_add_of_nonneg_right
    refine Finset.sum_nonneg fun S _ ↦ ?_
    have hn := (hb S.val).1.trans (hb S.val).2
    have hhn := neg_le_iff_add_nonneg.mp hn
    rw [← two_smul ℝ] at hhn
    simpa using smul_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹) hhn
  let W (S : {S : Finset ι // S.card ≤ d}) := B S.val + if S.val = ∅ then R else 0
  have ht : ∑ S, W S = C • (1 : Op) := by
    let o : {S : Finset ι // S.card ≤ d} := ⟨∅, Nat.zero_le _⟩
    have hp (S : {S : Finset ι // S.card ≤ d}) : S.val = ∅ ↔ S = o :=
      ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simp only [W, Finset.sum_add_distrib, hp, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    unfold R
    abel
  let G : Port ι d → Op := fun l ↦
    if l.2 then W l.1 - walsh H l.1.val else W l.1 + walsh H l.1.val
  refine ⟨G, hc, ?_, ?_, ?_⟩
  · intro l
    have hl : B l.1.val ≤ W l.1 :=
      le_add_of_nonneg_right (by split <;> first | exact hr | exact le_rfl)
    rw [← nonneg_iff_posSemidef]
    unfold G
    split
    · exact sub_nonneg.mpr ((hb _).2.trans hl)
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp ((neg_le_neg hl).trans (hb _).1)
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, G, ↓reduceIte, Bool.false_eq_true]
    simp only [sub_add_add_cancel, Finset.sum_add_distrib, ht, two_mul, add_smul]
  intro b
  have hu (S : {S : Finset ι // S.card ≤ d}) :
      ∑ v : Bool, portSign (S, v) b • G (S, v) =
        (2 : ℂ) • (parityOn S.val b • walsh H S.val) := by
    simp only [Fintype.sum_bool, portSign, G, ↓reduceIte, Bool.false_eq_true, neg_smul, smul_add,
      smul_sub, two_smul]
    abel
  rw [Fintype.sum_prod_type]
  simp_rw [hu]
  rw [← Finset.smul_sum, sum_supported (fun S ↦ parityOn S b • walsh H S)
    (fun S hS ↦ by rw [hw S hS, smul_zero]), walsh_inversion]

/-- The sum of the Walsh norms gives a budget for every finite-degree
Hermitian family. -/
theorem encoding_of_walsh (hh : ∀ b, (H b).IsHermitian)
    (hw : ∀ S, d < S.card → walsh H S = 0) :
    ∃ G, Encoding H d (mass 1 H) G := by
  refine encoding_of_majorant (B := fun S ↦ ‖walsh H S‖ • (1 : Op)) hw (mass_nonneg le_rfl H) ?_ ?_
  · simp only [mass, one_pow, one_mul, ← Finset.sum_smul, le_refl]
  intro S
  have hs := (walsh_hermitian hh S).isSelfAdjoint
  simpa only [Algebra.algebraMap_eq_smul_one] using And.intro
    (IsSelfAdjoint.neg_algebraMap_norm_le_self _ hs) (IsSelfAdjoint.le_algebraMap_norm_self _ hs)

/-- Operator Parseval estimate with a uniform norm bound. -/
theorem walsh_squares_le (hh : ∀ b, (H b).IsHermitian) (hc : 0 ≤ C)
    (hu : ∀ b, ‖H b‖ ≤ C) :
    ∑ S, (walsh H S) ^ 2 ≤ C ^ 2 • (1 : Op) := by
  have he : (∑ S, (walsh H S) ^ 2) = walsh (fun b ↦ H b * H b) ∅ := by
    rw [walsh_mul]
    exact Finset.sum_congr rfl fun S _ ↦ by
      rw [pow_two, show symmDiff S (∅ : Finset ι) = S from symmDiff_bot S]
  have ht : 0 ≤ ∑ S, (walsh H S) ^ 2 :=
    Finset.sum_nonneg fun S _ ↦ (walsh_hermitian hh S).isSelfAdjoint.sq_nonneg
  rw [← Algebra.algebraMap_eq_smul_one,
    ← CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) ht, he]
  apply norm_walsh_le
  intro b
  rw [pow_two]
  exact (norm_mul_le _ _).trans (mul_le_mul (hu b) (hu b) (norm_nonneg _) hc)

private theorem quadratic_majorant {A : Op} (ha : A.IsHermitian) {u : ℝ} (hu : 0 < u) :
    -(u⁻¹ • A ^ 2 + (u / 4) • (1 : Op)) ≤ A ∧ A ≤ u⁻¹ • A ^ 2 + (u / 4) • (1 : Op) := by
  have hp : IsSelfAdjoint ((u / 2) • (1 : Op)) :=
    IsSelfAdjoint.smul (IsSelfAdjoint.all _) (by simp [IsSelfAdjoint])
  have h₁ := smul_nonneg (inv_nonneg.mpr hu.le) (ha.isSelfAdjoint.add hp).sq_nonneg
  have h₂ := smul_nonneg (inv_nonneg.mpr hu.le) (ha.isSelfAdjoint.sub hp).sq_nonneg
  have hi : Function.Injective (fun B : Op ↦ u • B) := by
    intro B D he
    simpa [inv_smul_smul₀ hu.ne'] using congrArg (u⁻¹ • ·) he
  constructor
  · rw [neg_le_iff_add_nonneg]
    refine h₁.trans_eq ?_
    apply hi
    simp only [smul_add, smul_inv_smul₀ hu.ne', pow_two, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  rw [← sub_nonneg]
  refine h₂.trans_eq ?_
  apply hi
  simp only [smul_sub, smul_add, smul_inv_smul₀ hu.ne', pow_two, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  module

private theorem quadratic_budget {L u : ℝ} (hL : 0 < L) (hc : 0 < C)
    (he : u = 2 * C / L) (hn : (n : ℝ) ≤ L ^ 2) :
    u⁻¹ * C ^ 2 + n * (u / 4) ≤ L * C := by
  have hu : 0 < u := he.symm ▸ (by positivity : 0 < 2 * C / L)
  apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hn
    (by positivity : 0 ≤ u / 4)))
  rw [he]
  exact le_of_eq (by field_simp; ring)

/-- A degree-d family with at most L² nonvanishing Walsh coefficients
and norm at most C admits budget LC, with no commutativity hypothesis.
This includes every two-bit Hermitian function with L = 2. -/
theorem encoding_of_sparse (hh : ∀ b, (H b).IsHermitian) (hc : 0 ≤ C)
    (hu : ∀ b, ‖H b‖ ≤ C) (hw : ∀ S, d < S.card → walsh H S = 0)
    (A : Finset (Finset ι)) (ha : ∀ S ∉ A, walsh H S = 0)
    {L : ℝ} (hL : 0 < L) (hn : (A.card : ℝ) ≤ L ^ 2) :
    ∃ G, Encoding H d (L * C) G := by
  rcases hc.eq_or_lt with he | hc
  · subst C
    have hz : ∀ S, walsh H S = 0 := fun S ↦ norm_le_zero_iff.mp (norm_walsh_le hu S)
    simpa only [mass, hz, norm_zero, mul_zero, Finset.sum_const_zero]
      using encoding_of_walsh hh hw
  let u := 2 * C / L
  have hp : 0 < u := by unfold u; positivity
  let B (S : Finset ι) := u⁻¹ • (walsh H S) ^ 2 + if S ∈ A then (u / 4) • (1 : Op) else 0
  refine encoding_of_majorant (B := B) hw (by positivity) ?_ ?_
  · have he : (∑ S : Finset ι, if S ∈ A then (u / 4) • (1 : Op) else 0) =
        (A.card * (u / 4) : ℝ) • (1 : Op) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    unfold B
    rw [Finset.sum_add_distrib, he, ← Finset.smul_sum]
    have ht := smul_le_smul_of_nonneg_left (walsh_squares_le hh hc.le hu) (inv_nonneg.mpr hp.le)
    refine (add_le_add ht le_rfl).trans ?_
    rw [smul_smul, ← add_smul]
    exact smul_le_smul_of_nonneg_right (quadratic_budget hL hc rfl hn) zero_le_one
  intro S
  by_cases hs : S ∈ A
  · simpa only [B, ite_eq_left hs] using quadratic_majorant (walsh_hermitian hh S) hp
  simp [B, hs, ha S hs]

omit [DecidableEq ι] [Fintype α] in
/-- Each summand may use a different set of parity characters. -/
theorem encoding_sum {β : Type} [Fintype β] {A : β → Str → Op} {w : β → ℝ}
    (h : ∀ j, ∃ G, Encoding (A j) d (w j) G) :
    ∃ G, Encoding (fun b ↦ ∑ j, A j b) d (∑ j, w j) G := by
  choose G hG using h
  refine ⟨fun l ↦ ∑ j, G j l, Finset.sum_nonneg fun j _ ↦ (hG j).nonneg, ?_, ?_, ?_⟩
  · intro l
    exact nonneg_iff_posSemidef.mp
      (Finset.sum_nonneg fun j _ ↦ nonneg_iff_posSemidef.mpr ((hG j).psd l))
  · rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ (hG j).total
  intro b
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (hG j).signed b

omit [DecidableEq ι] in
/-- A function of two bits admits a budget twice the norm bound. -/
theorem encoding_of_pair (hh : ∀ b, (H b).IsHermitian) (hc : 0 ≤ C)
    (hu : ∀ b, ‖H b‖ ≤ C) {D : Finset ι} (hd : D.card ≤ 2)
    (he : ∀ b c, (∀ i ∈ D, b i = c i) → H b = H c) :
    ∃ G, Encoding H 2 (2 * C) G := by
  classical
  refine encoding_of_sparse hh hc hu (fun S h ↦ walsh_eq_zero he
    (fun hs ↦ h.not_ge ((Finset.card_le_card hs).trans hd))) D.powerset
    (fun S h ↦ walsh_eq_zero he (mt Finset.mem_powerset.mpr h)) (by norm_num) ?_
  rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) hd

/-- A geometric bound with a base decreasing as the inverse order. -/
theorem remainder_le (ha : 0 ≤ a) (hq : 0 < q) :
    remainder a q ≤ 3 * (2 * Real.exp 1 * a / q) ^ q := by
  have h := Real.pow_div_factorial_le_exp (q : ℝ) (Nat.cast_nonneg q) q
  rw [← mul_one (q : ℝ), Real.exp_natCast_mul] at h
  rw [mul_one] at h
  calc
    remainder a q = 3 * (2 * a / q) ^ q * ((q : ℝ) ^ q / q.factorial) := by
      unfold remainder
      rw [div_pow]
      field_simp
    _ ≤ 3 * (2 * a / q) ^ q * Real.exp 1 ^ q := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow]; congr 2; ring

end QuantumCircuit.Oracle

/-! ## Application to edge programs -/

open ManyBody ManyBody.WeakLink ManyBody.WeakLink.Fibre

namespace QuantumCircuit

open Oracle

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {X : V → Type} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
  {G : LayeredGraph V E} {u : ι → V} {x : V} {T δ : ℝ} {q m : ℕ}
  [Fintype ι] {D : Finset V} {U : (ι → Bool) → Matrix (Config X) (Config X) ℂ}
  {ρ B : Matrix (Config X) (Config X) ℂ}

/-- One pulse has a positive encoding with budget at most twice
the total strength of edges inside the retained region. -/
theorem slice_encoding (H : G.Slice X u D) :
    ∃ A, Encoding H.ham 2 (2 * internalWeight G D) A := by
  classical
  rw [internalWeight, Finset.sum_filter, Finset.mul_sum]
  refine encoding_sum (A := fun e b ↦ H.term b e) fun e ↦ ?_
  obtain ⟨I, hI, _, he⟩ := H.depends e
  refine encoding_of_pair (fun b ↦ (H.allowed b e).1)
    (ite_nonneg (G.nonneg e) le_rfl) (fun b ↦ ?_) hI he
  split
  · exact (H.allowed b e).2.2
  next h => rw [H.inactive b e h, norm_zero]

private theorem program_append (p : G.Program X u D T U) {a : ℝ}
    {P : (ι → Bool) → Matrix (Config X) (Config X) ℂ} (hp : FilteredSimulation 2 P a) :
    FilteredSimulation 2 (fun b ↦ U b * P b) (a + 2 * internalWeight G D * T) := by
  induction p generalizing P a with
  | nil => simpa only [Matrix.one_mul, mul_zero, add_zero]
  | @cons t τ W H hτ _ ih =>
    obtain ⟨A, ha⟩ := slice_encoding H
    simpa only [Matrix.mul_assoc, mul_add, add_assoc] using ih (hp.pulse ha (by decide) hτ)

/-- One circuit simulates a whole program, including switches
between terms controlled by unrelated pairs of bits. -/
theorem program_filtered (p : G.Program X u D T U) :
    FilteredSimulation 2 U (2 * internalWeight G D * T) := by
  simpa only [Matrix.mul_one, zero_add] using
    program_append p (FilteredSimulation.one ι (Config X) 2)

variable [DecidableEq ι]

/-- **Factorial error for ordinary bit queries.** The output observable
may be global. Neither the load nor the switch count enters the estimate. -/
theorem program_query_factorial [Nonempty ι] (p : G.Program X u D T U)
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) (hb : B.IsHermitian) (hB : ‖B‖ ≤ 1)
    (hq : 0 < q) :
    QueryUpperBound (fun b ↦ (ρ * ((U b)ᴴ * B * U b)).trace)
      ((16 * q + 4 : ℕ) : ℝ) (12 * (4 * internalWeight G D * T) ^ q / q.factorial) := by
  obtain ⟨n, hn, hu⟩ := (program_filtered p).query (by decide) hq
  refine (hu.observed (fun b ↦ (p.schedule b).unitary) hρ h₁ hb hB).approx
    (Nat.cast_le.mpr (by omega)) fun _ ↦ ?_
  rw [sub_self, norm_zero, add_zero, remainder]
  exact le_of_eq (by ring)

/-- A uniform cost for every load at a specified precision. -/
theorem simulationCost_factorial (hm : 0 < m) (hq : 0 < q)
    (he : 12 * (4 * internalWeight G Finset.univ * T) ^ q / q.factorial ≤ δ) :
    simulationCost G x m T δ ≤ 16 * q + 4 := by
  have : Nonempty (Fin m × V) := ⟨⟨0, hm⟩, x⟩
  apply Nat.sInf_le
  rintro X _ _ f ⟨U, ρ, B, p, hρ, h₁, _, hb, hB, hf⟩
  refine (program_query_factorial p hρ h₁ hb hB hq).approx le_rfl fun b ↦ ?_
  rwa [hf, sub_self, norm_zero, add_zero]

/-- Spatial truncation and coherent simulation on the retained box.
Accuracy has one term for each approximation. -/
theorem LocalMean.query_factorial [Nonempty ι] {Y : Type} [Fintype Y] [DecidableEq Y]
    {F : Fibre Y E} {n : ℕ} {j r v s : ℝ} {ds : List ℕ}
    {u : ι → Vertex Y n} {x : Vertex Y n} {f : (ι → Bool) → ℂ}
    {X : Vertex Y n → Type} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    (g : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r) (hjr : j ≤ r)
    (hb : Balanced ds j r v) (hs : 0 ≤ s)
    (p : LocalMean (F.graph n (fun _ ↦ hj.le) hr) X u x T f) (hm : LoadAtMost u m)
    (hq : 0 < q) :
    let W := enlargement ds.length s * coneVolume ds n v r T
    QueryUpperBound f (min (m * W) ((16 * q + 4 : ℕ) : ℝ))
      (12 * (8 * (ds.length + 1 : ℝ) * r * W * T) ^ q / q.factorial + Real.exp (-s)) := by
  have : Nonempty Y := ⟨x.2⟩
  obtain ⟨U, ρ, B, hp, hρ, h₁, hsup, hbase, hB, he⟩ := p
  have ht := (hp.schedule (fun _ ↦ false)).nonneg
  obtain ⟨U', hw, herr⟩ := g.simulate hj hr hjr hb hs x hp
  have hc := g.lightBox_card x (hj.le.trans hb.1) hr.le ht hs
  have hv := le_trans (Nat.cast_nonneg _) hc
  let G := F.graph n (fun _ ↦ hj.le) hr
  let D := F.lightBox x ds.length v r T s
  intro W
  have hcost : 4 * internalWeight G D * T ≤ 8 * (ds.length + 1 : ℝ) * r * W * T := by
    have hi := (internalWeight_box g hj hr hjr D).trans (mul_le_mul_of_nonneg_left hc
      (by positivity))
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)) ht
  have hw' : QueryUpperBound (fun b ↦ (ρ * ((U' b)ᴴ * B * U' b)).trace)
      (min (m * W) ((16 * q + 4 : ℕ) : ℝ))
      (12 * (8 * (ds.length + 1 : ℝ) * r * W * T) ^ q / q.factorial) := by
    rcases le_total (m * W) ((16 * q + 4 : ℕ) : ℝ) with h | h
    · rw [min_eq_left h]
      refine (readout_of_program hw hρ h₁ hbase hB).query.approx
        (g.card_addresses x (hj.le.trans hb.1) hr.le ht hs hm) fun b ↦ ?_
      rw [sub_self, norm_zero, add_zero]
      have : 0 ≤ W := hv
      positivity
    rw [min_eq_right h]
    refine (program_query_factorial hw hρ h₁ hbase hB hq).approx le_rfl fun _ ↦ ?_
    rw [sub_self, norm_zero, add_zero]
    have : 0 ≤ internalWeight G D := internalWeight_nonneg
    gcongr
  refine hw'.approx le_rfl fun b ↦ add_le_add_right ?_ _
  rw [← he b, ← trace_sub, ← mul_sub]
  refine (hρ.norm_trace_mul_le _).trans ?_
  rw [h₁, Complex.one_re, one_mul]
  exact (herr B hsup b).trans (mul_le_of_le_one_left (Real.exp_pos _).le hB)

end QuantumCircuit
