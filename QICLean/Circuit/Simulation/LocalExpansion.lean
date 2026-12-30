/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.WalshQuery
public import QICLean.ManyBody.Dynamics.LocalProgram
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import QICLean.ManyBody.Sites.Twirl
import QICLean.Analysis.Isometry.FramePerturbation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QICLean.Analysis.Exponential.HermitianUnitaryPath

/-!
# Short-time Walsh expansion of a local observable

Each commutator with an edge can reach at most one additional site
and use at most two additional records. With total incident strength
at most J and Walsh weight z ≥ 1 per bit, propagation of the absolute
mass for time T thus costs at most (1 - 8 J z² T)^(-k) on a k-site
observable, while the denominator is positive. The estimate covers
arbitrarily many switches and arbitrary finite site dimensions.

For z ≥ 2 and 16 J z² T ≤ 1, three passes through the expansion
truncated at degree n give a 3n-call XOR circuit with error at most
4/z^(n+1) in any single-site mean.
-/

@[expose] public section

open Matrix ManyBody ManyBody.WeakLink Set MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace QuantumCircuit

open Oracle

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {z J t τ : ℝ}

local notation "Input" => (ι → Bool)

private theorem mass_increment {α : Type} [DecidableEq α] [Fintype α]
    {F V : ℝ → Input → Matrix α α ℂ} (hz : 1 ≤ z) (ht : 0 ≤ t)
    (hd : ∀ b s, HasDerivAt (fun x ↦ F x b) (V s b) s)
    (hc : ∀ b, Continuous fun s ↦ V s b) {g g' : ℝ → ℝ}
    (hg : ∀ s ∈ Icc 0 t, HasDerivAt g (g' s) s)
    (hg' : ContinuousOn g' (Icc 0 t)) (hb : ∀ s ∈ Icc 0 t, mass z (V s) ≤ g' s) :
    mass z (F t) ≤ mass z (F 0) + (g t - g 0) := by
  let a (S : Finset ι) (s : ℝ) := walsh (V s) S
  have ha (S : Finset ι) : Continuous (a S) := by
    unfold a walsh
    exact (continuous_finsetSum Finset.univ
      fun b _ ↦ (hc b).const_smul (parityOn S b)).const_smul (Fintype.card Input : ℂ)⁻¹
  have hD (S : Finset ι) (s : ℝ) :
      HasDerivAt (fun x ↦ walsh (F x) S) (a S s) s := by
    exact (HasDerivAt.fun_sum (u := Finset.univ) (A := fun b x ↦ parityOn S b • F x b)
      fun b _ ↦ (hd b s).const_smul (parityOn S b)).const_smul (Fintype.card Input : ℂ)⁻¹
  have hS (S : Finset ι) : ‖walsh (F t) S‖ ≤ ‖walsh (F 0) S‖ +
      ∫ s in (0 : ℝ)..t, ‖a S s‖ := by
    have h := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := a S) ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hD S x)
      ((ha S).intervalIntegrable _ _)] at h
    exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans h))
  have hgi := hg'.intervalIntegrable_of_Icc (μ := volume) ht
  have hc' : Continuous (fun s ↦ mass z (V s)) :=
    continuous_finsetSum _ fun S _ ↦ continuous_const.mul (ha S).norm
  have h := intervalIntegral.integral_mono_on ht (hc'.intervalIntegrable _ _) hgi hb
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (by
    simpa only [uIcc_of_le ht] using hg : ∀ x ∈ uIcc 0 t, HasDerivAt g (g' x) x) hgi] at h
  refine le_trans ?_ (add_le_add_right h _)
  unfold mass
  rw [intervalIntegral.integral_finsetSum
    (f := fun S s ↦ z ^ S.card * ‖a S s‖)
    (fun S _ ↦ (continuous_const.mul (ha S).norm).intervalIntegrable _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hS S) (by positivity)

private noncomputable def profile (q t : ℝ) (k : ℕ) : ℝ := (1 - q * t)⁻¹ ^ k

variable {q s C : ℝ}

private theorem profile_pos (h : q * t < 1) (k : ℕ) : 0 < profile q t k := by
  unfold profile
  exact pow_pos (inv_pos.mpr (sub_pos.mpr h)) _

private theorem profile_one (hq : 0 ≤ q) (ht : 0 ≤ t) (h : q * t < 1) (k : ℕ) :
    1 ≤ profile q t k := by
  apply one_le_pow₀
  exact (one_le_inv₀ (sub_pos.mpr h)).mpr (sub_le_self _ (mul_nonneg hq ht))

private theorem profile_mono (hq : 0 ≤ q) (hs : 0 ≤ s) (hst : s ≤ t) (h : q * t < 1)
    {k l : ℕ} (hk : k ≤ l) : profile q s k ≤ profile q t l := by
  have hw : (1 - q * s)⁻¹ ≤ (1 - q * t)⁻¹ :=
    (inv_le_inv₀ (sub_pos.mpr ((mul_le_mul_of_nonneg_left hst hq).trans_lt h))
      (sub_pos.mpr h)).mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left hst hq) _)
  have hu : 1 ≤ (1 - q * t)⁻¹ := (one_le_inv₀ (sub_pos.mpr h)).mpr
    (sub_le_self _ (mul_nonneg hq (hs.trans hst)))
  exact (pow_le_pow_left₀ (by simpa [profile] using
    (profile_pos ((mul_le_mul_of_nonneg_left hst hq).trans_lt h) 1).le)
    hw k).trans (pow_le_pow_right₀ hu hk)

private theorem profile_deriv (h : q * (t + s) < 1) (k : ℕ) :
    HasDerivAt (fun r ↦ profile q (t + r) k)
      (q * k * profile q (t + s) (k + 1)) s := by
  have hd : HasDerivAt (fun r ↦ 1 - q * (t + r)) (-(q * 1)) s :=
    (((hasDerivAt_id' s).const_add t).const_mul q).const_sub 1
  have h₀ := (sub_pos.mpr h).ne'
  refine ((hd.inv h₀).pow k).congr_deriv ?_
  cases k with
  | zero => simp
  | succ k =>
    simp only [profile, Nat.add_sub_cancel, Pi.inv_apply, inv_pow]
    field_simp
    ring

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : LayeredGraph V E} {X : V → Type} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    {u : ι → V} {D S : Finset V}

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {A B U : (ι → Bool) → Matrix (Config X) (Config X) ℂ}

private noncomputable def evolved (U A : Input → Op) (b : Input) : Op :=
  (U b)ᴴ * A b * U b

private def Controls (X : V → Type) [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    (U : Input → Matrix (Config X) (Config X) ℂ) (z q t C : ℝ) : Prop :=
  ∀ (S : Finset V) (A : Input → Matrix (Config X) (Config X) ℂ),
    (∀ b, A b ∈ supportedOperators X S) →
    mass z (evolved U A) ≤ C * profile q t S.card * mass z A

private theorem Controls.coarse (hz : 1 ≤ z) (hq : 0 ≤ q) (ht : 0 ≤ t) (h : q * t < 1)
    (hu : ∀ b, U b ∈ unitary Op) :
    Controls X U z q t ((2 * z) ^ Fintype.card ι) := by
  intro S A _
  have hn : ∀ b, ‖evolved U A b‖ ≤ mass z A := by
    intro b
    rw [evolved, CStarRing.norm_mul_mem_unitary _ (hu b), ← Matrix.star_eq_conjTranspose,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu b))]
    exact norm_le_mass hz A b
  refine (mass_le_of_depends (D := Finset.univ) hz hn ?_).trans ?_
  · exact fun b c h ↦ by rw [show b = c from funext fun i ↦ h i (Finset.mem_univ _)]
  rw [Finset.card_univ]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (profile_one hq ht h _)) (mass_nonneg hz A)

private noncomputable def bracket (A B : Input → Op) (b : Input) : Op :=
  Complex.I • (A b * B b - B b * A b)

omit [Fintype E] in
private theorem bracket_mass (hz : 1 ≤ z) (H : G.Slice X u D) (e : E) (A : Input → Op) :
    mass z (bracket A (fun b ↦ H.term b e)) ≤ 8 * z ^ 2 * mass z A * G.weight e := by
  let B := fun b ↦ H.term b e
  have hb : mass z B ≤ (2 * z) ^ 2 * G.weight e := by
    obtain ⟨I,hi,_,he⟩ := H.depends e
    exact (mass_le_of_depends hz (fun b ↦ (H.allowed b e).2.2) he).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 2 * z) hi) (G.nonneg _))
  unfold bracket
  rw [mass_smul, Complex.norm_I, one_mul]
  refine (mass_sub_le hz _ _).trans ((add_le_add (mass_mul_le hz A B)
    (mass_mul_le hz B A)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (mass_nonneg hz A))
    (mul_le_mul_of_nonneg_right hb (mass_nonneg hz A))).trans_eq ?_
  ring

omit [Fintype E] in
private theorem Controls.edge (hz : 1 ≤ z) (hq : 0 ≤ q) (ht : 0 ≤ t) (h : q * t < 1)
    (hC : 0 ≤ C) (hu : Controls X U z q t C)
    (H : G.Slice X u D) (e : E) (hA : ∀ b, A b ∈ supportedOperators X S) :
    mass z (evolved U (bracket A (fun b ↦ H.term b e))) ≤
      C * profile q t (S.card + 1) * (8 * z ^ 2 * mass z A) *
        ∑ x ∈ S, if x ∈ G.pair e then G.weight e else 0 := by
  have ha := mass_nonneg hz A
  have hp := profile_pos h (S.card + 1)
  have hn (x : V) (_ : x ∈ S) : 0 ≤ if x ∈ G.pair e then G.weight e else 0 :=
    ite_nonneg (G.nonneg e) le_rfl
  by_cases hd : Disjoint S (G.pair e)
  · have he : evolved U (bracket A (fun b ↦ H.term b e)) = (fun _ ↦ 0) := by
      funext b
      have hc := commute_of_mem_supportedOperators_of_disjoint
        (hA b) (H.allowed b e).2.1 hd
      simp [evolved, bracket, hc.eq]
    rw [he]
    refine (mass_const_le hz _ _).trans ?_
    rw [norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg hn)
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp hd
  have hc : (S ∪ G.pair e).card ≤ S.card + 1 := by
    have hp : (G.pair e).card ≤ 2 := Finset.card_le_two
    have hi : 1 ≤ (S ∩ G.pair e).card :=
      Finset.one_le_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hx,hx'⟩⟩
    have := Finset.card_union_add_card_inter S (G.pair e)
    omega
  have hw : G.weight e ≤ ∑ x ∈ S, if x ∈ G.pair e then G.weight e else 0 := by
    simpa only [ite_eq_left hx'] using Finset.single_le_sum hn hx
  have hs (b : Input) : bracket A (fun b ↦ H.term b e) b ∈ supportedOperators X (S ∪ G.pair e) := by
    have h₁ := supportedOperators_mono (D' := S ∪ G.pair e) Finset.subset_union_left (hA b)
    have h₂ := supportedOperators_mono (D' := S ∪ G.pair e)
      Finset.subset_union_right (H.allowed b e).2.1
    exact (supportedOperators X _).smul_mem (sub_mem (mul_mem h₁ h₂) (mul_mem h₂ h₁)) _
  refine (hu _ _ hs).trans ?_
  rw [mul_assoc (C * _)]
  have hh := mass_nonneg hz (bracket A (fun b ↦ H.term b e))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (profile_mono hq ht le_rfl h hc) hC)
    ((bracket_mass hz H e A).trans (mul_le_mul_of_nonneg_left hw (by positivity))) hh
    (by positivity)

private theorem Controls.growth (hz : 1 ≤ z) (hJ : 0 ≤ J)
    (hg : ∀ x, ∑ e with x ∈ G.pair e, G.weight e ≤ J) (ht : 0 ≤ t)
    (h : 8 * J * z ^ 2 * t < 1) (hC : 0 ≤ C) (hu : Controls X U z (8 * J * z ^ 2) t C)
    (H : G.Slice X u D) (hA : ∀ b, A b ∈ supportedOperators X S) :
    mass z (evolved U (bracket A H.ham)) ≤
      C * (8 * J * z ^ 2 * S.card * profile (8 * J * z ^ 2) t (S.card + 1)) * mass z A := by
  let q := 8 * J * z ^ 2
  have ha := mass_nonneg hz A
  have hp := profile_pos h (S.card + 1)
  let K := C * profile q t (S.card + 1) * (8 * z ^ 2 * mass z A)
  have hK : 0 ≤ K := by unfold K q; positivity
  have he : evolved U (bracket A H.ham) =
      (fun b ↦ ∑ e, evolved U (bracket A (fun b ↦ H.term b e)) b) := by
    funext b
    simp only [evolved, bracket, LayeredGraph.Slice.ham, Matrix.sum_mul, Matrix.mul_sum,
      ← Finset.sum_sub_distrib, Finset.smul_sum]
  rw [he]
  refine (mass_sum_le hz Finset.univ (fun e ↦ evolved U
    (bracket A (fun b ↦ H.term b e)))).trans ?_
  calc
    _ ≤ ∑ e, K * ∑ x ∈ S, if x ∈ G.pair e then G.weight e else 0 :=
      Finset.sum_le_sum fun e _ ↦ hu.edge hz (by positivity) ht h hC H e hA
    _ ≤ K * (S.card * J) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ hK
      simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := S) fun x _ ↦ hg x
    _ = _ := by unfold K q; ring

private noncomputable def ramp (H : G.Slice X u D) (U : Input → Op) (s : ℝ) (b : Input) : Op :=
  (H.ham b).hermitianUnitaryPath s * U b

omit [Fintype ι] [DecidableEq ι] in
private theorem ramp_unitary (H : G.Slice X u D) (hu : ∀ b, U b ∈ unitary Op)
    (s : ℝ) (b : Input) : ramp H U s b ∈ unitary Op :=
  mul_mem (Matrix.mem_unitaryGroup_iff.mpr (hermitianUnitaryPath_mul_conjTranspose _
    (H.admissible b).hermitian _)) (hu b)

omit [Fintype ι] [DecidableEq ι] in
private theorem ramp_deriv (H : G.Slice X u D) (U A : Input → Op) (b : Input) (s : ℝ) :
    HasDerivAt (fun r ↦ evolved (ramp H U r) A b)
      (evolved (ramp H U s) (bracket A H.ham) b) s := by
  have hd : HasDerivAt (H.ham b).hermitianUnitaryPath
      ((Complex.I • H.ham b) * (H.ham b).hermitianUnitaryPath s) s :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H.ham b) s
  have h := hd.mul_const (U b)
  refine ((h.star.mul_const (A b)).mul h).congr_deriv ?_
  simp only [evolved, ramp, bracket, star_mul, star_smul, star_eq_conjTranspose,
    Complex.star_def, Complex.conj_I, (H.admissible b).hermitian.eq, neg_smul,
    neg_mul, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, smul_sub]
  abel

private theorem step_estimate (hz : 1 ≤ z) (hJ : 0 ≤ J)
    (hg : ∀ x, ∑ e with x ∈ G.pair e, G.weight e ≤ J) (ht : 0 ≤ t)
    (H : G.Slice X u D) (hs : 0 ≤ s) (h : 8 * J * z ^ 2 * (t + s) < 1)
    (hU : Controls X U z (8 * J * z ^ 2) t 1) (hC : 0 ≤ C)
    (hu : ∀ r ∈ Icc 0 s, Controls X (ramp H U r) z (8 * J * z ^ 2) (t + r) C)
    (hA : ∀ b, A b ∈ supportedOperators X S) :
    mass z (evolved (ramp H U s) A) ≤
      (C * profile (8 * J * z ^ 2) (t + s) S.card -
        (C - 1) * profile (8 * J * z ^ 2) t S.card) * mass z A := by
  let q := 8 * J * z ^ 2
  have hq : 0 ≤ q := by unfold q; positivity
  have hr (r : ℝ) (hr : r ∈ Icc 0 s) : q * (t + r) < 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hr.2 _) hq).trans_lt h
  let V := fun r ↦ evolved (ramp H U r) (bracket A H.ham)
  let g (r : ℝ) := C * profile q (t + r) S.card * mass z A
  let g' (r : ℝ) := C * (q * S.card * profile q (t + r) (S.card + 1)) * mass z A
  have h₁ (r : ℝ) (h' : r ∈ Icc 0 s) : HasDerivAt g (g' r) r :=
    ((profile_deriv (hr r h') S.card).const_mul C).mul_const _
  have h₂ : ContinuousOn g' (Icc 0 s) := by
    intro r h'
    have hc := (profile_deriv (hr r h') (S.card + 1)).continuousAt
    exact (continuousAt_const.mul ((continuousAt_const.mul hc))).mul
      continuousAt_const |>.continuousWithinAt
  have h₃ (b : Input) : Continuous (fun r ↦ V r b) :=
    continuous_iff_continuousAt.mpr fun r ↦ (ramp_deriv H U (bracket A H.ham) b r).continuousAt
  have he := mass_increment hz hs (ramp_deriv H U A) h₃ h₁ h₂
    fun r h' ↦ (hu r h').growth hz hJ hg (add_nonneg ht h'.1) (hr r h') hC H hA
  have h₀ : ramp H U 0 = U := by funext b; simp [ramp]
  rw [h₀] at he
  refine he.trans ((add_le_add_left (hU _ _ hA) _).trans_eq ?_)
  simp only [g, add_zero, q]
  ring

private theorem controls_ramp (hz : 1 ≤ z) (hJ : 0 ≤ J)
    (hg : ∀ x, ∑ e with x ∈ G.pair e, G.weight e ≤ J) (ht : 0 ≤ t)
    (H : G.Slice X u D) (hτ : 0 ≤ τ) (h : 8 * J * z ^ 2 * (t + τ) < 1)
    (hu : ∀ b, U b ∈ unitary Op) (hU : Controls X U z (8 * J * z ^ 2) t 1) :
    Controls X (ramp H U τ) z (8 * J * z ^ 2) (t + τ) 1 := by
  let q := 8 * J * z ^ 2
  have hq : 0 ≤ q := by unfold q; positivity
  let M := profile q (t + τ) (Fintype.card V)
  have hM : 1 ≤ M := profile_one hq (add_nonneg ht hτ) h _
  have hM' : 0 < M := zero_lt_one.trans_le hM
  let R := (2 * z) ^ Fintype.card ι - 1
  let a := 1 - M⁻¹
  have hR : 0 ≤ R := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have ha : 0 ≤ a := sub_nonneg.mpr (inv_le_one_of_one_le₀ hM)
  have ha' : a < 1 := sub_lt_self _ (inv_pos.mpr hM')
  have hs (s : ℝ) (hs : s ∈ Icc 0 τ) : q * (t + s) < 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hs.2 _) hq).trans_lt h
  have hb : ∀ n : ℕ, ∀ s ∈ Icc 0 τ,
      Controls X (ramp H U s) z q (t + s) (1 + R * a ^ n) := by
    intro n
    induction n with
    | zero =>
      intro s hs'
      rw [pow_zero, mul_one, show 1 + R = (2 * z) ^ Fintype.card ι by unfold R; ring]
      exact Controls.coarse hz hq (add_nonneg ht hs'.1) (hs s hs') (ramp_unitary H hu s)
    | succ n ih =>
      intro s hs' S A hA
      have hk : M⁻¹ * profile q (t + s) S.card ≤ profile q t S.card := by
        refine le_trans ?_ (profile_one hq ht ((mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right hτ) hq).trans_lt h) _)
        exact (inv_mul_le_iff₀ hM').mpr (by
          rw [mul_one]
          exact profile_mono hq (add_nonneg ht hs'.1) (add_le_add_right hs'.2 _) h
            (Finset.card_le_univ _))
      have hi := step_estimate hz hJ hg ht H hs'.1 (hs s hs') hU
        (show 0 ≤ 1 + R * a ^ n by positivity)
        (fun r hr ↦ ih r ⟨hr.1, hr.2.trans hs'.2⟩) hA
      refine hi.trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg hz A))
      have hl := mul_le_mul_of_nonneg_left hk (show 0 ≤ R * a ^ n by positivity)
      rw [pow_succ]
      change (1 + R * a ^ n) * profile q (t + s) S.card -
        (1 + R * a ^ n - 1) * profile q t S.card ≤
        (1 + R * (a ^ n * (1 - M⁻¹))) * profile q (t + s) S.card
      linarith only [hl]
  intro S A hA
  have hl := (((tendsto_pow_atTop_nhds_zero_of_lt_one ha ha').const_mul R).const_add
    1).mul_const (profile q (t + τ) S.card) |>.mul_const (mass z A)
  rw [mul_zero, add_zero] at hl
  exact ge_of_tendsto' hl fun n ↦ hb n τ (right_mem_Icc.mpr hτ) S A hA

private theorem controls_program (hz : 1 ≤ z) (hJ : 0 ≤ J)
    (hg : ∀ x, ∑ e with x ∈ G.pair e, G.weight e ≤ J) (p : G.Program X u D τ U)
    (ht : 0 ≤ t) (h : 8 * J * z ^ 2 * (t + τ) < 1) {W : Input → Op}
    (hw : ∀ b, W b ∈ unitary Op) (hW : Controls X W z (8 * J * z ^ 2) t 1) :
    Controls X (fun b ↦ U b * W b) z (8 * J * z ^ 2) (t + τ) 1 := by
  induction p generalizing t W with
  | nil => simpa only [one_mul, add_zero]
  | @cons τ s R H hs p ih =>
    have hτ := (p.schedule (fun _ ↦ false)).nonneg
    rw [← add_assoc] at h
    have h₁ : 8 * J * z ^ 2 * (t + s) < 1 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hτ) (by positivity)).trans_lt h
    have hr := controls_ramp hz hJ hg ht H hs h₁ hw hW
    rw [← add_assoc]
    simpa only [ramp, Matrix.mul_assoc] using
      ih (add_nonneg ht hs) h (ramp_unitary H hw s) hr

/-- Weighted absolute Walsh mass under arbitrary local pulses. The
factor depends on the initial number of sites and the incident weight,
independently of the number of input bits and pulses. -/
theorem mass_program (hz : 1 ≤ z) (hJ : 0 ≤ J)
    (hg : ∀ x, ∑ e with x ∈ G.pair e, G.weight e ≤ J) (p : G.Program X u D t U)
    (h : 8 * J * z ^ 2 * t < 1) (hA : ∀ b, A b ∈ supportedOperators X S) :
    mass z (fun b ↦ (U b)ᴴ * A b * U b) ≤
      (1 - 8 * J * z ^ 2 * t)⁻¹ ^ S.card * mass z A := by
  have hW : Controls X (fun _ : Input ↦ 1) z (8 * J * z ^ 2) 0 1 := by
    intro S B _
    unfold evolved
    simp [profile]
  have he := controls_program hz hJ hg p le_rfl (by simpa using h)
    (fun _ ↦ one_mem _) hW S A hA
  unfold evolved at he
  simpa only [Matrix.mul_one, zero_add, one_mul, profile] using he

/-- A single-site contraction has mass at most two whenever
16 J z² t ≤ 1, for any choice of z ≥ 1. -/
theorem mass_local (hz : 1 ≤ z) (hJ : 0 ≤ J)
    (hg : ∀ x, ∑ e with x ∈ G.pair e, G.weight e ≤ J) (p : G.Program X u D t U)
    (h : 16 * J * z ^ 2 * t ≤ 1) {x : V} {B : Op}
    (hs : B ∈ supportedOperators X {x}) (hb : ‖B‖ ≤ 1) :
    mass z (fun b ↦ (U b)ᴴ * B * U b) ≤ 2 := by
  have hh : 8 * J * z ^ 2 * t < 1 := by linarith
  refine (mass_program hz hJ hg p hh (A := fun _ ↦ B) (fun _ ↦ hs)).trans ?_
  rw [Finset.card_singleton, pow_one]
  have hi : (1 - 8 * J * z ^ 2 * t)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (sub_pos.mpr hh)).mpr (by linarith)
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (sub_nonneg.mpr hh.le))
    ((mass_const_le hz B ι).trans hb)).trans hi

variable {n : ℕ} {x : V}
    {B ρ : Matrix (Config X) (Config X) ℂ}

/-- The unitary whose Hermitian part is the requested contraction
can be chosen on exactly the same sites. -/
theorem supported_real_part (hs : B ∈ supportedOperators X S) (hb : B.IsHermitian)
    (hB : ‖B‖ ≤ 1) :
    ∃ L : Op, L ∈ supportedOperators X S ∧ L ∈ unitary Op ∧
      (2 : ℂ)⁻¹ • (L + Lᴴ) = B := by
  let R := CFC.sqrt (1 - B ^ 2)
  have hr := sqrt_mem_supportedOperators (sub_mem (one_mem _) (pow_mem hs 2))
  have hh : Rᴴ = R :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  refine ⟨B + Complex.I • R,add_mem hs ((supportedOperators X S).smul_mem hr _),
    IsSelfAdjoint.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary B hb hB,?_⟩
  rw [conjTranspose_add, hb.eq, conjTranspose_smul, hh, Complex.star_def, Complex.conj_I,
    neg_smul, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

omit [Fintype ι] [DecidableEq ι] in
/-- A short-time block for the Heisenberg evolution of any prescribed
single-site unitary. No bound on the number of local records is needed. -/
theorem local_unitary_query [Finite ι] (hz : 2 ≤ z) (hJ : 0 ≤ J)
    (hg : ∀ x, ∑ e with x ∈ G.pair e, G.weight e ≤ J) (p : G.Program X u D t U)
    (h : 16 * J * z ^ 2 * t ≤ 1) (hs : B ∈ supportedOperators X {x})
    (hu : B ∈ unitary Op) (hn : 0 < n) :
    BlockQuery (fun b ↦ (U b)ᴴ * B * U b) (3 * n) (4 / z ^ (n+1)) := by
  classical
  let _ := Fintype.ofFinite ι
  have hz' : 1 ≤ z := by linarith
  have hm := mass_local hz' hJ hg p h hs
    (Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hu.1)
  have hw (b : Input) : (U b)ᴴ * B * U b ∈ unitary Op :=
    mul_mem (mul_mem (Unitary.star_mem (p.schedule b).unitary) hu) (p.schedule b).unitary
  obtain ⟨P,_,_,a,W,L,R,hl,hr,hW,he⟩ := walsh_query hz' hw (hm.trans hz) hn
  refine ⟨P,_,_,a,W,L,R,hl,hr,hW,fun b ↦ (he b).trans ?_⟩
  rw [← mul_div_assoc, show (4:ℝ) = 2 * 2 by norm_num]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)

/-- A measured XOR circuit for a single-site response. The error
decreases exponentially at fixed time in the convergence range. -/
theorem program_query_short [Nonempty ι] (hz : 2 ≤ z) (hJ : 0 ≤ J)
    (hg : ∀ x, ∑ e with x ∈ G.pair e, G.weight e ≤ J) (p : G.Program X u D t U)
    (h : 16 * J * z ^ 2 * t ≤ 1) (hs : B ∈ supportedOperators X {x})
    (hb : B.IsHermitian) (hB : ‖B‖ ≤ 1) (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1)
    (hn : 0 < n) :
    QueryUpperBound (fun b ↦ (ρ * ((U b)ᴴ * B * U b)).trace)
      ((3 * n : ℕ) : ℝ) (4 / z ^ (n+1)) := by
  obtain ⟨L,hl,hu,he⟩ := supported_real_part hs hb hB
  have hw := (local_unitary_query hz hJ hg p h hl hu hn).read hρ h₁
  have he' (b : Input) :
      (2 : ℂ)⁻¹ • ((U b)ᴴ * L * U b + ((U b)ᴴ * L * U b)ᴴ) = (U b)ᴴ * B * U b := by
    rw [← he]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simpa only [he'] using hw

end QuantumCircuit
