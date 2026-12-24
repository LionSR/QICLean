/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Derivative sequences and Gevrey bounds

A path on a set `I ⊆ ℝ` is studied with the whole sequence of its derivatives. The predicate
`Gevrey.IsJet I a` says that `a 0, a 1, …` are successive derivatives within `I`, and
`Gevrey.Bound α I p C d a` is the estimate
`‖a k s‖ ≤ C d ^ k ((k + p)!) ^ (1 + α) / (k + p + 1) ^ 2` of Nenciu, used by Ge, Molnár and
Cirac (arXiv:1508.00570v2, Supplemental Material, Section "Proof of the adiabatic theorem with
almost exponential error decay").

## Main results

* `Gevrey.sum_choose_mul_weight_le` — Lemma `lem:sum`, with the constant `4π²/3`.
* `Gevrey.IsJet.bilin`, `Gevrey.Bound.bilin` — the Leibniz rule and Lemma `lem:product`.
* `Gevrey.bound_inverse` — the induction for the derivatives of an inverse in the proof of
  Lemma `lem:inverse`.
-/

@[expose] public section

open Set Finset
open scoped Nat ContDiff

namespace Gevrey

/-- The weight `(k!) ^ (1 + α) / (k + 1) ^ 2`. -/
noncomputable def weight (α : ℝ) (k : ℕ) : ℝ :=
  (k ! : ℝ) ^ (1 + α) / ((k : ℝ) + 1) ^ 2

/-- The constant `4π²/3` of Lemma `lem:sum` of arXiv:1508.00570v2. -/
noncomputable def sumConst : ℝ := 4 * Real.pi ^ 2 / 3

theorem one_le_sumConst : 1 ≤ sumConst := by
  have := Real.pi_gt_three
  unfold sumConst; nlinarith

theorem sumConst_pos : 0 < sumConst := one_pos.trans_le one_le_sumConst

theorem weight_pos (α : ℝ) (k : ℕ) : 0 < weight α k := by
  unfold weight; positivity

theorem weight_zero (α : ℝ) : weight α 0 = 1 := by simp [weight]

theorem weight_one (α : ℝ) : weight α 1 = 1 / 4 := by norm_num [weight]

private theorem sum_inv_sq_le (n : ℕ) (p : ℕ) :
    ∑ l ∈ range n, 1 / ((l : ℝ) + p + 1) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two
  have hinj : Function.Injective fun l : ℕ ↦ l + p + 1 := fun a b h ↦ by simpa using h
  calc ∑ l ∈ range n, 1 / ((l : ℝ) + p + 1) ^ 2
      = ∑ m ∈ (range n).image (fun l ↦ l + p + 1), 1 / (m : ℝ) ^ 2 := by
        rw [sum_image fun a _ b _ h ↦ hinj h]; push_cast; rfl
    _ ≤ Real.pi ^ 2 / 6 := sum_le_hasSum _ (fun _ _ ↦ by positivity) h

private theorem choose_mul_rpow_le {α : ℝ} (hα : 0 ≤ α) {k l : ℕ} (hl : l ≤ k) (p q : ℕ) :
    (k.choose l : ℝ) * (((l + p)! : ℝ) ^ (1 + α) * ((k - l + q)! : ℝ) ^ (1 + α)) ≤
      ((k + p + q)! : ℝ) ^ (1 + α) := by
  have h1 : k.choose l ≤ (k + p + q).choose (l + p) := by
    calc k.choose l = k.choose (k - l) := (Nat.choose_symm hl).symm
      _ ≤ (k + p).choose (k - l) := Nat.choose_le_choose _ (by omega)
      _ = (k + p).choose (l + p) := by
        rw [← Nat.choose_symm (show l + p ≤ k + p by omega)]; congr 1; omega
      _ ≤ _ := Nat.choose_le_choose _ (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show l + p ≤ k + p + q by omega)
  rw [show k + p + q - (l + p) = k - l + q by omega] at h2
  set c := (k + p + q).choose (l + p)
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 : (c : ℝ) ≤ (c : ℝ) ^ (1 + α) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hc (show (1 : ℝ) ≤ 1 + α by linarith)
  rw [← h2]; push_cast
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    mul_assoc]
  gcongr
  exact (Nat.cast_le.mpr h1).trans h3

/-- **Lemma `lem:sum`** of arXiv:1508.00570v2 (Supplemental Material). -/
theorem sum_choose_mul_weight_le {α : ℝ} (hα : 0 ≤ α) (k p q : ℕ) :
    ∑ l ∈ range (k + 1), (k.choose l : ℝ) * (weight α (l + p) * weight α (k - l + q)) ≤
      sumConst * weight α (k + p + q) := by
  set F : ℝ := ((k + p + q)! : ℝ) ^ (1 + α)
  set m : ℝ := (k : ℝ) + p + q + 1
  have hm : 0 < m := by positivity
  have key : ∀ l ∈ range (k + 1),
      (k.choose l : ℝ) * (weight α (l + p) * weight α (k - l + q)) ≤
        F * (2 / m ^ 2) * (1 / ((l : ℝ) + p + 1) ^ 2 + 1 / (((k - l : ℕ) : ℝ) + q + 1) ^ 2) := by
    intro l hl
    have hl : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h := choose_mul_rpow_le hα hl p q
    set u : ℝ := (l : ℝ) + p + 1
    set v : ℝ := ((k - l : ℕ) : ℝ) + q + 1
    have hu : 0 < u := by positivity
    have hv : 0 < v := by positivity
    have huv : m ≤ u + v := by
      simp only [u, v, m]; rw [Nat.cast_sub hl]; linarith
    have hF : 0 < F := by positivity
    have e : (k.choose l : ℝ) * (weight α (l + p) * weight α (k - l + q)) =
        (k.choose l : ℝ) * (((l + p)! : ℝ) ^ (1 + α) * ((k - l + q)! : ℝ) ^ (1 + α)) *
          (1 / (u ^ 2 * v ^ 2)) := by
      simp only [weight, u, v]; push_cast; field_simp
    rw [e]
    calc _ ≤ F * (1 / (u ^ 2 * v ^ 2)) := by gcongr
      _ ≤ F * ((2 / m ^ 2) * (1 / u ^ 2 + 1 / v ^ 2)) := by
        gcongr
        rw [div_add_div _ _ (by positivity) (by positivity), div_mul_div_comm,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : m ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
        have h2 : 0 < u ^ 2 * v ^ 2 := by positivity
        nlinarith
      _ = _ := by ring
  have hs2 : ∑ l ∈ range (k + 1), 1 / (((k - l : ℕ) : ℝ) + q + 1) ^ 2 ≤ Real.pi ^ 2 / 6 := by
    rw [← sum_range_reflect]
    refine le_trans (le_of_eq (sum_congr rfl fun l hl ↦ ?_)) (sum_inv_sq_le (k + 1) q)
    have hl : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [show k - (k + 1 - 1 - l) = l by omega]
  calc _ ≤ _ := sum_le_sum key
    _ = F * (2 / m ^ 2) * (∑ l ∈ range (k + 1), 1 / ((l : ℝ) + p + 1) ^ 2 +
          ∑ l ∈ range (k + 1), 1 / (((k - l : ℕ) : ℝ) + q + 1) ^ 2) := by
        rw [← mul_sum, sum_add_distrib]
    _ ≤ F * (2 / m ^ 2) * (Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6) := by
        gcongr
        exact sum_inv_sq_le (k + 1) p
    _ ≤ sumConst * weight α (k + p + q) := by
        have : weight α (k + p + q) = F / m ^ 2 := by simp only [weight, F, m]; push_cast; rfl
        rw [this, sumConst]
        have h : 0 ≤ F / m ^ 2 * Real.pi ^ 2 := by positivity
        calc _ = 2 / 3 * (F / m ^ 2 * Real.pi ^ 2) := by ring
          _ ≤ 4 / 3 * (F / m ^ 2 * Real.pi ^ 2) := by gcongr; norm_num
          _ = _ := by ring

section Jet

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {I : Set ℝ}

/-- The functions `a 0, a 1, …` are successive derivatives within `I`. -/
def IsJet (I : Set ℝ) (a : ℕ → ℝ → E) : Prop :=
  ∀ k, ∀ s ∈ I, HasDerivWithinAt (a k) (a (k + 1) s) I s

/-- The Gevrey estimate `‖a k s‖ ≤ C d ^ k ((k + p)!) ^ (1 + α) / (k + p + 1) ^ 2` on `I`. -/
def Bound (α : ℝ) (I : Set ℝ) (p : ℕ) (C d : ℝ) (a : ℕ → ℝ → E) : Prop :=
  ∀ k, ∀ s ∈ I, ‖a k s‖ ≤ C * d ^ k * weight α (k + p)

/-- The derivatives of a smooth path form a jet. -/
theorem isJet_iteratedDerivWithin (hI : UniqueDiffOn ℝ I) {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f I) :
    IsJet I fun k ↦ iteratedDerivWithin k f I := by
  intro k s hs
  have h := (hf.differentiableOn_iteratedDerivWithin (m := k)
    (by exact_mod_cast WithTop.coe_lt_top _) hI s hs).hasDerivWithinAt
  rwa [← iteratedDerivWithin_succ] at h

/-- A jet is determined by its first member. -/
theorem IsJet.unique (hI : UniqueDiffOn ℝ I) {a b : ℕ → ℝ → E} (ha : IsJet I a) (hb : IsJet I b)
    (h : EqOn (a 0) (b 0) I) (k : ℕ) : EqOn (a k) (b k) I := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro s hs
    exact (hI s hs).eq_deriv _ (ha k s hs) ((hb k s hs).congr ih (ih hs))

/-- A jet consists of the iterated derivatives of its first member. -/
theorem IsJet.eq_iteratedDerivWithin (hI : UniqueDiffOn ℝ I) {a : ℕ → ℝ → E} (ha : IsJet I a)
    (k : ℕ) : EqOn (a k) (iteratedDerivWithin k (a 0) I) I := by
  induction k with
  | zero => intro s _; simp
  | succ k ih =>
    intro s hs
    rw [iteratedDerivWithin_succ, ← derivWithin_congr ih (ih hs)]
    exact ((ha k s hs).derivWithin (hI s hs)).symm

/-- The first member of a jet is smooth. -/
theorem IsJet.contDiffOn (hI : UniqueDiffOn ℝ I) {a : ℕ → ℝ → E} (ha : IsJet I a) :
    ContDiffOn ℝ ∞ (a 0) I :=
  contDiffOn_of_differentiableOn_deriv fun m _ s hs ↦
    (ha m s hs).differentiableWithinAt.congr
      (fun _ ht ↦ (ha.eq_iteratedDerivWithin hI m ht).symm)
      (ha.eq_iteratedDerivWithin hI m hs).symm

theorem IsJet.add {a b : ℕ → ℝ → E} (ha : IsJet I a) (hb : IsJet I b) :
    IsJet I fun k s ↦ a k s + b k s :=
  fun k s hs ↦ (ha k s hs).fun_add (hb k s hs)

theorem IsJet.continuousOn {a : ℕ → ℝ → E} (ha : IsJet I a) (k : ℕ) : ContinuousOn (a k) I :=
  fun s hs ↦ (ha k s hs).continuousWithinAt

theorem IsJet.shift {a : ℕ → ℝ → E} (ha : IsJet I a) : IsJet I fun k ↦ a (k + 1) :=
  fun k ↦ ha (k + 1)

theorem IsJet.clm (L : E →L[ℝ] F) {a : ℕ → ℝ → E} (ha : IsJet I a) :
    IsJet I fun k s ↦ L (a k s) :=
  fun k s hs ↦ L.hasFDerivAt.comp_hasDerivWithinAt s (ha k s hs)

/-- The Leibniz sequence of a bilinear map. -/
def bilin (B : E →L[ℝ] F →L[ℝ] G) (a : ℕ → ℝ → E) (b : ℕ → ℝ → F) (k : ℕ) (s : ℝ) : G :=
  ∑ l ∈ range (k + 1), k.choose l • B (a l s) (b (k - l) s)

@[simp] theorem bilin_zero (B : E →L[ℝ] F →L[ℝ] G) (a : ℕ → ℝ → E) (b : ℕ → ℝ → F) (s : ℝ) :
    bilin B a b 0 s = B (a 0 s) (b 0 s) := by simp [bilin]

/-- The Leibniz rule at order `k`, using the derivatives of the factors up to order `k`. -/
theorem hasDerivWithinAt_bilin (B : E →L[ℝ] F →L[ℝ] G) {a : ℕ → ℝ → E} {b : ℕ → ℝ → F} {k : ℕ}
    {s : ℝ} (ha : ∀ l ≤ k, HasDerivWithinAt (a l) (a (l + 1) s) I s)
    (hb : ∀ l ≤ k, HasDerivWithinAt (b l) (b (l + 1) s) I s) :
    HasDerivWithinAt (bilin B a b k) (bilin B a b (k + 1) s) I s := by
  have h : HasDerivWithinAt (fun s ↦ ∑ l ∈ range (k + 1), k.choose l • B (a l s) (b (k - l) s))
      (∑ l ∈ range (k + 1), k.choose l •
        (B (a l s) (b (k - l + 1) s) + B (a (l + 1) s) (b (k - l) s))) I s := by
    refine HasDerivWithinAt.fun_sum fun l hl ↦ ?_
    have hl : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
    exact (B.hasDerivWithinAt_of_bilinear (ha l hl)
      (hb (k - l) (Nat.sub_le _ _))).fun_const_smul (k.choose l)
  have e : bilin B a b (k + 1) s = ∑ l ∈ range (k + 1), k.choose l •
      (B (a l s) (b (k - l + 1) s) + B (a (l + 1) s) (b (k - l) s)) := by
    have := sum_choose_succ_nsmul (fun i j ↦ B (a i s) (b j s)) k
    simp only [bilin, smul_add, sum_add_distrib]
    rw [show k + 1 + 1 = k + 2 from rfl, this]
    congr 1
    refine sum_congr rfl fun l hl ↦ ?_
    have hl : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [show k + 1 - l = k - l + 1 by omega]
  rw [e]
  exact h

theorem IsJet.bilin (B : E →L[ℝ] F →L[ℝ] G) {a : ℕ → ℝ → E} {b : ℕ → ℝ → F} (ha : IsJet I a)
    (hb : IsJet I b) : IsJet I (bilin B a b) :=
  fun _ s hs ↦ hasDerivWithinAt_bilin B (fun l _ ↦ ha l s hs) fun l _ ↦ hb l s hs

omit [NormedSpace ℝ E] in
theorem Bound.mono {α C C' d d' : ℝ} {p : ℕ} {a : ℕ → ℝ → E} (h : Bound α I p C d a)
    (hC0 : 0 ≤ C) (hC : C ≤ C') (hd0 : 0 ≤ d) (hd : d ≤ d') : Bound α I p C' d' a := by
  intro k s hs
  have := (weight_pos α (k + p)).le
  exact (h k s hs).trans (by gcongr; exact hC0.trans hC)

omit [NormedSpace ℝ E] in
theorem Bound.add {α C C' d : ℝ} {p : ℕ} {a b : ℕ → ℝ → E} (ha : Bound α I p C d a)
    (hb : Bound α I p C' d b) : Bound α I p (C + C') d fun k s ↦ a k s + b k s :=
  fun k s hs ↦ (norm_add_le _ _).trans
    ((add_le_add (ha k s hs) (hb k s hs)).trans_eq (by ring))

omit [NormedSpace ℝ E] in
theorem Bound.shift {α C d : ℝ} {p : ℕ} {a : ℕ → ℝ → E} (h : Bound α I p C d a) :
    Bound α I (p + 1) (C * d) d fun k ↦ a (k + 1) := by
  intro k s hs
  have := h (k + 1) s hs
  rw [show k + (p + 1) = k + 1 + p by ring]
  exact this.trans (le_of_eq (by ring))

theorem Bound.clm {α C d : ℝ} {p : ℕ} {a : ℕ → ℝ → E} (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (h : Bound α I p C d a) : Bound α I p C d fun k s ↦ L (a k s) :=
  fun k s hs ↦ ((L.le_of_opNorm_le hL _).trans_eq (one_mul _)).trans (h k s hs)

/-- A finite Leibniz sum in which the bounds of the factors are only used at the orders that
occur. -/
theorem norm_bilin_le {α : ℝ} (hα : 0 ≤ α) (B : E →L[ℝ] F →L[ℝ] G)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {a : ℕ → ℝ → E} {b : ℕ → ℝ → F} {C D g : ℝ} {p q k : ℕ}
    {s : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hg : 0 ≤ g)
    (ha : ∀ l ≤ k, ‖a l s‖ ≤ C * g ^ l * weight α (l + p))
    (hb : ∀ l ≤ k, ‖b l s‖ ≤ D * g ^ l * weight α (l + q)) :
    ‖bilin B a b k s‖ ≤ sumConst * (C * D) * g ^ k * weight α (k + p + q) := by
  calc ‖bilin B a b k s‖ ≤ ∑ l ∈ range (k + 1), (k.choose l : ℝ) *
        ((C * g ^ l * weight α (l + p)) * (D * g ^ (k - l) * weight α (k - l + q))) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun l hl ↦ ?_)
        have hl : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
        rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
        have h1 := ha l hl
        have h2 := hb (k - l) (Nat.sub_le _ _)
        have h3 : 0 ≤ C * g ^ l * weight α (l + p) := (norm_nonneg _).trans h1
        gcongr
        exact (hB _ _).trans (by gcongr)
    _ = C * D * g ^ k *
        ∑ l ∈ range (k + 1), (k.choose l : ℝ) * (weight α (l + p) * weight α (k - l + q)) := by
        rw [mul_sum]
        refine sum_congr rfl fun l hl ↦ ?_
        have hl : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
        rw [← Nat.add_sub_cancel' hl, pow_add]
        simp only [Nat.add_sub_cancel_left]
        ring
    _ ≤ C * D * g ^ k * (sumConst * weight α (k + p + q)) := by
        gcongr; exact sum_choose_mul_weight_le hα k p q
    _ = _ := by ring

/-- **Lemma `lem:product`** of arXiv:1508.00570v2 (Supplemental Material), for a bilinear map of
norm at most one. -/
theorem Bound.bilin {α : ℝ} (hα : 0 ≤ α) (B : E →L[ℝ] F →L[ℝ] G)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {a : ℕ → ℝ → E} {b : ℕ → ℝ → F} {C D d f g : ℝ} {p q : ℕ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hd : 0 ≤ d) (hf : 0 ≤ f) (hdg : d ≤ g) (hfg : f ≤ g)
    (ha : Bound α I p C d a) (hb : Bound α I q D f b) :
    Bound α I (p + q) (sumConst * (C * D)) g (bilin B a b) := by
  intro k s hs
  rw [← add_assoc]
  exact norm_bilin_le hα B hB hC hD (hd.trans hdg)
    (fun l _ ↦ ha.mono hC le_rfl hd hdg l s hs) fun l _ ↦ hb.mono hD le_rfl hf hfg l s hs

end Jet

section Inverse

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {I : Set ℝ}

/-- Multiplication as a bilinear map satisfies the norm bound used by `Gevrey.Bound.bilin`. -/
theorem norm_mul_apply_le (x y : A) : ‖ContinuousLinearMap.mul ℝ A x y‖ ≤ ‖x‖ * ‖y‖ :=
  norm_mul_le x y

/-- The inverse of a smooth path is smooth. -/
theorem contDiffOn_inverse [CompleteSpace A] {f g : ℝ → A} (hf : ContDiffOn ℝ ∞ f I)
    (h1 : ∀ s ∈ I, f s * g s = 1) (h2 : ∀ s ∈ I, g s * f s = 1) : ContDiffOn ℝ ∞ g I := by
  intro s hs
  have h : ContDiffWithinAt ℝ ∞ (fun t ↦ Ring.inverse (f t)) I s :=
    (contDiffAt_ringInverse ℝ (⟨f s, g s, h1 s hs, h2 s hs⟩ : Aˣ)).comp_contDiffWithinAt s
      (hf s hs)
  have e : ∀ t ∈ I, g t = Ring.inverse (f t) := fun t ht ↦
    (Ring.inverse_unit (⟨f t, g t, h1 t ht, h2 t ht⟩ : Aˣ)).symm
  exact h.congr e (e s hs)

/-- **The induction in Lemma `lem:inverse`** of arXiv:1508.00570v2 (Supplemental Material). If
`a` is invertible on `I` with inverse `r`, `‖r‖ ≤ ρ`, and the derivatives of positive order of `a`
satisfy the Gevrey bound with constants `K, c`, then those of `r` satisfy it with constants
`ρ, ρ K c (4π²/3)`.

**Local fix (size of `K`):** the printed induction uses `1 ≤ ρ K (4π²/3)` without saying so. The
estimate fails for small `K`: see `docs/paper-gaps/gmc15_gevrey_constants.tex`. -/
theorem bound_inverse {α : ℝ} (hα : 0 ≤ α) (hI : UniqueDiffOn ℝ I) {a r : ℕ → ℝ → A}
    (ha : IsJet I a) (hr : IsJet I r) (har : ∀ s ∈ I, a 0 s * r 0 s = 1)
    (hra : ∀ s ∈ I, r 0 s * a 0 s = 1) {K c ρ : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (hr0 : ∀ s ∈ I, ‖r 0 s‖ ≤ ρ) (hab : ∀ k, ∀ s ∈ I, ‖a (k + 1) s‖ ≤
      K * c ^ (k + 1) * weight α (k + 1)) (hKρ : 1 ≤ ρ * K * sumConst) :
    Bound α I 0 ρ (ρ * K * c * sumConst) r := by
  set B := ContinuousLinearMap.mul ℝ A
  set g := ρ * K * c * sumConst with hg
  have hS := sumConst_pos
  have hg0 : 0 ≤ g := by positivity
  have hone : IsJet I fun k (_ : ℝ) ↦ if k = 0 then (1 : A) else 0 := by
    intro k s _
    simpa using hasDerivWithinAt_const s I (if k = 0 then (1 : A) else 0)
  have hzero (k : ℕ) (s : ℝ) (hs : s ∈ I) : bilin B a r (k + 1) s = 0 := by
    simpa using (ha.bilin B hr).unique hI hone (fun t ht ↦ by simpa [B] using har t ht) (k + 1) hs
  intro k s hs
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simpa [weight_zero] using hr0 s hs
    · -- the terms of positive order in `a`
      let a' : ℕ → ℝ → A := fun l t ↦ if l = 0 then 0 else a l t
      let r' : ℕ → ℝ → A := fun l t ↦ if l = k + 1 then 0 else r l t
      have hsplit : bilin B a r (k + 1) s = bilin B a' r' (k + 1) s + a 0 s * r (k + 1) s := by
        simp only [bilin]
        rw [sum_range_succ' _ (k + 1), sum_range_succ' _ (k + 1)]
        have h0 : ((k + 1).choose 0) • B (a' 0 s) (r' (k + 1 - 0) s) = 0 := by simp [a']
        rw [h0, add_zero]
        congr 1
        · refine sum_congr rfl fun l _ ↦ ?_
          simp only [a', r', ite_eq_right (Nat.succ_ne_zero l),
            ite_eq_right (show k + 1 - (l + 1) ≠ k + 1 by omega)]
        · simp [B]
      have hr1 : r (k + 1) s = -(r 0 s * bilin B a' r' (k + 1) s) := by
        have h := hzero k s hs
        rw [hsplit] at h
        have h' : r 0 s * (a 0 s * r (k + 1) s) = -(r 0 s * bilin B a' r' (k + 1) s) := by
          rw [← mul_neg]; congr 1; exact (neg_eq_of_add_eq_zero_right h).symm
        rwa [← mul_assoc, hra s hs, one_mul] at h'
      have hgc : c ≤ g := by
        calc c = 1 * c := (one_mul c).symm
          _ ≤ (ρ * K * sumConst) * c := by gcongr
          _ = g := by rw [hg]; ring
      -- `K c ^ l ≤ (K c / g) g ^ l` for `l ≥ 1`
      have hac : ∀ l ≤ k + 1, ‖a' l s‖ ≤ (K * c / g) * g ^ l * weight α (l + 0) := by
        intro l _
        rcases l with _ | l
        · simp only [a', ite_true, norm_zero]
          have := weight_pos α (0 + 0); positivity
        · simp only [a', Nat.succ_ne_zero, ite_false, add_zero]
          refine (hab l s hs).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (weight_pos α (l + 1)).le
          rcases hg0.eq_or_lt with h0 | h0
          · have : c = 0 := le_antisymm (h0 ▸ hgc) hc
            simp [this]
          · calc K * c ^ (l + 1) = K * c * c ^ l := by ring
              _ ≤ K * c * g ^ l := by gcongr
              _ = K * c / g * g ^ (l + 1) := by rw [pow_succ]; field_simp
      have hrc : ∀ l ≤ k + 1, ‖r' l s‖ ≤ ρ * g ^ l * weight α (l + 0) := by
        intro l hl
        by_cases h : l = k + 1
        · simp only [r', h, ite_true, norm_zero]
          have := weight_pos α (k + 1 + 0); positivity
        · simp only [r', h, ite_false]
          exact ih l (by omega)
      have hb := norm_bilin_le hα B norm_mul_apply_le (by positivity) hρ hg0 hac hrc
      rw [hr1, norm_neg]
      calc ‖r 0 s * bilin B a' r' (k + 1) s‖ ≤
            ρ * (sumConst * (K * c / g * ρ) * g ^ (k + 1) * weight α (k + 1 + 0 + 0)) := by
            refine (norm_mul_le _ _).trans ?_
            gcongr
            exact hr0 s hs
        _ ≤ ρ * g ^ (k + 1) * weight α (k + 1 + 0) := by
            have h1 : sumConst * (K * c / g * ρ) ≤ 1 := by
              rw [show sumConst * (K * c / g * ρ) = g / g by rw [hg]; ring]
              exact div_self_le_one g
            have := weight_pos α (k + 1)
            simp only [add_zero]
            calc _ = ρ * (sumConst * (K * c / g * ρ)) * g ^ (k + 1) * weight α (k + 1) := by ring
              _ ≤ ρ * 1 * g ^ (k + 1) * weight α (k + 1) := by gcongr
              _ = _ := by ring

end Inverse

end Gevrey
