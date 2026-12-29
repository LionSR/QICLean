/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.WindowSecondMoment
import QICLean.Algebra.Combinatorics.ZModCyclicSums

/-!
# Testing the last increment with a linear ramp

A sum of nested window Hamiltonians is a linear ramp of interactions. Its second moment
telescopes by polarization. Pairing the ramp with the change of excitation at the heavier
end sees only the boundary interaction. This fixes the last increment individually, where
the two-step growth estimate alone would leave an ambiguity between the two parities.
-/

@[expose] public section

open scoped InnerProductSpace
open LinearMap Submodule

namespace ProjectionGeometry.IntervalGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ} [NeZero N]
  {h : ZMod N → E →ₗ[ℂ] E} {v : E} {lam : ℝ}

private noncomputable def ramp (u : ℕ → ZMod N → E) (m : ℕ) (s : ZMod N) :=
  ∑ i ∈ Finset.range m, u (i + 1) s

private theorem ramp_step {u : ℕ → ZMod N → E} {F : ℕ → ℝ}
    (hu : ∀ k, (∑ s, ‖u k s‖ ^ 2) = F k) {n : ℕ}
    (hd : ∀ i < n, (∑ s, ‖u (i + 1) s - u (n + 1) s‖ ^ 2) = F (n - i)) :
    (∑ s, ‖ramp u (n + 1) s‖ ^ 2) =
      (∑ s, ‖ramp u n s‖ ^ 2) + (n + 1 : ℝ) * F (n + 1) := by
  have hi (i : ℕ) (hi : i ∈ Finset.range n) :
      2 * (∑ s, (⟪u (i + 1) s, u (n + 1) s⟫_ℂ).re) =
        F (i + 1) + F (n + 1) - F (n - i) := by
    have he := hd i (Finset.mem_range.mp hi)
    simp only [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hu] at he
    linarith
  have href : (∑ i ∈ Finset.range n, F (n - i)) =
      ∑ i ∈ Finset.range n, F (i + 1) := by
    rw [← Finset.sum_range_reflect (fun i ↦ F (i + 1)) n]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    congr 1
    omega
  have hstep (s : ZMod N) : ramp u (n + 1) s = ramp u n s + u (n + 1) s :=
    Finset.sum_range_succ _ _
  simp only [hstep, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, Finset.sum_add_distrib,
    ← Finset.mul_sum, hu]
  conv_lhs =>
    lhs
    rhs
    rhs
    simp only [ramp, sum_inner, Complex.re_sum]
    rw [Finset.sum_comm]
  rw [Finset.mul_sum, Finset.sum_congr rfl hi, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    href, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private theorem ramp_bound {u : ℕ → ZMod N → E} {F : ℕ → ℝ} {a b : ℝ}
    (hu : ∀ k, (∑ s, ‖u k s‖ ^ 2) = F k) {m : ℕ}
    (hd : ∀ n < m, ∀ i < n, (∑ s, ‖u (i + 1) s - u (n + 1) s‖ ^ 2) = F (n - i))
    (hf : ∀ n < m, F (n + 1) ≤ a + n * b) :
    (∑ s, ‖ramp u m s‖ ^ 2) ≤ m * (m + 1 : ℝ) / 2 * a + m * (m ^ 2 - 1 : ℝ) / 3 * b := by
  induction m with
  | zero => simp [ramp]
  | succ m ih =>
    rw [ramp_step hu (hd m (by omega))]
    have he := ih (fun n hn ↦ hd n (by omega)) (fun n hn ↦ hf n (by omega))
    have hb := mul_le_mul_of_nonneg_left (hf m (by omega)) (show (0 : ℝ) ≤ m + 1 by positivity)
    push_cast
    linarith only [he, hb]

private theorem ramp_test {u : ℕ → ZMod N → E} {F : ℕ → ℝ} {a b : ℝ}
    (hu : ∀ k, (∑ s, ‖u k s‖ ^ 2) = F k) {m : ℕ}
    (hd : ∀ n < m, ∀ i < n, (∑ s, ‖u (i + 1) s - u (n + 1) s‖ ^ 2) = F (n - i))
    (hf : ∀ n < m, F (n + 1) ≤ a + n * b) {d : ZMod N → E} {c : ZMod N → ℝ}
    (hc : ∀ s, ∀ i < m, (⟪u (i + 1) s, d s⟫_ℂ).re = c s) :
    2 * m * (∑ s, c s) ≤ (∑ s, ‖d s‖ ^ 2) + m * (m + 1 : ℝ) / 2 * a +
      m * (m ^ 2 - 1 : ℝ) / 3 * b := by
  have he (s : ZMod N) : 2 * m * c s ≤ ‖d s‖ ^ 2 + ‖ramp u m s‖ ^ 2 := by
    have hg := sq_nonneg ‖ramp u m s - d s‖
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, ramp, sum_inner, Complex.re_sum,
      Finset.sum_congr rfl (fun i hi ↦ hc s i (Finset.mem_range.mp hi)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hg
    unfold ramp
    linarith only [hg]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ he s
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at ht
  linarith only [ht, ramp_bound hu hd hf]

private theorem window_diff_moment (h : ZMod N → E →ₗ[ℂ] E) (v : E)
    {i n : ℕ} (hi : i < n) {p q : ZMod N} (hpq : p = q ∨ p = q + (↑(n - i) : ZMod N)) :
    (∑ s, ‖cyclicWindowSum h (i + 1) (s + p) v - cyclicWindowSum h (n + 1) (s + q) v‖ ^ 2) =
      windowMoment h v (n - i) := by
  rcases hpq with rfl | rfl
  · have he (s : ZMod N) : cyclicWindowSum h (n + 1) (s + p) =
        cyclicWindowSum h (i + 1) (s + p) + cyclicWindowSum h (n - i) (s + (p + ↑(i + 1))) := by
      rw [← add_assoc, ← window_add, show i + 1 + (n - i) = n + 1 by omega]
    simp only [he, LinearMap.add_apply, sub_add_cancel_left, norm_neg]
    exact windowMoment_shift h v _ _
  · have he (s : ZMod N) : cyclicWindowSum h (n + 1) (s + q) =
        cyclicWindowSum h (n - i) (s + q) + cyclicWindowSum h (i + 1) (s + (q + ↑(n - i))) := by
      rw [← add_assoc, ← window_add, show n - i + (i + 1) = n + 1 by omega]
    simp only [he, LinearMap.add_apply, sub_add_cancel_right, norm_neg]
    exact windowMoment_shift h v _ _

variable [FiniteDimensional ℂ E]

omit [NeZero N] in
private theorem norm_increment (h : ZMod N → E →ₗ[ℂ] E) (v : E)
    {n m : ℕ} {p q : ZMod N} (hpq : ker (cyclicWindowSum h m p) ≤ ker (cyclicWindowSum h n q)) :
    ‖excitation h v m p - excitation h v n q‖ ^ 2 =
      ‖excitation h v m p‖ ^ 2 - ‖excitation h v n q‖ ^ 2 := by
  have hx := excitation_mem h v n q
  rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm, inner_excitation (orthogonal_le hpq hx),
    ← inner_excitation hx, inner_self_eq_norm_sq]
  ring

namespace IsChain

variable (hc : IsChain h)
include hc

private theorem ramp_window (v : E) {m : ℕ} (hm : m < N) (p : ℕ → ZMod N)
    (hp : ∀ n < m, ∀ i < n, p (i + 1) = p (n + 1) ∨ p (i + 1) = p (n + 1) + ↑(n - i))
    (d : ZMod N → E) (c : ZMod N → ℝ)
    (hd : ∀ s, ∀ i < m, (⟪cyclicWindowSum h (i + 1) (s + p (i + 1)) v, d s⟫_ℂ).re = c s) :
    2 * m * (∑ s, c s) ≤ (∑ s, ‖d s‖ ^ 2) + m * (m + 1 : ℝ) / 2 * form (∑ i, h i) v v +
      m * (m ^ 2 - 1 : ℝ) / 3 * ‖(∑ i, h i) v‖ ^ 2 := by
  refine ramp_test (u := fun k s ↦ cyclicWindowSum h k (s + p k) v)
    (fun k ↦ windowMoment_shift h v k (p k))
    (fun n hn i hi ↦ window_diff_moment h v hi (hp n hn i hi)) ?_ hd
  intro n hn
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
    hc.windowMoment_le v (r := n + 1) (by omega) (by omega)

omit [NeZero N] in
private theorem left_overlap (v : E) (s : ZMod N) {n i : ℕ} (hi : i ≤ n) :
    (⟪cyclicWindowSum h (i + 1) s v,
      excitation h v (n + 1) s - excitation h v n (s + 1)⟫_ℂ).re =
      form (h s) v v - form (h s) (excitation h v n (s + 1)) v := by
  let d := excitation h v (n + 1) s - excitation h v n (s + 1)
  have hd : d ∈ ker (cyclicWindowSum h n (s + 1)) := by
    rw [show d = (v - excitation h v n (s + 1)) - (v - excitation h v (n + 1) s) by
      dsimp [d]; abel]
    exact sub_mem (sub_excitation_mem _ _ _ _) (hc.ker_tail n s (sub_excitation_mem _ _ _ _))
  have hx : h s (excitation h v (n + 1) s) = h s v := by
    simpa only [Nat.cast_zero, add_zero] using
      hc.term_excitation v s (n := n + 1) (j := 0) (by omega)
  change form (cyclicWindowSum h (i + 1) s) v d = _
  rw [form_symm (hc.window_pos _ _).isSymmetric, Nat.add_comm i, window_add, window_one,
    Nat.cast_one, form_add, form, form, mem_ker.mp (hc.ker_mono hi hd), inner_zero_left]
  simp [form, d, hx, inner_sub_left]

omit [NeZero N] in
private theorem right_overlap (v : E) (s : ZMod N) {n i : ℕ} (hi : i ≤ n) :
    (⟪cyclicWindowSum h (i + 1) (s + ↑(n - i)) v,
      excitation h v (n + 1) s - excitation h v n s⟫_ℂ).re =
      form (h (s + n)) v v - form (h (s + n)) (excitation h v n s) v := by
  let d := excitation h v (n + 1) s - excitation h v n s
  have hd : d ∈ ker (cyclicWindowSum h n s) := by
    rw [show d = (v - excitation h v n s) - (v - excitation h v (n + 1) s) by
      dsimp [d]; abel]
    exact sub_mem (sub_excitation_mem _ _ _ _)
      (hc.ker_mono (Nat.le_succ n) (s := s) (sub_excitation_mem _ _ _ _))
  have hw : cyclicWindowSum h i (s + ↑(n - i)) d = 0 := by
    rw [← mem_ker, hc.mem_ker_window]
    intro j hj
    rw [add_assoc, ← Nat.cast_add]
    exact hc.mem_ker_window.mp hd _ (by omega)
  change form (cyclicWindowSum h (i + 1) (s + ↑(n - i))) v d = _
  rw [form_symm (hc.window_pos _ _).isSymmetric, window_add, window_one, add_assoc,
    ← Nat.cast_add, Nat.sub_add_cancel hi, form_add, form, hw, inner_zero_left]
  simp [form, d, hc.term_excitation v s (Nat.lt_succ_self n), inner_sub_left]

/-- The last increment alone has at least triangular growth, up to errors proportional to
the eigenvalue. The two ramps start at the newly added terms of the left and right extensions. -/
theorem endpoint (hv : (∑ i, h i) v = (lam : ℂ) • v) (hl : 0 ≤ lam)
    {m : ℕ} (hm : m < N) (hm' : 1 ≤ m) :
    m * (m + 1 : ℝ) / 2 * form (∑ i, h i) v v - m * (lam * mass h v m) -
      m * (m ^ 2 - 1 : ℝ) / 3 * (lam * form (∑ i, h i) v v) ≤ mass h v m - mass h v (m - 1) := by
  obtain _ | n := m
  · omega
  have hL := hc.ramp_window v hm (fun _ ↦ 0) (fun _ _ _ _ ↦ .inl rfl)
    (fun s ↦ excitation h v (n + 1) s - excitation h v n (s + 1))
    (fun s ↦ form (h s) v v - form (h s) (excitation h v n (s + 1)) v)
    (fun s i hi ↦ by rw [add_zero]; exact hc.left_overlap v s (by omega))
  have hp (r : ℕ) (hr : r < n + 1) (i : ℕ) (hi : i < r) :
      1 + (↑(n - i) : ZMod N) = 1 + ↑(n - r) + ↑(r - i) := by
    rw [add_assoc, ← Nat.cast_add, show n - r + (r - i) = n - i by omega]
  have hR := hc.ramp_window v hm (fun k ↦ 1 + ↑(n - (k - 1)))
    (fun r hr i hi ↦ .inr (hp r hr i hi))
    (fun s ↦ excitation h v (n + 1) (s + 1) - excitation h v n (s + 1))
    (fun s ↦ form (h (s + 1 + n)) v v - form (h (s + 1 + n)) (excitation h v n (s + 1)) v)
    (fun s i hi ↦ by rw [← add_assoc]; exact hc.right_overlap v (s + 1) (by omega))
  have hex := Finset.sum_le_sum (s := Finset.univ)
    (fun s _ ↦ (hc.exterior hv (n := n) (by omega) s).1)
  have hs (r : ℕ) : ∑ s, ‖excitation h v r (s + 1)‖ ^ 2 = mass h v r :=
    ZModCyclicSums.sum_comp_addRight (fun i ↦ ‖excitation h v r i‖ ^ 2) 1
  have he := norm_sum_sq hv
  simp only [norm_increment h v (hc.ker_tail n _), Finset.sum_sub_distrib, form_sum, hs, he] at hL
  simp only [norm_increment h v (hc.ker_mono (Nat.le_succ n)), Finset.sum_sub_distrib, hs, he] at hR
  rw [show (∑ s : ZMod N, form (h (s + 1 + n)) v v) = form (∑ i, h i) v v by
    simp only [add_assoc]
    rw [ZModCyclicSums.sum_comp_addRight (fun s ↦ form (h s) v v) _, form_sum]] at hR
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs,
    ZModCyclicSums.sum_comp_addRight (fun s ↦ form (cyclicWindowSum h n s) v v) _,
    form_windows] at hex
  have hb := mul_le_mul_of_nonneg_left (hex.trans
    (sub_le_sub (mul_le_mul_of_nonneg_left
      (hc.mass_mono v (Nat.le_succ n)) hl) le_rfl)) (show (0 : ℝ) ≤ n + 1 by positivity)
  rw [Nat.add_sub_cancel]
  unfold mass at *
  push_cast at hL hR ⊢
  linarith only [hL, hR, hb]

end IsChain

end ProjectionGeometry.IntervalGap
