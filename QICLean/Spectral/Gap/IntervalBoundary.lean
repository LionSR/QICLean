/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.IntervalExcitation

/-!
# The cost of adjoining one boundary term

Consider the projections of the same vector onto the supports of three nested intervals.
The new boundary term `p` commutes with the smallest interval and belongs to the largest.
The two successive orthogonal increments control the energy of the middle projection.
Keeping a remainder in this estimate will let one control both the norm and the energy
of a weighted sum of interval excitations.
-/

@[expose] public section

open scoped InnerProductSpace
open LinearMap Submodule

namespace ProjectionGeometry.IntervalGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {p : E →ₗ[ℂ] E} {v x y z : E}

theorem form_smul_add_left (p : E →ₗ[ℂ] E) (a : ℝ) (x y z : E) :
    form p ((a : ℂ) • x + y) z = a * form p x z + form p y z := by
  simp only [form, map_add, map_smul, inner_add_left, inner_smul_left, Complex.conj_ofReal,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem form_smul_add_right (p : E →ₗ[ℂ] E) (a : ℝ) (x y z : E) :
    form p x ((a : ℂ) • y + z) = a * form p x y + form p x z := by
  simp only [form, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem form_smul_add (hp : p.IsSymmetric) (a : ℝ) (x y : E) :
    form p ((a : ℂ) • x + y) ((a : ℂ) • x + y) =
      a ^ 2 * form p x x + form p y y + 2 * a * form p y x := by
  rw [form_smul_add_left, form_smul_add_right, form_smul_add_right, form_symm hp x y]
  ring

theorem form_id (x : E) : form LinearMap.id x x = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

private theorem form_triple (hp : p.IsSymmetric) (a b c : ℝ) (x y z : E) :
    let t := (a : ℂ) • x + ((b : ℂ) • y + (c : ℂ) • z)
    form p t t = a ^ 2 * form p x x + b ^ 2 * form p y y + c ^ 2 * form p z z +
      2 * a * b * form p x y + 2 * a * c * form p x z + 2 * b * c * form p y z := by
  dsimp only
  rw [form_smul_add hp, form_smul_add hp, form_smul_add_left]
  simp only [form, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h₁ := form_symm hp y x
  have h₂ := form_symm hp z x
  have h₃ := form_symm hp z y
  unfold form at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  ring

/-- Hypotheses visible to one end of a nested triple of intervals. -/
structure BoundaryData (p : E →ₗ[ℂ] E) (v x y z : E) : Prop where
  pos : p.IsPositive
  bounded : ∀ w, form p w w ≤ ‖w‖ ^ 2
  xy : ⟪x, y⟫_ℂ = ⟪x, x⟫_ℂ
  xz : ⟪x, z⟫_ℂ = ⟪x, x⟫_ℂ
  yz : ⟪y, z⟫_ℂ = ⟪y, y⟫_ℂ
  small : form p x v = form p x x
  middle : form p x y = form p x x
  large : p z = p v

namespace BoundaryData

variable (hd : BoundaryData p v x y z)
include hd

/-- Apply the contraction to a difference of two orthogonal increments. -/
private theorem increments :
    form p v v - 4 * form p y v + 4 * form p y y - form p x x ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2 := by
  have hz (u : E) : form p z u = form p v u := by rw [form, hd.large, form]
  have hxz : form p x z = form p x x := by
    rw [form_symm hd.pos.isSymmetric, hz, form_symm hd.pos.isSymmetric, hd.small]
  have hyz : form p y z = form p y v := by
    rw [form_symm hd.pos.isSymmetric, hz, form_symm hd.pos.isSymmetric]
  have hzz : form p z z = form p v v := by
    rw [hz, form_symm hd.pos.isSymmetric, hz]
  have hid (u w : E) (hu : ⟪u, w⟫_ℂ = ⟪u, u⟫_ℂ) : form LinearMap.id u w = ‖u‖ ^ 2 := by
    rw [form, LinearMap.id_apply, hu]
    exact form_id u
  have hb := hd.bounded (((1 : ℝ) : ℂ) • x + (((-2 : ℝ) : ℂ) • y + ((1 : ℝ) : ℂ) • z))
  rw [← form_id, form_triple hd.pos.isSymmetric, form_triple IsSymmetric.id, hd.middle,
    hxz, hyz, hzz, hid _ _ hd.xy, hid _ _ hd.xz, hid _ _ hd.yz, form_id, form_id, form_id] at hb
  linarith only [hb]

/-- Subtract a multiple of the smallest projection to isolate a nonnegative
quadratic remainder. -/
private theorem residual (a : ℝ) :
    (a + 1) ^ 2 * form p x x ≤ 4 * form p y y + 4 * (a - 1) * form p y v +
      (a - 1) ^ 2 * form p v v := by
  have ht := hd.pos.re_inner_nonneg_left
    (((-(a + 1) : ℝ) : ℂ) • x + (((2 : ℝ) : ℂ) • y + ((a - 1 : ℝ) : ℂ) • v))
  change 0 ≤ form p _ _ at ht
  rw [form_triple hd.pos.isSymmetric, hd.middle, hd.small] at ht
  linarith only [ht]

/-- The diagonal excess alone costs at most a quarter of the two-step growth. -/
theorem diagonal_le :
    4 * (form p y y - form p y v) ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2 := by
  have ht := hd.pos.re_inner_nonneg_left (((-1 : ℝ) : ℂ) • x + v)
  change 0 ≤ form p _ _ at ht
  rw [form_smul_add hd.pos.isSymmetric, form_symm hd.pos.isSymmetric v x, hd.small] at ht
  linarith only [hd.increments, ht]

/-- Trade part of the quadratic remainder for control of the diagonal excess.
`a` is the bias in the shifted square, and `t` is the fraction of that square used. -/
theorem growth (a t : ℝ) (ht : 0 ≤ t) (ha : 1 ≤ t * (a + 1) ^ 2) :
    (1 - t * (a - 1) ^ 2) * form p v v - 4 * t * a * form p y v +
        4 * (1 - t) * (form p y y - form p y v) ≤
      ‖z‖ ^ 2 - ‖x‖ ^ 2 := by
  have hx : 0 ≤ form p x x := hd.pos.re_inner_nonneg_left x
  linarith only [hd.increments, mul_le_mul_of_nonneg_left (hd.residual a) ht,
    mul_le_mul_of_nonneg_right ha hx]

end BoundaryData

variable [FiniteDimensional ℂ E] {N : ℕ} {h : ZMod N → E →ₗ[ℂ] E}

namespace IsChain

variable (hc : IsChain h)
include hc

private theorem boundary_of {i s t u : ZMod N} {r n m : ℕ} (v : E)
    (hxy : ker (cyclicWindowSum h n t) ≤ ker (cyclicWindowSum h r s))
    (hyz : ker (cyclicWindowSum h m u) ≤ ker (cyclicWindowSum h n t))
    (hsmall : Commute (cyclicWindowSum h r s) (h i))
    (hlarge : h i (excitation h v m u) = h i v) :
    BoundaryData (h i) v (excitation h v r s) (excitation h v n t) (excitation h v m u) := by
  have hx := excitation_mem h v r s
  have hy := excitation_mem h v n t
  have hp := map_mem_of_commute hsmall hx (hc.positive i).isSymmetric
  refine ⟨hc.positive i, hc.bounded i, ?_, ?_, ?_, ?_, ?_, hlarge⟩
  · rw [inner_excitation (orthogonal_le hxy hx), inner_excitation hx]
  · rw [inner_excitation (orthogonal_le (hyz.trans hxy) hx), inner_excitation hx]
  · rw [inner_excitation (orthogonal_le hyz hy), inner_excitation hy]
  · exact (form_excitation hp v).symm
  · rw [form_excitation (orthogonal_le hxy hp), form_excitation hp]

/-- At the left end, removing the first term makes the remaining sum commute with
the term just outside the interval. -/
theorem boundary_left (v : E) (s : ZMod N) {r : ℕ} (hr : r + 3 ≤ N) :
    BoundaryData (h s) v (excitation h v r (s + 1 + 1))
      (excitation h v (r + 1) (s + 1)) (excitation h v (r + 2) s) := by
  apply hc.boundary_of v (hc.ker_tail r (s + 1)) (hc.ker_tail (r + 1) s)
  · refine Commute.sum_left _ _ _ fun i _ ↦ ?_
    have he := (hc.commute (1 + 1 + i.val) (by omega) (by omega) s).symm
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using he
  · simpa using hc.term_excitation v s (n := r + 2) (j := 0) (by omega)

/-- The corresponding nested intervals at the right end. -/
theorem boundary_right (v : E) (t : ZMod N) {r : ℕ} (hr : r + 3 ≤ N) :
    BoundaryData (h (t + (r + 1 : ℕ))) v (excitation h v r t)
      (excitation h v (r + 1) t) (excitation h v (r + 2) t) := by
  apply hc.boundary_of v (hc.ker_mono (Nat.le_succ r)) (hc.ker_mono (Nat.le_succ (r + 1)))
  · refine Commute.sum_left _ _ _ fun i _ ↦ ?_
    exact hc.commute_offsets t (i := i.val) (j := r + 1) (by omega) (by omega)
  · exact hc.term_excitation v t (Nat.lt_succ_self _)

end IsChain

end ProjectionGeometry.IntervalGap
