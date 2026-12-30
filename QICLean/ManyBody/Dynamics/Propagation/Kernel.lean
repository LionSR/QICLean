/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Moment
public import QICLean.ManyBody.Dynamics.Propagation.Commutator
import QICLean.Analysis.Norm.Commutator
import Mathlib.Tactic.Ring

/-!
# A summable kernel for disturbances of local observables

Use the smaller of the radial and unitary bounds at each pair.
When summing over the lattice this charges a ball of polynomial
volume in place of an exponentially growing prefactor in time.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {β : ι → ℝ → ℝ} {S D : Finset V} {p : ℝ → V → ℝ} {w : V → ℝ} {b : ℝ}
  {G : SimpleGraph V} {W : ℕ → ℝ} {r s t : ℝ}

open Real Finset

theorem HasSiteMoment.test_dist_le {a : ι → ℝ}
    (h : HasSiteMoment G T a W b) (hG : G.Connected)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ x, 0 ≤ w x)
    (he : ∀ x y, w y ≤ W (G.dist x y) * w x) (x : V) :
    siteSum T a w x ≤ b * w x := by
  let L := univ.sup fun i ↦ (T i).sup (G.dist x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h L x) (hw x))
  unfold siteSum
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy ↦ ?_) (ha i)
  have hv : G.dist x y ≤ L :=
    (le_sup (f := G.dist x) hy).trans (le_sup (f := fun j ↦ (T j).sup (G.dist x)) (mem_univ i))
  simpa [capDistance, ← (hG x y).coe_dist_eq_edist,
    min_eq_left (Nat.cast_le (α := ℕ∞) |>.mpr hv)] using he x y

section
omit [DecidableEq V]

/-- The unitary bound cuts off growth near the source. -/
noncomputable def pairKernel (G : SimpleGraph V) (W : ℕ → ℝ) (b t : ℝ) (x y : V) : ℝ :=
  min 1 (exp (2 * b * t) / W (G.dist x y))

theorem pairKernel_nonneg (hW : IsRadialWeight W) (x y : V) :
    0 ≤ pairKernel G W b t x y :=
  le_min zero_le_one (div_nonneg (exp_pos _).le (hW.pos _).le)

theorem pairKernel_comm (G : SimpleGraph V) (W : ℕ → ℝ) (b t : ℝ) (x y : V) :
    pairKernel G W b t x y = pairKernel G W b t y x := by
  rw [pairKernel, pairKernel, SimpleGraph.dist_comm]

theorem pairKernel_mono (hW : IsRadialWeight W) (hb : 0 ≤ b) (hrs : r ≤ s) (x y : V) :
    pairKernel G W b r x y ≤ pairKernel G W b s x y := by
  unfold pairKernel
  have h := hW.pos (G.dist x y)
  gcongr

/-- The exponent of time can be reduced in exchange for a broader
spatial profile. This holds all the way down to zero exponent. -/
theorem pairKernel_exp_le {a θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (x y : V) :
    pairKernel G (fun k ↦ exp (a * k)) b t x y ≤
      exp (θ * (2 * b * t)) * exp (-(θ * a * G.dist x y)) := by
  rw [pairKernel, ← exp_sub, ← exp_add, show θ * (2 * b * t) + -(θ * a * G.dist x y) =
    θ * (2 * b * t - a * G.dist x y) by ring]
  rcases le_total 0 (2 * b * t - a * G.dist x y) with h | h
  · exact (min_le_left _ _).trans (one_le_exp (mul_nonneg hθ h))
  exact (min_le_right _ _).trans
    (exp_le_exp.mpr (le_mul_of_le_one_left h hθ'))

private theorem weight_div_le (hG : G.Connected) (hW : IsRadialWeight W) (x y z : V) :
    1 / W (G.dist y z) ≤ W (G.dist x y) * (1 / W (G.dist x z)) := by
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (hW.pos _) (hW.pos _), one_mul]
  exact (hW.mono hG.dist_triangle).trans (hW.add_le _ _)

private theorem le_double_sum {f : V → V → ℝ} {x y : V} (hf : ∀ u v, 0 ≤ f u v)
    (hx : x ∈ S) (hy : y ∈ D) : f x y ≤ ∑ u ∈ S, ∑ v ∈ D, f u v :=
  (single_le_sum (fun z _ ↦ hf x z) hy).trans
    (single_le_sum (fun u _ ↦ sum_nonneg fun v _ ↦ hf u v) hx)

end

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {A B : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- A two-support bound valid for arbitrary time segments. -/
theorem norm_commutator_propagator_mul_le_of_pairKernel
    (hG : G.Connected) (hW : IsRadialWeight W) (hb : 0 ≤ b)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ u).multiWeight W b)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hA : A ∈ supportedOperators X S) (hB : B ∈ supportedOperators X D)
    (hr : r ∈ Icc (0 : ℝ) 1) (hrs : r ≤ s) (hs : s ≤ 1) :
    ‖(U s * (U r)ᴴ)ᴴ * A * (U s * (U r)ᴴ) * B -
      B * ((U s * (U r)ᴴ)ᴴ * A * (U s * (U r)ᴴ))‖ ≤
      2 * ‖B‖ * (∑ x ∈ S, ∑ y ∈ D, pairKernel G W b (s - r) x y) * ‖A‖ := by
  have hu := fun {u} (hu : u ∈ Icc (0 : ℝ) 1) ↦
    MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
      (G := fun v ↦ (Φ v).hamiltonian)
      (fun v hv ↦ Interaction.isHermitian_hamiltonian (hH v hv)) hU₀ hU hu
  by_cases he : 1 ≤ ∑ x ∈ S, ∑ y ∈ D, pairKernel G W b (s - r) x y
  · have hup : U s * (U r)ᴴ ∈ unitaryGroup (Config X) ℂ :=
      mul_mem (hu ⟨hr.1.trans hrs, hs⟩) (Unitary.star_mem (hu hr))
    refine (_root_.norm_commutator_le _ _).trans ?_
    rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq hup hup]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) he) (norm_nonneg _)
  have he' (x) (hx : x ∈ S) (y) (hy : y ∈ D) :
      pairKernel G W b (s - r) x y = exp (2 * b * (s - r)) * (1 / W (G.dist x y)) := by
    have hlt := (le_double_sum (pairKernel_nonneg (G := G) (b := b)
      (t := s - r) hW) hx hy).trans_lt (lt_of_not_ge he)
    rw [pairKernel, ← mul_div_assoc, mul_one]
    exact min_eq_right (le_of_not_ge fun h₁ ↦ hlt.not_ge (le_min le_rfl h₁))
  let w (x : V) := 2 * ‖B‖ * ∑ y ∈ D, 1 / W (G.dist x y)
  have hp (x y : V) : 0 ≤ 1 / W (G.dist x y) := one_div_nonneg.mpr (hW.pos _).le
  have hw (x : V) : 0 ≤ w x :=
    mul_nonneg (by positivity) (sum_nonneg fun y _ ↦ hp x y)
  have hw' (x y : V) : w y ≤ W (G.dist x y) * w x := by
    unfold w
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]
    exact sum_le_sum fun z _ ↦ weight_div_le hG hW x y z
  have hwB (R) (M : Op) (hM : M ∈ supportedOperators X R) :
      ‖M * B - B * M‖ ≤ (∑ x ∈ R, w x) * ‖M‖ := by
    by_cases hdis : Disjoint R D
    · rw [(commute_of_mem_supportedOperators_of_disjoint hM hB hdis).eq, sub_self, norm_zero]
      exact mul_nonneg (sum_nonneg fun x _ ↦ hw x) (norm_nonneg _)
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hdis
    have hone := le_double_sum hp hx hx'
    rw [SimpleGraph.dist_self, hW.zero, div_one] at hone
    refine (_root_.norm_commutator_le _ _).trans ?_
    unfold w
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hone) (norm_nonneg _)
  refine (norm_commutator_propagator_mul_le_of_siteSum hH hc hb hw
    (fun u hu ↦ (h u hu).test_dist_le hG (Φ u).multiWeight_nonneg hw hw') hU₀ hU hA hwB
    hr hrs hs).trans_eq ?_
  rw [sum_congr rfl fun x hx ↦ sum_congr rfl (he' x hx)]
  simp only [w, ← mul_sum]
  ring

end ManyBody
