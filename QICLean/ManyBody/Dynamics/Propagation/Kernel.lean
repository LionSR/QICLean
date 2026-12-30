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

/-- The radial profile of a region. The empty region has zero profile. -/
noncomputable def regionWeight (G : SimpleGraph V) (W : ℕ → ℝ) (D : Finset V) (x : V) : ℝ :=
  if D.Nonempty then 1 / W (setEdist G D x).toNat else 0

/-- Saturate once per source site, using the closest target. -/
noncomputable def regionKernel (G : SimpleGraph V) (W : ℕ → ℝ)
    (b t : ℝ) (D : Finset V) (x : V) : ℝ :=
  min 1 (exp (2 * b * t) * regionWeight G W D x)

theorem regionWeight_nonneg (hW : IsRadialWeight W) (D : Finset V) (x : V) :
    0 ≤ regionWeight G W D x := by
  unfold regionWeight
  split_ifs
  · exact one_div_nonneg.mpr (hW.pos _).le
  exact le_rfl

theorem regionWeight_of_mem (hW : IsRadialWeight W) {x : V} (hx : x ∈ D) :
    regionWeight G W D x = 1 := by
  simp [regionWeight, show D.Nonempty from ⟨x, hx⟩, setEdist_eq_zero_iff.mpr hx, hW.zero]

theorem regionKernel_nonneg (hW : IsRadialWeight W) (D : Finset V) (x : V) :
    0 ≤ regionKernel G W b t D x :=
  le_min zero_le_one (mul_nonneg (exp_pos _).le (regionWeight_nonneg hW D x))

theorem regionKernel_mono (hW : IsRadialWeight W) (hb : 0 ≤ b) (hrs : r ≤ s)
    (D : Finset V) (x : V) :
    regionKernel G W b r D x ≤ regionKernel G W b s D x := by
  unfold regionKernel
  have := regionWeight_nonneg (G := G) hW D x
  gcongr

/-- No multiplicity factor when several sites of `D` are equally close. -/
theorem exists_regionKernel_eq_pairKernel (hD : D.Nonempty) (x : V) :
    ∃ y ∈ D, regionKernel G W b t D x = pairKernel G W b t x y := by
  obtain ⟨y, hy, he⟩ := D.exists_mem_eq_inf hD (fun z ↦ G.edist x z)
  refine ⟨y, hy, ?_⟩
  rw [regionKernel, regionWeight, ite_eq_left hD, setEdist, he, ← mul_div_assoc, mul_one]
  rfl

theorem regionKernel_le_sum (hW : IsRadialWeight W) (D : Finset V) (x : V) :
    regionKernel G W b t D x ≤ ∑ y ∈ D, pairKernel G W b t x y := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp [regionKernel, regionWeight]
  obtain ⟨y, hy, he⟩ := exists_regionKernel_eq_pairKernel (G := G) (W := W) (b := b) (t := t) hD x
  exact he.trans_le (single_le_sum (f := pairKernel G W b t x)
    (fun z _ ↦ pairKernel_nonneg hW x z) hy)

theorem regionWeight_le (hG : G.Connected) (hW : IsRadialWeight W) (D : Finset V) (x y : V) :
    regionWeight G W D y ≤ W (G.dist x y) * regionWeight G W D x := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp [regionWeight]
  obtain ⟨z, hz, he⟩ := D.exists_mem_eq_inf hD (fun z ↦ G.edist y z)
  have hd : (setEdist G D x).toNat ≤ G.dist x y + (setEdist G D y).toNat := by
    rw [show setEdist G D y = G.edist y z from he]
    refine le_trans ?_ (hG.dist_triangle (u := x) (v := y) (w := z))
    exact ENat.toNat_le_toNat (setEdist_le_edist hz)
      (SimpleGraph.edist_ne_top_iff_reachable.mpr (hG x z))
  rw [regionWeight, regionWeight, ite_eq_left hD, ite_eq_left hD,
    ← mul_div_assoc, mul_one, div_le_div_iff₀ (hW.pos _) (hW.pos _), one_mul]
  exact (hW.mono hd).trans (hW.add_le _ _)

end

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {A B : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Charge each source site once, using its distance to the entire target. -/
theorem norm_commutator_propagator_mul_le_of_regionKernel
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
      2 * ‖B‖ * (∑ x ∈ S, regionKernel G W b (s - r) D x) * ‖A‖ := by
  have hu := fun {u} (hu : u ∈ Icc (0 : ℝ) 1) ↦
    MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
      (G := fun v ↦ (Φ v).hamiltonian)
      (fun v hv ↦ Interaction.isHermitian_hamiltonian (hH v hv)) hU₀ hU hu
  by_cases he : 1 ≤ ∑ x ∈ S, regionKernel G W b (s - r) D x
  · have hup : U s * (U r)ᴴ ∈ unitaryGroup (Config X) ℂ :=
      mul_mem (hu ⟨hr.1.trans hrs, hs⟩) (Unitary.star_mem (hu hr))
    refine (_root_.norm_commutator_le _ _).trans ?_
    rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq hup hup]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) he) (norm_nonneg _)
  have he' (x) (hx : x ∈ S) : regionKernel G W b (s - r) D x =
      exp (2 * b * (s - r)) * regionWeight G W D x := by
    have hlt := (single_le_sum (f := regionKernel G W b (s - r) D)
      (fun z _ ↦ regionKernel_nonneg hW D z) hx).trans_lt (lt_of_not_ge he)
    exact min_eq_right (le_of_not_ge fun h₁ ↦ hlt.not_ge (le_min le_rfl h₁))
  let w (x : V) := 2 * ‖B‖ * regionWeight G W D x
  have hw (x : V) : 0 ≤ w x := mul_nonneg (by positivity) (regionWeight_nonneg hW D x)
  have hw' (x y : V) : w y ≤ W (G.dist x y) * w x := by
    unfold w
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (regionWeight_le hG hW D x y) (by positivity)
  have hwB (R) (M : Op) (hM : M ∈ supportedOperators X R) :
      ‖M * B - B * M‖ ≤ (∑ x ∈ R, w x) * ‖M‖ := by
    by_cases hdis : Disjoint R D
    · rw [(commute_of_mem_supportedOperators_of_disjoint hM hB hdis).eq, sub_self, norm_zero]
      exact mul_nonneg (sum_nonneg fun x _ ↦ hw x) (norm_nonneg _)
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hdis
    have hone := single_le_sum (fun y _ ↦ hw y) hx
    rw [show w x = 2 * ‖B‖ by unfold w; rw [regionWeight_of_mem hW hx', mul_one]] at hone
    exact (_root_.norm_commutator_le _ _).trans (mul_le_mul_of_nonneg_right hone (norm_nonneg _))
  refine (norm_commutator_propagator_mul_le_of_siteSum hH hc hb hw
    (fun u hu ↦ (h u hu).test_dist_le hG (Φ u).multiWeight_nonneg hw hw') hU₀ hU hA hwB
    hr hrs hs).trans_eq ?_
  rw [sum_congr rfl he']
  simp only [w, ← mul_sum]
  ring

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
  refine (norm_commutator_propagator_mul_le_of_regionKernel hG hW hb hH hc h hU₀ hU
    hA hB hr hrs hs).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum fun x _ ↦ regionKernel_le_sum hW D x) (by positivity)) (norm_nonneg _)

end ManyBody
