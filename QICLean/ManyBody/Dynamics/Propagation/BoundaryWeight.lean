/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Static
import QICLean.ManyBody.Dynamics.WeightedCommutator
import QICLean.ManyBody.Sites.Placement.Basic
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import QICLean.Analysis.Norm.Commutator

/-!
# Propagation from the boundary of a region

Charge each site of the source according to its distance to the entire target.
The smaller of the two directional sums replaces a factor counting every site
at the shortest distance. A freely chosen cap handles disconnected graphs.
No bound on the on-site terms is used.
-/

@[expose] public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} {G : SimpleGraph V} {W : ℕ → ℝ} {S Y D : Finset V} {R l : ℕ}

/-- Weighted size of the source `S` as seen from `Y`, with distances capped at `R`. -/
noncomputable def boundaryWeight (G : SimpleGraph V) (W : ℕ → ℝ) (R : ℕ)
    (S Y : Finset V) : ℝ :=
  ∑ x ∈ S, 1 / W (capDistance R (setEdist G Y x))

theorem boundaryWeight_nonneg (hW : IsRadialWeight W) :
    0 ≤ boundaryWeight G W R S Y :=
  Finset.sum_nonneg fun _ _ ↦ one_div_nonneg.mpr (hW.pos _).le

/-- The nearest-distance estimate follows by discarding depth information. -/
theorem IsGraphSeparated.boundaryWeight_le (h : IsGraphSeparated G S Y l)
    (hW : IsRadialWeight W) (hR : l < R) :
    boundaryWeight G W R S Y ≤ S.card / W (l + 1) := by
  unfold boundaryWeight
  refine (Finset.sum_le_sum fun x hx ↦ show 1 / W _ ≤ 1 / W (l + 1) from
    one_div_le_one_div_of_le (hW.pos _) (hW.mono ?_)).trans_eq ?_
  · rw [← Nat.cast_le (α := ℕ∞), coe_capDistance]
    refine le_min (le_setEdist_iff.mpr fun y hy ↦ ?_) (Nat.cast_le.mpr hR)
    rw [Nat.cast_add, Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr (h x hx y hy)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem IsGraphSeparated.min_boundaryWeight_le (h : IsGraphSeparated G S Y l)
    (hW : IsRadialWeight W) (hR : l < R) :
    min (boundaryWeight G W R S Y) (boundaryWeight G W R Y S) ≤
      (min S.card Y.card : ℕ) / W (l + 1) := by
  rcases le_total S.card Y.card with hS | hS
  · rw [min_eq_left hS]
    exact (min_le_left _ _).trans (h.boundaryWeight_le hW hR)
  rw [min_eq_right hS]
  exact (min_le_right _ _).trans (h.symm.boundaryWeight_le hW hR)

theorem IsGraphSeparated.disjoint_of_separation (h : IsGraphSeparated G S Y l) :
    Disjoint S Y := by
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  simpa using h x hx x hy

/-- The inverse distance weight grows by at most the radial cost of one step. -/
theorem IsRadialWeight.boundary_ratio (hW : IsRadialWeight W) (G : SimpleGraph V) (Y : Finset V)
    (R : ℕ) (x y : V) :
    1 / W (capDistance R (setEdist G Y y)) ≤
      W (capDistance R (G.edist x y)) * (1 / W (capDistance R (setEdist G Y x))) := by
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (hW.pos _) (hW.pos _), one_mul,
    SimpleGraph.edist_comm]
  exact (hW.mono (capDistance_triangle G Y R y x)).trans (hW.add_le _ _)

variable [Fintype V] [DecidableEq V] {X : V → Type*} [∀ x, Fintype (X x)]
  [∀ x, DecidableEq (X x)] {κ : Type*} [Fintype κ] {T : κ → Finset V}
  {Φ : Interaction X T} {A B : Matrix (Config X) (Config X) ℂ} {M : ℝ}

namespace Interaction

/-- Open-boundary error, weighted by depth inside the region. -/
theorem norm_heisenberg_sub_restrict_le_boundaryWeight
    (hH : ∀ k, (Φ.term k).IsHermitian) (hW : IsRadialWeight W) (hM : 0 ≤ M)
    (h : HasSiteMoment G T Φ.multiWeight W M) (hA : A ∈ supportedOperators X S)
    (hD : S ⊆ D) (R : ℕ) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A -
        heisenbergEvolution (Φ.restrict fun k ↦ T k ⊆ D).hamiltonian t A‖ ≤
      (exp (2 * M * |t|) - 1) * boundaryWeight G W R S Dᶜ * ‖A‖ := by
  have hr := Φ.isRegionalFlow_smul D (-t)
  have hm := h.smul (-t)
  rw [abs_neg] at hm
  let w (x : V) := 1 / W (capDistance R (setEdist G Dᶜ x))
  have hw (x : V) : 0 ≤ w x := one_div_nonneg.mpr (hW.pos _).le
  have hd (x : V) (hx : x ∈ Dᶜ) : 1 ≤ w x := by
    simp [w, setEdist_eq_zero_iff.mpr hx, capDistance, hW.zero]
  have hu (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (hermitianUnitaryPath ((-t) • Φ.hamiltonian))
        (Complex.I • (((-t) • Φ).hamiltonian *
          hermitianUnitaryPath ((-t) • Φ.hamiltonian) s)) (Icc 0 1) s := by
    rw [LocalInteraction.hamiltonian_smul]
    exact hasDerivWithinAt_hermitianUnitaryPath _ _ s
  have hb := norm_propagator_sub_restrict_le_of_siteSum (Φ := fun _ ↦ (-t) • Φ)
    (fun _ _ k ↦ LocalInteraction.isHermitian_smul_term (-t) (hH k))
    (fun _ ↦ continuousOn_const) (mul_nonneg hM (abs_nonneg t)) hw hd
    (fun _ _ x _ ↦ hm.test_le (Interaction.multiWeight_nonneg _) hw R
      (hW.boundary_ratio G Dᶜ R) x)
    (hermitianUnitaryPath_zero _) hu hr.zero hr.deriv hD hA ⟨zero_le_one, le_rfl⟩
  have hK : (Φ.restrict fun k ↦ T k ⊆ D).hamiltonian.IsHermitian :=
    Interaction.isHermitian_hamiltonian fun k ↦
      LocalInteraction.isHermitian_restrict_term (hH k)
  rw [conjTranspose_hermitianUnitaryPath_neg_smul_mul_mul (Φ.isHermitian_hamiltonian hH),
    conjTranspose_hermitianUnitaryPath_neg_smul_mul_mul hK, mul_one, ← mul_assoc 2] at hb
  exact hb

private theorem norm_commutator_le_boundaryWeight
    (hH : ∀ k, (Φ.term k).IsHermitian) (hW : IsRadialWeight W) (hM : 0 ≤ M)
    (h : HasSiteMoment G T Φ.multiWeight W M) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X Y) (hSY : Disjoint S Y) (R : ℕ) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * (‖A‖ * ‖B‖) * boundaryWeight G W R S Y * (exp (2 * M * |t|) - 1) := by
  have hd : S ⊆ Yᶜ := fun _ hx ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp hSY hx)
  have he := norm_heisenberg_sub_restrict_le_boundaryWeight hH hW hM h hA hd R t
  rw [compl_compl] at he
  let K := (Φ.restrict fun k ↦ T k ⊆ Yᶜ).hamiltonian
  have hu (s : ℝ) := hermitianUnitaryPath_mem_supportedOperators
    (hamiltonian_restrict_mem_supportedOperators Φ Yᶜ) s
  have hc : Commute (heisenbergEvolution K t A) B :=
    commute_of_mem_supportedOperators_of_disjoint
      (mul_mem (mul_mem (hu t) (supportedOperators_mono hd hA)) (hu (-t))) hB disjoint_compl_left
  have hb := norm_commutator_le
    (heisenbergEvolution Φ.hamiltonian t A - heisenbergEvolution K t A) B
  rw [sub_mul, mul_sub, hc.eq, sub_sub_sub_cancel_right] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * ‖B‖)).trans_eq
    (by ring))

/-- **Symmetric Lieb–Robinson bound with boundary sums**, for either sign of time. -/
theorem norm_heisenberg_commutator_le_boundaryWeight
    (hH : ∀ k, (Φ.term k).IsHermitian) (hW : IsRadialWeight W) (hM : 0 ≤ M)
    (h : HasSiteMoment G T Φ.multiWeight W M) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X Y) (hSY : Disjoint S Y) (R : ℕ) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * (‖A‖ * ‖B‖) * min (boundaryWeight G W R S Y) (boundaryWeight G W R Y S) *
        (exp (2 * M * |t|) - 1) := by
  rcases le_total (boundaryWeight G W R S Y) (boundaryWeight G W R Y S) with h' | h'
  · rw [min_eq_left h']
    exact norm_commutator_le_boundaryWeight hH hW hM h hA hB hSY R t
  rw [min_eq_right h', norm_commutator_heisenbergEvolution_neg
    (Φ.isHermitian_hamiltonian hH), mul_comm ‖A‖]
  simpa only [abs_neg] using norm_commutator_le_boundaryWeight hH hW hM h hB hA hSY.symm R (-t)

/-- Uniform consequence when only a lower bound on the separation is known. -/
theorem norm_heisenberg_commutator_le_of_moment
    (hH : ∀ k, (Φ.term k).IsHermitian) (hW : IsRadialWeight W) (hM : 0 ≤ M)
    (h : HasSiteMoment G T Φ.multiWeight W M) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X Y) (hSY : IsGraphSeparated G S Y l) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * (‖A‖ * ‖B‖) * ((min S.card Y.card : ℕ) / W (l + 1)) *
        (exp (2 * M * |t|) - 1) := by
  refine (norm_heisenberg_commutator_le_boundaryWeight hH hW hM h hA hB
    hSY.disjoint_of_separation (l + 1) t).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hSY.min_boundaryWeight_le hW (Nat.lt_succ_self _))
      (by positivity)) (sub_nonneg.mpr (one_le_exp (by positivity)))

end Interaction

end ManyBody
