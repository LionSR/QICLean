/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.MissingBonds
public import QICLean.ManyBody.Sites.Lattice.ExteriorSum

/-!
# Optimal single-site localization from lattice spheres

A single-site bound is required uniformly over all on-site dimensions
and all commuting Hermitian interactions with the prescribed pair decay.
The cap at the total site budget matters when the exterior sum diverges.
-/

@[expose] public section

open Matrix Finset Real IntegerLattice Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V}
  {F : ℕ∞ → ℝ} {b t ε : ℝ} {d l : ℕ}

/-- A uniform relative error for approximating time-evolved single-site observables
on a radius `l` ball. The approximant is free to depend on the full model. -/
def CommutingSiteBound (G : SimpleGraph V) (x : V) (l : ℕ) (F : ℕ∞ → ℝ) (b t ε : ℝ) : Prop :=
  ∀ {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {ι : Type u} [Fintype ι] {T : ι → Finset V} (Φ : Interaction X T),
    (∀ i, (Φ.term i).IsHermitian) →
    (∀ i j, Commute (Φ.term i) (Φ.term j)) →
    HasDecayBound G T (fun i ↦ ‖Φ.term i‖) F b →
    ∀ A ∈ supportedOperators X {x}, ∃ B ∈ supportedOperators X (graphBall G x l),
      ‖heisenbergEvolution Φ.hamiltonian t A - B‖ ≤ ε * ‖A‖

/-- An exact criterion on any finite graph. The necessity uses two-body
interactions, two-dimensional spins, and one fixed observable. -/
theorem commutingSiteBound_iff (hF : ∀ r, 0 ≤ F r) (hb : 0 ≤ b) :
    CommutingSiteBound G x l F b t ε ↔
      localizationModulus t (exteriorCapacity G x (graphBall G x l) F b) ≤ ε := by
  have hx : x ∈ graphBall G x l := mem_graphBall.mpr (by simp)
  constructor
  · intro h
    obtain ⟨J, hJ, hlow⟩ := Ising.exists_star_error_ge (G := G) hx hF hb
      (exteriorCapacity_nonneg G x (graphBall G x l) hF hb) le_rfl t
    obtain ⟨B, hB, he⟩ := h (Ising.starInteraction x _ J)
      (Ising.starInteraction_isHermitian _ _ _) (Ising.starInteraction_commute _ _ _)
      hJ _ (Ising.spinFlip_mem x)
    simpa only [Ising.norm_spinFlip, mul_one] using (hlow B hB).trans he
  · intro h X _ _ ι _ T Φ hh hc hd A hA
    obtain ⟨B, hB, he⟩ := Interaction.exists_local_of_exteriorCapacity hh hc hd hx hA t
    exact ⟨B, hB, he.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

/-- Maximal strength available to a single spin from `n` consecutive
lattice shells beyond the localization region. -/
noncomputable def shellCapacity (d l n : ℕ) (F : ℕ∞ → ℝ) (b : ℝ) : ℝ :=
  min (b * F 0) (b * ∑ i ∈ range n, shellWeight d (fun r ↦ F ↑r) (i + (l + 1)))

/-- Maximal available strength in the full lattice. For a divergent sum of
nonnegative shell weights the site budget is attained at finite volume. -/
noncomputable def latticeCapacity (d l : ℕ) (F : ℕ∞ → ℝ) (b : ℝ) : ℝ := by
  classical
  exact if Summable (shellWeight d (fun r ↦ F ↑r)) then
    min (b * F 0) (b * exteriorMass d (fun r ↦ F ↑r) l) else b * F 0

theorem shellCapacity_nonneg (hF : ∀ r, 0 ≤ F r) (hb : 0 ≤ b) (d l n : ℕ) :
    0 ≤ shellCapacity d l n F b :=
  le_min (mul_nonneg hb (hF _)) (mul_nonneg hb (sum_nonneg
    fun _ _ ↦ shellWeight_nonneg (fun r ↦ hF r) _ _))

/-- A nonsummable tail fills the entire budget in finitely many shells. -/
theorem exists_shellCapacity_eq_of_not_summable (hF : ∀ r, 0 ≤ F r) (hb : 0 ≤ b)
    (hs : ¬ Summable (shellWeight d (fun r ↦ F ↑r))) (l : ℕ) :
    ∃ n, shellCapacity d l n F b = b * F 0 := by
  have h : ∃ n, F 0 < ∑ i ∈ range n, shellWeight d (fun r ↦ F ↑r) (i + (l + 1)) := by
    by_contra! h
    exact hs ((summable_nat_add_iff (l + 1)).mp (summable_of_sum_range_le
      (fun _ ↦ shellWeight_nonneg (fun r ↦ hF r) _ _) h))
  obtain ⟨n, hn⟩ := h
  exact ⟨n, min_eq_left (mul_le_mul_of_nonneg_left hn.le hb)⟩

/-- Largest balls in a family suffice to prove necessity of the infinite-volume bound. -/
theorem localizationModulus_latticeCapacity_le (hF : ∀ r, 0 ≤ F r) (hb : 0 ≤ b)
    (h : ∀ n, localizationModulus t (shellCapacity d l n F b) ≤ ε) :
    localizationModulus t (latticeCapacity d l F b) ≤ ε := by
  unfold latticeCapacity
  split
  · rename_i hs
    have hlim : Tendsto (shellCapacity d l · F b) atTop
        (𝓝 (min (b * F 0) (b * exteriorMass d (fun r ↦ F ↑r) l))) :=
      tendsto_const_nhds.min
        (((summable_nat_add_iff (l + 1)).mpr hs).hasSum.tendsto_sum_nat.const_mul b)
    exact le_of_tendsto ((continuous_sin.tendsto _).comp
      (((hlim.mul_const |t|).const_mul 2).min (tendsto_const_nhds (x := π / 2))))
      (Eventually.of_forall h)
  · rename_i hs
    obtain ⟨n, hn⟩ := exists_shellCapacity_eq_of_not_summable hF hb hs l
    exact hn ▸ h n

/-- Any family with at most the full lattice sphere counts obeys the bound. -/
theorem commutingSiteBound_of_sphere_le (hF : ∀ r, 0 ≤ F r) (htop : F ⊤ = 0)
    (hb : 0 ≤ b) (hcard : ∀ r : ℕ, (univ.filter fun y ↦ G.edist x y = r).card ≤
      (IntegerLattice.sphere d r).card)
    (h : localizationModulus t (latticeCapacity d l F b) ≤ ε) :
    CommutingSiteBound G x l F b t ε := by
  apply (commutingSiteBound_iff hF hb).mpr
  refine le_trans (localizationModulus_mono (exteriorCapacity_nonneg _ _ _ hF hb) ?_ t) h
  unfold latticeCapacity
  split
  · rename_i hs
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (sum_exterior_le_exteriorMass hF htop hcard hs l) hb)
  · exact min_le_left _ _

/-- A bound on one sufficiently large finite ball already controls the finite-shell error. -/
theorem CommutingSiteBound.shell_le (h : CommutingSiteBound G x l F b t ε)
    (hF : ∀ r, 0 ≤ F r) (hb : 0 ≤ b) (n : ℕ)
    (hcard : ∀ r ≤ n + l, (graphBall G x r).card = Nat.delannoy d r) :
    localizationModulus t (shellCapacity d l n F b) ≤ ε :=
  le_trans (localizationModulus_mono (shellCapacity_nonneg hF hb d l n)
    (min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (sum_shellWeight_le_exterior hF l n hcard) hb)) t)
    ((commutingSiteBound_iff hF hb).mp h)

end ManyBody
