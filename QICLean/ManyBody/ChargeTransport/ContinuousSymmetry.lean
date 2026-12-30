/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.Dynamics.Symmetrize
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Termwise conservation from continuous on-site symmetries

There is no integrality condition on the on-site spectrum. For the
symmetrized interaction **every** conserved sum of on-site observables
commutes with every term, even when different charges do not commute.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {q : V → Matrix (Config X) (Config X) ℂ} {D S : Finset V}
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- A Hermitian observable at each site, with arbitrary real spectrum. -/
structure IsOnSiteObservable (q : V → Matrix (Config X) (Config X) ℂ) : Prop where
  /-- Single-site support. -/
  mem (v : V) : q v ∈ supportedOperators X {v}
  /-- Hermiticity. -/
  isHermitian (v : V) : (q v).IsHermitian

theorem IsOnSiteCharge.observable (h : IsOnSiteCharge q) : IsOnSiteObservable q :=
  ⟨h.mem, h.isHermitian⟩

namespace IsOnSiteObservable

theorem regionCharge_mem (h : IsOnSiteObservable q) (D : Finset V) :
    regionCharge q D ∈ supportedOperators X D :=
  sum_mem fun x hx ↦ supportedOperators_mono (Finset.singleton_subset_iff.mpr hx) (h.mem x)

theorem isHermitian_regionCharge (h : IsOnSiteObservable q) (D : Finset V) :
    (regionCharge q D).IsHermitian :=
  isSelfAdjoint_sum _ fun x _ ↦ h.isHermitian x

theorem commute (h : IsOnSiteObservable q) (x y : V) : Commute (q x) (q y) := by
  by_cases he : x = y
  · exact he ▸ Commute.refl _
  exact commute_of_mem_supportedOperators_of_disjoint (h.mem x) (h.mem y) (by simp [he])

theorem commute_regionCharge (h : IsOnSiteObservable q) (D E : Finset V) :
    Commute (regionCharge q D) (regionCharge q E) :=
  Commute.sum_left _ _ _ fun x _ ↦ Commute.sum_right _ _ _ fun y _ ↦ h.commute x y

/-- Global rotations of an on-site observable preserve every support. -/
theorem rotate_mem (h : IsOnSiteObservable q) {A : Op} (ha : A ∈ supportedOperators X D)
    (t : ℝ) : heisenbergEvolution (regionCharge q Finset.univ) t A ∈ supportedOperators X D := by
  have he : regionCharge q Finset.univ = regionCharge q D + regionCharge q Dᶜ := by
    rw [← regionCharge_union _ disjoint_compl_right, Finset.union_compl]
  rw [he, heisenbergEvolution_add_of_commute (h.commute_regionCharge _ _)
    (commute_of_mem_supportedOperators_of_disjoint (h.regionCharge_mem _) ha disjoint_compl_left)]
  exact mul_mem (mul_mem (hermitianUnitaryPath_mem_supportedOperators (h.regionCharge_mem _) t) ha)
    (hermitianUnitaryPath_mem_supportedOperators (h.regionCharge_mem _) _)

/-- Every member of a generally noncommuting family of on-site symmetries
is conserved by the same symmetrized terms. The family `s` can contain
all Hamiltonians of a time-dependent drive. -/
theorem commute_symmetrize (h : IsOnSiteObservable q) {s : Set Op}
    (hs : ∀ H ∈ s, Commute H (regionCharge q Finset.univ)) (Φ : Interaction X T) (i : ι) :
    Commute ((Φ.symmetrize s).term i) (regionCharge q Finset.univ) := by
  let Q := regionCharge q Finset.univ
  let A := (Φ.symmetrize s).term i
  have hQ := h.isHermitian_regionCharge Finset.univ
  have hf (t : ℝ) : heisenbergEvolution Q t A = A := by
    let U : unitaryGroup (Config X) ℂ :=
      ⟨_, SpectralFilter.hermitianUnitaryPath_mem_unitary hQ t⟩
    have hu : U ∈ localSymmetries (supportedOperators X) s := by
      refine ⟨fun D B hB ↦ ?_, fun H hH ↦ ?_⟩
      · change hermitianUnitaryPath Q t * B * (hermitianUnitaryPath Q t)ᴴ ∈ _
        rw [SpectralFilter.hermitianUnitaryPath_conjTranspose hQ]
        exact h.rotate_mem hB t
      exact (((hs H hH).smul_right Complex.I).smul_right t).exp_right
    have hc : Commute A (hermitianUnitaryPath Q t) := Φ.commute_symmetrize s hu i
    rw [heisenbergEvolution, ← hc.eq, Matrix.mul_assoc, ← hermitianUnitaryPath_add,
      add_neg_cancel, hermitianUnitaryPath_zero, Matrix.mul_one]
  have hd := hasDerivAt_heisenbergEvolution_commutator Q A 0
  rw [heisenbergEvolution_zero, show (fun t ↦ heisenbergEvolution Q t A) = fun _ ↦ A from
    funext hf] at hd
  have hz := hd.unique (hasDerivAt_const _ _)
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)).symm

/-- Conservation of the total Hamiltonian suffices for a static interaction. -/
theorem commute_symmetrize_singleton [Fintype ι] (h : IsOnSiteObservable q)
    (hs : Commute Φ.hamiltonian (regionCharge q Finset.univ)) (i : ι) :
    Commute ((Φ.symmetrize {Φ.hamiltonian}).term i) (regionCharge q Finset.univ) :=
  h.commute_symmetrize (by simpa) Φ i

end IsOnSiteObservable

end ManyBody
