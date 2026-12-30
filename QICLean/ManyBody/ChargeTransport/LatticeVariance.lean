/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.AreaLaw
public import QICLean.ManyBody.Sites.Lattice.SecondMoment

/-!
# Charge variance per boundary edge

If the strength at a site, weighted by support size, is at most `J` and
the range is `R`, the variance per boundary edge is at most `m² R J / δ`.
The same bound controls the excited part at arbitrary ground rank.
No local dimension or ambient volume enters.
-/

@[expose] public section

open Matrix Finset SimpleGraph
open scoped Matrix.Norms.L2Operator

namespace ManyBody.IsOnSiteObservable

variable {ι : Type*} [Fintype ι] {R : ℕ} {J m E δ : ℝ} {z : ι → ℂ}

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {q : V → Matrix (Config X) (Config X) ℂ} {c : V → ℂ}
  {T : ι → Finset V} {Φ : Interaction X T}

private theorem surface_of_budget
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (D : Finset V) {L : ℝ}
    (hl : 2 * cutMoment T D (fun i ↦ ‖Φ.term i - z i • 1‖) 2 ≤ L) :
    let P := kernelProjection (Φ.hamiltonian - (E : ℂ) • 1)
    let B := m ^ 2 * L
    δ * ‖(1 - P) * regionCharge q D * P‖ ^ 2 ≤ B ∧
      ∀ Ω : EuclideanSpace ℂ (Config X), ‖Ω‖ = 1 → groundSpace Φ.hamiltonian E =
        Submodule.span ℂ {Ω} → δ * vectorVariance Ω (regionCharge q D) ≤ B := by
  have hb : 2 * m ^ 2 * cutMoment T D (fun i ↦ ‖Φ.term i - z i • 1‖) 2 ≤ m ^ 2 * L := by
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  exact ⟨(hq.ground_regionCharge_le hc hm hH h hδ D z).trans hb, fun _ hΩ hline ↦
    (hq.variance_regionCharge_le hc hm hH h hδ hΩ hline D z).trans hb⟩

end General

section Box

variable {d : ℕ} {a b : Fin d → ℤ} {X : integerBox a b → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {q : integerBox a b → Matrix (Config X) (Config X) ℂ}
  {T : ι → Finset (integerBox a b)} {Φ : Interaction X T} {c : integerBox a b → ℂ}

/-- **Open boxes.** A bound uniform in dimension and linear in the
interaction range, for any shape of the region. -/
theorem charge_area_box
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hJ : 0 ≤ J) (hdiam : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, l1Dist x.val y.val ≤ R)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ‖Φ.term i - z i • 1‖ ≤ J)
    (D : Finset (integerBox a b)) :
    let P := kernelProjection (Φ.hamiltonian - (E : ℂ) • 1)
    let B := m ^ 2 * (R * J * (edgeBoundary (integerBoxGraph a b) D).card)
    δ * ‖(1 - P) * regionCharge q D * P‖ ^ 2 ≤ B ∧
      ∀ Ω : EuclideanSpace ℂ (Config X), ‖Ω‖ = 1 → groundSpace Φ.hamiltonian E =
        Submodule.span ℂ {Ω} → δ * vectorVariance Ω (regionCharge q D) ≤ B :=
  hq.surface_of_budget hc hm hH h hδ D
    (integerBoxGraph.two_mul_cutMoment_two_le T (fun _ ↦ norm_nonneg _) hJ hdiam hs D)

end Box

section Periodic

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {q : V → Matrix (Config X) (Config X) ℂ} {c : V → ℂ}
  {T : ι → Finset V} {Φ : Interaction X T}

/-- **Periodic boundary conditions.** The same estimate on all finite
abelian Cayley graphs, in particular on rectangular tori. -/
theorem charge_area_circulant (U : Set V)
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ v, ‖q v - c v • 1‖ ≤ m)
    (hH : Φ.hamiltonian.IsHermitian) (h : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hJ : 0 ≤ J) (hdiam : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (circulantGraph U).edist x y ≤ R)
    (hs : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ T i),
      (T i).card * ‖Φ.term i - z i • 1‖ ≤ J)
    (D : Finset V) :
    let P := kernelProjection (Φ.hamiltonian - (E : ℂ) • 1)
    let B := m ^ 2 * (R * J * (edgeBoundary (circulantGraph U) D).card)
    δ * ‖(1 - P) * regionCharge q D * P‖ ^ 2 ≤ B ∧
      ∀ Ω : EuclideanSpace ℂ (Config X), ‖Ω‖ = 1 → groundSpace Φ.hamiltonian E =
        Submodule.span ℂ {Ω} → δ * vectorVariance Ω (regionCharge q D) ≤ B :=
  hq.surface_of_budget hc hm hH h hδ D
    (two_mul_cutMoment_two_le_circulant U T (fun _ ↦ norm_nonneg _) hJ hdiam hs D)

end Periodic

end ManyBody.IsOnSiteObservable
