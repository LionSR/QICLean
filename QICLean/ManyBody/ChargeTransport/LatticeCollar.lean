/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.SurfaceCollar

/-!
# Linear range and boundary costs for charge corrections

Specialize the cut capacity estimate to open boxes, tori with arbitrary
periods and general finite abelian Cayley graphs.
-/

@[expose] public section

open Matrix Real Telegraph SineStrip
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {Γ D : Finset V}
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T} {i : ι}
  {m : ℝ} {c : V → ℂ} {z : ι → ℂ} {w : ι → ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

variable [Fintype ι] {I I₁ I₂ : Finset ι} {G : SimpleGraph V} {W : ℕ → ℝ}
  {l : ℕ} {v M L r κ δ E τ : ℝ} {μ : Window τ}
  {U : ι → Finset V} {P : Matrix (Config X) (Config X) ℂ}

variable {B₁ B₂ : Finset V} {K K₁ K₂ : Matrix (Config X) (Config X) ℂ}

variable {R : ℕ} {C S A B J k N e : ℝ} {D₁ D₂ : Finset V}

/-- Number of cut edges times interaction range. -/
noncomputable def boundaryLoad (G : SimpleGraph V) (Γ : Finset V) (R : ℕ) : ℝ :=
  R * ((edgeBoundary G Γ).card : ℝ)

namespace IsOnSiteObservable

/-- Includes both the cubic and the rectangular torus, in all dimensions. -/
theorem circulant_corrections [AddCommGroup V] (U : Set V)
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (SimpleGraph.circulantGraph U).edist x y ≤ (R : ℕ∞))
    (hA : 0 < A) (hB : 0 ≤ B)
    (h₁ : ∀ x, ∑ i with x ∈ T i, ((T i).card - 1 : ℝ) * Φ.multiWeight i ≤ A)
    (h₂ : ∀ x, ∑ i with x ∈ T i, Φ.multiWeight i ≤ B)
    (hκ : 0 ≤ κ) (hκ' : κ < 1) (l : ℕ)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    HasChargeCorrections q Γ (graphNeighborhood (SimpleGraph.circulantGraph U) B₁ l)
      (graphNeighborhood (SimpleGraph.circulantGraph U) B₂ l)
      (kernelProjection (Φ.hamiltonian - (E : ℂ) • 1))
      (durationCost δ κ * (2 * m * (B * boundaryLoad (SimpleGraph.circulantGraph U) Γ R)))
      (collarError δ A B κ m
        (B * boundaryLoad (SimpleGraph.circulantGraph U) Γ R)
        ((A + B) * boundaryLoad (SimpleGraph.circulantGraph U) Γ R)
        ((↑(l + 1) : ℝ) / R)) :=
  hq.surface_corrections hc hm hm₀ hH hgap hδ hR₀ hR hA hB h₁ h₂
    (cutCapacity_le_circulant U hR Γ) hκ hκ' l hgeo

section Box

variable {d : ℕ} {a b : Fin d → ℤ} {X : integerBox a b → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {q : integerBox a b → Matrix (Config X) (Config X) ℂ}
  {T : ι → Finset (integerBox a b)} {Φ : Interaction X T} {c : integerBox a b → ℂ}
  {Γ B₁ B₂ : Finset (integerBox a b)}

/-- No periodicity or lower bound on the side lengths is needed. -/
theorem box_corrections
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, l1Dist x.val y.val ≤ R)
    (hA : 0 < A) (hB : 0 ≤ B)
    (h₁ : ∀ x, ∑ i with x ∈ T i, ((T i).card - 1 : ℝ) * Φ.multiWeight i ≤ A)
    (h₂ : ∀ x, ∑ i with x ∈ T i, Φ.multiWeight i ≤ B)
    (hκ : 0 ≤ κ) (hκ' : κ < 1) (l : ℕ)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    HasChargeCorrections q Γ (graphNeighborhood (integerBoxGraph a b) B₁ l)
      (graphNeighborhood (integerBoxGraph a b) B₂ l)
      (kernelProjection (Φ.hamiltonian - (E : ℂ) • 1))
      (durationCost δ κ * (2 * m * (B * boundaryLoad (integerBoxGraph a b) Γ R)))
      (collarError δ A B κ m
        (B * boundaryLoad (integerBoxGraph a b) Γ R)
        ((A + B) * boundaryLoad (integerBoxGraph a b) Γ R)
        ((↑(l + 1) : ℝ) / R)) := by
  have hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (integerBoxGraph a b).edist x y ≤ (R : ℕ∞) := by
    intro i x hx y hy
    rw [integerBoxGraph.edist]
    exact Nat.cast_le.mpr (hR i x hx y hy)
  exact hq.surface_corrections hc hm hm₀ hH hgap hδ hR₀ hd hA hB h₁ h₂
    (integerBoxGraph.cutCapacity_le hR Γ) hκ hκ' l hgeo

end Box

end IsOnSiteObservable

end ManyBody
