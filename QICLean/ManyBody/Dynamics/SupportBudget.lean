/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.UniformlyLocalRange
public import QICLean.ManyBody.Sites.Lattice.ActiveAxes

/-!
# Uniform locality with the sharp dimension exponent

Use the support count, rather than the power set of an enclosing box,
for both open and periodic boundaries. The polynomial degrees for site
strength and sphere growth do not depend on the system size.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section

variable {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} {ι : Type*} [Fintype ι] {T : ι → Finset V}
  {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 T} {R k N kg : ℕ} {Kg J : ℝ}

/-- Turn any uniform bound on the number of admissible supports into
a site budget for a uniformly local interaction. -/
theorem IsUniformlyLocal.of_support_count
    (hT : Function.Injective T) (hne : ∀ i, (T i).Nonempty)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ R)
    (hk : ∀ i, (T i).card ≤ k)
    (hc : ∀ x, (supportFamily G x R k).card ≤ N)
    (hs : ∀ x (r : ℕ), ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
      Kg * ((r : ℝ) + 1) ^ kg)
    (hΦ : ∀ i, ‖Φ.term i‖ ≤ J) (hJ : 0 ≤ J) :
    IsUniformlyLocal G Φ R k (N * J) Kg kg where
  nonempty := hne
  edist_le := hR
  card_le := hk
  card_sphere_le := hs
  sum_norm_le x := by
    refine (sum_le_card_nsmul _ _ J fun i _ ↦ hΦ i).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hJ
    exact (card_le_card_of_injOn T (fun i hi ↦
      mem_supportFamily.mpr ⟨(mem_filter.mp hi).2, hk i, hR i⟩) hT.injOn).trans (hc x)

end

variable {d : ℕ} {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] {R k : ℕ} {J : ℝ}

/-- Arity-sensitive uniform locality on open boxes in any dimension. -/
theorem isUniformlyLocal_integerBoxGraph_of_arity {a b : Fin d → ℤ}
    {𝓡 : Finset (integerBox a b) → StarSubalgebra ℂ (Matrix n n ℂ)}
    {T : ι → Finset (integerBox a b)} {Φ : LocalInteraction 𝓡 T}
    (hT : Function.Injective T) (hne : ∀ i, (T i).Nonempty)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (integerBoxGraph a b).edist x y ≤ R)
    (hk : ∀ i, (T i).card ≤ k)
    (hΦ : ∀ i, ‖Φ.term i‖ ≤ J) (hJ : 0 ≤ J) :
    IsUniformlyLocal (integerBoxGraph a b) Φ R k
      (Nat.latticeIncidentCount d k R * J) (max 1 (2 * d : ℝ)) (d - 1) :=
  .of_support_count hT hne hR hk (fun x ↦ integerBoxGraph.card_supportFamily_le x R k)
    integerBoxGraph.card_sphere_le_sharp hΦ hJ

/-- Arity-sensitive uniform locality on all products of cycles. -/
theorem isUniformlyLocal_rectangularTorusGraph_of_arity {L : Fin d → ℕ} [∀ i, NeZero (L i)]
    {𝓡 : Finset (∀ i, ZMod (L i)) → StarSubalgebra ℂ (Matrix n n ℂ)}
    {T : ι → Finset (∀ i, ZMod (L i))} {Φ : LocalInteraction 𝓡 T}
    (hT : Function.Injective T) (hne : ∀ i, (T i).Nonempty)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (rectangularTorusGraph L).edist x y ≤ R)
    (hk : ∀ i, (T i).card ≤ k)
    (hΦ : ∀ i, ‖Φ.term i‖ ≤ J) (hJ : 0 ≤ J) :
    IsUniformlyLocal (rectangularTorusGraph L) Φ R k
      (Nat.latticeIncidentCount d k R * J) (max 1 (2 * d : ℝ)) (d - 1) :=
  .of_support_count hT hne hR hk (fun x ↦ rectangularTorusGraph.card_supportFamily_le x R k)
    rectangularTorusGraph.card_sphere_le_sharp hΦ hJ

end ManyBody
