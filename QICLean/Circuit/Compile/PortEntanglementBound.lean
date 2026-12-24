/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Schmidt.Rank
public import QICLean.Circuit.Compile.PortCode
public import QICLean.Circuit.Compile.PortLightCone
public import QICLean.Circuit.Geometry.Port
public import QICLean.ManyBody.Sites.CutMatrix
public import QICLean.Circuit.Core.Cost
public import QICLean.Circuit.Core.Dimension

/-!
# The environment left by a port-ring dilation

The Schmidt rank across a cut `(A, Aᶜ)` of the sites is multiplicative under tensor products and
unchanged by sitewise embeddings. Together with the entanglement capacity of the ring with physical
ports (`Circuit.cutSchmidtRank_portRing_conjTranspose_le`) this bounds the environment left by a
unitary dilation: if the dilation maps `ψ ⊗ e₀` to `φ ⊗ η` with `φ` a product state across
`S₀ ×ˢ univ`, then undoing the circuit gives
`cutRank (S₀ ×ˢ univ) ψ ≤ d ^ (2 * b * c.depth) * cutRank (S₀ ×ˢ univ) η` for
`b = ringBoundaryCount N S₀`. The final environment cannot factor over the sites when the input
Schmidt rank exceeds `d ^ (2 * b * c.depth)`, and in particular for an entangled input at
depth `0`.

## Main results

* `QuantumCircuit.cutSchmidtRank_le_tensor`, `QuantumCircuit.cutSchmidtRank_tensor_le_of_le_one`,
  `QuantumCircuit.cutSchmidtRank_basisInclusion_eq` — tensor products and sitewise embeddings.
* `QuantumCircuit.Circuit.cutSchmidtRank_env_lower_bound_of_portRing` — lower bound forcing an
  entangled, non-factorizable final environment `η`.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, Supplement, Proposition 2, pp. 7–8 (entanglement
  generation across a cut by local circuits with fixed physical ports and arbitrary onsite
  ancillas).
-/

@[expose] public section

open Matrix ManyBody
open scoped Kronecker

namespace QuantumCircuit

/-! ### Bipartite Schmidt rank across a cut -/

section CutRank

variable {S : Type} [Fintype S] [DecidableEq S]
set_option linter.unusedFintypeInType false

/-- A product across the cut `(A, Aᶜ)` has Schmidt rank at most `1`. -/
theorem cutSchmidtRank_factor_le_one {X : S → Type} [∀ s, Fintype (X s)] (A : Finset S)
    (u : RegionConfig X A → ℂ) (v : ComplConfig X A → ℂ) :
    cutRank A (fun x ↦ u (fun s ↦ x s.val) * v (fun s ↦ x s.val)) ≤ 1 := by
  refine le_of_eq_of_le (congrArg Matrix.rank ?_) (Matrix.rank_vecMulVec_le u v)
  ext a b
  exact congrArg₂ (u · * v ·) (funext fun s ↦ cutEquiv_symm_apply_mem a b s.property)
    (funext fun s ↦ cutEquiv_symm_apply_not_mem a b s.property)

/-- A sitewise product vector has Schmidt rank at most `1` across every cut. -/
theorem cutSchmidtRank_piProduct_le_one {X : S → Type} [∀ s, Fintype (X s)] (A : Finset S)
    (v : ∀ s : S, X s → ℂ) :
    cutRank A (fun x ↦ ∏ s : S, v s (x s)) ≤ 1 := by
  convert cutSchmidtRank_factor_le_one A (fun a ↦ ∏ s : {s // s ∈ A}, v s.val (a s))
    (fun b ↦ ∏ s : {s // s ∉ A}, v s.val (b s)) using 2
  funext x
  convert (Fintype.prod_subtype_mul_prod_subtype (p := (· ∈ A)) (fun s ↦ v s (x s))).symm

/-- Tensoring a vector with a nonzero environment does not decrease its Schmidt rank across any
cut `A`. -/
theorem cutSchmidtRank_le_tensor {X E : S → Type} [∀ s, Fintype (X s)] [∀ s, Fintype (E s)]
    (A : Finset S) (ψ : Config X → ℂ) (η : Config E → ℂ) (hη : η ≠ 0) :
    cutRank A ψ ≤
      cutRank (X := fun s ↦ X s × E s) A
        (fun w ↦ ψ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)) := by
  rw [cutRank_tensor]
  exact Nat.le_mul_of_pos_right _ (cutRank_pos hη)

/-- Tensoring a vector `η` with a vector `φ` of Schmidt rank at most `1` across `A` does not
increase the Schmidt rank beyond `cutRank A η`. -/
theorem cutSchmidtRank_tensor_le_of_le_one {Z F : S → Type}
    [∀ s, Fintype (Z s)] [∀ s, Fintype (F s)] (A : Finset S)
    (φ : Config Z → ℂ) (hφ : cutRank A φ ≤ 1) (η : Config F → ℂ) :
    cutRank (X := fun s ↦ Z s × F s) A
      (fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)) ≤ cutRank A η := by
  rw [cutRank_tensor]
  exact (Nat.mul_le_mul_right _ hφ).trans_eq (one_mul _)

/-- Sitewise embeddings preserve Schmidt rank across every cut: such an embedding is a product
operator across the cut, and so is its adjoint, which undoes it. -/
theorem cutSchmidtRank_basisInclusion_eq {X Y : S → Type} [∀ s, Fintype (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (A : Finset S) (e : ∀ s, X s ↪ Y s) (ψ : Config X → ℂ) :
    cutRank A (basisInclusion (Function.Embedding.piCongrRight e) *ᵥ ψ) =
      cutRank A ψ := by
  classical
  have hcut : reindex (cutEquiv Y A) (cutEquiv X A)
      (basisInclusion (Function.Embedding.piCongrRight e)) =
      basisInclusion (Function.Embedding.piCongrRight fun s : {s // s ∈ A} ↦ e s) ⊗ₖ
        basisInclusion (Function.Embedding.piCongrRight fun s : {s // s ∉ A} ↦ e s) := by
    ext ⟨yA, yC⟩ ⟨xA, xC⟩
    simp only [reindex_apply, submatrix_apply, basisInclusion, kronecker_apply, Matrix.one_apply,
      id_eq, ite_zero_mul_ite_zero, mul_one]
    refine if_congr ?_ rfl rfl
    rw [Equiv.symm_apply_eq, Prod.ext_iff]
    refine and_congr (Eq.congr_right (funext fun s ↦ ?_)) (Eq.congr_right (funext fun s ↦ ?_))
    · exact (congrArg (e s) (cutEquiv_symm_apply_mem xA xC s.property))
    · exact (congrArg (e s) (cutEquiv_symm_apply_not_mem xA xC s.property))
  refine (cutRank_mulVec_le_of_cutOperator_eq_kronecker hcut ψ).antisymm ?_
  have hadj := congrArg conjTranspose hcut
  rw [conjTranspose_reindex, conjTranspose_kronecker] at hadj
  have h := cutRank_mulVec_le_of_cutOperator_eq_kronecker hadj
    (basisInclusion (Function.Embedding.piCongrRight e) *ᵥ ψ)
  rwa [Matrix.mulVec_mulVec, basisInclusion_isIsometry, Matrix.one_mulVec] at h

end CutRank

/-! ### Physical-port ring entanglement capacity -/

section PortRingCapacity

variable {N W : ℕ} [NeZero W]

/-- **Obstruction to site-factorized final environments.** If a unitary dilation `c` on
`Geometry.portRing N W` (with port wires outside `D` of dimension at most `d ≥ 1`) sends
`ψ ⊗ e₀` to `φ ⊗ η` where `φ` has Schmidt rank at most `1` across `S₀ ×ˢ univ` (for instance, a
sitewise product state), then
`cutRank (S₀ ×ˢ univ) ψ ≤ (d ^ (2 * b)) ^ c.depth * cutRank (S₀ ×ˢ univ) η`
where `b = ringBoundaryCount N S₀`. Whenever `cutRank (S₀ ×ˢ univ) ψ > (d ^ (2 * b)) ^ T`
(and in particular for any entangled input when `c.depth = 0`), the discarded environment `η`
must have Schmidt rank at least `2` across `S₀ ×ˢ univ` and cannot factor across the cut.

Source: arXiv:2103.13367, main text, paragraph "State transformations with QC and LOCC" and
Supplement, Proposition 2, pp. 7–8. -/
theorem Circuit.cutSchmidtRank_env_lower_bound_of_portRing {d : ℕ} (hd : 1 ≤ d)
    {D : Finset (Fin N × Fin W)} (hportD : ∀ i : Fin N, (i, 0) ∉ D) (S₀ : Finset (Fin N))
    {X Z E F : Fin N × Fin W → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Finite (Z s)] [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)] [∀ s, Finite (F s)]
    (e₀ : ∀ s, E s)
    (c : Circuit (Geometry.portRing N W) KrausGate (fun s ↦ X s × E s) (fun s ↦ Z s × F s))
    (hc : c.Forall KrausGate.ev KrausFamily.IsUnitary) (hdim : c.IsDimBounded Dᶜ d)
    (p : c.Index) (ψ : Config X → ℂ) (φ : Config Z → ℂ) (η : Config F → ℂ)
    (hφ : cutRank (S₀ ×ˢ Finset.univ) φ ≤ 1)
    (hvec : (c.kraus KrausGate.ev p *ᵥ fun w ↦
        if (fun s ↦ (w s).2) = e₀ then ψ (fun s ↦ (w s).1) else 0) =
      fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)) :
    cutRank (S₀ ×ˢ Finset.univ) ψ ≤
      (d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth *
        cutRank (S₀ ×ˢ Finset.univ) η := by
  classical
  let _ : ∀ s, Fintype (Z s) := fun s ↦ Fintype.ofFinite (Z s)
  let _ : ∀ s, Fintype (F s) := fun s ↦ Fintype.ofFinite (F s)
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev (hc.mono fun _ hK ↦ hK.1)
  let _ : Unique (c.krausFamily KrausGate.ev).Index := u
  have hp : p = default := u.uniq p
  subst hp
  have hUU : (c.kraus KrausGate.ev default)ᴴ * c.kraus KrausGate.ev default = 1 := by
    have hTP := Circuit.isTP_krausFamily KrausGate.ev c (hc.mono fun _ hK ↦ hK.isTP)
    rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect, Fintype.sum_unique] at hTP
  set δ : Config E → ℂ := fun e ↦ if e = e₀ then 1 else 0
  have hδ : δ ≠ 0 := fun h ↦ by
    have := congrFun h e₀
    simp [δ] at this
  have hprep : (fun w : Config (fun s ↦ X s × E s) ↦
      if (fun s ↦ (w s).2) = e₀ then ψ (fun s ↦ (w s).1) else 0) =
      fun w ↦ ψ (fun s ↦ (w s).1) * δ (fun s ↦ (w s).2) := by
    funext w
    by_cases hw : (fun s ↦ (w s).2) = e₀ <;> simp [δ, hw]
  have hback : (fun w : Config (fun s ↦ X s × E s) ↦
      ψ (fun s ↦ (w s).1) * δ (fun s ↦ (w s).2)) =
      (c.kraus KrausGate.ev default)ᴴ *ᵥ
        (fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)) := by
    rw [← hvec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec, hprep]
  calc
    cutRank (S₀ ×ˢ Finset.univ) ψ
      ≤ cutRank (X := fun s ↦ X s × E s) (S₀ ×ˢ Finset.univ)
          (fun w ↦ ψ (fun s ↦ (w s).1) * δ (fun s ↦ (w s).2)) :=
        cutSchmidtRank_le_tensor (S₀ ×ˢ Finset.univ) ψ δ hδ
    _ = cutRank (S₀ ×ˢ Finset.univ)
          ((c.kraus KrausGate.ev default)ᴴ *ᵥ
            (fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2))) := by rw [hback]
    _ ≤ (d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth *
          cutRank (X := fun s ↦ Z s × F s) (S₀ ×ˢ Finset.univ)
            (fun w ↦ φ (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)) :=
        c.cutSchmidtRank_portRing_conjTranspose_le hd hportD S₀ hdim default _
    _ ≤ (d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth *
          cutRank (S₀ ×ˢ Finset.univ) η :=
        Nat.mul_le_mul_left _ (cutSchmidtRank_tensor_le_of_le_one (S₀ ×ˢ Finset.univ) φ hφ η)

end PortRingCapacity

end QuantumCircuit
