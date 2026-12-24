/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ZeroErrorCapacity
public import QICLean.Algebra.Module.PencilKernel
public import QICLean.Kraus.Wielandt.ConfusabilityGramBlocks
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound

/-!
# Irreducibility and strict diagonal distinctness in \(M_4(\mathbb{C})\)

Let \(T \subseteq M_4(\mathbb{C})\) be a self-adjoint subspace of dimension at least \(4\) without
elements of rank \(1\) or \(2\). Then \(T\) has no proper nontrivial invariant subspace. If \(T\)
contains \(I_4\) and a non-scalar positive diagonal matrix \(P^2\), then the four diagonal entries
of \(P\) are pairwise distinct.

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_isCompl_of_invariant`
* `Kraus.exists_rank_le_two_of_invariant_pair`
* `Kraus.irreducible_of_four_dim_rank_ge_three_of_eq_four`
* `Kraus.distinct_diag_of_nonscalar_gramSpan_rank_ge_three`

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ

/-! ### Irreducibility and strict diagonal distinctness in \(M_4(\mathbb{C})\) -/

/-- An invariant subspace of a self-adjoint space of matrices has an invariant complement. -/
theorem exists_isCompl_of_invariant {n : ℕ} {T : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hT : ∀ X ∈ T, Xᴴ ∈ T) {V : Submodule ℂ (Fin n → ℂ)} (hV : ∀ X ∈ T, ∀ v ∈ V, X *ᵥ v ∈ V) :
    ∃ W : Submodule ℂ (Fin n → ℂ), IsCompl V W ∧ ∀ X ∈ T, ∀ v ∈ W, X *ᵥ v ∈ W := by
  obtain ⟨P, hPh, hPidem, -, hPrange⟩ := exists_orthProj_onto_submodule V
  have hPV : ∀ v ∈ V, P *ᵥ v = v := fun v hv ↦ by
    obtain ⟨w, rfl⟩ : v ∈ LinearMap.range P.mulVecLin := hPrange.symm ▸ hv
    rw [mulVecLin_apply, mulVec_mulVec, hPidem]
  have hPmem : ∀ v, P *ᵥ v ∈ V := fun v ↦ hPrange ▸ ⟨v, rfl⟩
  have hPXP : ∀ X ∈ T, P * X * P = P * X := fun X hX ↦ by
    have h : P * Xᴴ * P = Xᴴ * P := Matrix.ext_of_mulVec_single fun j ↦ by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      exact hPV _ (hV _ (hT X hX) _ (hPmem _))
    simpa [hPh, Matrix.mul_assoc] using congrArg conjTranspose h
  refine ⟨LinearMap.ker P.mulVecLin, ⟨disjoint_iff.mpr <| eq_bot_iff.mpr fun v ⟨hv, hv'⟩ ↦
      (hPV v hv).symm.trans hv', codisjoint_iff.mpr <| eq_top_iff.mpr fun v _ ↦ ?_⟩,
    fun X hX v hv ↦ ?_⟩
  · rw [← add_sub_cancel (P *ᵥ v) v]
    refine Submodule.add_mem_sup (hPmem v) ?_
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, hPidem, sub_self]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    rw [mulVec_mulVec, ← hPXP X hX, ← mulVec_mulVec, hv, mulVec_zero]

/-- A matrix that kills nonzero vectors of two subspaces with zero intersection has a kernel of
dimension at least \(2\). -/
lemma rank_add_two_le_of_mulVec_eq_zero {n : ℕ} {V W : Submodule ℂ (Fin n → ℂ)}
    (hVW : V ⊓ W = ⊥) {X : Matrix (Fin n) (Fin n) ℂ} {u w : Fin n → ℂ} (huV : u ∈ V) (hwW : w ∈ W)
    (hu : u ≠ 0) (hw : w ≠ 0) (hXu : X *ᵥ u = 0) (hXw : X *ᵥ w = 0) : X.rank + 2 ≤ n := by
  have hli : LinearIndependent ℂ ![u, w] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hmem : s • u ∈ V ⊓ W := ⟨V.smul_mem _ huV, by
      rw [eq_neg_of_add_eq_zero_left hst]; exact W.neg_mem (W.smul_mem _ hwW)⟩
    rw [hVW, Submodule.mem_bot] at hmem
    have hs : s = 0 := (smul_eq_zero.mp hmem).resolve_right hu
    simpa [hs, hw] using hst
  have h1 : 2 ≤ Module.finrank ℂ (LinearMap.ker X.mulVecLin) := by
    rw [← Fintype.card_fin 2, ← finrank_span_eq_card hli]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    fin_cases j
    exacts [hXu, hXw]
  have := Matrix.rank_add_finrank_ker X
  omega

/-- A subspace \(T \subseteq M_4(\mathbb{C})\) of dimension at least \(4\) with two nonzero
invariant subspaces \(V, W\), \(V \cap W = 0\), contains a nonzero matrix of rank at most \(2\):
if \(\dim V \le 2\) and \(0 \ne u \in V\), the elements of \(T\) killing \(u\) form a space of
dimension at least \(2\), and one of them also kills a nonzero vector of \(W\). -/
theorem exists_rank_le_two_of_invariant_pair {T : Submodule ℂ Mat4}
    (hT4 : 4 ≤ Module.finrank ℂ T) {V W : Submodule ℂ (Fin 4 → ℂ)} (hV0 : V ≠ ⊥) (hW0 : W ≠ ⊥)
    (hVW : V ⊓ W = ⊥) (hV : ∀ X ∈ T, ∀ v ∈ V, X *ᵥ v ∈ V) (hW : ∀ X ∈ T, ∀ v ∈ W, X *ᵥ v ∈ W) :
    ∃ X ∈ T, X ≠ 0 ∧ X.rank ≤ 2 := by
  wlog hV2 : Module.finrank ℂ V ≤ 2 generalizing V W
  · refine this hW0 hV0 (inf_comm V W ▸ hVW) hW hV ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
    have h2 := (V ⊔ W).finrank_le
    rw [Module.finrank_fin_fun] at h2
    rw [hVW, finrank_bot] at h1
    omega
  obtain ⟨u, huV, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
  let ev : Mat4 →ₗ[ℂ] Fin 4 → ℂ := (Matrix.mulVecBilin ℂ ℂ).flip u
  have hev : ∀ X, ev X = X *ᵥ u := fun X ↦ rfl
  have hker : 2 ≤ Module.finrank ℂ ↥(T ⊓ LinearMap.ker ev) := by
    have h1 := finrank_map_add_inf_ker T ev
    have h2 : Module.finrank ℂ (T.map ev) ≤ Module.finrank ℂ V :=
      Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr fun X hX ↦ hV X hX u huV)
    omega
  have : Nontrivial ↥(T ⊓ LinearMap.ker ev) := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨X, hX⟩ := exists_ne (0 : ↥(T ⊓ LinearMap.ker ev))
  obtain ⟨Y, hXY⟩ := exists_linearIndependent_pair_of_one_lt_finrank hker hX
  let act : ↥(T ⊓ LinearMap.ker ev) → W →ₗ[ℂ] W := fun Z ↦
    Z.val.mulVecLin.restrict fun w hw ↦ hW Z.val Z.property.1 w hw
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW0
  obtain ⟨α, β, hαβ, w, hw, hZw⟩ := LinearMap.exists_pencil_kernel le_rfl (act X) (act Y)
  let Z := α • X + β • Y
  have hZ : Z.val ≠ 0 := fun h ↦ by
    have := LinearIndependent.pair_iff.mp hXY α β (Subtype.ext h)
    exact hαβ.elim (· this.1) (· this.2)
  have hZw' : Z.val *ᵥ w.val = 0 := by
    have h : α • X.val *ᵥ w.val + β • Y.val *ᵥ w.val = 0 := congrArg Subtype.val hZw
    simpa [Z, add_mulVec, smul_mulVec] using h
  have hZu : Z.val *ᵥ u = 0 := Z.property.2
  refine ⟨Z.val, Z.property.1, hZ, ?_⟩
  have := rank_add_two_le_of_mulVec_eq_zero hVW huV w.property hu
    (fun h ↦ hw (Subtype.ext h)) hZu hZw'
  omega

/-- **Irreducibility of \(4\)-dimensional rank-\(\ge 3\) self-adjoint subspaces of
\(M_4(\mathbb{C})\).** Every self-adjoint subspace \(T \subseteq M_4(\mathbb{C})\) of dimension at
least \(4\) whose nonzero elements all have rank at least \(3\) admits no proper nontrivial
invariant subspace in \(\mathbb{C}^4\). -/
theorem irreducible_of_four_dim_rank_ge_three_of_eq_four
    {T : Submodule ℂ Mat4} (hT4 : 4 ≤ Module.finrank ℂ T)
    (hTadj : ∀ X ∈ T, Xᴴ ∈ T) (hno2 : ∀ X ∈ T, X ≠ 0 → 3 ≤ X.rank)
    {S : Submodule ℂ (Fin 4 → ℂ)} (hSinv : ∀ X ∈ T, ∀ v ∈ S, X *ᵥ v ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨W, hSW, hW⟩ := exists_isCompl_of_invariant hTadj hSinv
  obtain ⟨X, hX, hX0, hX2⟩ := exists_rank_le_two_of_invariant_pair hT4 hnot.1
    (fun h ↦ hnot.2 (by simpa [h] using hSW.sup_eq_top)) hSW.inf_eq_bot hSinv hW
  have := hno2 X hX hX0
  omega

/-- **Strict diagonal distinctness in rank-\(\ge 3\) subspaces of \(M_4(\mathbb{C})\).** If a
complex subspace \(T \subseteq M_4(\mathbb{C})\) avoids ranks \(1\) and \(2\) and contains both
\(I_4\) and \(P^2 = \operatorname{diag}(p_0^2, p_1^2, p_2^2, p_3^2)\) for a non-scalar positive
vector \(p : \operatorname{Fin} 4 \to \mathbb{R}_{>0}\), then all four entries of \(p\) are
pairwise distinct. -/
theorem distinct_diag_of_nonscalar_gramSpan_rank_ge_three
    {T : Submodule ℂ Mat4} (hno2 : ∀ X ∈ T, X ≠ 0 → 3 ≤ X.rank)
    {p : Fin 4 → ℝ} (hp : ∀ j, 0 < p j) (hnon : ∃ i j : Fin 4, p i ≠ p j)
    (hI : (1 : Mat4) ∈ T) (hP2 : diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) ∈ T) :
    Function.Injective p := by
  intro a b hab
  by_contra hne
  let w : Fin 4 → ℂ := fun j ↦ ((p j ^ 2 : ℝ) : ℂ) - ((p a ^ 2 : ℝ) : ℂ)
  have hXT : diagonal w ∈ T := by
    convert T.sub_mem hP2 (T.smul_mem ((p a ^ 2 : ℝ) : ℂ) hI) using 1
    rw [smul_one_eq_diagonal, diagonal_sub]
  have hXne : diagonal w ≠ 0 := fun h0 ↦ by
    obtain ⟨i, j, hij⟩ := hnon
    have hp_eq (k : Fin 4) : p k = p a := by
      have hk : ((p k ^ 2 : ℝ) : ℂ) - ((p a ^ 2 : ℝ) : ℂ) = 0 := congrFun (diagonal_eq_zero.1 h0) k
      have hsq : p k ^ 2 = p a ^ 2 := by exact_mod_cast sub_eq_zero.mp hk
      nlinarith only [hsq, hp k, hp a]
    exact hij ((hp_eq i).trans (hp_eq j).symm)
  have hge3 := hno2 _ hXT hXne
  have hle := rank_diagonal_add_two_le (w := w) hne (sub_self _) (by simp [w, hab])
  omega

end Kraus

end
