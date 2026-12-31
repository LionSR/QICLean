/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerGraph.GraphForm

/-!
# Every stabilizer state is a graph state up to local unitaries

M. Van den Nest, J. Dehaene and B. De Moor, *Graphical description of the action of local Clifford
transformations on graph states*, Phys. Rev. A 69, 022316 (2004), arXiv:quant-ph/0308151, Theorem 1:
every stabilizer state of qubits is equivalent to a graph state under local Clifford operations.

The proof follows the binary picture of the source. The labels `(a, b)` of the Pauli strings
stabilizing `ψ` form an isotropic subgroup `L` with `2^{|V|}` elements.
1. Hadamard gates on a suitable set `T` of qubits make `L = {(a, M a)}` (`exists_twist_bijective`),
   with `M` additive and symmetric.
2. Phase gates on the qubits with `M_{vv} = 1` remove the diagonal, leaving `{(a, Γ a)}` with
   `Γ` the adjacency matrix of a graph `G`.
3. The resulting state is then `(-1)^{c · x}` times the graph state
   (`eq_smul_graphState_of_isEigen`).

We record the conclusion as a product `⊗_v U_v` of single-qubit unitaries, each `U_v` a product of
Hadamard, phase and Pauli `Z` gates and their adjoints, applied to the graph state, up to a phase.

## Main results

* `StabilizerGraph.exists_localUnitary_graphState` — the reduction.
-/

@[expose] public section

open Finset Matrix StabilizerPolytope MultiEntropy MultiEntropy.RenyiTwo Complex
open scoped BigOperators

namespace StabilizerGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem piKronecker_one :
    (piKronecker fun _ : V ↦ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  have := piKronecker_diagonal (ν := V) (ι := fun _ ↦ ZMod 2) fun _ _ ↦ (1 : ℂ)
  simp only [diagonal_one, Finset.prod_const_one] at this
  exact this

theorem piKronecker_unitary {U : V → Matrix (ZMod 2) (ZMod 2) ℂ} (hU : ∀ v, (U v)ᴴ * U v = 1) :
    (piKronecker U)ᴴ * piKronecker U = 1 := by
  rw [conjTranspose_piKronecker, piKronecker_mul]
  simp only [hU, piKronecker_one]

theorem conjTranspose_mulVec_cancel {U : V → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hU : ∀ v, (U v)ᴴ * U v = 1) (ψ : (V → ZMod 2) → ℂ) :
    (piKronecker U)ᴴ *ᵥ (piKronecker U *ᵥ ψ) = ψ := by
  rw [mulVec_mulVec, piKronecker_unitary hU, one_mulVec]

/-- A unitary preserves `ψ† ψ`. -/
theorem star_dotProduct_piKronecker {U : V → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hU : ∀ v, (U v)ᴴ * U v = 1) (ψ : (V → ZMod 2) → ℂ) :
    star (piKronecker U *ᵥ ψ) ⬝ᵥ (piKronecker U *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, piKronecker_unitary hU, vecMul_one]

theorem unitary_mul_comm {A : Matrix (ZMod 2) (ZMod 2) ℂ} (h : Aᴴ * A = 1) : A * Aᴴ = 1 :=
  mul_eq_one_comm.mp h

variable [LinearOrder V]

/-- **Every stabilizer state is a graph state up to local unitaries** (Van den Nest, Dehaene,
De Moor, arXiv:quant-ph/0308151, Theorem 1). -/
theorem exists_localUnitary_graphState {ψ : (V → ZMod 2) → ℂ} (hψ : IsStabilizerState ψ) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj) (U : V → Matrix (ZMod 2) (ZMod 2) ℂ) (κ : ℂ),
      (∀ v, (U v)ᴴ * U v = 1) ∧ ‖κ‖ = 1 ∧ ψ = κ • (piKronecker U *ᵥ graphState G) := by
  classical
  have hne := ne_zero_of_isStabilizerState hψ
  obtain ⟨T, hT⟩ := exists_twist_bijective (eigenLabels ψ)
    (fun x hx y hy ↦ symp_eq_zero_of_mem hne hx hy) (natCard_eigenLabels hψ)
  choose pre hpre using hT.surjective
  -- step 1: the twisted labels are `(a, M a)`
  let M : (V → ZMod 2) → V → ZMod 2 := fun a ↦ (hadamardTwist T (pre a).val).snd
  have hpre' (a : V → ZMod 2) : hadamardTwist T (pre a).val = (a, M a) := Prod.ext (hpre a) rfl
  have hMadd (a b : V → ZMod 2) : M (a + b) = M a + M b := by
    have : pre (a + b) = pre a + pre b := hT.injective (by
      change (hadamardTwist T (pre (a + b)).val).fst =
        (hadamardTwist T ((pre a).val + (pre b).val)).fst
      rw [hadamardTwist_add, hpre', hpre', hpre']; rfl)
    change (hadamardTwist T (pre (a + b)).val).snd = _
    rw [this]
    change (hadamardTwist T ((pre a).val + (pre b).val)).snd = _
    rw [hadamardTwist_add, hpre', hpre']; rfl
  have hM0 : M 0 = 0 := by
    have := hMadd 0 0
    rw [add_zero] at this
    exact (add_eq_left.mp this.symm)
  have hMsym (u v : V) : M (Pi.single v 1) u = M (Pi.single u 1) v := by
    have h := symp_eq_zero_of_mem hne (pre (Pi.single u 1)).property
      (pre (Pi.single v 1)).property
    rw [← symp_hadamardTwist T, hpre', hpre'] at h
    simp only [symp, single_one_dotProduct] at h
    rw [← dotProduct_comm, single_one_dotProduct] at h
    have h2 (x y : ZMod 2) : x + y = 0 → x = y := by revert x y; decide
    exact h2 _ _ h
  have hMlin (a : V → ZMod 2) (u : V) : M a u = ∑ v, a v * M (Pi.single v 1) u := by
    let Mh : (V → ZMod 2) →+ (V → ZMod 2) := { toFun := M, map_zero' := hM0, map_add' := hMadd }
    have hsingle (v : V) (t : ZMod 2) : M (Pi.single v t) = fun u ↦ t * M (Pi.single v 1) u := by
      rcases ZMod.eq_zero_or_one t with rfl | rfl
      · funext u; simp [hM0]
      · funext u; simp
    have hsum : M a = ∑ v, M (Pi.single v (a v)) := by
      have := map_sum Mh (fun v ↦ Pi.single v (a v)) univ
      rw [Finset.univ_sum_single] at this
      exact this
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hsingle]
  -- the graph
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ M (Pi.single v 1) u = 1
      symm := ⟨fun u v h ↦ ⟨h.1.symm, by rw [hMsym]; exact h.2⟩⟩
      loopless := ⟨fun v h ↦ h.1 rfl⟩ }
  let d : V → ZMod 2 := fun v ↦ M (Pi.single v 1) v
  have hadj (a : V → ZMod 2) (u : V) : M a u + d u * a u = adjApply G a u := by
    have hterm (w : V) : a w * M (Pi.single w 1) u =
        (if G.Adj u w then a w else 0) + (if w = u then a u * d u else 0) := by
      by_cases hw : w = u
      · subst hw; simp [G, d]
      · simp only [G, hw, ite_false, add_zero, Ne.symm hw, ne_eq, not_false_eq_true, true_and]
        rcases ZMod.eq_zero_or_one (M (Pi.single w 1) u) with h | h <;> simp [h]
    rw [hMlin, Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [add_assoc, mul_comm (d u), CharTwo.add_self_eq_zero, add_zero]
    rfl
  -- step 1 as unitaries: Hadamard gates on `T`
  let U₁ : V → Matrix (ZMod 2) (ZMod 2) ℂ := fun v ↦ if v ∈ T then hadamardOne else 1
  have hU₁ (v : V) : (U₁ v)ᴴ * U₁ v = 1 := by
    by_cases hv : v ∈ T <;> simp [U₁, hv, hadamardOne_unitary]
  let ψ₁ := piKronecker U₁ *ᵥ ψ
  have hψ₁ (a : V → ZMod 2) : IsEigen ψ₁ (a, M a) := by
    have := isEigen_piKronecker (ψ := ψ) U₁ (fun v a b ↦ if v ∈ T then (b, a) else (a, b))
      (fun v a b ↦ if v ∈ T then bitSign (a * b) else 1) (fun v a b ↦ by
        by_cases hv : v ∈ T
        · simp only [U₁, hv, ite_true]; exact pauliOne_mul_hadamardOne a b
        · simp [U₁, hv]) (pre a).property
    convert this using 1
    rw [← hpre' a]
    ext v <;> by_cases hv : v ∈ T <;> simp [hadamardTwist, hv]
  -- step 2: phase gates on the diagonal
  let U₂ : V → Matrix (ZMod 2) (ZMod 2) ℂ := fun v ↦ if d v = 1 then phaseOne else 1
  have hU₂ (v : V) : (U₂ v)ᴴ * U₂ v = 1 := by
    by_cases hv : d v = 1 <;> simp [U₂, hv, phaseOne_unitary]
  let ψ₂ := piKronecker U₂ *ᵥ ψ₁
  have hψ₂ (a : V → ZMod 2) : IsEigen ψ₂ (a, adjApply G a) := by
    have := isEigen_piKronecker (ψ := ψ₁) U₂ (fun v a b ↦ if d v = 1 then (a, a + b) else (a, b))
      (fun v a b ↦ if d v = 1 then (if a = 1 then -I else 1) else 1) (fun v a b ↦ by
        by_cases hv : d v = 1
        · simp only [U₂, hv, ite_true]; exact pauliOne_mul_phaseOne a b
        · simp [U₂, hv]) (hψ₁ a)
    convert this using 1
    ext v
    · by_cases hv : d v = 1 <;> simp [hv]
    · dsimp only
      rw [← hadj a v]
      rcases ZMod.eq_zero_or_one (d v) with hv | hv <;> simp [hv, add_comm]
  have hback : ψ = (piKronecker U₁)ᴴ *ᵥ ((piKronecker U₂)ᴴ *ᵥ ψ₂) := by
    simp only [ψ₂, ψ₁, conjTranspose_mulVec_cancel hU₂, conjTranspose_mulVec_cancel hU₁]
  have hψ₂ne : ψ₂ ≠ 0 := by
    intro h
    apply hne
    rw [hback, h, mulVec_zero, mulVec_zero]
  -- step 3: identification
  obtain ⟨κ, c, hκ⟩ := eq_smul_graphState_of_isEigen G hψ₂ne hψ₂
  rw [← piKronecker_zSign_mulVec] at hκ
  let U : V → Matrix (ZMod 2) (ZMod 2) ℂ := fun v ↦ (U₁ v)ᴴ * ((U₂ v)ᴴ * zSign c v)
  have hU (v : V) : (U v)ᴴ * U v = 1 := by
    simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U₁ v) (U₁ v)ᴴ, unitary_mul_comm (hU₁ v), Matrix.one_mul,
      ← Matrix.mul_assoc (U₂ v) (U₂ v)ᴴ, unitary_mul_comm (hU₂ v), Matrix.one_mul, zSign_unitary]
  have hψeq : ψ = κ • (piKronecker U *ᵥ graphState G) := by
    rw [hback, hκ, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec,
      conjTranspose_piKronecker, conjTranspose_piKronecker, piKronecker_mul, piKronecker_mul]
    simp only [U, Matrix.mul_assoc]
  refine ⟨G, inferInstance, U, κ, hU, ?_, hψeq⟩
  -- the phase has modulus one
  have hg : star (graphState G) ⬝ᵥ graphState G = 1 := by
    rw [star_dotProduct_self]
    simp only [norm_graphState_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]; norm_num
  have h1 : star ψ ⬝ᵥ ψ = 1 := by rw [star_dotProduct_self, hψ.1]; simp
  rw [hψeq, star_smul, smul_dotProduct, dotProduct_smul, star_dotProduct_piKronecker hU, hg]
    at h1
  simp only [smul_eq_mul, mul_one] at h1
  have : ‖κ‖ ^ 2 = 1 := by
    have := congrArg Complex.re h1
    rw [show star κ * κ = ((‖κ‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.star_def, Complex.conj_mul']; norm_cast] at this
    rwa [Complex.ofReal_re, Complex.one_re] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg κ) two_ne_zero).mp this

end StabilizerGraph
