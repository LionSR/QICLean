/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.PureLOCC
public import QICLean.Circuit.Model.ProductEvent
public import QICLean.ManyBody.Sites.CutMatrix
import QICLean.Channel.Entanglement.Repeater.TerminalRigidity

/-!
# Exact catalysts and cut ranks

An output with a pure factor has this same factor in every
ensemble. Thus tensoring with a pure state multiplies the mixed
state Schmidt number by the pure state's rank. Applied to the
input and output of a product operation, this cancels even an
arbitrary mixed catalyst on postselected success.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.PureLOCC

open Matrix ManyBody Finset
open scoped Matrix Kronecker

open scoped ComplexOrder

variable {V I : Type} {X Y W : Bundle V}

/-- Tensor a pure projector with a matrix in site order. -/
def joint (x : X.Ket) (σ : Matrix W.Label W.Label ℂ) :
    Matrix (X.prod W).Label (X.prod W).Label ℂ :=
  of fun a b ↦ x (fun v ↦ (a v).1) * star (x (fun v ↦ (b v).1)) *
    σ (fun v ↦ (a v).2) (fun v ↦ (b v).2)

theorem joint_pure (x : X.Ket) (z : W.Ket) :
    joint x (vecMulVec z (star z)) = vecMulVec (tensor x z) (star (tensor x z)) := by
  ext a b
  simp only [joint, of_apply, vecMulVec_apply, Pi.star_apply, tensor, star_mul]
  ac_rfl

theorem joint_sum [Fintype I] (x : X.Ket) (z : I → W.Ket) :
    joint x (∑ i, vecMulVec (z i) (star (z i))) =
      ∑ i, vecMulVec (tensor x (z i)) (star (tensor x (z i))) := by
  simp_rw [← joint_pure]
  ext a b
  simp only [joint, Matrix.sum_apply, of_apply, Finset.mul_sum]

/-- Any ensemble of a state with a pure factor consists of
vectors sharing that factor, including the zero records. -/
theorem joint_split [Fintype I] {x : X.Ket} (hx : x ≠ 0)
    {σ : Matrix W.Label W.Label ℂ} (w : I → (X.prod W).Ket)
    (h : joint x σ = ∑ i, vecMulVec (w i) (star (w i))) :
    ∃ z : I → W.Ket, (∀ i, w i = tensor x (z i)) ∧
      σ = ∑ i, vecMulVec (z i) (star (z i)) := by
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hx
  change x b ≠ 0 at hb
  have hc (a d : X.Label) (k l : W.Label) :
      ∑ i, w i (pair a k) * star (w i (pair d l)) = σ k l * (x a * star (x d)) := by
    have he := congrArg (fun M ↦ M (pair a k) (pair d l)) h.symm
    rw [mul_comm (σ k l)]
    simpa only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply] using! he
  let z (i : I) (k : W.Label) := w i (pair b k) / x b
  have hw (i : I) : w i = tensor x (z i) := by
    funext q
    let a : X.Label := fun v ↦ (q v).1
    let k : W.Label := fun v ↦ (q v).2
    have he := QuantumInfo.Repeater.Terminal.collinear
      (fun j u ↦ w j (pair u k)) x (fun u v ↦ hc u v k k) i a b
    change w i (pair a k) = x a * (w i (pair b k) / x b)
    field_simp
    simpa only [mul_comm] using he
  refine ⟨z, hw, ?_⟩
  simp_rw [hw] at h
  rw [← joint_sum] at h
  ext k l
  exact mul_left_cancel₀ (mul_ne_zero hb (star_ne_zero.mpr hb))
    (congrArg (fun M ↦ M (pair b k) (pair b l)) h)

variable [DecidableEq V] {D : Finset V} {n r : ℕ}

/-- Schmidt number across a cut, in site coordinates. -/
def HasCutNumberLE (D : Finset V) (n : ℕ) (σ : Matrix W.Label W.Label ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (z : J → W.Ket), (∀ j, cutRank D (z j) ≤ n) ∧
    σ = ∑ j, vecMulVec (z j) (star (z j))

namespace HasCutNumberLE

variable {σ : Matrix W.Label W.Label ℂ} {x : X.Ket}

section

variable [Finite V]

theorem finite (D : Finset V) (h : σ.PosSemidef) : ∃ n, HasCutNumberLE D n σ := by
  obtain ⟨p, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp h
  exact ⟨_, Fin p, inferInstance, v, fun i ↦ cutRank_le_prod_card _, rfl⟩

theorem pos (h : HasCutNumberLE D n σ) (hs : σ ≠ 0) : 0 < n := by
  by_contra! hn
  obtain ⟨J, _, z, hz, rfl⟩ := h
  have he (j) := cutRank_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ((hz j).trans hn))
  exact hs (by simp [he])

theorem lift (h : HasCutNumberLE D n σ) (x : X.Ket) :
    HasCutNumberLE D (cutRank D x * n) (joint x σ) := by
  obtain ⟨J, _, z, hz, rfl⟩ := h
  refine ⟨J, inferInstance, fun j ↦ tensor x (z j), fun j ↦ ?_, joint_sum _ _⟩
  exact (cutRank_tensor D x (z j)).trans_le (Nat.mul_le_mul_left _ (hz j))

theorem cancel (h : HasCutNumberLE D r (joint x σ)) (hx : x ≠ 0) :
    HasCutNumberLE D (r / cutRank D x) σ := by
  obtain ⟨J, _, w, hw, hh⟩ := h
  obtain ⟨z, hz, he⟩ := joint_split hx w hh
  refine ⟨J, inferInstance, z, fun j ↦ ?_, he⟩
  rw [Nat.le_div_iff_mul_le (cutRank_pos hx), mul_comm, ← cutRank_tensor]
  exact (hz j ▸ hw j : cutRank D (tensor x (z j)) ≤ r)


theorem rescale (h : HasCutNumberLE D n σ) {a : ℝ} (ha : 0 < a) :
    HasCutNumberLE D n ((a : ℂ) • σ) := by
  obtain ⟨J, _, z, hz, rfl⟩ := h
  let c : ℂ := Real.sqrt a
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  refine ⟨J, inferInstance, fun j ↦ c • z j, fun j ↦ ?_, ?_⟩
  · rw [cutRank, cutMatrix_smul, rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hc)]
    exact hz j
  rw [Finset.smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]
  simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt ha.le]

end

/-- Every postselected product operation preserves the bound. -/
theorem event [Fintype V] (h : HasCutNumberLE D n σ)
    {τ : Matrix Y.Label Y.Label ℂ} (he : τ ∈ productEvents V σ) :
    HasCutNumberLE D n τ := by
  obtain ⟨I, _, M, _, rfl⟩ := he
  obtain ⟨J, _, z, hz, rfl⟩ := h
  refine ⟨I × J, inferInstance, fun p ↦ piKronecker (M p.1) *ᵥ z p.2, fun p ↦ ?_, ?_⟩
  · exact (cutRank_mulVec_le_of_cutOperator_eq_kronecker
      (reindex_cutEquiv_piKronecker (M p.1)) (z p.2)).trans (hz p.2)
  simp only [Kraus.map, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul, mul_vecMulVec,
    vecMulVec_mul, ← star_mulVec]

end HasCutNumberLE

/-- Exact return of an arbitrary nonzero positive matrix as a
product with the pure target cannot increase any cut rank, even
on postselected success of arbitrarily small positive probability.
Closure is at fixed finite local dimensions. -/
theorem catalytic_rank_le [Fintype V] [Nonempty V] {x : X.Ket} {y : Y.Ket}
    {σ : Matrix W.Label W.Label ℂ} (hs : σ.PosSemidef) (hz : σ ≠ 0)
    {p : ℝ} (hp : 0 < p)
    (he : (p : ℂ) • joint y σ ∈ closure (productEvents V (joint x σ))) (D : Finset V) :
    cutRank D y ≤ cutRank D x := by
  classical
  by_cases hy : y = 0
  · rw [hy, cutRank_eq_zero_iff.mpr rfl]
    exact Nat.zero_le _
  rw [(isCompact_productEvents _).isClosed.closure_eq] at he
  have h := HasCutNumberLE.finite D hs
  have hq := Nat.find_spec h
  have hτ := ((hq.lift x).event he).rescale (inv_pos.mpr hp)
  rw [Complex.ofReal_inv, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')] at hτ
  have hk := Nat.find_min' h (hτ.cancel hy)
  rw [Nat.le_div_iff_mul_le (cutRank_pos hy), mul_comm (Nat.find h)] at hk
  exact Nat.le_of_mul_le_mul_right hk (hq.pos hz)


/-- A deterministic local circuit cannot raise the rank of a
nonzero input, independently of either normalization. -/
theorem Sends.cutRank_le [Fintype V] {A : Type} {x : A → X.Ket} {y : A → Y.Ket}
    (h : Sends x y) (a : A) (hx : x a ≠ 0) (D : Finset V) :
    cutRank D (y a) ≤ cutRank D (x a) := by
  obtain ⟨c, hc, hq⟩ := h
  choose _ r hr using hq
  have hne : ∃ q, r q ≠ 0 := by
    by_contra! h0
    have htr := c.trace_map KrausGate.ev hc (vecMulVec (x a) (star (x a)))
    have he : c.map KrausGate.ev (vecMulVec (x a) (star (x a))) = 0 := by
      change (∑ q : c.Index, c.kraus KrausGate.ev q *
        vecMulVec (x a) (star (x a)) * (c.kraus KrausGate.ev q)ᴴ) = _
      simp only [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, hr, h0, zero_smul, star_zero,
        vecMulVec_zero, sum_const_zero]
    rw [he, trace_zero, trace_vecMulVec, dotProduct_comm] at htr
    exact hx (dotProduct_star_self_eq_zero.mp htr.symm)
  obtain ⟨q, hq⟩ := hne
  have he := hr q a
  rw [c.kraus_eq_piKronecker_partyKraus] at he
  have hk := cutRank_mulVec_le_of_cutOperator_eq_kronecker (D := D)
    (reindex_cutEquiv_piKronecker (c.partyKraus KrausGate.ev q)) (x a)
  rw [he, cutRank, cutMatrix_smul, rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hq)] at hk
  exact hk

end QuantumCircuit.PureLOCC
