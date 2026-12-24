/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PauliString
public import QICLean.ManyBody.Hamiltonian.Stability.Defs
import Mathlib.Algebra.CharP.Two
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.Spectral.Projection.KernelProjection

/-!
# Local topological quantum order of stabilizer Hamiltonians

The terms of a stabilizer Hamiltonian are the projections `(1 - Sᵢ) / 2` with Pauli strings `Sᵢ`, up
to phases. An operator on a region `B` is a combination of Pauli strings on `B`. A Pauli string that
anticommutes with a generator supported in a larger region `B'` has compression zero to the ground
space of `B'`, and a product of generators supported in `B'` acts on this ground space as a scalar.
So the compression of every operator on `B` to the ground space of `B'` is a multiple of the
identity as soon as every Pauli string on `B` that commutes with the generators in `B'` is, up to a
phase, a product of generators in `B'`.

## Main results

* `ManyBody.pauliString_mem_supportedOperators` — the support of a Pauli string.
* `ManyBody.trace_conjTranspose_pauliString_mul_eq_zero` — the Pauli coefficients of a supported
  operator vanish off its region.
* `ManyBody.Interaction.exists_compression_eq_smul_of_pauli` — the criterion.

## References

* Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section `subs:stabilizer`.
-/

public section

open Matrix
open scoped ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Pauli string `X^a Z^b` is supported on every region outside which `a` and `b` vanish. -/
theorem pauliString_mem_supportedOperators {a b : V → ZMod 2} {D : Finset V}
    (ha : ∀ v ∉ D, a v = 0) (hb : ∀ v ∉ D, b v = 0) :
    pauliString a b ∈ supportedOperators (fun _ : V ↦ ZMod 2) D := by
  rw [mem_supportedOperators_iff]
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [pauliString_apply, ite_eq_right]
    rintro rfl
    exact hne (by simp [ha v hv])
  · have h5 : σ = τ + a ↔ σ' = τ' + a := by
      simp only [funext_iff, Pi.add_apply]
      refine forall_congr' fun v ↦ ?_
      by_cases hv : v ∈ D
      · rw [h1 v hv, h2 v hv]
      · simp [ha v hv, h3 v hv, h4 v hv]
    have h6 : b ⬝ᵥ τ = b ⬝ᵥ τ' := Finset.sum_congr rfl fun v _ ↦ by
      by_cases hv : v ∈ D
      · rw [h2 v hv]
      · rw [hb v hv, zero_mul, zero_mul]
    simp only [pauliString_apply, h5, h6]

/-- The trace of `P O` vanishes if some involution commutes with `O` and anticommutes with `P`. -/
private theorem trace_mul_eq_zero_of_anticommute {n : Type*} [Fintype n] [DecidableEq n]
    {P O Q : Matrix n n ℂ} (hQ : Q * Q = 1) (hO : Commute Q O) (hP : Q * P = -(P * Q)) :
    (P * O).trace = 0 := by
  have h : (P * O).trace = -(P * O).trace := by
    calc (P * O).trace = (Q * (Q * P * O)).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
      _ = (Q * P * (O * Q)).trace := by rw [trace_mul_comm, Matrix.mul_assoc (Q * P)]
      _ = -(P * (Q * Q) * O).trace := by
          rw [← hO.eq, hP, Matrix.neg_mul, trace_neg]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ, Matrix.mul_one]
  linear_combination (1 / 2 : ℂ) * h

private theorem conjTranspose_mul_anticommute {a b a' b' : V → ZMod 2}
    (h : a' ⬝ᵥ b + b' ⬝ᵥ a = 1) :
    pauliString a' b' * (pauliString a b)ᴴ = -((pauliString a b)ᴴ * pauliString a' b') := by
  rw [conjTranspose_pauliString, Matrix.mul_smul, pauliString_mul_comm, h, bitSign_one,
    Matrix.smul_mul, neg_one_smul, smul_neg]

/-- **Pauli coefficients of a supported operator.** The coefficient of `X^a Z^b` in an operator
supported on `D` vanishes if `a` or `b` is nonzero at a site outside `D`. -/
theorem trace_conjTranspose_pauliString_mul_eq_zero {D : Finset V}
    {O : Matrix (V → ZMod 2) (V → ZMod 2) ℂ}
    (hO : O ∈ supportedOperators (fun _ : V ↦ ZMod 2) D) {a b : V → ZMod 2} {v : V} (hv : v ∉ D)
    (h : a v ≠ 0 ∨ b v ≠ 0) : ((pauliString a b)ᴴ * O).trace = 0 := by
  have h1 {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by revert x; decide
  have hs (u : V) (hu : u ∉ ({v} : Finset V)) : (Pi.single v 1 : V → ZMod 2) u = 0 :=
    Pi.single_eq_of_ne (by simpa using hu) _
  have hd : Disjoint ({v} : Finset V) D := Finset.disjoint_singleton_left.mpr hv
  have h2 (u : V) (_ : u ∉ ({v} : Finset V)) : (0 : V → ZMod 2) u = 0 := rfl
  obtain h | h := h
  · refine trace_mul_eq_zero_of_anticommute (Q := pauliString 0 (Pi.single v 1)) ?_
      (commute_of_mem_supportedOperators_of_disjoint
        (pauliString_mem_supportedOperators h2 hs) hO hd)
      (conjTranspose_mul_anticommute (by simp [h1 h]))
    rw [pauliString_mul]; simp [CharTwo.add_self_eq_zero, ← Pi.single_add]
  · refine trace_mul_eq_zero_of_anticommute (Q := pauliString (Pi.single v 1) 0) ?_
      (commute_of_mem_supportedOperators_of_disjoint
        (pauliString_mem_supportedOperators hs h2) hO hd)
      (conjTranspose_mul_anticommute (by simp [h1 h]))
    rw [pauliString_mul]; simp [CharTwo.add_self_eq_zero, ← Pi.single_add]

/-- The Pauli strings that act on the columns of `K` as scalars are closed under products. -/
theorem exists_pauliString_mul_eq_smul_of_mem_span {m : Type*} {K : Matrix (V → ZMod 2) m ℂ}
    {S : Set ((V → ZMod 2) × (V → ZMod 2))}
    (hS : ∀ g ∈ S, ∃ c : ℂ, pauliString g.1 g.2 * K = c • K) {g : (V → ZMod 2) × (V → ZMod 2)}
    (hg : g ∈ Submodule.span (ZMod 2) S) : ∃ c : ℂ, pauliString g.1 g.2 * K = c • K := by
  induction hg using Submodule.span_induction with
  | mem g hg => exact hS g hg
  | zero => exact ⟨1, by simp⟩
  | add g h _ _ hg hh =>
    obtain ⟨c, hc⟩ := hg
    obtain ⟨d, hd⟩ := hh
    refine ⟨bitSign (g.2 ⬝ᵥ h.1) * (d * c), ?_⟩
    have h1 : pauliString (g + h).1 (g + h).2 =
        bitSign (g.2 ⬝ᵥ h.1) • (pauliString g.1 g.2 * pauliString h.1 h.2) := by
      rw [pauliString_mul, smul_smul, bitSign_mul_self, one_smul, Prod.fst_add, Prod.snd_add]
    rw [h1, Matrix.smul_mul, Matrix.mul_assoc, hd, Matrix.mul_smul, hc, smul_smul, smul_smul,
      mul_assoc]
  | smul x g _ hg =>
    obtain rfl | rfl : x = 0 ∨ x = 1 := by revert x; decide
    · exact ⟨1, by simp⟩
    · simpa using hg

namespace Interaction

variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ ZMod 2) T}

/-- **Compressions of local operators to the ground space of a stabilizer Hamiltonian.** Let the
terms of `Φ` be projections `(1 - cᵢ X^{xᵢ} Z^{zᵢ}) / 2`. Suppose that every Pauli string on the
region `B` that commutes with the generators supported in the region `B'` is a product of these
generators up to a phase. Then the compression of every operator on `B` to the ground space of `B'`
is a multiple of the identity. This is the condition of Bravyi, Hastings and Michalakis,
arXiv:1001.0344, Section `subs:stabilizer`, for both of their conditions on topological order. -/
theorem exists_compression_eq_smul_of_pauli {x z : ι → V → ZMod 2} {c : ι → ℂ}
    (hterm : ∀ i, Φ.term i = (1 / 2 : ℂ) • (1 - c i • pauliString (x i) (z i)))
    (hΦ : ∀ i, IsStarProjection (Φ.term i)) {B B' : Finset V}
    (hB : ∀ a b : V → ZMod 2, (∀ v ∉ B, a v = 0) → (∀ v ∉ B, b v = 0) →
      (∀ i, T i ⊆ B' → a ⬝ᵥ z i + b ⬝ᵥ x i = 0) →
      (a, b) ∈ Submodule.span (ZMod 2) ((fun i ↦ (x i, z i)) '' {i | T i ⊆ B'}))
    {O : Matrix (V → ZMod 2) (V → ZMod 2) ℂ}
    (hO : O ∈ supportedOperators (fun _ : V ↦ ZMod 2) B) :
    ∃ w : ℂ, Φ.regionGroundProjection B' * O * Φ.regionGroundProjection B' =
      w • Φ.regionGroundProjection B' := by
  have hpos (i : ι) : (Φ.term i).PosSemidef := by
    open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator in
    exact nonneg_iff_posSemidef.mp (hΦ i).nonneg
  set K := Φ.regionGroundProjection B' with hK
  have hKp : IsStarProjection K := Φ.isStarProjection_regionGroundProjection B'
  -- the generators in `B'` fix the ground space
  have hSK (i : ι) (hi : T i ⊆ B') : c i • (pauliString (x i) (z i) * K) = K := by
    have h1 : Φ.term i * K = 0 := by
      refine Matrix.ext_of_mulVec_single fun j ↦ ?_
      rw [← mulVec_mulVec, zero_mulVec]
      refine (regionGroundProjection_mulVec_eq_self_iff hpos (B := B')).mp ?_ i hi
      rw [mulVec_mulVec, ← hK, hKp.isIdempotentElem.eq]
    rw [hterm, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, smul_eq_zero,
      sub_eq_zero] at h1
    exact (h1.resolve_left (by norm_num)).symm
  have hKS (i : ι) (hi : T i ⊆ B') : c i • (K * pauliString (x i) (z i)) = K := by
    have h1 : c i • pauliString (x i) (z i) = 1 - (2 : ℂ) • Φ.term i := by
      rw [hterm, smul_smul]; norm_num
    have h2 : (c i • pauliString (x i) (z i))ᴴ = c i • pauliString (x i) (z i) := by
      rw [h1, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, (hpos i).isHermitian.eq]
      norm_num
    have h3 := congrArg conjTranspose (hSK i hi)
    rwa [← Matrix.smul_mul, conjTranspose_mul, h2, Matrix.mul_smul,
      show Kᴴ = K from hKp.isSelfAdjoint] at h3
  -- the compression of one Pauli string
  have hpauli (a b : V → ZMod 2) (ha : ∀ v ∉ B, a v = 0) (hb : ∀ v ∉ B, b v = 0) :
      ∃ w : ℂ, K * pauliString a b * K = w • K := by
    by_cases h : ∀ i, T i ⊆ B' → a ⬝ᵥ z i + b ⬝ᵥ x i = 0
    · obtain ⟨w, hw⟩ := exists_pauliString_mul_eq_smul_of_mem_span (K := K) (fun g hg ↦ by
        obtain ⟨i, hi, rfl⟩ := hg
        by_cases hc : c i = 0
        · have h0 := hSK i hi
          rw [hc, zero_smul] at h0
          exact ⟨0, by simp [← h0]⟩
        · refine ⟨(c i)⁻¹, ?_⟩
          conv_rhs => rw [← hSK i hi]
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]) (hB a b ha hb h)
      exact ⟨w, by rw [Matrix.mul_assoc, hw, Matrix.mul_smul, hKp.isIdempotentElem.eq]⟩
    · push Not at h
      obtain ⟨i, hi, h⟩ := h
      have h1 : a ⬝ᵥ z i + b ⬝ᵥ x i = 1 := by
        generalize a ⬝ᵥ z i + b ⬝ᵥ x i = y at h; revert y; decide
      refine ⟨0, ?_⟩
      have h2 : K * pauliString a b * K = -(K * pauliString a b * K) := by
        calc K * pauliString a b * K =
              K * pauliString a b * (c i • (pauliString (x i) (z i) * K)) := by rw [hSK i hi]
          _ = c i • (K * (pauliString a b * pauliString (x i) (z i)) * K) := by
              simp only [Matrix.mul_smul, Matrix.mul_assoc]
          _ = -(c i • (K * pauliString (x i) (z i)) * pauliString a b * K) := by
              rw [pauliString_mul_comm, h1, bitSign_one, neg_one_smul]
              simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.smul_mul,
                Matrix.mul_assoc]
          _ = _ := by rw [hKS i hi]
      rw [zero_smul]
      have h3 : (2 : ℂ) • (K * pauliString a b * K) = 0 := by
        rw [two_smul]; nth_rw 1 [h2]; exact neg_add_cancel _
      exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  -- the expansion of `O`
  have hterm' (a b : V → ZMod 2) : ∃ w : ℂ,
      K * (((pauliString a b)ᴴ * O).trace • pauliString a b) * K = w • K := by
    by_cases h : (∀ v ∉ B, a v = 0) ∧ ∀ v ∉ B, b v = 0
    · obtain ⟨w, hw⟩ := hpauli a b h.1 h.2
      exact ⟨((pauliString a b)ᴴ * O).trace * w, by
        rw [Matrix.mul_smul, Matrix.smul_mul, hw, smul_smul]⟩
    · refine ⟨0, ?_⟩
      have h0 : ((pauliString a b)ᴴ * O).trace = 0 := by
        rw [not_and_or] at h
        push Not at h
        obtain ⟨v, hv, h⟩ | ⟨v, hv, h⟩ := h
        · exact trace_conjTranspose_pauliString_mul_eq_zero hO hv (.inl h)
        · exact trace_conjTranspose_pauliString_mul_eq_zero hO hv (.inr h)
      rw [h0]; simp
  choose w hw using hterm'
  have h2 : (2 : ℂ) ^ Fintype.card V ≠ 0 := by positivity
  refine ⟨((2 : ℂ) ^ Fintype.card V)⁻¹ * ∑ a, ∑ b, w a b, ?_⟩
  have hO' : O = ((2 : ℂ) ^ Fintype.card V)⁻¹ •
      ∑ a, ∑ b, ((pauliString a b)ᴴ * O).trace • pauliString a b := by
    rw [sum_trace_mul_pauliString, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [hO', Matrix.mul_smul, Matrix.smul_mul, mul_smul]
  simp only [Finset.mul_sum, Finset.sum_mul, hw, Finset.sum_smul]

end Interaction

end ManyBody
