/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QICLean.Algebra.Combinatorics.BinaryRearrangement
public import QICLean.Algebra.Kronecker.PauliString
public import QICLean.Entropy.Stabilizer.CubeWeight

/-!
# The stabilizer Rényi entropy of order two and the Gowers norm

For a pure state `ψ` of the qubits `V` the stabilizer purity is
`2^{-|V|} ∑_P ⟨ψ|P|ψ⟩⁴`, the sum over all Hermitian Pauli strings, and the stabilizer Rényi entropy
`M₂ ψ` is minus its binary logarithm (arXiv:2609.13106, Eq. `eq:sre`).

We show that the stabilizer purity is the sum of the products of `ψ` over all three-dimensional
cubes `x + {0, u} + {0, v} + {0, w}` in the group of bit strings, with complex conjugates at the
vertices of odd weight. It is therefore `2^{4 |V|} ‖ψ‖^8` for the Gowers norm `U³` of the function
`ψ`. By the rearrangement inequality for linear forms on bit strings, among all states with
given moduli of the amplitudes the purity is largest, and the entropy smallest, for the state with
nonnegative amplitudes that decrease in the binary order.

## Main definitions

* `StabilizerEntropy.hermitianPauli`, `StabilizerEntropy.stabilizerPurity`,
  `StabilizerEntropy.stabilizerRenyiEntropy`.
* `StabilizerEntropy.gowersCubeSum` — the sum over all cubes.

## Main results

* `StabilizerEntropy.stabilizerPurity_eq_gowersCubeSum`.
* `StabilizerEntropy.stabilizerPurity_le_of_rearrangement`.
* `StabilizerEntropy.stabilizerPurity_eq_of_range` — the purity of a state supported on an
  embedded group of bit strings.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace StabilizerEntropy

open Matrix

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-! ### Definitions -/

/-- The Hermitian Pauli string with labels `a, b`: the matrix `X^a Z^b`, multiplied by `i` if
`a · b = 1`. Up to a sign, which does not matter for even powers of expectation values, it is the
tensor product of the matrices `1, X, Y, Z` with labels `(a v, b v)`. -/
noncomputable def hermitianPauli (a b : V → ZMod 2) : Matrix (V → ZMod 2) (V → ZMod 2) ℂ :=
  (if a ⬝ᵥ b = 0 then 1 else Complex.I) • pauliString a b

/-- The expectation value `⟨ψ|A|ψ⟩`. -/
def expectation (ψ : (V → ZMod 2) → ℂ) (A : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) : ℂ :=
  star ψ ⬝ᵥ (A *ᵥ ψ)

/-- **The stabilizer purity** `2^{-|V|} ∑_P ⟨ψ|P|ψ⟩⁴` over all Hermitian Pauli strings. -/
noncomputable def stabilizerPurity (ψ : (V → ZMod 2) → ℂ) : ℝ :=
  (∑ a : V → ZMod 2, ∑ b : V → ZMod 2, (expectation ψ (hermitianPauli a b)).re ^ 4) /
    2 ^ Fintype.card V

/-- **The stabilizer Rényi entropy of order two**, `M₂ ψ = - log₂ (2^{-|V|} ∑_P ⟨ψ|P|ψ⟩⁴)`
(arXiv:2609.13106, Eq. `eq:sre`). -/
noncomputable def stabilizerRenyiEntropy (ψ : (V → ZMod 2) → ℂ) : ℝ :=
  -Real.logb 2 (stabilizerPurity ψ)

/-- Complex conjugation at the vertices `1, 2, 4, 7` of odd weight, the identity at the others. -/
def vertexConj (j : Fin 8) (z : ℂ) : ℂ :=
  if vertexBit j 0 + vertexBit j 1 + vertexBit j 2 = 0 then z else conj z

/-- **The sum over all cubes** of the product of `f`, or its complex conjugate, over the vertices.
It is `2^{4 |V|}` times the eighth power of the Gowers norm `U³` of `f`. -/
def gowersCubeSum (f : (V → ZMod 2) → ℂ) : ℂ :=
  ∑ p : Fin 4 → V → ZMod 2, ∏ j, vertexConj j (f (cubePoint p j))

/-! ### The purity as a sum over cubes -/

omit [DecidableEq V] in
theorem isHermitian_hermitianPauli (a b : V → ZMod 2) : (hermitianPauli a b).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianPauli, conjTranspose_smul, conjTranspose_pauliString, smul_smul]
  congr 1
  split_ifs with h
  · simp [h]
  · have h1 : a ⬝ᵥ b = 1 := by
      generalize a ⬝ᵥ b = x at h; revert h; revert x; decide
    simp [h1]

theorem expectation_im_eq_zero (ψ : (V → ZMod 2) → ℂ) {A : Matrix (V → ZMod 2) (V → ZMod 2) ℂ}
    (hA : A.IsHermitian) : (expectation ψ A).im = 0 := by
  have h : star (expectation ψ A) = expectation ψ A := by
    rw [expectation, ← star_dotProduct_star, star_star, star_mulVec, hA.eq, dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.mp h

theorem expectation_re_pow_four (ψ : (V → ZMod 2) → ℂ) (a b : V → ZMod 2) :
    (expectation ψ (hermitianPauli a b)).re ^ 4 =
      Complex.normSq (expectation ψ (pauliString a b)) ^ 2 := by
  have h1 : Complex.normSq (expectation ψ (hermitianPauli a b)) =
      (expectation ψ (hermitianPauli a b)).re ^ 2 := by
    rw [Complex.normSq_apply, expectation_im_eq_zero ψ (isHermitian_hermitianPauli a b)]; ring
  have h2 : Complex.normSq (expectation ψ (hermitianPauli a b)) =
      Complex.normSq (expectation ψ (pauliString a b)) := by
    rw [hermitianPauli, expectation, smul_mulVec, dotProduct_smul, smul_eq_mul, map_mul]
    split_ifs <;> simp [expectation]
  rw [← h2, h1]; ring

omit [Fintype V] [DecidableEq V] in
private theorem add_self (e : V → ZMod 2) : e + e = 0 :=
  funext fun _ ↦ CharTwo.add_self_eq_zero _

private theorem expectation_pauliString (ψ : (V → ZMod 2) → ℂ) (a b : V → ZMod 2) :
    expectation ψ (pauliString a b) = ∑ τ, bitSign (b ⬝ᵥ τ) * (conj (ψ (τ + a)) * ψ τ) := by
  simp only [expectation, dotProduct, mulVec, pauliString_apply, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.sum_eq_single (τ + a)]
  · simp only [ite_true, Complex.star_def]; ring
  · intro σ _ hσ; simp [hσ]
  · simp

/-- The sum over four elements, written with four summation variables. -/
private theorem sum_fin_four {G M : Type*} [Fintype G] [AddCommMonoid M] (F : (Fin 4 → G) → M) :
    ∑ p, F p = ∑ x, ∑ u, ∑ v, ∑ w, F ![x, u, v, w] := by
  let e : (Fin 4 → G) ≃ G × G × G × G :=
    { toFun := fun p ↦ (p 0, p 1, p 2, p 3)
      invFun := fun q ↦ ![q.1, q.2.1, q.2.2.1, q.2.2.2]
      left_inv := fun p ↦ by funext k; fin_cases k <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem sum_normSq_sq (g : (V → ZMod 2) → ℂ) :
    ∑ b : V → ZMod 2, ((Complex.normSq (∑ τ, bitSign (b ⬝ᵥ τ) * g τ) ^ 2 : ℝ) : ℂ) =
      2 ^ Fintype.card V * ∑ x, ∑ u, ∑ v,
        g x * conj (g (x + u)) * conj (g (x + v)) * g (x + u + v) := by
  have h1 (b : V → ZMod 2) : ((Complex.normSq (∑ τ, bitSign (b ⬝ᵥ τ) * g τ) ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, ∑ z, ∑ t, bitSign (b ⬝ᵥ (x + y + z + t)) *
        (g x * conj (g y) * conj (g z) * g t) := by
    have hs (y : V → ZMod 2) : conj (bitSign (b ⬝ᵥ y)) = bitSign (b ⬝ᵥ y) := star_bitSign _
    rw [Complex.ofReal_pow, ← Complex.mul_conj, map_sum,
      show ∀ S T : ℂ, (S * T) ^ 2 = S * (T * (T * S)) from fun S T ↦ by ring]
    simp only [Finset.sum_mul, Finset.mul_sum, map_mul, hs]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [dotProduct_add, bitSign_add]
    ring
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft x)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft x)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single (x + u + v)]
  · rw [← Finset.sum_mul]
    have hz : x + (x + u) + (x + v) + (x + u + v) = 0 := by
      rw [show x + (x + u) + (x + v) + (x + u + v) = (x + x) + (x + x) + (u + u) + (v + v) by abel]
      simp only [add_self, add_zero]
    simp only [Equiv.coe_addLeft, hz, dotProduct_zero, bitSign_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · intro t _ ht
    rw [← Finset.sum_mul]
    have hne : x + (x + u) + (x + v) + t ≠ 0 := by
      intro h
      refine ht ?_
      have : t = (x + (x + u) + (x + v) + t) + (x + u + v) := by
        rw [show x + (x + u) + (x + v) + t + (x + u + v) =
          (x + x) + (x + x) + (u + u) + (v + v) + t by abel]
        simp only [add_self, zero_add]
      rw [this, h, zero_add]
    have hsum := sum_bitSign_dotProduct (x + (x + u) + (x + v) + t)
    rw [ite_eq_right hne] at hsum
    simp only [Equiv.coe_addLeft]
    rw [Finset.sum_congr rfl fun b _ ↦ by rw [dotProduct_comm b], hsum, zero_mul]
  · simp

omit [Fintype V] [DecidableEq V] in
private theorem prod_vertexConj (f : (V → ZMod 2) → ℂ) (x u v w : V → ZMod 2) :
    ∏ j, vertexConj j (f (cubePoint ![x, u, v, w] j)) =
      (conj (f (x + w)) * f x) * conj (conj (f (x + u + w)) * f (x + u)) *
        conj (conj (f (x + v + w)) * f (x + v)) * (conj (f (x + u + v + w)) * f (x + u + v)) := by
  rw [Fin.prod_univ_eight, cubePoint_zero, cubePoint_one, cubePoint_two, cubePoint_three,
    cubePoint_four, cubePoint_five, cubePoint_six, cubePoint_seven]
  have h0 (z : ℂ) : vertexConj 0 z = z := ite_eq_left (by decide)
  have h1 (z : ℂ) : vertexConj 1 z = conj z := ite_eq_right (by decide)
  have h2 (z : ℂ) : vertexConj 2 z = conj z := ite_eq_right (by decide)
  have h3 (z : ℂ) : vertexConj 3 z = z := ite_eq_left (by decide)
  have h4 (z : ℂ) : vertexConj 4 z = conj z := ite_eq_right (by decide)
  have h5 (z : ℂ) : vertexConj 5 z = z := ite_eq_left (by decide)
  have h6 (z : ℂ) : vertexConj 6 z = z := ite_eq_left (by decide)
  have h7 (z : ℂ) : vertexConj 7 z = conj z := ite_eq_right (by decide)
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, map_mul, Complex.conj_conj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **The stabilizer purity is the sum over all cubes.** In terms of the Gowers norm,
`2^{-M₂ ψ} = 2^{4 |V|} ‖ψ‖_{U³}^8`. -/
theorem stabilizerPurity_eq_gowersCubeSum (ψ : (V → ZMod 2) → ℂ) :
    (stabilizerPurity ψ : ℂ) = gowersCubeSum ψ := by
  have h2 : (2 : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [stabilizerPurity, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
    div_eq_iff h2, Complex.ofReal_sum, gowersCubeSum, sum_fin_four]
  simp only [Complex.ofReal_sum, expectation_re_pow_four, expectation_pauliString, sum_normSq_sq]
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [prod_vertexConj]

/-! ### Rearrangement of amplitudes -/

theorem norm_vertexConj (j : Fin 8) (z : ℂ) : ‖vertexConj j z‖ = ‖z‖ := by
  unfold vertexConj; split_ifs <;> simp

theorem vertexConj_ofReal (j : Fin 8) (r : ℝ) : vertexConj j (r : ℂ) = r := by
  unfold vertexConj; split_ifs <;> simp

theorem stabilizerPurity_le_sum_norm (ψ : (V → ZMod 2) → ℂ) :
    stabilizerPurity ψ ≤ ∑ p : Fin 4 → V → ZMod 2, ∏ j, ‖ψ (cubePoint p j)‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, stabilizerPurity_eq_gowersCubeSum, gowersCubeSum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [norm_prod]
  simp only [norm_vertexConj, le_refl]

theorem stabilizerPurity_ofReal (f : (V → ZMod 2) → ℝ) :
    stabilizerPurity (fun x ↦ (f x : ℂ)) = ∑ p : Fin 4 → V → ZMod 2, ∏ j, f (cubePoint p j) := by
  have h := stabilizerPurity_eq_gowersCubeSum fun x ↦ (f x : ℂ)
  simp only [gowersCubeSum, vertexConj_ofReal] at h
  exact_mod_cast h

/-- **Rearrangement of the amplitudes.** Let `f` be a function on bit strings that decreases in the
binary order and takes the values `‖ψ x‖` with the same multiplicities. Then the stabilizer purity
of `ψ` is at most that of the state with the amplitudes `f`.

This concerns states with prescribed moduli of the amplitudes, hence permutations and
phases of the basis vectors. It does not by itself bound the purity over all local unitaries. -/
theorem stabilizerPurity_le_of_rearrangement {n : ℕ} (ψ : (Fin n → ZMod 2) → ℂ)
    {f : (Fin n → ZMod 2) → ℝ} (hf : BinaryRearrangement.IsBinaryDecreasing f)
    (σ : Equiv.Perm (Fin n → ZMod 2)) (hσ : ∀ x, f x = ‖ψ (σ x)‖) :
    stabilizerPurity ψ ≤ stabilizerPurity fun x ↦ (f x : ℂ) := by
  rw [stabilizerPurity_ofReal]
  exact (stabilizerPurity_le_sum_norm ψ).trans
    (BinaryRearrangement.linearFormSum_le_of_isBinaryDecreasing cubeForm
      (f := fun _ x ↦ ‖ψ x‖) (g := fun _ ↦ f) (fun _ _ ↦ norm_nonneg _) (fun _ ↦ σ)
      (fun _ ↦ funext hσ) fun _ ↦ hf)

/-! ### States supported on an embedded group of bit strings -/

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem map_cubePoint (ι : (V → ZMod 2) →+ (W → ZMod 2)) (p : Fin 4 → V → ZMod 2) (j : Fin 8) :
    cubePoint (fun k ↦ ι (p k)) j = ι (cubePoint p j) := by
  have h (c : ZMod 2) (x : V → ZMod 2) : c • ι x = ι (c • x) := by
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl <;> simp
  simp only [cubePoint_eq, map_add, h]

/-- If `f` vanishes outside the range of an injective homomorphism `ι`, the sum of the products of
`f` over all cubes is that of `f ∘ ι`. -/
theorem sum_cubes_eq_of_range (ι : (V → ZMod 2) →+ (W → ZMod 2)) (hι : Function.Injective ι)
    (f : (W → ZMod 2) → ℝ) (hf : ∀ y, f y ≠ 0 → ∃ x, ι x = y) :
    ∑ p : Fin 4 → W → ZMod 2, ∏ j, f (cubePoint p j) =
      ∑ p : Fin 4 → V → ZMod 2, ∏ j, f (ι (cubePoint p j)) := by
  symm
  refine Finset.sum_of_injOn (fun p k ↦ ι (p k)) (fun p _ q _ h ↦ ?_) (fun _ _ ↦ Finset.mem_univ _)
    (fun p _ hp ↦ ?_) fun p _ ↦ ?_
  · exact funext fun k ↦ hι (congrFun h k)
  · by_contra hne
    refine hp ?_
    have hv (j : Fin 8) := hf _ (Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ j))
    obtain ⟨x, hx⟩ := hv 0
    obtain ⟨u, hu⟩ := hv 1
    obtain ⟨v, hv'⟩ := hv 2
    obtain ⟨w, hw⟩ := hv 4
    rw [cubePoint_zero] at hx
    rw [cubePoint_one] at hu
    rw [cubePoint_two] at hv'
    rw [cubePoint_four] at hw
    have hs (z : V → ZMod 2) (k : Fin 4) (hz : ι z = p 0 + p k) : ι (x + z) = p k := by
      rw [map_add, hx, hz, ← add_assoc, add_self, zero_add]
    refine ⟨![x, x + u, x + v, x + w], by simp, funext fun k ↦ ?_⟩
    fin_cases k
    exacts [hx, hs u 1 hu, hs v 2 hv', hs w 3 hw]
  · simp only [map_cubePoint]

/-- The purity of a state with real amplitudes supported on an embedded group of bit strings. -/
theorem stabilizerPurity_eq_of_range (ι : (V → ZMod 2) →+ (W → ZMod 2))
    (hι : Function.Injective ι) (f : (W → ZMod 2) → ℝ) (hf : ∀ y, f y ≠ 0 → ∃ x, ι x = y) :
    stabilizerPurity (fun y ↦ (f y : ℂ)) = stabilizerPurity fun x ↦ (f (ι x) : ℂ) := by
  rw [stabilizerPurity_ofReal, stabilizerPurity_ofReal fun x ↦ f (ι x),
    sum_cubes_eq_of_range ι hι f hf]

/-! ### Positivity -/

/-- The purity of a nonzero vector is positive. -/
theorem stabilizerPurity_pos {ψ : (V → ZMod 2) → ℂ} (hψ : ψ ≠ 0) : 0 < stabilizerPurity ψ := by
  have h0 : 0 < (expectation ψ (hermitianPauli 0 0)).re ^ 4 := by
    have h1 : expectation ψ (hermitianPauli 0 0) = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [hermitianPauli, dotProduct_zero, ite_eq_left rfl, one_smul, pauliString_zero, expectation,
        one_mulVec, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [h1, Complex.ofReal_re]
    refine pow_pos ?_ 4
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hψ
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨x, Finset.mem_univ x, pow_pos (norm_pos_iff.mpr hx) 2⟩
  refine div_pos ?_ (by positivity)
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    ⟨0, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_univ _, h0⟩⟩

/-- A larger purity means a smaller entropy. -/
theorem stabilizerRenyiEntropy_le_of_purity_le {ψ : (V → ZMod 2) → ℂ} {φ : (W → ZMod 2) → ℂ}
    (hψ : ψ ≠ 0) (h : stabilizerPurity ψ ≤ stabilizerPurity φ) :
    stabilizerRenyiEntropy φ ≤ stabilizerRenyiEntropy ψ :=
  neg_le_neg (Real.logb_le_logb_of_le (by norm_num) (stabilizerPurity_pos hψ) h)

end StabilizerEntropy
