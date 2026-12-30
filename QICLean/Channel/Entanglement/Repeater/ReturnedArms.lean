/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Repeater.ReturnedBond
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Algebra.Matrix.MatrixTracePairing

/-!
# Rewiring the returned arms of a two-relay experiment

Write U,V for all source and sink arms including borrowed factors,
H,K for the borrowed factors to return, G for a borrowed direct pair
and F for a borrowed pair between relays. Group the two relays after
inserting the central resource. Bending the four returned arm indices
around the terminals gives square matrices. Every normalization factor
will be kept explicitly.
-/

@[expose] public section

noncomputable section

namespace QuantumInfo.Repeater.Borrowed

open Matrix Finset Bridge Matrix.Relay Matrix.ProductIsometry
open scoped Matrix Kronecker

variable {U V H K G F Z J : Type}

/-- Unnormalized superposition on the image of an indexing map. -/
def packet {P A : Type} [Fintype P] (x : P → A) : A → ℂ := by
  classical
  exact fun a ↦ ∑ p, if x p = a then 1 else 0

section Packet

variable {P A B : Type} [Fintype P] [Fintype A]

theorem read_packet (x : P → A) (y : A → ℂ) :
    star (packet x) ⬝ᵥ y = ∑ p, y (x p) := by
  classical
  simp only [dotProduct, Pi.star_apply, packet, star_sum, star_ite, star_one, star_zero,
    sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

theorem apply_packet (x : P → A) (M : Matrix B A ℂ) (b : B) :
    (M *ᵥ packet x) b = ∑ p, M b (x p) := by
  classical
  simp only [mulVec, dotProduct, packet, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  simp

omit [Fintype A] in
theorem packet_at {x : P → A} (hx : Function.Injective x) (p : P) :
    packet x (x p) = 1 := by
  classical
  simp [packet, hx.eq_iff]

theorem packet_norm {x : P → A} (hx : Function.Injective x) :
    star (packet x) ⬝ᵥ packet x = (Fintype.card P : ℂ) := by
  rw [read_packet]
  simp [packet_at hx]

end Packet

/-- Coordinates after the bridge pair is inserted. The sink and
source come first, then the two joint relay inputs. -/
abbrev Input (V U G : Type) := ((V × G) × (U × G)) × (V × U)

/-- Output coordinates including all six returns. -/
abbrev Output (Z H K G F : Type) :=
  (((Z × K) × G) × ((Z × H) × G)) × ((H × K) × (F × F))

/-- Joint row index of the bent matrix. -/
abbrev Row (Z H K G : Type) := ((Z × K) × G) × H

/-- Assign equal labels at both ends of all four arms and of the
direct borrowed pair. -/
def start : (V × U × G) ↪ Input V U G where
  toFun i := (((i.1, i.2.2), (i.2.1, i.2.2)), (i.1, i.2.1))
  inj' := by
    intro a b h
    exact congrArg (fun x : Input V U G ↦ (x.2.1, x.2.2, x.1.1.2)) h

/-- Relabel columns so all required returns lie on the diagonal. -/
def flip : Row Z H K G ≃ Row Z K H G where
  toFun i := (((i.1.1.1, i.2), i.1.2), i.1.1.2)
  invFun i := (((i.1.1.1, i.2), i.1.2), i.1.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every output entry appears exactly once. -/
def view : (F × F) × (Row Z H K G × Row Z H K G) ≃ Output Z H K G F where
  toFun p := ((p.2.1.1, (flip p.2.2).1), ((p.2.1.2, (flip p.2.2).2), p.1))
  invFun q := (q.2.2, (q.1.1, q.2.1.1), flip.symm (q.1.2, q.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A terminal pair and the returned resources, with unit amplitudes. -/
def finish : F × Row Z H K G ↪ Output Z H K G F where
  toFun p := view ((p.1, p.1), p.2, p.2)
  inj' := by
    intro p q h
    have hh := view.injective h
    exact Prod.ext (congrArg (fun x ↦ x.1.1) hh) (congrArg (fun x ↦ x.2.1) hh)

/-- Group the four returned arm labels as the row and column of the
interior matrix. Keep both central outputs visible. -/
def middle (W : F → F → Matrix (V × H) (U × K) ℂ) :
    Matrix ((H × K) × (F × F)) (V × U) ℂ :=
  of fun p x ↦ W p.2.1 p.2.2 (x.1, p.1.1) (x.2, p.1.2)

/-- Product form of a complete branch after absorbing the central pair. -/
def branch (T : Matrix ((Z × K) × G) (V × G) ℂ)
    (S : Matrix ((Z × H) × G) (U × G) ℂ)
    (W : F → F → Matrix (V × H) (U × K) ℂ) :
    Matrix (Output Z H K G F) (Input V U G) ℂ :=
  (T ⊗ₖ S) ⊗ₖ middle W

variable [Fintype U] [Fintype V] [Fintype H] [Fintype K] [Fintype G]
  [Fintype F] [Fintype Z] [DecidableEq G] [DecidableEq K] [DecidableEq H]

/-- Move the spectator through the two returned arm coordinates. -/
def move : (V × G) × H ≃ (V × H) × G where
  toFun i := ((i.1.1, i.2), i.1.2)
  invFun i := ((i.1.1, i.2), i.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The direct borrowed link is an identity passing the middle matrix. -/
def lift (B : Matrix (V × H) (U × K) ℂ) (G : Type) [DecidableEq G] :
    Matrix ((V × G) × H) ((U × G) × K) ℂ :=
  (B ⊗ₖ (1 : Matrix G G ℂ)).submatrix move move

/-- Exact matrix action with the spectator identities exposed. -/
def matrix (T : Matrix ((Z × K) × G) (V × G) ℂ)
    (S : Matrix ((Z × H) × G) (U × G) ℂ)
    (B : Matrix (V × H) (U × K) ℂ) :
    Matrix (Row Z H K G) (Row Z H K G) ℂ :=
  (T ⊗ₖ (1 : Matrix H H ℂ)) * lift B G *
    (S ⊗ₖ (1 : Matrix K K ℂ))ᵀ.submatrix id flip

omit [Fintype U] [Fintype K] [Fintype Z] [DecidableEq K] in
private theorem first_mul (T : Matrix ((Z × K) × G) (V × G) ℂ)
    (B : Matrix (V × H) (U × K) ℂ) (a : Row Z H K G) (x : U × G) (k : K) :
    ((T ⊗ₖ (1 : Matrix H H ℂ)) * lift B G) a (x, k) =
      ∑ v, T a.1 (v, x.2) * B (v, a.2) (x.1, k) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_eq_single_of_mem x.2 (mem_univ _)]
  · rw [sum_eq_single_of_mem a.2 (mem_univ _)]
    · simp [lift, move]
    intro h _ hn
    simp [Ne.symm hn]
  intro g _ hn
  simp [lift, move, hn]

omit [Fintype F] [Fintype Z] in
theorem bent (T : Matrix ((Z × K) × G) (V × G) ℂ)
    (S : Matrix ((Z × H) × G) (U × G) ℂ)
    (W : F → F → Matrix (V × H) (U × K) ℂ) (i j : F) (a b : Row Z H K G) :
    (branch T S W *ᵥ packet start) (view ((i, j), a, b)) = matrix T S (W i j) a b := by
  rw [apply_packet, Fintype.sum_prod_type, matrix, Matrix.mul_apply,
    Fintype.sum_prod_type (α₁ := U × G) (α₂ := K), sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_eq_single_of_mem (flip b).2 (mem_univ _)]
  · rw [first_mul]
    simp only [submatrix_apply, transpose_apply, kroneckerMap_apply, id_eq, one_apply_eq,
      mul_one, Finset.sum_mul]
    refine sum_congr rfl fun v _ ↦ ?_
    change T a.1 (v, x.2) * S (flip b).1 x * W i j (v, a.2) (x.1, (flip b).2) =
      T a.1 (v, x.2) * W i j (v, a.2) (x.1, (flip b).2) * S (flip b).1 x
    exact mul_right_comm _ _ _
  intro k _ hk
  simp [Ne.symm hk]

section Norms

variable {P Q M N : Type} [Fintype P] [Fintype Q] [Fintype M] [Fintype N]

theorem norm_submatrix (A : Matrix P Q ℂ) (x : M ≃ P) (y : N ≃ Q) :
    frobeniusNormSq (A.submatrix x y) = frobeniusNormSq A := by
  simp only [frobeniusNormSq_eq_sum_norm_sq, submatrix_apply]
  rw [← x.sum_comp (fun i ↦ ∑ j, ‖A i j‖ ^ 2)]
  exact sum_congr rfl (fun i _ ↦ y.sum_comp (fun j ↦ ‖A (x i) j‖ ^ 2))

theorem norm_pair (A : Matrix P Q ℂ) (B : Matrix M N ℂ) :
    frobeniusNormSq (A ⊗ₖ B) = frobeniusNormSq A * frobeniusNormSq B := by
  simp only [frobeniusNormSq_eq_sum_norm_sq]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, norm_mul, mul_pow,
    Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]

theorem norm_one (P : Type) [Fintype P] [DecidableEq P] :
    frobeniusNormSq (1 : Matrix P P ℂ) = Fintype.card P := by
  rw [frobenius_gram, conjTranspose_one, one_mul, trace_one, Complex.natCast_re]

theorem norm_transpose (A : Matrix P Q ℂ) :
    frobeniusNormSq Aᵀ = frobeniusNormSq A := by
  simp only [frobeniusNormSq_eq_sum_norm_sq, transpose_apply]
  rw [sum_comm]

omit [DecidableEq G] [DecidableEq K] [DecidableEq H] in
private theorem norm_middle (W : F → F → Matrix (V × H) (U × K) ℂ) :
    frobeniusNormSq (middle W) = ∑ i, ∑ j, frobeniusNormSq (W i j) := by
  let p : ((H × K) × (F × F)) × (V × U) ≃ (F × F) × (V × H) × (U × K) :=
    { toFun i := (i.1.2, (i.2.1, i.1.1.1), (i.2.2, i.1.1.2))
      invFun y := (((y.2.1.2, y.2.2.2), y.1), (y.2.1.1, y.2.2.1))
      left_inv _ := rfl
      right_inv _ := rfl }
  let g (y : (F × F) × (V × H) × (U × K)) := ‖W y.1.1 y.1.2 y.2.1 y.2.2‖ ^ 2
  have h := p.sum_comp g
  simp only [frobeniusNormSq_eq_sum_norm_sq, Fintype.sum_prod_type] at h ⊢
  exact h

end Norms

section Matrices

variable {N : ℕ} (p : Fin N ≃ Row Z H K G) (q : Fin N ≃ (V × G) × H)
  (s : Fin N ≃ (U × G) × K)
  (T : Matrix ((Z × K) × G) (V × G) ℂ)
  (S : Matrix ((Z × H) × G) (U × G) ℂ)
  (W : F → F → Matrix (V × H) (U × K) ℂ)

/-- Receiver extended by the source returns. -/
def receiver : Matrix (Fin N) (Fin N) ℂ :=
  (T ⊗ₖ (1 : Matrix H H ℂ)).submatrix p q

/-- Transposed source extended by the receiver returns. -/
def sender : Matrix (Fin N) (Fin N) ℂ :=
  ((S ⊗ₖ (1 : Matrix K K ℂ))ᵀ.submatrix id flip).submatrix s p

/-- Middle operator extended by the direct pair. -/
def interior (i j : F) : Matrix (Fin N) (Fin N) ℂ :=
  (lift (W i j) G).submatrix q s

omit [Fintype F] [Fintype Z] in
theorem product (i j : F) :
    receiver p q T * interior q s W i j * sender p s S =
      (matrix T S (W i j)).submatrix p p := by
  unfold receiver interior sender matrix
  rw [submatrix_mul_equiv, submatrix_mul_equiv]

theorem accounting :
    mass (receiver p q T) * (∑ i, ∑ j, mass (interior q s W i j)) * mass (sender p s S) =
      (Fintype.card H * Fintype.card K * Fintype.card G : ℝ) *
      frobeniusNormSq (branch T S W) := by
  have he : ((S ⊗ₖ (1 : Matrix K K ℂ))ᵀ.submatrix id flip).frobeniusNormSq =
      (S ⊗ₖ (1 : Matrix K K ℂ)).frobeniusNormSq :=
    (norm_submatrix _ (Equiv.refl _) flip).trans (norm_transpose _)
  have hf (A : Matrix (Fin N) (Fin N) ℂ) : mass A = frobeniusNormSq A :=
    (frobenius_gram A).symm
  simp only [hf, receiver, interior, sender, norm_submatrix, he, lift, branch,
    norm_pair, norm_one, norm_middle, ← Finset.sum_mul]
  ring

omit [Fintype F] in
private theorem total (i j : F) :
    mass (receiver p q T * interior q s W i j * sender p s S) =
      ∑ a, ∑ b, ‖(branch T S W *ᵥ packet start) (view ((i, j), a, b))‖ ^ 2 := by
  rw [product]
  unfold mass
  rw [← frobenius_gram, norm_submatrix, frobeniusNormSq_eq_sum_norm_sq]
  simp only [bent]

private theorem output :
    (∑ i, ∑ j, mass (receiver p q T * interior q s W i j * sender p s S)) =
      (star (branch T S W *ᵥ packet start) ⬝ᵥ (branch T S W *ᵥ packet start)).re := by
  let x := branch T S W *ᵥ packet start
  have he : (star x ⬝ᵥ x).re = ∑ y, ‖x y‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
      mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [he, ← view.sum_comp (fun y ↦ ‖x y‖ ^ 2)]
  conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [total]
  conv_rhs => rw [Fintype.sum_prod_type]

private theorem overlap :
    (receiver p q T * (∑ i, interior q s W i i) * sender p s S).trace =
    star (packet finish) ⬝ᵥ (branch T S W *ᵥ packet start) := by
  rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum, read_packet, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [product, trace_submatrix_equiv, Matrix.trace]
  exact sum_congr rfl fun a _ ↦ (bent T S W i i a a).symm

end Matrices

section Scores

variable {P Q A B : Type} [Fintype P] [Fintype Q] [Fintype A] [Fintype B]

/-- Projector onto the uniform superposition, normalized when the
label type is nonempty. -/
def density (x : P ↪ A) : Matrix A A ℂ :=
  (Fintype.card P : ℂ)⁻¹ • vecMulVec (packet x) (star (packet x))

theorem density_trace [Nonempty P] (x : P ↪ A) : (density x).trace = 1 := by
  rw [density, trace_smul, trace_vecMulVec, dotProduct_comm, packet_norm x.injective,
    smul_eq_mul, inv_mul_cancel₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

open scoped ComplexOrder in
omit [Fintype A] in
theorem density_pos (x : P ↪ A) : (density x).PosSemidef := by
  apply (posSemidef_vecMulVec_self_star _).smul
  exact inv_nonneg.mpr (Nat.cast_nonneg _)

theorem density_self [Nonempty P] (x : P ↪ A) : density x * density x = density x := by
  rw [density, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
    packet_norm x.injective, vecMulVec_smul, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀, mul_one]
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

variable [Fintype J] {M : J → Matrix B A ℂ}

private theorem weighted_score [Nonempty P] [Nonempty Q] (x : P ↪ A) (y : Q ↪ B)
    (M : J → Matrix B A ℂ) :
    (Fintype.card P * Fintype.card Q : ℝ) *
      (density y * Kraus.map M (density x)).trace.re =
      ∑ j, Complex.normSq (star (packet y) ⬝ᵥ M j *ᵥ packet x) := by
  let X := vecMulVec (packet x) (star (packet x))
  let Y := vecMulVec (packet y) (star (packet y))
  have h : (Y * Kraus.map M X).trace.re =
      ∑ j, Complex.normSq (star (packet y) ⬝ᵥ M j *ᵥ packet x) := by
    simp only [X, Y, Kraus.map, mul_vecMulVec_mul_conjTranspose, Matrix.mul_sum, trace_sum,
      Complex.re_sum, trace_vecMulVec_mul_vecMulVec, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← h]
  have h₁ : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h₂ : (Fintype.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  change _ * ( ( (Fintype.card Q : ℂ)⁻¹ • Y) *
    Kraus.mapLM M ((Fintype.card P : ℂ)⁻¹ • X)).trace.re = _
  rw [map_smul, Kraus.mapLM_apply, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  field_simp

theorem sum_frob [DecidableEq A] (ht : Kraus.IsTP M) :
    ∑ j, frobeniusNormSq (M j) = (Fintype.card A : ℝ) := by
  unfold Kraus.IsTP at ht
  simp_rw [frobenius_gram]
  rw [← Complex.re_sum, ← trace_sum, ht, trace_one, Complex.natCast_re]

private theorem sum_mass [DecidableEq A] (x : P ↪ A) (ht : Kraus.IsTP M) :
    ∑ j, (star (M j *ᵥ packet x) ⬝ᵥ (M j *ᵥ packet x)).re = (Fintype.card P : ℝ) := by
  have he := Kraus.trace_map_of_isTP _ ht (vecMulVec (packet x) (star (packet x)))
  rw [trace_vecMulVec, dotProduct_comm, packet_norm x.injective] at he
  have hh := congrArg Complex.re he
  simp only [Kraus.map, mul_vecMulVec_mul_conjTranspose, trace_sum, trace_vecMulVec,
    Complex.re_sum, Complex.natCast_re] at hh
  simpa only [dotProduct_comm (star _)] using hh

end Scores

section Principle

private theorem normalize {n f i h b x : ℝ} (hi : 0 < i) (hf : 0 < f) (hn : 0 < n)
    (he : h * i = n ^ 2)
    (hs : (i * (f * n) * x) ^ 3 ≤ f ^ 3 * (b * n) * (h * i ^ 2) * i ^ 2) :
    x ^ 3 ≤ b := by
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos hi (mul_pos hf hn)) 3)
  rw [← mul_pow]
  refine hs.trans_eq ?_
  calc
    _ = f ^ 3 * b * n * (h * i) * i ^ 3 := by ring
    _ = _ := by rw [he]; ring

variable [Fintype J] [DecidableEq U] [DecidableEq V]
  [Nonempty U] [Nonempty V] [Nonempty G] [Nonempty F]
  {N r : ℕ} {X Y L R : Type}
  [Finite X] [Finite Y] [Finite L] [Finite R]

omit [DecidableEq U] [DecidableEq V] [DecidableEq G] [DecidableEq K] [DecidableEq H]
    [Nonempty V] [Nonempty U] [Nonempty G] in
theorem balance (q : Fin N ≃ (V × G) × H) (s : Fin N ≃ (U × G) × K) :
    (Fintype.card H * Fintype.card K * Fintype.card G : ℝ) *
      Fintype.card (V × U × G) = (N : ℝ) ^ 2 ∧
    (Fintype.card (Input V U G) : ℝ) = (Fintype.card (V × U × G) : ℝ) ^ 2 := by
  let I := (Fintype.card (V × U × G) : ℝ)
  let H' := (Fintype.card H * Fintype.card K * Fintype.card G : ℝ)
  have he : H' * I = (N : ℝ) ^ 2 := by
    have hq : (Fintype.card ((V × G) × H) : ℝ) = N :=
      by exact_mod_cast (Fintype.card_congr q).symm.trans (Fintype.card_fin N)
    have hs : (Fintype.card ((U × G) × K) : ℝ) = N :=
      by exact_mod_cast (Fintype.card_congr s).symm.trans (Fintype.card_fin N)
    conv_rhs => rw [sq]; lhs; rw [← hq]
    conv_rhs => rhs; rw [← hs]
    simp only [I, H', Fintype.card_prod, Nat.cast_mul]
    ring
  have hi : (Fintype.card (Input V U G) : ℝ) = I ^ 2 := by
    simp only [I, Input, Fintype.card_prod, Nat.cast_mul]
    ring
  exact ⟨he, hi⟩

omit [DecidableEq K] [DecidableEq H] in
/-- With all returned arms and the direct pair accounted for, a
trace norm bound on the enlarged interior matrices bounds the
cube of the actual normalized joint overlap. -/
theorem principle (p : Fin N ≃ Row Z H K G) (q : Fin N ≃ (V × G) × H)
    (s : Fin N ≃ (U × G) × K) (e : Fin N ≃ X × Y) (f : Fin N ≃ L × R)
    (hN : 0 < N) {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ M, Length e f r M → traceNorm M ^ 2 ≤ b * N * mass M)
    (T : J → Matrix ((Z × K) × G) (V × G) ℂ)
    (S : J → Matrix ((Z × H) × G) (U × G) ℂ)
    (W : J → F → F → Matrix (V × H) (U × K) ℂ)
    (h : ∀ j, (acrossBond e f (interior q s (W j))).rank ≤ r * Fintype.card F)
    (ht : Kraus.IsTP (fun j ↦ branch (T j) (S j) (W j))) :
    (density finish *
      Kraus.map (fun j ↦ branch (T j) (S j) (W j)) (density start)).trace.re ^ 3 ≤ b := by
  classical
  have hj : Fintype.card (Row Z H K G) = N :=
    (Fintype.card_congr p).symm.trans (Fintype.card_fin N)
  let _ : Nonempty (Row Z H K G) := ⟨p ⟨0, hN⟩⟩
  obtain ⟨he, hi⟩ := balance q s
  have hx := returned_overlap e f (mul_nonneg hb (Nat.cast_nonneg N)) bound
    (fun j ↦ receiver p q (T j)) (fun j ↦ sender p s (S j))
    (fun j ↦ interior q s (W j)) h
  simp_rw [overlap, accounting, output] at hx
  rw [← Finset.mul_sum, sum_frob ht, sum_mass start ht, hi,
    ← weighted_score start finish (fun j ↦ branch (T j) (S j) (W j)),
    Fintype.card_prod F (Row Z H K G), hj, Nat.cast_mul] at hx
  exact normalize (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr hN) he hx

end Principle

section Embedding

private theorem tensor_inclusion {A B C D : Type} [DecidableEq C] [DecidableEq D]
    (i : A ↪ C) (j : B ↪ D) :
    basisInclusion i ⊗ₖ basisInclusion j = basisInclusion (i.prodMap j) := by
  ext ⟨c, d⟩ ⟨a, b⟩
  simp only [basisInclusion, kronecker_apply, submatrix_apply, id_eq, Matrix.one_apply,
    Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map_apply, Prod.mk.injEq]
  by_cases h : c = i a <;> simp [h]

open scoped Classical in
omit [DecidableEq G] [DecidableEq H] [DecidableEq K] in
private theorem packet_finish (x : Output Z H K G F) :
    packet finish x =
      @ite ℂ ((view.symm x).1.1 = (view.symm x).1.2 ∧ (view.symm x).2.1 = (view.symm x).2.2)
        (Classical.propDecidable _) 1 0 := by
  classical
  obtain ⟨⟨⟨i,j⟩,u,v⟩, rfl⟩ := view.surjective x
  rw [Equiv.symm_apply_apply]
  by_cases h : i = j ∧ u = v
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact packet_at finish.injective (i,u)
  rw [ite_eq_right h]
  apply sum_eq_zero
  rintro ⟨a,b⟩ _
  apply ite_eq_right
  intro he
  simp only [finish, Function.Embedding.coeFn_mk, view.injective.eq_iff,
    Prod.mk.injEq] at he
  exact h ⟨he.1.1.symm.trans he.1.2, he.2.1.symm.trans he.2.2⟩

variable {D : Type} [Fintype D] [DecidableEq D] [DecidableEq F]

private abbrev endpoint (W : Type) (a : Z ↪ D) :
    (Z × W) × G ↪ (D × W) × G :=
  (a.prodMap (.refl _)).prodMap (.refl _)

private abbrev inclusion (a : Z ↪ D) :
    Output Z H K G F ↪ Output D H K G F :=
  ((endpoint K a).prodMap (endpoint H a)).prodMap (.refl _)

omit [DecidableEq D] [DecidableEq F] [DecidableEq G] [DecidableEq H] [DecidableEq K] in
private theorem packet_inclusion (a : Z ↪ D) (x : Output Z H K G F) :
    packet finish (inclusion a x) = packet finish x := by
  classical
  rw [packet_finish, packet_finish]
  have h : (view.symm (inclusion a x)).2.1 = (view.symm (inclusion a x)).2.2 ↔
      (view.symm x).2.1 = (view.symm x).2.2 := by
    change (((a x.1.1.1.1, x.1.1.1.2), x.1.1.2), x.2.1.1) =
      (((a x.1.2.1.1, x.2.1.2), x.1.2.2), x.1.2.1.2) ↔
      (((x.1.1.1.1, x.1.1.1.2), x.1.1.2), x.2.1.1) =
      (((x.1.2.1.1, x.2.1.2), x.1.2.2), x.1.2.1.2)
    simp only [Prod.mk.injEq, a.injective.eq_iff]
  exact @ite_cond_congr ℂ _ _ (Classical.propDecidable _) (Classical.propDecidable _)
    _ _ (propext (and_congr Iff.rfl h))

private theorem test_inclusion [Nonempty Z] (a : Z ↪ D) :
    let M := basisInclusion (inclusion (H := H) (K := K) (G := G) (F := F) a)
    Mᴴ * density finish * M =
      (((Fintype.card Z : ℝ) / Fintype.card D : ℝ) : ℂ) • density finish := by
  ext x y
  rw [mul_basisInclusion_apply, conjTranspose_basisInclusion_mul_apply]
  simp only [density, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
    packet_inclusion, Row, Fintype.card_prod, Nat.cast_mul, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_natCast]
  have hz : (Fintype.card Z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [_root_.mul_inv_rev, div_eq_mul_inv]
  field_simp

variable [Fintype J] [DecidableEq U] [DecidableEq V]
  [Nonempty U] [Nonempty V] [Nonempty G] [Nonempty F] [Nonempty Z]
  {N r : ℕ} {X Y L R : Type}
  [Finite X] [Finite Y] [Finite L] [Finite R]

omit [DecidableEq H] [DecidableEq K] [DecidableEq F] [DecidableEq D] in
/-- Both terminal letters may be included in a larger alphabet.
The relative dimension multiplies the joint overlap, independently
of the sizes of the recovered pairs. -/
theorem smaller (p : Fin N ≃ Row D H K G) (q : Fin N ≃ (V × G) × H)
    (s : Fin N ≃ (U × G) × K) (e : Fin N ≃ X × Y) (f : Fin N ≃ L × R)
    (hN : 0 < N) {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ M, Length e f r M → traceNorm M ^ 2 ≤ b * N * mass M)
    (a : Z ↪ D) (T : J → Matrix ((Z × K) × G) (V × G) ℂ)
    (S : J → Matrix ((Z × H) × G) (U × G) ℂ)
    (W : J → F → F → Matrix (V × H) (U × K) ℂ)
    (h : ∀ j, (acrossBond e f (interior q s (W j))).rank ≤ r * Fintype.card F)
    (ht : Kraus.IsTP (fun j ↦ branch (T j) (S j) (W j))) :
    ((Fintype.card Z : ℝ) / Fintype.card D * (density finish *
      Kraus.map (fun j ↦ branch (T j) (S j) (W j)) (density start)).trace.re) ^ 3 ≤ b := by
  classical
  let M := basisInclusion (inclusion (H := H) (K := K) (G := G) (F := F) a)
  let A := basisInclusion (endpoint (G := G) K a)
  let C := basisInclusion (endpoint (G := G) H a)
  let K' := fun j ↦ branch (T j) (S j) (W j)
  let _ : DecidableEq (Output Z H K G F) := Classical.typeDecidableEq _
  have hi : Mᴴ * M = 1 := basisInclusion_isIsometry _
  have he : M = (A ⊗ₖ C) ⊗ₖ 1 := by
    have Hid : (1 : Matrix ((H × K) × F × F) _ ℂ) =
        basisInclusion (Function.Embedding.refl _) := rfl
    rw [Hid]
    unfold A C
    rw [tensor_inclusion, tensor_inclusion]
  have hj : (fun j ↦ branch (A * T j) (C * S j) (W j)) = fun j ↦ M * K' j := by
    funext j
    unfold K'
    rw [he, branch, branch, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul]
  have ht' : Kraus.IsTP (fun j ↦ branch (A * T j) (C * S j) (W j)) := by
    rw [hj]
    unfold Kraus.IsTP
    simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ M, hi, Matrix.one_mul]
    exact ht
  have hx := principle p q s e f hN hb bound (fun j ↦ A * T j) (fun j ↦ C * S j) W h ht'
  have hm : Kraus.map (fun j ↦ M * K' j) (density start) =
      M * Kraus.map K' (density start) * Mᴴ := by
    simp only [Kraus.map, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
  have hc : Mᴴ * density finish * M =
      (((Fintype.card Z : ℝ) / Fintype.card D : ℝ) : ℂ) • density finish := test_inclusion a
  rw [hj, hm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm _ Mᴴ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.smul_mul, trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul] at hx
  exact hx

end Embedding

section Cut

variable [DecidableEq F] [DecidableEq Z]

private def terminal (P : Matrix ((Z × K) × G) ((Z × K) × G) ℂ) :
    Matrix (Output Z H K G F) (Output Z H K G F) ℂ :=
  (P ⊗ₖ 1) ⊗ₖ 1

omit [Fintype F] [Fintype H] [Fintype K] [Fintype G] [Fintype Z] in
private theorem terminal_entry (P : Matrix ((Z × K) × G) ((Z × K) × G) ℂ)
    (x y : F × Row Z H K G) (h : x ≠ y) :
    terminal P (finish x) (finish y) = 0 := by
  have hn : ¬ ((x.2.1.1.1 = y.2.1.1.1 ∧ x.2.2 = y.2.2) ∧ x.2.1.2 = y.2.1.2) ∨
      ¬ ((x.2.2 = y.2.2 ∧ x.2.1.1.2 = y.2.1.1.2) ∧ x.1 = y.1 ∧ x.1 = y.1) := by
    simp only [ne_eq, Prod.ext_iff] at h
    tauto
  simp only [terminal, kroneckerMap_apply, finish, view, flip,
    Function.Embedding.coeFn_mk, Equiv.coe_fn_mk, Matrix.one_apply, Prod.mk.injEq]
  rcases hn with h | h <;> simp only [ite_eq_right h, mul_zero, zero_mul]

private theorem terminal_trace (P : Matrix ((Z × K) × G) ((Z × K) × G) ℂ) :
    star (packet finish) ⬝ᵥ (terminal (F := F) (H := H) P *ᵥ packet finish) =
      (Fintype.card F * Fintype.card H : ℂ) * P.trace := by
  rw [read_packet]
  have he (x : F × Row Z H K G) :
      (terminal P *ᵥ packet finish) (finish x) = P x.2.1 x.2.1 := by
    rw [apply_packet, sum_eq_single_of_mem x (mem_univ _)]
    · simp only [terminal, kroneckerMap_apply, one_apply_eq, mul_one]
      rfl
    exact fun y _ hy ↦ terminal_entry P x y (Ne.symm hy)
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp only [Row, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, mul_assoc]
  simp only [trace, diag_apply, Fintype.sum_prod_type]

omit [DecidableEq G] [DecidableEq K] [DecidableEq H] [DecidableEq F] [DecidableEq Z] in
private theorem proj_bound {A : Type} [Fintype A] {P : Matrix A A ℂ}
    (hh : Pᴴ = P) (hi : P * P = P)
    (x y : A → ℂ) (hy : P *ᵥ y = y) :
    Complex.normSq (star x ⬝ᵥ y) ≤
      (star x ⬝ᵥ P *ᵥ x).re * (star y ⬝ᵥ y).re := by
  have hc := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 (P *ᵥ x) : EuclideanSpace ℂ A)
    (WithLp.toLp 2 y)
  have h := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_mulVec_dotProduct, hh, hy,
    mul_pow, EuclideanSpace.norm_toLp_sq_eq_re, EuclideanSpace.norm_toLp_sq_eq_re,
    star_mulVec_dotProduct, mulVec_mulVec, hh, hi] at h
  rwa [Complex.normSq_eq_norm_sq]

omit [DecidableEq K] [DecidableEq G] [DecidableEq H] [DecidableEq F] [DecidableEq Z] in
private theorem one_cut (T : Matrix ((Z × K) × G) (V × G) ℂ)
    (S : Matrix ((Z × H) × G) (U × G) ℂ) (W : F → F → Matrix (V × H) (U × K) ℂ) :
    let y := branch T S W *ᵥ packet start
    Complex.normSq (star (packet finish) ⬝ᵥ y) ≤
      (Fintype.card F * Fintype.card H * Fintype.card (V × G) : ℝ) * (star y ⬝ᵥ y).re := by
  classical
  let y := branch T S W *ᵥ packet start
  let P := (isHermitian_mul_conjTranspose_self T).supportProj
  let Q := terminal (H := H) (F := F) P
  have hp : P.IsHermitian := (isHermitian_mul_conjTranspose_self T).supportProj_isHermitian
  have hi : P * P = P := (isHermitian_mul_conjTranspose_self T).supportProj_idem
  have ht : P * T = T := supportProj_mul_conjTranspose_mul_self T
  have h₁ : Qᴴ = Q := by
    simp only [Q, terminal, conjTranspose_kronecker, conjTranspose_one, hp.eq]
  have h₂ : Q * Q = Q := by
    simp only [Q, terminal, ← mul_kronecker_mul, Matrix.one_mul, hi]
  have h₃ : Q *ᵥ y = y := by
    simp only [Q, terminal, y, branch, mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul, ht]
  have h := proj_bound h₁ h₂ (packet finish) y h₃
  unfold Q at h
  rw [terminal_trace, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← hp.rank_eq_trace_re_of_idem hi] at h
  have hr : P.rank ≤ Fintype.card (V × G) := by
    rw [show P.rank = (T * Tᴴ).rank from (isHermitian_mul_conjTranspose_self T).supportProj_rank]
    exact (rank_mul_le_left _ _).trans (rank_le_card_width _)
  have hn : 0 ≤ (star y ⬝ᵥ y).re := by
    rw [← EuclideanSpace.norm_toLp_sq_eq_re]
    exact sq_nonneg _
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hr) (by positivity)) hn)

variable [Nonempty F] [Nonempty H] [Nonempty K] [Nonempty G] [Nonempty Z]
  [Nonempty V] [Nonempty U] [Fintype J] [DecidableEq V] [DecidableEq U]

omit [DecidableEq H] [DecidableEq K] [DecidableEq F] [DecidableEq Z] in
/-- The receiver's input dimension bounds its output dimension
times joint overlap. This also covers alphabets larger than the
ordinary cut. -/
theorem terminal_cut (T : J → Matrix ((Z × K) × G) (V × G) ℂ)
    (S : J → Matrix ((Z × H) × G) (U × G) ℂ)
    (W : J → F → F → Matrix (V × H) (U × K) ℂ)
    (ht : Kraus.IsTP (fun j ↦ branch (T j) (S j) (W j))) :
    (Fintype.card Z * Fintype.card K : ℝ) * (density finish *
      Kraus.map (fun j ↦ branch (T j) (S j) (W j)) (density start)).trace.re ≤
      Fintype.card V := by
  have h := sum_le_sum (s := univ) fun j _ ↦ one_cut (T j) (S j) (W j)
  rw [← Finset.mul_sum, sum_mass start ht, ← weighted_score start finish] at h
  let M := (Fintype.card (V × U × G) * Fintype.card F *
    Fintype.card G * Fintype.card H : ℝ)
  have hh : 0 < M := by unfold M; positivity
  refine le_of_mul_le_mul_left ?_ hh
  unfold M
  simp only [Row, Fintype.card_prod, Nat.cast_mul] at h ⊢
  convert h using 1 <;> ring

end Cut

end QuantumInfo.Repeater.Borrowed
