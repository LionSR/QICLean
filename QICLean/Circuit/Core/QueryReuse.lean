/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.Adversary
import QICLean.Analysis.Isometry.FramePerturbation

/-!
# Removing the catalyst with two public copies

A phase-query transducer with cost C gives, for each N > 0, a block encoding of
its target using N queries with operator error at most 2C/(N+C). The workspace is
the direct sum of *two* copies of the public space with the original private
space. To implement the next query, interpolate the Gram matrix of the public
state linearly in the number of queries already made.

The free unitaries depend on the entire problem and the query number.
There is no bound on the complexity of synthesizing these unitaries.

## References

* A. Belovs, S. Jeffery and D. Yolcu, Taming Quantum Time Complexity,
  arXiv:2311.15873, Theorem 3.2.
* B. Chen et al., Time-Dependent Hamiltonian Simulation with Optimal Query Complexity,
  arXiv:2608.06094, Lemma 4.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QuantumCircuit.Oracle

variable {ι α P κ : Type} [Fintype α] [DecidableEq α]
  [Fintype P] [DecidableEq P]

local notation "Str" => (ι → Bool)
local notation "Op" => Matrix α α ℂ

/-- The label none marks a row untouched by a phase query. -/
def phase (a : P → Option ι) (b : Str) : Matrix P P ℂ :=
  diagonal (fun p ↦ if (a p).any b then -1 else 1)

/-- A sequence of phase calls with fixed intervening unitaries. -/
inductive PhaseWord (a : P → Option ι) : ℕ → (Str → Matrix P P ℂ) → Prop
  | nil : PhaseWord a 0 (fun _ ↦ 1)
  | step {n W} (h : PhaseWord a n W)
      {S : Matrix P P ℂ} (hs : S ∈ unitary _) :
      PhaseWord a (n + 1) (fun b ↦ S * phase a b * W b)

omit [Fintype P] in
theorem phase_hermitian (a : P → Option ι) (b : Str) : (phase a b)ᴴ = phase a b := by
  ext i j
  by_cases hi : i = j
  · subst j
    simp [phase, apply_ite star]
  · simp [phase, hi, Ne.symm hi]

theorem phase_unitary (a : P → Option ι) (b : Str) : phase a b ∈ unitary _ := by
  have h := phase_hermitian a b
  have he : phase a b * phase a b = 1 := by
    unfold phase
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext p
    split <;> simp
  exact ⟨by rw [star_eq_conjTranspose, h, he], by rw [star_eq_conjTranspose, h, he]⟩

theorem PhaseWord.unitary {a : P → Option ι} {n : ℕ} {W : Str → Matrix P P ℂ}
    (h : PhaseWord a n W) (b : Str) : W b ∈ unitary _ := by
  induction h with
  | nil => exact one_mem _
  | step h hs ih => exact mul_mem (mul_mem hs (phase_unitary _ _)) ih

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Priv" => Matrix (ι × κ) α ℂ
local notation "Aux" => ((α ⊕ α) ⊕ (ι × κ))
local notation "Full" => Matrix Aux α ℂ

private def label : Aux → Option ι
  | .inl _ => none
  | .inr (i, _) => some i

private noncomputable def packet (m k : ℕ) (U : Op) (R : Priv) : Full :=
  fromRows (fromRows (Real.sqrt m • (1 : Op)) (Real.sqrt k • U)) R

private theorem phase_packet (m k : ℕ) (U : Op) (R : Priv) (b : Str) :
    phase label b * packet m k U R = packet m k U (signed b R) := by
  ext i j
  rw [phase, diagonal_mul]
  cases i with
  | inl x => simp [label, packet]
  | inr y => cases h : b y.1 <;> simp [label, packet, signed, h]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem packet_gram (m k : ℕ) (U V : Op) (R T : Priv) :
    (packet m k U R)ᴴ * packet m k V T =
      (m : ℝ) • (1 : Op) + (k : ℝ) • (Uᴴ * V) + Rᴴ * T := by
  simp only [packet, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows, conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    conjTranspose_one, Matrix.one_mul]

variable {S : Matrix (α ⊕ ι × κ) (α ⊕ ι × κ) ℂ} {U : (ι → Bool) → Matrix α α ℂ}
  {R : (ι → Bool) → Matrix (ι × κ) α ℂ} {C : ℝ}

private theorem packet_step (m k : ℕ) (hs : S ∈ unitary _)
    (h : ∀ b, S * fromRows 1 (signed b (R b)) = fromRows (U b) (R b)) :
    ∃ A ∈ unitary (Matrix Aux Aux ℂ), ∀ b,
      A * (phase label b * packet (m+1) k (U b) (R b)) = packet m (k+1) (U b) (R b) := by
  apply common_unitary
  intro b c
  have he : (fromRows (U b) (R b))ᴴ * fromRows (U c) (R c) =
      (fromRows (1 : Op) (signed b (R b)))ᴴ * fromRows (1 : Op) (signed c (R c)) := by
    rw [← h b, ← h c, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ,
      show Sᴴ * S = 1 from hs.1, Matrix.one_mul]
  simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_one, Matrix.one_mul] at he
  simp only [phase_packet, packet_gram, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  calc
    _ = (m : ℝ) • (1 : Op) + (k : ℝ) • ((U b)ᴴ * U c) +
        ((U b)ᴴ * U c + (R b)ᴴ * R c) := by abel
    _ = _ := by rw [he]; abel

private theorem packets (n : ℕ) (hs : S ∈ unitary _)
    (h : ∀ b, S * fromRows 1 (signed b (R b)) = fromRows (U b) (R b)) (k : ℕ) (hk : k ≤ n) :
    ∃ W : Str → Matrix Aux Aux ℂ, PhaseWord label k W ∧ ∀ b,
      W b * packet n 0 (U b) (R b) = packet (n-k) k (U b) (R b) := by
  induction k with
  | zero => exact ⟨_, .nil, fun b ↦ by rw [Matrix.one_mul, Nat.sub_zero]⟩
  | succ k ih =>
    obtain ⟨W,hW,hW'⟩ := ih (by omega)
    obtain ⟨A,hA,hA'⟩ := packet_step (n-(k+1)) k hs h
    refine ⟨_, hW.step hA, fun b ↦ ?_⟩
    rw [Matrix.mul_assoc, hW' b, show n - k = n - (k+1) + 1 by omega,
      Matrix.mul_assoc, hA' b]

omit [Fintype α] [DecidableEq α] in
private theorem gram_preserved {W : Matrix P P ℂ}
    (hw : Wᴴ * W = 1) (D E : Matrix P α ℂ) :
    (W * D)ᴴ * (W * E) = Dᴴ * E := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hw, Matrix.one_mul]

omit [Fintype α] in
/-- Exact shifted defect. The vectors F and J are the ideal output and input
isometries, and G is orthogonal to both. The shift t can be optimized even
when the private space is large. -/
theorem compression_defect {W : Matrix P P ℂ} {J F G : Matrix P α ℂ}
    (hw : W ∈ unitary _) (hj : J.IsIsometry) (hf : F.IsIsometry)
    (ho : Jᴴ * G = 0) (hp : Fᴴ * G = 0)
    (h : W * (J + G) = F + G) (t : ℝ) :
    1 - Fᴴ * W * J = (F - t • (F + G))ᴴ *
      ((F - t • (F + G)) - W * (J - t • (J + G))) := by
  have ht := gram_preserved (W := W) hw.1 (J + G) J
  have ho' := congrArg conjTranspose ho
  have hp' := congrArg conjTranspose hp
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at ho' hp'
  have ht' : (F + G)ᴴ * (F - W * J) = 0 := by
    rw [Matrix.mul_sub, ← h, ht, h, conjTranspose_add, conjTranspose_add, Matrix.add_mul,
      Matrix.add_mul, show Jᴴ * J = 1 from hj, show Fᴴ * F = 1 from hf,
      hp', ho', sub_self]
  rw [Matrix.mul_sub W, Matrix.mul_smul W, h, sub_sub_sub_cancel_right,
    conjTranspose_sub, Matrix.sub_mul, conjTranspose_smul, Matrix.smul_mul, ht',
    smul_zero, sub_zero, Matrix.mul_sub, show Fᴴ * F = 1 from hf, Matrix.mul_assoc]

omit [DecidableEq P] in
private theorem residual_norm {J G : Matrix P α ℂ}
    (hj : J.IsIsometry) (ho : Jᴴ * G = 0) (hg : ‖G‖ * ‖G‖ ≤ C) :
    ‖J - (1 + C)⁻¹ • (J + G)‖ ≤ Real.sqrt (C / (1 + C)) := by
  have hc : 0 ≤ C := le_trans (by positivity) hg
  let t := (1 + C)⁻¹
  have ho' := congrArg conjTranspose ho
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at ho'
  have he : J - t • (J + G) = (1 - t) • J - t • G := by
    rw [sub_smul, one_smul, smul_add, sub_sub]
  have ht : ((1 - t) • J - t • G)ᴴ * ((1 - t) • J - t • G) =
      ((1-t)*(1-t)) • (Jᴴ * J) + (t*t) • (Gᴴ * G) := by
    simp only [conjTranspose_sub, conjTranspose_smul, star_trivial,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ho, ho', smul_zero, sub_zero, zero_sub, smul_neg, sub_neg_eq_add]
  have hn : ‖J‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hj
  apply Real.le_sqrt_of_sq_le
  rw [he, pow_two, ← l2_opNorm_conjTranspose_mul_self, ht]
  calc
    _ ≤ _ := norm_add_le _ _
    _ = (1-t)*(1-t) * (‖J‖ * ‖J‖) + t*t * (‖G‖ * ‖G‖) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_self_nonneg _), abs_of_nonneg (mul_self_nonneg _),
        l2_opNorm_conjTranspose_mul_self, l2_opNorm_conjTranspose_mul_self]
    _ ≤ (1-t)*(1-t) * 1 + t*t * C := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) hn).trans hn) (mul_self_nonneg _))
        (mul_le_mul_of_nonneg_left hg (mul_self_nonneg _))
    _ = _ := by
      dsimp [t]
      field_simp
      ring

/-- A bound for the compressed block in terms of the private cost. -/
theorem compression_error {W : Matrix P P ℂ} {V : Matrix α α ℂ} {J K G : Matrix P α ℂ}
    (hw : W ∈ unitary _) (hv : V ∈ unitary _) (hj : J.IsIsometry) (hk : K.IsIsometry)
    (ho : Jᴴ * G = 0) (hp : Kᴴ * G = 0) (hg : ‖G‖ * ‖G‖ ≤ C)
    (h : W * (J + G) = K * V + G) :
    ‖Kᴴ * W * J - V‖ ≤ 2 * C / (1 + C) := by
  have hc : 0 ≤ C := le_trans (by positivity) hg
  have hf : (K * V).IsIsometry := by
    rw [IsIsometry, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ,
      show Kᴴ * K = 1 from hk, Matrix.one_mul]
    exact hv.1
  have hp' : (K * V)ᴴ * G = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, hp, Matrix.mul_zero]
  let L := K * V - (1 + C)⁻¹ • (K * V + G)
  let D := J - (1 + C)⁻¹ • (J + G)
  let r := Real.sqrt (C / (1 + C))
  have hl : ‖L‖ ≤ r := residual_norm hf hp' hg
  have hd : ‖D‖ ≤ r := residual_norm hj ho hg
  have hn : ‖W * D‖ ≤ r := (l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _)
      (l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (L := W) hw.1)).trans hd)
  calc
    _ = ‖Vᴴ * (V - Kᴴ * W * J)‖ := by
      rw [← star_eq_conjTranspose, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hv),
        norm_sub_rev]
    _ = ‖Lᴴ * (L - W * D)‖ := by
      rw [Matrix.mul_sub, show Vᴴ * V = 1 from hv.1, ← Matrix.mul_assoc Vᴴ,
        ← Matrix.mul_assoc Vᴴ, ← conjTranspose_mul,
        compression_defect hw hj hf ho hp' h (1 + C)⁻¹]
    _ ≤ ‖Lᴴ‖ * ‖L - W * D‖ := l2_opNorm_mul _ _
    _ ≤ r * (r + r) := by
      rw [l2_opNorm_conjTranspose]
      exact mul_le_mul hl ((norm_sub_le _ _).trans (add_le_add hl hn))
        (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [mul_add, show r * r = C / (1 + C) from Real.mul_self_sqrt (by positivity)]
      ring

/-- Every transducer acts unitarily on the public space. -/
theorem Transduces.unitary (h : Transduces S U C) (b : Str) : U b ∈ unitary _ := by
  obtain ⟨hs,R,hR⟩ := h
  have he := gram_preserved (W := S) hs.1
    (fromRows 1 (signed b (R b))) (fromRows 1 (signed b (R b)))
  have hd : (signed b (R b))ᴴ * signed b (R b) = (R b)ᴴ * R b := by
    ext x y
    simp only [Matrix.mul_apply, conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hb : b i.1 <;> simp [signed, hb]
  simp only [(hR b).2, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows, conjTranspose_one, Matrix.one_mul, hd, add_left_inj] at he
  exact Matrix.mem_unitaryGroup_iff'.2 he

private def first : Full := fromRows (fromRows 1 0) 0
private def second : Full := fromRows (fromRows 0 1) 0
private def priv (B : Priv) : Full := fromRows 0 B

omit [DecidableEq ι] [DecidableEq κ] in
private theorem endpoint (n : ℕ) (hn : 0 < n) (V : Op) (B : Priv)
    (W : Matrix Aux Aux ℂ) (h : W * packet n 0 V B = packet 0 n V B) :
    W * (first + (Real.sqrt n)⁻¹ • priv B) =
      second * V + (Real.sqrt n)⁻¹ • priv B := by
  have hs : Real.sqrt n ≠ 0 := by positivity
  have hs' : (↑(Real.sqrt n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hl : (Real.sqrt n)⁻¹ • packet n 0 V B = first + (Real.sqrt n)⁻¹ • priv B := by
    ext ((x|y)|z) j <;> simp [packet, first, priv, inv_mul_cancel_left₀ hs']
  have hr : (Real.sqrt n)⁻¹ • packet 0 n V B =
      second * V + (Real.sqrt n)⁻¹ • priv B := by
    ext ((x|y)|z) j <;> simp [packet, second, priv, fromRows_mul, inv_mul_cancel_left₀ hs']
  rw [← hl, ← hr, Matrix.mul_smul, h]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem priv_norm (n : ℕ) (B : Priv) (h : ‖B‖ * ‖B‖ ≤ C) :
    ‖(Real.sqrt n)⁻¹ • priv B‖ * ‖(Real.sqrt n)⁻¹ • priv B‖ ≤ C / n := by
  have he : (priv B)ᴴ * priv B = Bᴴ * B := by
    rw [priv, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_zero, Matrix.zero_mul, zero_add]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
    ← l2_opNorm_conjTranspose_mul_self, he, l2_opNorm_conjTranspose_mul_self, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **Two public copies suffice.** There are fixed input and output isometries
and a word of n queries giving operator error at most 2C/(n+C), with no
requirement to supply the catalyst. -/
theorem Transduces.reuse (h : Transduces S U C) (n : ℕ) (hn : 0 < n) :
    ∃ (a : Aux → Option ι) (J K : Full) (W : Str → Matrix Aux Aux ℂ),
      J.IsIsometry ∧ K.IsIsometry ∧ PhaseWord a n W ∧ ∀ b,
        ‖Kᴴ * W b * J - U b‖ ≤ 2 * C / (n + C) := by
  have hu := h.unitary
  obtain ⟨hs,R,hr⟩ := h
  obtain ⟨W,hW,hW'⟩ := packets n hs (fun b ↦ (hr b).2) n le_rfl
  have hj : (first (ι := ι) (α := α) (κ := κ)).IsIsometry := by
    simp [IsIsometry, first, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows]
  have hk : (second (ι := ι) (α := α) (κ := κ)).IsIsometry := by
    simp [IsIsometry, second, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows]
  refine ⟨label, first, second, W, hj, hk, hW, fun b ↦ ?_⟩
  have he := endpoint n hn (U b) (R b) (W b) (by simpa only [Nat.sub_self] using hW' b)
  have hc : 0 ≤ C := le_trans (by positivity) (hr b).1
  have he' : 2 * (C / n) / (1 + C / n) = 2 * C / (n + C) := by
    field_simp
  rw [← he']
  refine compression_error (hW.unitary b) (hu b) hj hk ?_ ?_ (priv_norm n _ (hr b).1) he <;>
    simp [Matrix.mul_smul, first, second, priv,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

end QuantumCircuit.Oracle
