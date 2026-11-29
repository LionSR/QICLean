/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.KrausMap.OrderedRectangular
import QICLean.Kraus.Word

/-!
# Ordered rectangular Kraus products

Successive Kraus matrices may have different input and output dimensions. Their ordered
matrix product and the corresponding ordered channel act on the actual endpoint spaces.
The transfer of the product equals the composition of the successive site transfers.

## References

* Wolf, *Quantum Channels & Operations*, Chapter 2, composition of Kraus representations.
-/

open Matrix
open scoped BigOperators

namespace Matrix

/-- Relabeling the input and output of a rectangular Kraus family by equal dimensions
preserves its channel property. No ambient-space extension is involved. -/
theorem isKrausCPTP_rectangularKrausMap_finCast {d a b a' b' : ℕ}
    (ha : a = a') (hb : b = b')
    (A : Fin d → Matrix (Fin a') (Fin b') ℂ)
    (hA : IsKrausCPTP (rectangularKrausMap A)) :
    IsKrausCPTP (rectangularKrausMap
      (fun i => (A i).submatrix (Fin.cast ha) (Fin.cast hb))) := by
  subst a'
  subst b'
  exact hA

end Matrix

namespace Kraus

namespace Chain

universe u v

/-- Ordered matrix product along a chain with site-dependent physical alphabets `α`
and bond basis types `β`. -/
def eval : {n : ℕ} → (α : ℕ → Type u) → (β : ℕ → Type v) →
    [∀ i, Fintype (β i)] → [∀ i, DecidableEq (β i)] →
    (∀ i : Fin n, α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ) →
    (∀ i : Fin n, α i.val) → Matrix (β 0) (β n) ℂ
  | 0, _, _, _, _, _, _ => 1
  | _n + 1, α, β, _, _, A, s =>
      A ⟨0, Nat.succ_pos _⟩ (s ⟨0, Nat.succ_pos _⟩) *
        eval (fun i => α (i + 1)) (fun i => β (i + 1))
          (fun i => A i.succ) (fun i => s i.succ)

/-- Evaluating an empty chain yields the identity matrix on `β 0`. -/
@[simp] theorem eval_zero (α : ℕ → Type u) (β : ℕ → Type v)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (A : ∀ i : Fin 0, α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ)
    (s : ∀ i : Fin 0, α i.val) :
    eval α β A s = 1 := rfl

/-- Evaluating a nonempty chain peels off the leftmost site matrix. -/
@[simp] theorem eval_succ {n : ℕ} (α : ℕ → Type u) (β : ℕ → Type v)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (A : ∀ i : Fin (n + 1), α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ)
    (s : ∀ i : Fin (n + 1), α i.val) :
    eval α β A s =
      A ⟨0, Nat.succ_pos _⟩ (s ⟨0, Nat.succ_pos _⟩) *
        eval (fun i => α (i + 1)) (fun i => β (i + 1))
          (fun i => A i.succ) (fun i => s i.succ) := rfl

/-- For constant physical and bond bases and a constant Kraus family, chain evaluation
agrees with `Kraus.evalWord` on `List.ofFn s`. -/
theorem eval_const_eq_evalWord {n : ℕ} {α : Type u} {β : Type v}
    [Fintype β] [DecidableEq β]
    (A : α → Matrix β β ℂ) (s : Fin n → α) :
    eval (fun _ => α) (fun _ => β) (fun _ => A) s = Kraus.evalWord A (List.ofFn s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eval_succ, List.ofFn_succ, Kraus.evalWord_cons, ih]
    rfl

/-- Two chains whose selected site matrices agree at every site evaluate to the same matrix. -/
theorem eval_congr {n : ℕ} (α : ℕ → Type u) (β : ℕ → Type v)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {A B : ∀ i : Fin n, α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ}
    {s t : ∀ i : Fin n, α i.val}
    (h : ∀ i : Fin n, A i (s i) = B i (t i)) :
    eval α β A s = eval α β B t := by
  induction n generalizing α β with
  | zero => rfl
  | succ n ih =>
    rw [eval_succ, eval_succ, h ⟨0, Nat.succ_pos _⟩,
      ih (fun i => α (i + 1)) (fun i => β (i + 1)) (fun i => h i.succ)]

/-- Scaling each site matrix by `c i` scales the chain product by `∏ i, c i`. -/
theorem eval_smul {n : ℕ} (α : ℕ → Type u) (β : ℕ → Type v)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (c : Fin n → ℂ)
    (A : ∀ i : Fin n, α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ)
    (s : ∀ i : Fin n, α i.val) :
    eval α β (fun i x => c i • A i x) s = (∏ i, c i) • eval α β A s := by
  induction n generalizing α β with
  | zero => simp
  | succ n ih =>
    rw [eval_succ, eval_succ, Matrix.smul_mul, Fin.prod_univ_succ, mul_smul]
    congr 1
    rw [← Matrix.mul_smul]
    congr 1
    exact ih (fun i => α (i + 1)) (fun i => β (i + 1)) (fun i => c i.succ)
      (fun i => A i.succ) (fun i => s i.succ)

/-- Ordered composition of the rectangular site transfer maps on arbitrary physical
and bond basis types. -/
noncomputable def transfer : {n : ℕ} → (α : ℕ → Type u) → (β : ℕ → Type v) →
    [∀ i, Fintype (α i)] → [∀ i, Fintype (β i)] →
    (∀ i : Fin n, α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ) →
    (Matrix (β n) (β n) ℂ →ₗ[ℂ] Matrix (β 0) (β 0) ℂ)
  | 0, _, _, _, _, _ => LinearMap.id
  | _n + 1, α, β, _, _, A =>
      (Matrix.rectangularKrausMap (A ⟨0, Nat.succ_pos _⟩)).comp
        (transfer (fun i => α (i + 1)) (fun i => β (i + 1)) (fun i => A i.succ))

/-- The ordered chain transfer map expands as a Kraus sum over all chain configurations. -/
theorem transfer_apply {n : ℕ} (α : ℕ → Type u) (β : ℕ → Type v)
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (A : ∀ i : Fin n, α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ)
    (X : Matrix (β n) (β n) ℂ) :
    transfer α β A X = ∑ s, eval α β A s * X * (eval α β A s)ᴴ := by
  induction n generalizing α β with
  | zero => simp [transfer, eval, Finset.univ_unique]
  | succ n ih =>
    rw [transfer, LinearMap.comp_apply, ih]
    simp only [map_sum, Matrix.rectangularKrausMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm, ← (Fin.consEquiv (fun i : Fin (n + 1) => α i.val)).sum_comp,
      Fintype.sum_prod_type]
    congr 1
    funext i
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [eval, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rfl

end Chain

/-- Ordered multiplication on the actual bond spaces of a rectangular chain. -/
def rectangularEval {d : ℕ} : {n : ℕ} → (b : ℕ → ℕ) →
    (∀ i : Fin n, Fin d → Matrix (Fin (b i.val)) (Fin (b (i.val + 1))) ℂ) →
    (Fin n → Fin d) → Matrix (Fin (b 0)) (Fin (b n)) ℂ
  | 0, _, _, _ => 1
  | _n + 1, b, A, s => A ⟨0, Nat.succ_pos _⟩ (s ⟨0, Nat.succ_pos _⟩) *
      rectangularEval (fun i => b (i + 1)) (fun i => A i.succ) (fun i => s i.succ)

/-- `rectangularEval` is the finite-index specialization of `Chain.eval`. -/
theorem rectangularEval_eq_chain_eval {d n : ℕ} (b : ℕ → ℕ)
    (A : ∀ i : Fin n, Fin d → Matrix (Fin (b i.val)) (Fin (b (i.val + 1))) ℂ)
    (s : Fin n → Fin d) :
    rectangularEval b A s = Chain.eval (fun _ => Fin d) (fun i => Fin (b i)) A s := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [rectangularEval, Chain.eval_succ, ih]

/-- The ordered composition of the actual rectangular transfer maps. -/
noncomputable def rectangularTransfer {d : ℕ} : {n : ℕ} → (b : ℕ → ℕ) →
    (∀ i : Fin n, Fin d → Matrix (Fin (b i.val)) (Fin (b (i.val + 1))) ℂ) →
    (Matrix (Fin (b n)) (Fin (b n)) ℂ →ₗ[ℂ]
      Matrix (Fin (b 0)) (Fin (b 0)) ℂ)
  | 0, _, _ => LinearMap.id
  | _n + 1, b, A => (Matrix.rectangularKrausMap (A ⟨0, Nat.succ_pos _⟩)).comp
      (rectangularTransfer (fun i => b (i + 1)) (fun i => A i.succ))

/-- `rectangularTransfer` is the finite-index specialization of `Chain.transfer`. -/
theorem rectangularTransfer_eq_chain_transfer {d n : ℕ} (b : ℕ → ℕ)
    (A : ∀ i : Fin n, Fin d → Matrix (Fin (b i.val)) (Fin (b (i.val + 1))) ℂ) :
    rectangularTransfer b A = Chain.transfer (fun _ => Fin d) (fun i => Fin (b i)) A := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [rectangularTransfer, Chain.transfer, ih]

/-- The actual rectangular product has exactly the ordered site transfer map. -/
theorem rectangularTransfer_apply {d n : ℕ} (b : ℕ → ℕ)
    (A : ∀ i : Fin n, Fin d → Matrix (Fin (b i.val)) (Fin (b (i.val + 1))) ℂ)
    (X : Matrix (Fin (b n)) (Fin (b n)) ℂ) :
    rectangularTransfer b A X = ∑ s, rectangularEval b A s * X * (rectangularEval b A s)ᴴ := by
  rw [rectangularTransfer_eq_chain_transfer, Chain.transfer_apply]
  simp_rw [rectangularEval_eq_chain_eval]

/-- The recursive rectangular Kraus transfer equals the ordered interval of the actual
site channels. This identifies two descriptions of the same finite composition. -/
theorem rectangularTransfer_eq_channelInterval {d n : ℕ} (b : ℕ → ℕ)
    (A : ∀ i : Fin n, Fin d → Matrix (Fin (b i.val)) (Fin (b (i.val + 1))) ℂ)
    (E : ∀ i, Matrix (Fin (b (i + 1))) (Fin (b (i + 1))) ℂ →ₗ[ℂ]
      Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (hE : ∀ i : Fin n, E i.val = Matrix.rectangularKrausMap (A i)) :
    rectangularTransfer b A = Matrix.channelInterval E 0 n (Nat.zero_le n) := by
  induction n generalizing b with
  | zero => simp [rectangularTransfer]
  | succ n ih =>
    have htail := ih (fun i => b (i + 1)) (fun i => A i.succ)
      (fun i => E (i + 1)) (fun i => hE i.succ)
    have hshift (m : ℕ) :
        Matrix.channelInterval (D := fun i => b (i + 1)) (fun i => E (i + 1))
          0 m (Nat.zero_le m) =
        Matrix.channelInterval E 1 (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) := by
      induction m with
      | zero => simp
      | succ m hm =>
        rw [Matrix.channelInterval_succ (D := fun i => b (i + 1))
          (fun i => E (i + 1)) (Nat.zero_le m), hm,
          Matrix.channelInterval_succ E (Nat.succ_le_succ (Nat.zero_le m))]
    rw [rectangularTransfer, htail, hshift n, ← hE ⟨0, Nat.succ_pos n⟩]
    exact Matrix.channelInterval_succ_left E (Nat.succ_le_succ (Nat.zero_le n))

end Kraus
