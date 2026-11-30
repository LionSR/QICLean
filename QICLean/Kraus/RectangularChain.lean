/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Algebra.Matrix.MatrixReindex
import QICLean.Algebra.Word.OrderedProduct
import QICLean.Channel.KrausMap.OrderedRectangular
import QICLean.Kraus.Transfer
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

/-- Evaluating a nonempty chain peels off the rightmost site matrix. -/
theorem eval_succ' {n : ℕ} (α : ℕ → Type u) (β : ℕ → Type v)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (A : ∀ i : Fin (n + 1), α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ)
    (s : ∀ i : Fin (n + 1), α i.val) :
    eval α β A s =
      eval α β (fun i => A i.castSucc) (fun i => s i.castSucc) *
        A ⟨n, Nat.lt_succ_self n⟩ (s ⟨n, Nat.lt_succ_self n⟩) := by
  induction n generalizing α β with
  | zero =>
    rw [eval_succ, eval_zero, eval_zero, Matrix.mul_one, Matrix.one_mul]
  | succ n ih =>
    rw [eval_succ α β A s, eval_succ α β (fun i => A i.castSucc) (fun i => s i.castSucc),
      Matrix.mul_assoc]
    congr 1
    exact ih (fun i => α (i + 1)) (fun i => β (i + 1)) (fun i => A i.succ) (fun i => s i.succ)

/-- Splitting a chain of length `m + n` at position `m` factors the chain product. -/
theorem eval_add {m n : ℕ} (α : ℕ → Type u) (β : ℕ → Type v)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (A : ∀ i : Fin (m + n), α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ)
    (s : ∀ i : Fin (m + n), α i.val) :
    eval α β A s =
      eval α β (fun i => A (Fin.castAdd n i)) (fun i => s (Fin.castAdd n i)) *
        eval (fun i => α (m + i)) (fun i => β (m + i))
          (fun i => A (Fin.natAdd m i)) (fun i => s (Fin.natAdd m i)) := by
  induction n with
  | zero =>
    rw [eval_zero, Matrix.mul_one]
    exact eval_congr α β fun i => by rfl
  | succ n ih =>
    rw [eval_succ' (n := m + n) α β A s, ih (fun i => A i.castSucc) (fun i => s i.castSucc),
      Matrix.mul_assoc]
    congr 1
    rw [eval_succ' (fun i => α (m + i)) (fun i => β (m + i))
      (fun i => A (Fin.natAdd m i)) (fun i => s (Fin.natAdd m i))]
    rfl

/-- For a constant physical alphabet, evaluating on a concatenated configuration splits
the chain product at the concatenation boundary. -/
theorem eval_append {m n : ℕ} {α : Type u} (β : ℕ → Type v)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (A : ∀ i : Fin (m + n), α → Matrix (β i.val) (β (i.val + 1)) ℂ)
    (s₁ : Fin m → α) (s₂ : Fin n → α) :
    eval (fun _ => α) β A (Fin.append s₁ s₂) =
      eval (fun _ => α) β (fun i => A (Fin.castAdd n i)) s₁ *
        eval (fun _ => α) (fun i => β (m + i)) (fun i => A (Fin.natAdd m i)) s₂ := by
  rw [eval_add (fun _ => α) β A (Fin.append s₁ s₂)]
  congr 1
  · exact eval_congr (fun _ => α) β fun i => by rw [Fin.append_left]
  · exact eval_congr (fun _ => α) (fun i => β (m + i)) fun i => by rw [Fin.append_right]

/-- An entry of the chain product is the sum over end-pinned virtual paths of the
product of site matrix entries along the path. -/
theorem eval_apply_eq_sum_path {n : ℕ} (α : ℕ → Type u) (β : ℕ → Type v)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (A : ∀ i : Fin n, α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ)
    (s : ∀ i : Fin n, α i.val) (a : β 0) (b : β n) :
    eval α β A s a b =
      ∑ g : (k : Fin (n + 1)) → β k.val,
        if g ⟨0, Nat.succ_pos n⟩ = a ∧ g ⟨n, Nat.lt_succ_self n⟩ = b then
          ∏ k : Fin n, A k (s k) (g k.castSucc) (g k.succ)
        else 0 := by
  induction n generalizing α β with
  | zero =>
    rw [eval_zero]
    have h0 : (1 : Matrix (β 0) (β 0) ℂ) a b =
        ∑ x : β 0, if x = a ∧ x = b then (1 : ℂ) else 0 := by
      simp_rw [ite_and]
      rw [Finset.sum_ite_eq' Finset.univ a (fun x => if x = b then (1 : ℂ) else 0)]
      simp [Matrix.one_apply]
    rw [h0]
    let e : ((k : Fin 1) → β k.val) ≃ β 0 :=
      { toFun := fun g => g ⟨0, Nat.succ_pos 0⟩
        invFun := fun x k => Subsingleton.elim ⟨0, Nat.succ_pos 0⟩ k ▸ x
        left_inv := fun g => funext fun k => by
          have hk : k = ⟨0, Nat.succ_pos 0⟩ := Subsingleton.elim k _
          subst hk; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (if x = a ∧ x = b then (1 : ℂ) else 0) =
      if e.symm x ⟨0, Nat.succ_pos 0⟩ = a ∧ e.symm x ⟨0, Nat.lt_succ_self 0⟩ = b then
        ∏ _ : Fin 0, _ else 0
    have h1 : e.symm x ⟨0, Nat.succ_pos 0⟩ = x := rfl
    rw [h1, Fin.prod_univ_zero]
  | succ n ih =>
    have hmid : eval α β A s a b =
        ∑ g' : (k : Fin (n + 1)) → β (k.val + 1),
          if g' ⟨n, Nat.lt_succ_self n⟩ = b then
            A ⟨0, Nat.succ_pos n⟩ (s ⟨0, Nat.succ_pos n⟩) a (g' ⟨0, Nat.succ_pos n⟩) *
              ∏ k : Fin n, A k.succ (s k.succ) (g' k.castSucc) (g' k.succ)
          else 0 := by
      rw [eval_succ, Matrix.mul_apply]
      calc ∑ x : β 1, A ⟨0, Nat.succ_pos n⟩ (s ⟨0, Nat.succ_pos n⟩) a x *
              eval (fun i => α (i + 1)) (fun i => β (i + 1))
                (fun i => A i.succ) (fun i => s i.succ) x b
          = ∑ x : β 1, ∑ g' : (k : Fin (n + 1)) → β (k.val + 1),
              if g' ⟨0, Nat.succ_pos n⟩ = x ∧ g' ⟨n, Nat.lt_succ_self n⟩ = b then
                A ⟨0, Nat.succ_pos n⟩ (s ⟨0, Nat.succ_pos n⟩) a x *
                  ∏ k : Fin n, A k.succ (s k.succ) (g' k.castSucc) (g' k.succ)
              else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [ih (fun i => α (i + 1)) (fun i => β (i + 1))
              (fun i => A i.succ) (fun i => s i.succ) x b, Finset.mul_sum]
            exact Finset.sum_congr rfl fun g' _ => by rw [mul_ite, mul_zero]
        _ = ∑ g' : (k : Fin (n + 1)) → β (k.val + 1), ∑ x : β 1,
              if g' ⟨0, Nat.succ_pos n⟩ = x ∧ g' ⟨n, Nat.lt_succ_self n⟩ = b then
                A ⟨0, Nat.succ_pos n⟩ (s ⟨0, Nat.succ_pos n⟩) a x *
                  ∏ k : Fin n, A k.succ (s k.succ) (g' k.castSucc) (g' k.succ)
              else 0 := Finset.sum_comm
        _ = ∑ g' : (k : Fin (n + 1)) → β (k.val + 1),
              if g' ⟨n, Nat.lt_succ_self n⟩ = b then
                A ⟨0, Nat.succ_pos n⟩ (s ⟨0, Nat.succ_pos n⟩) a (g' ⟨0, Nat.succ_pos n⟩) *
                  ∏ k : Fin n, A k.succ (s k.succ) (g' k.castSucc) (g' k.succ)
              else 0 := by
            refine Finset.sum_congr rfl fun g' _ => ?_
            simp_rw [ite_and]
            rw [Finset.sum_ite_eq Finset.univ (g' ⟨0, Nat.succ_pos n⟩)]
            exact ite_eq_left (Finset.mem_univ _)
    rw [hmid]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun k : Fin (n + 2) => β k.val)),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g' _ => ?_
    have hcons : ∀ x : β 0,
        (if Fin.cons (α := fun k : Fin (n + 2) => β k.val) x g' ⟨0, Nat.succ_pos (n + 1)⟩ = a ∧
            Fin.cons (α := fun k : Fin (n + 2) => β k.val) x g'
              ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = b then
          ∏ k : Fin (n + 1), A k (s k)
            (Fin.cons (α := fun k : Fin (n + 2) => β k.val) x g' k.castSucc)
            (Fin.cons (α := fun k : Fin (n + 2) => β k.val) x g' k.succ)
        else 0) =
        if x = a then
          (if g' ⟨n, Nat.lt_succ_self n⟩ = b then
            A ⟨0, Nat.succ_pos n⟩ (s ⟨0, Nat.succ_pos n⟩) x (g' ⟨0, Nat.succ_pos n⟩) *
              ∏ k : Fin n, A k.succ (s k.succ) (g' k.castSucc) (g' k.succ)
          else 0)
        else 0 := by
      intro x
      have hlast : Fin.cons (α := fun k : Fin (n + 2) => β k.val) x g'
          ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = g' ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.cons_succ (α := fun k : Fin (n + 2) => β k.val) x g' ⟨n, Nat.lt_succ_self n⟩
      have hfirst : Fin.cons (α := fun k : Fin (n + 2) => β k.val) x g'
          ⟨0, Nat.succ_pos (n + 1)⟩ = x := rfl
      rw [hfirst, hlast, ite_and]
      refine if_congr Iff.rfl (if_congr Iff.rfl ?_ rfl) rfl
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun k _ => ?_)
      · have h0' : Fin.cons (α := fun k : Fin (n + 2) => β k.val) x g'
            (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).succ = g' ⟨0, Nat.succ_pos n⟩ :=
          Fin.cons_succ (α := fun k : Fin (n + 2) => β k.val) x g' ⟨0, Nat.succ_pos n⟩
        exact congrArg (A ⟨0, Nat.succ_pos n⟩ (s ⟨0, Nat.succ_pos n⟩) x) h0'
      · have hc1 : Fin.cons (α := fun k : Fin (n + 2) => β k.val) x g' k.succ.castSucc =
            g' k.castSucc :=
          Fin.cons_succ (α := fun k : Fin (n + 2) => β k.val) x g' k.castSucc
        have hc2 : Fin.cons (α := fun k : Fin (n + 2) => β k.val) x g' k.succ.succ =
            g' k.succ :=
          Fin.cons_succ (α := fun k : Fin (n + 2) => β k.val) x g' k.succ
        rw [hc1, hc2]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun x _ => (hcons x).symm)
    symm
    refine (Finset.sum_ite_eq' Finset.univ a (fun x =>
      if g' ⟨n, Nat.lt_succ_self n⟩ = b then
        A ⟨0, Nat.succ_pos n⟩ (s ⟨0, Nat.succ_pos n⟩) x (g' ⟨0, Nat.succ_pos n⟩) *
          ∏ k : Fin n, A k.succ (s k.succ) (g' k.castSucc) (g' k.succ)
      else 0)).trans ?_
    exact ite_eq_left (Finset.mem_univ _)

/-- When both endpoint bond spaces are subsingletons, any entry of the chain product
is the unconstrained sum over all virtual paths. -/
theorem eval_apply_unique_endpoints {n : ℕ} (α : ℕ → Type u) (β : ℕ → Type v)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    [Subsingleton (β 0)] [Subsingleton (β n)]
    (A : ∀ i : Fin n, α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ)
    (s : ∀ i : Fin n, α i.val) (a : β 0) (b : β n) :
    eval α β A s a b =
      ∑ g : (k : Fin (n + 1)) → β k.val,
        ∏ k : Fin n, A k (s k) (g k.castSucc) (g k.succ) := by
  rw [eval_apply_eq_sum_path]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact ite_eq_left ⟨Subsingleton.elim (g ⟨0, Nat.succ_pos n⟩) a,
    Subsingleton.elim (g ⟨n, Nat.lt_succ_self n⟩) b⟩

/-- For a positive-length chain with an identification `e` between the endpoint bond
spaces, the diagonal sum of the chain product equals the sum over cyclic virtual paths
closed by `e`. -/
theorem sum_diag_eval_eq_sum_cyclic {n : ℕ} [NeZero n] (α : ℕ → Type u) (β : ℕ → Type v)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (A : ∀ i : Fin n, α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ)
    (s : ∀ i : Fin n, α i.val) (e : β 0 ≃ β n) :
    ∑ a : β 0, eval α β A s a (e a) =
      ∑ g : (k : Fin n) → β k.val,
        ∏ k : Fin n, A k (s k) (g k)
          (Fin.snoc (α := fun j : Fin (n + 1) => β j.val) g
            (e (g ⟨0, NeZero.pos n⟩)) k.succ) := by
  calc ∑ a : β 0, eval α β A s a (e a)
      = ∑ a : β 0, ∑ ρ : (k : Fin (n + 1)) → β k.val,
          if ρ ⟨0, Nat.succ_pos n⟩ = a ∧ ρ ⟨n, Nat.lt_succ_self n⟩ = e a then
            ∏ k : Fin n, A k (s k) (ρ k.castSucc) (ρ k.succ)
          else 0 := Finset.sum_congr rfl fun a _ => eval_apply_eq_sum_path α β A s a (e a)
    _ = ∑ ρ : (k : Fin (n + 1)) → β k.val, ∑ a : β 0,
          if ρ ⟨0, Nat.succ_pos n⟩ = a ∧ ρ ⟨n, Nat.lt_succ_self n⟩ = e a then
            ∏ k : Fin n, A k (s k) (ρ k.castSucc) (ρ k.succ)
          else 0 := Finset.sum_comm
    _ = ∑ ρ : (k : Fin (n + 1)) → β k.val,
          if ρ ⟨n, Nat.lt_succ_self n⟩ = e (ρ ⟨0, Nat.succ_pos n⟩) then
            ∏ k : Fin n, A k (s k) (ρ k.castSucc) (ρ k.succ)
          else 0 := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp_rw [ite_and]
        rw [Finset.sum_ite_eq Finset.univ (ρ ⟨0, Nat.succ_pos n⟩)]
        exact ite_eq_left (Finset.mem_univ _)
    _ = ∑ p : β n × ((k : Fin n) → β k.val),
          if Fin.snoc (α := fun j : Fin (n + 1) => β j.val) p.2 p.1 ⟨n, Nat.lt_succ_self n⟩ =
              e (Fin.snoc (α := fun j : Fin (n + 1) => β j.val) p.2 p.1 ⟨0, Nat.succ_pos n⟩) then
            ∏ k : Fin n, A k (s k)
              (Fin.snoc (α := fun j : Fin (n + 1) => β j.val) p.2 p.1 k.castSucc)
              (Fin.snoc (α := fun j : Fin (n + 1) => β j.val) p.2 p.1 k.succ)
          else 0 :=
        (Equiv.sum_comp (Fin.snocEquiv (fun j : Fin (n + 1) => β j.val)) _).symm
    _ = ∑ g : (k : Fin n) → β k.val, ∑ c : β n,
          if c = e (g ⟨0, NeZero.pos n⟩) then
            ∏ k : Fin n, A k (s k) (g k)
              (Fin.snoc (α := fun j : Fin (n + 1) => β j.val) g c k.succ)
          else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => ?_
        have hzero : Fin.snoc (α := fun j : Fin (n + 1) => β j.val) g c ⟨0, Nat.succ_pos n⟩ =
            g ⟨0, NeZero.pos n⟩ :=
          Fin.snoc_castSucc (α := fun j : Fin (n + 1) => β j.val) c g ⟨0, NeZero.pos n⟩
        have hlast : Fin.snoc (α := fun j : Fin (n + 1) => β j.val) g c
            ⟨n, Nat.lt_succ_self n⟩ = c :=
          Fin.snoc_last (α := fun j : Fin (n + 1) => β j.val) c g
        rw [hlast, hzero]
        refine if_congr Iff.rfl (Finset.prod_congr rfl fun k _ => ?_) rfl
        rw [Fin.snoc_castSucc]
    _ = ∑ g : (k : Fin n) → β k.val,
          ∏ k : Fin n, A k (s k) (g k)
            (Fin.snoc (α := fun j : Fin (n + 1) => β j.val) g
              (e (g ⟨0, NeZero.pos n⟩)) k.succ) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_ite_eq' Finset.univ (e (g ⟨0, NeZero.pos n⟩))]
        simp

/-- For a positive-length chain with constant bond space `γ`, the trace of the chain
product is the sum over cyclic bond configurations of the entry products around the loop. -/
theorem trace_eval_constBond_eq_sum_cyclic {n : ℕ} [NeZero n] (α : ℕ → Type u) {γ : Type v}
    [Fintype γ] [DecidableEq γ]
    (A : ∀ i : Fin n, α i.val → Matrix γ γ ℂ)
    (s : ∀ i : Fin n, α i.val) :
    Matrix.trace (eval α (fun _ => γ) A s) =
      ∑ g : Fin n → γ, ∏ k : Fin n, A k (s k) (g k) (g (k + 1)) := by
  have htr : Matrix.trace (eval α (fun _ => γ) A s) =
      ∑ a : γ, eval α (fun _ => γ) A s a ((Equiv.refl γ) a) := rfl
  rw [htr, sum_diag_eval_eq_sum_cyclic α (fun _ => γ) A s (Equiv.refl γ)]
  refine Finset.sum_congr rfl fun g _ => Finset.prod_congr rfl fun k _ => ?_
  congr 1
  by_cases hk : k.val + 1 < n
  · have hsucc : k.succ = (⟨k.val + 1, hk⟩ : Fin n).castSucc := Fin.ext rfl
    have hadd : k + 1 = ⟨k.val + 1, hk⟩ := by
      apply Fin.ext
      have h1 : (1 : Fin n).val = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      simp only [Fin.val_add_eq_ite, h1]
      split_ifs <;> omega
    rw [hsucc, Fin.snoc_castSucc, hadd]
  · have hlast : k.succ = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    have hadd : k + 1 = ⟨0, NeZero.pos n⟩ := by
      apply Fin.ext
      rcases eq_or_ne n 1 with rfl | hn1
      · omega
      · have h1 : (1 : Fin n).val = 1 := by
          rw [Fin.val_one']
          exact Nat.mod_eq_of_lt (by have := NeZero.pos n; omega)
        simp only [Fin.val_add_eq_ite, h1]
        split_ifs <;> omega
    rw [hlast, Fin.snoc_last, Equiv.refl_apply, hadd]

/-- For a constant bond space `γ`, chain evaluation is the ordered list product of the
selected site matrices. -/
theorem eval_constBond_eq_prod_ofFn {n : ℕ} (α : ℕ → Type u) {γ : Type v}
    [Fintype γ] [DecidableEq γ]
    (A : ∀ i : Fin n, α i.val → Matrix γ γ ℂ)
    (s : ∀ i : Fin n, α i.val) :
    eval α (fun _ => γ) A s = (List.ofFn fun k => A k (s k)).prod := by
  induction n generalizing α with
  | zero => simp
  | succ n ih =>
    rw [eval_succ, List.ofFn_succ, List.prod_cons, ih (fun i => α (i + 1))]
    rfl

/-- For a constant bond space `γ`, chain evaluation equals `Fin.prod` of the selected
site matrices. -/
theorem eval_constBond_eq_finProd {n : ℕ} (α : ℕ → Type u) {γ : Type v}
    [Fintype γ] [DecidableEq γ]
    (A : ∀ i : Fin n, α i.val → Matrix γ γ ℂ)
    (s : ∀ i : Fin n, α i.val) :
    eval α (fun _ => γ) A s = Fin.prod fun k => A k (s k) := by
  rw [eval_constBond_eq_prod_ofFn, Fin.prod_eq_prod_map_finRange, ← List.ofFn_eq_map]

/-- The rectangular Kraus map of the chain product equals the chain transfer map. -/
theorem rectangularKrausMap_eval {n : ℕ} (α : ℕ → Type u) (β : ℕ → Type v)
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (A : ∀ i : Fin n, α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ) :
    Matrix.rectangularKrausMap (eval α β A) = transfer α β A := by
  ext1 X
  exact (transfer_apply α β A X).symm

/-- For a constant bond space `γ`, the chain transfer map is the ordered product of the
site transfer maps in `Module.End`. -/
theorem transfer_constBond_eq_prod_ofFn {n : ℕ} (α : ℕ → Type u) {γ : Type v}
    [∀ i, Fintype (α i)] [Fintype γ] [DecidableEq γ]
    (A : ∀ i : Fin n, α i.val → Matrix γ γ ℂ) :
    transfer α (fun _ => γ) A = (List.ofFn fun i => Kraus.transferMap (A i)).prod := by
  induction n generalizing α with
  | zero =>
    rw [transfer, List.ofFn_zero, List.prod_nil]
    rfl
  | succ n ih =>
    rw [transfer, List.ofFn_succ, List.prod_cons, ih (fun i => α (i + 1)),
      Module.End.mul_eq_comp]
    rfl

/-- If every site Kraus family satisfies the row-isometry condition
$\sum_x A_i^x (A_i^x)^\dagger = 1$, then so does the chain product. -/
theorem eval_row_isometry {n : ℕ} (α : ℕ → Type u) (β : ℕ → Type v)
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (A : ∀ i : Fin n, α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ)
    (hA : ∀ i : Fin n, ∑ x : α i.val, A i x * (A i x)ᴴ = 1) :
    ∑ s : ∀ i : Fin n, α i.val, eval α β A s * (eval α β A s)ᴴ = 1 := by
  have htr : transfer α β A 1 = 1 := by
    induction n generalizing α β with
    | zero => rfl
    | succ n ih =>
      rw [transfer, LinearMap.comp_apply,
        ih (fun i => α (i + 1)) (fun i => β (i + 1)) (fun i => A i.succ) (fun i => hA i.succ)]
      simp only [Matrix.rectangularKrausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one]
      exact hA ⟨0, Nat.succ_pos n⟩
  simpa [Matrix.mul_one] using (transfer_apply α β A 1).symm.trans htr

/-- The recursive chain transfer on finite bond spaces equals the ordered interval of
the corresponding site channels. -/
theorem transfer_eq_channelInterval {n : ℕ} (α : ℕ → Type u) [∀ i, Fintype (α i)]
    (b : ℕ → ℕ)
    (A : ∀ i : Fin n, α i.val → Matrix (Fin (b i.val)) (Fin (b (i.val + 1))) ℂ)
    (E : ∀ i, Matrix (Fin (b (i + 1))) (Fin (b (i + 1))) ℂ →ₗ[ℂ]
      Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (hE : ∀ i : Fin n, E i.val = Matrix.rectangularKrausMap (A i)) :
    transfer α (fun i => Fin (b i)) A = Matrix.channelInterval E 0 n (Nat.zero_le n) := by
  induction n generalizing α b with
  | zero => simp [transfer]
  | succ n ih =>
    have htail := ih (fun i => α (i + 1)) (fun i => b (i + 1)) (fun i => A i.succ)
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
    rw [transfer, htail, hshift n, ← hE ⟨0, Nat.succ_pos n⟩]
    exact Matrix.channelInterval_succ_left E (Nat.succ_le_succ (Nat.zero_le n))

/-- Zero padding commutes with positive-length chain evaluation whenever all bond
dimensions along the chain are bounded by `D`. -/
theorem zeroPad_eval {n D : ℕ} (α : ℕ → Type u) (b : ℕ → ℕ)
    (A : ∀ i : Fin n, α i.val → Matrix (Fin (b i.val)) (Fin (b (i.val + 1))) ℂ)
    (s : ∀ i : Fin n, α i.val)
    (hb : ∀ i ≤ n, b i ≤ D) (hn : 0 < n) :
    Matrix.zeroPad D (eval α (fun i => Fin (b i)) A s) =
      eval α (fun _ => Fin D) (fun i x => Matrix.zeroPad D (A i x)) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m generalizing α b with
  | zero =>
    simp [eval_succ, eval_zero]
  | succ m ih =>
    rw [eval_succ, eval_succ, Matrix.zeroPad_mul _ _ (hb 1 (by omega))]
    congr 1
    exact ih (fun i => α (i + 1)) (fun i => b (i + 1)) (fun i => A i.succ) (fun i => s i.succ)
      (fun i hi => hb (i + 1) (by omega)) (Nat.succ_pos m)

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
    rectangularTransfer b A = Matrix.channelInterval E 0 n (Nat.zero_le n) :=
  (rectangularTransfer_eq_chain_transfer b A).trans
    (Chain.transfer_eq_channelInterval (fun _ => Fin d) b A E hE)

end Kraus
