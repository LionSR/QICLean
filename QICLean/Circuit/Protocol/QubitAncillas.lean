/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.MatrixKroneckerContraction
public import QICLean.Analysis.Norm.RootChannel
public import QICLean.ManyBody.Sites.Placement.Basic
public import QICLean.ManyBody.Sites.SumSites

/-!
# Ancilla qubits in the state `|0 ⋯ 0⟩`

The sites `V` of a system are extended by a set `A` of qubits. A vector `x` of the system becomes
`x ⊗ |0 ⋯ 0⟩`.

## Main definitions

* `QuantumCircuit.WithQubits` — the system with the additional qubits.
* `QuantumCircuit.ancillaPart` — the configuration of the qubits.
* `QuantumCircuit.withIdentity` — the operator `M ⊗ 1`.
* `QuantumCircuit.addZeros` — the isometry `x ↦ x ⊗ |0 ⋯ 0⟩`.

## Main results

* `QuantumCircuit.withIdentity_addZeros` — `(M ⊗ 1) (x ⊗ |0 ⋯ 0⟩) = M x ⊗ |0 ⋯ 0⟩`.
* `QuantumCircuit.place_zero_addZeros` — the qubits of `x ⊗ |0 ⋯ 0⟩` on a region are in `|0 ⋯ 0⟩`.
* `QuantumCircuit.norm_withIdentity_le` — the norm of `M ⊗ 1`.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace QuantumCircuit

/-- The system `X` on the sites `V` with a qubit at each site of `A`. -/
abbrev WithQubits {V : Type*} (X : V → Type) (A : Type*) : V ⊕ A → Type :=
  Sum.elim X fun _ ↦ Fin 2

variable {V : Type*} {X : V → Type} {A : Type*}

instance [∀ v, Fintype (X v)] : ∀ s, Fintype (WithQubits X A s)
  | .inl v => inferInstanceAs (Fintype (X v))
  | .inr _ => inferInstanceAs (Fintype (Fin 2))

instance [∀ v, DecidableEq (X v)] : ∀ s, DecidableEq (WithQubits X A s)
  | .inl v => inferInstanceAs (DecidableEq (X v))
  | .inr _ => inferInstanceAs (DecidableEq (Fin 2))

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- The configuration of the qubits. -/
def ancillaPart (σ : Config (WithQubits X A)) : A → Fin 2 := fun a ↦ σ (.inr a)

/-- The configuration of the system. -/
def systemPart (σ : Config (WithQubits X A)) : Config X := fun v ↦ σ (.inl v)

variable (X A) in
/-- A configuration is a configuration of the system and one of the qubits. -/
def splitConfig : Config (WithQubits X A) ≃ Config X × (A → Fin 2) where
  toFun σ := (systemPart σ, ancillaPart σ)
  invFun p := fun s ↦ match s with
    | .inl v => p.1 v
    | .inr a => p.2 a
  left_inv σ := by funext s; cases s <;> rfl
  right_inv p := rfl

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] in
@[simp] theorem systemPart_splitConfig_symm (p : Config X × (A → Fin 2)) :
    systemPart ((splitConfig X A).symm p) = p.1 := rfl

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] in
@[simp] theorem ancillaPart_splitConfig_symm (p : Config X × (A → Fin 2)) :
    ancillaPart ((splitConfig X A).symm p) = p.2 := rfl

variable (X A) in
/-- The isometry `x ↦ x ⊗ |0 ⋯ 0⟩`. -/
noncomputable def addZeros :
    EuclideanSpace ℂ (Config X) →ₗᵢ[ℂ] EuclideanSpace ℂ (Config (WithQubits X A)) where
  toFun x := WithLp.toLp 2 fun σ ↦
    if ancillaPart σ = 0 then x.ofLp (systemPart σ) else 0
  map_add' x y := by ext σ; by_cases h : ancillaPart σ = 0 <;> simp [h]
  map_smul' c x := by ext σ; by_cases h : ancillaPart σ = 0 <;> simp [h]
  norm_map' x := by
    change ‖WithLp.toLp 2 fun σ : Config (WithQubits X A) ↦
      if ancillaPart σ = 0 then x.ofLp (systemPart σ) else 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      ← Equiv.sum_comp (splitConfig X A).symm, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (0 : A → Fin 2)]
    · simp
    · intro b _ hb; simp [hb]
    · simp

omit [∀ v, DecidableEq (X v)] in
theorem addZeros_apply (x : EuclideanSpace ℂ (Config X)) (σ : Config (WithQubits X A)) :
    (addZeros X A x).ofLp σ = if ancillaPart σ = 0 then x.ofLp (systemPart σ) else 0 := rfl

variable (A) in
/-- The operator `M ⊗ 1` on the system with qubits. -/
noncomputable def withIdentity (M : Matrix (Config X) (Config X) ℂ) :
    Matrix (Config (WithQubits X A)) (Config (WithQubits X A)) ℂ :=
  inlOp (Z := WithQubits X A) M

omit [Fintype V] [DecidableEq V] [DecidableEq A] [∀ v, Fintype (X v)] in
theorem withIdentity_apply (M : Matrix (Config X) (Config X) ℂ)
    (σ τ : Config (WithQubits X A)) : withIdentity A M σ τ =
      if ancillaPart σ = ancillaPart τ then M (systemPart σ) (systemPart τ) else 0 := by
  refine (inlOp_apply (Z := WithQubits X A) M σ τ).trans ?_
  by_cases h : ancillaPart σ = ancillaPart τ
  · rw [ite_eq_left h]; exact ite_eq_left h
  · rw [ite_eq_right h]; exact ite_eq_right h

theorem withIdentity_mul (M N : Matrix (Config X) (Config X) ℂ) :
    withIdentity A (M * N) = withIdentity A M * withIdentity A N :=
  inlOp_mul (Z := WithQubits X A) M N

/-- An operator of the system acts on `x ⊗ |0 ⋯ 0⟩` through `x`. -/
theorem withIdentity_addZeros (M : Matrix (Config X) (Config X) ℂ)
    (x : EuclideanSpace ℂ (Config X)) :
    toEuclideanCLM (𝕜 := ℂ) (withIdentity A M) (addZeros X A x) =
      addZeros X A (toEuclideanCLM (𝕜 := ℂ) M x) := by
  ext σ
  change (withIdentity A M *ᵥ (addZeros X A x).ofLp) σ =
    if ancillaPart σ = 0 then (M *ᵥ x.ofLp) (systemPart σ) else 0
  rw [mulVec, dotProduct, ← Equiv.sum_comp (splitConfig X A).symm, Fintype.sum_prod_type]
  by_cases h : ancillaPart σ = 0
  · rw [ite_eq_left h, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_eq_single (0 : A → Fin 2)]
    · simp [withIdentity_apply, addZeros_apply, h]
    · intro b _ hb; simp [addZeros_apply, hb]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun τ _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = 0
    · subst hb; simp [withIdentity_apply, h]
    · simp [addZeros_apply, hb]

/-- The qubits of `x ⊗ |0 ⋯ 0⟩` on a set `E` of ancilla sites are in the state `|0 ⋯ 0⟩`. -/
theorem place_zero_addZeros (E : Finset (V ⊕ A)) (hE : ∀ s ∈ E, s.isRight)
    (z : RegionConfig (WithQubits X A) E) (hz : ∀ a (h : .inr a ∈ E), z ⟨.inr a, h⟩ = (0 : Fin 2))
    (x : EuclideanSpace ℂ (Config X)) :
    toEuclideanCLM (𝕜 := ℂ) (place E (Matrix.single z z 1)) (addZeros X A x) =
      addZeros X A x := by
  ext σ
  change (place E (Matrix.single z z 1) *ᵥ (addZeros X A x).ofLp) σ = _
  have hd : (Matrix.single z z 1 : Matrix _ _ ℂ) = diagonal fun w ↦ if w = z then 1 else 0 := by
    ext a b
    rw [Matrix.single_apply, diagonal_apply]
    by_cases h1 : a = b
    · subst h1; simp only [and_self, ite_true, eq_comm]
    · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 (h.1.symm.trans h.2)]
  rw [hd, place_diagonal_mulVec]
  split_ifs with h
  · rw [one_mul]
  · rw [zero_mul, addZeros_apply, ite_eq_right]
    intro h0
    refine h (funext fun ⟨s, hs⟩ ↦ ?_)
    rcases s with v | a
    · simpa using hE _ hs
    · exact (congrFun h0 a).trans (hz a hs).symm

/-- The map `M ↦ M ⊗ 1` as a linear map. -/
noncomputable def withIdentityLM (X : V → Type) (A : Type*) [Fintype A] [DecidableEq A]
    [∀ v, DecidableEq (X v)] :
    Matrix (Config X) (Config X) ℂ →ₗ[ℂ]
      Matrix (Config (WithQubits X A)) (Config (WithQubits X A)) ℂ where
  toFun := withIdentity A
  map_add' M N := by
    ext σ τ; simp only [withIdentity_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c M := by
    ext σ τ; simp only [withIdentity_apply, Matrix.smul_apply]; split_ifs <;> simp

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
@[simp] theorem withIdentityLM_apply (M : Matrix (Config X) (Config X) ℂ) :
    withIdentityLM X A M = withIdentity A M := rfl

omit [Fintype V] [DecidableEq V] [DecidableEq A] [∀ v, Fintype (X v)] in
theorem conjTranspose_withIdentity (M : Matrix (Config X) (Config X) ℂ) :
    (withIdentity A M)ᴴ = withIdentity A Mᴴ :=
  conjTranspose_inlOp (Z := WithQubits X A) M

theorem withIdentity_mem_supportedOperators {D : Finset V} {M : Matrix (Config X) (Config X) ℂ}
    (hM : M ∈ supportedOperators X D) :
    withIdentity A M ∈ supportedOperators (WithQubits X A) (D.disjSum ∅) :=
  inlOp_mem_supportedOperators (Z := WithQubits X A) hM

/-- The operator `M ⊗ 1` has norm at most the norm of `M`. -/
theorem norm_withIdentity_le (M : Matrix (Config X) (Config X) ℂ) :
    ‖withIdentity A M‖ ≤ ‖M‖ := by
  have hi := (Equiv.sumPiEquivProdPi (WithQubits X A)).injective
  exact (l2_opNorm_submatrix_le_of_injective _ hi hi).trans (l2_opNorm_kronecker_one_le M)

end QuantumCircuit
