/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.LOCC
public import QICLean.Circuit.Model.Channel
public import QICLean.Circuit.Core.TensorRight
public import QICLean.Channel.KrausMap.KrausFamilyEncoding

/-!
# Coherent families of inputs for finite-round LOCC

One adaptive circuit acts on an entire family of pure input vectors.
Each branch selects one of the specified responses and has a common
amplitude for every input label. The latter condition makes the rule
stable under arbitrary linear combinations and coherent side information.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.PureLOCC

open Matrix ManyBody Finset
open scoped Matrix Kronecker

variable {V I J A B : Type}

/-- Finite local systems with a nonempty computational basis. -/
structure Bundle (V : Type) where
  basis : V → Type
  [finite : ∀ v, Fintype (basis v)]
  [decidable : ∀ v, DecidableEq (basis v)]
  [inhabited : ∀ v, Nonempty (basis v)]

attribute [instance] Bundle.finite Bundle.decidable Bundle.inhabited

namespace Bundle

/-- Computational configurations. -/
abbrev Label (X : Bundle V) := Config X.basis

/-- A pure state, with no normalisation condition. -/
abbrev Ket (X : Bundle V) := X.Label → ℂ

/-- Keep two systems at every site. -/
abbrev prod (X Y : Bundle V) : Bundle V where
  basis v := X.basis v × Y.basis v

end Bundle

variable {X Y Z : Bundle V}

/-- Regroup two computational configurations by vertex. -/
def pair (x : X.Label) (y : Y.Label) : (X.prod Y).Label := fun v ↦ (x v, y v)

/-- Tensor product in vertex order. -/
def tensor (x : X.Ket) (y : Y.Ket) : (X.prod Y).Ket :=
  fun a ↦ x (fun v ↦ (a v).1) * y (fun v ↦ (a v).2)

variable [Fintype V] [DecidableEq V]

/-- A computational basis vector. -/
def ket (a : X.Label) : X.Ket := fun b ↦ if b = a then 1 else 0

/-- Every branch has one response and one scalar valid for the
entire family. The circuit may adapt to all its previous reports. -/
def Implements (x : A → X.Ket) (y : I → A → Y.Ket) : Prop :=
  ∃ c : Circuit (Geometry.sites V) KrausGate X.basis Y.basis,
    c.Forall KrausGate.ev KrausFamily.IsTP ∧
      ∀ q : c.Index, ∃ i r, ∀ a, (c.kraus KrausGate.ev q) *ᵥ x a = (r : ℂ) • y i a

/-- All branches give the same output up to amplitude. -/
abbrev Sends (x : A → X.Ket) (y : A → Y.Ket) : Prop :=
  Implements x (fun _ : Unit ↦ y)

namespace Implements

variable {x : A → X.Ket} {y : I → A → Y.Ket} {z : J → A → Z.Ket}

theorem append (h : Implements x y) (g : ∀ i, Implements (y i) z) : Implements x z := by
  obtain ⟨c, hc, hq⟩ := h
  choose i r hr using hq
  have ex (q : c.Index) := g (i q)
  unfold Implements at ex
  choose k hk hg using ex
  refine ⟨c.append k, Circuit.Forall.append _ hc hk, fun q ↦ ?_⟩
  let w := c.appendIndexEquiv k q
  obtain ⟨j, s, hs⟩ := hg w.1 w.2
  refine ⟨j, r w.1 * s, fun a ↦ ?_⟩
  rw [Circuit.kraus_append, ← mulVec_mulVec, hr, mulVec_smul, hs, smul_smul]

theorem mono (h : Implements x y) {w : J → A → Y.Ket}
    (p : ∀ i, ∃ j r, ∀ a, y i a = (r : ℂ) • w j a) : Implements x w := by
  obtain ⟨c, hc, hq⟩ := h
  refine ⟨c, hc, fun q ↦ ?_⟩
  obtain ⟨i, s, hs⟩ := hq q
  obtain ⟨j, r, hr⟩ := p i
  exact ⟨j, s * r, fun a ↦ by rw [hs, hr, smul_smul]⟩

theorem pull (h : Implements x y) (f : B → A) :
    Implements (fun b ↦ x (f b)) (fun i b ↦ y i (f b)) := by
  obtain ⟨c, hc, hq⟩ := h
  refine ⟨c, hc, fun q ↦ ?_⟩
  obtain ⟨i, s, hs⟩ := hq q
  exact ⟨i, s, fun b ↦ hs (f b)⟩

/-- The same circuit implements every coherent combination of the
original labels, with the same reports and amplitudes. -/
theorem linear (h : Implements x y) {D : B → Type} [∀ b, Fintype (D b)]
    (t : ∀ b, D b → ℂ) (f : ∀ b, D b → A) :
    Implements (fun b ↦ ∑ d, t b d • x (f b d))
      (fun i b ↦ ∑ d, t b d • y i (f b d)) := by
  obtain ⟨c, hc, hq⟩ := h
  refine ⟨c, hc, fun q ↦ ?_⟩
  obtain ⟨i, s, hs⟩ := hq q
  refine ⟨i, s, fun b ↦ ?_⟩
  rw [mulVec_sum, Finset.smul_sum]
  exact sum_congr rfl fun d _ ↦ by rw [mulVec_smul, hs, smul_comm]

/-- A matrix applied to the first factor acts on that vector alone. -/
theorem mul_tensor (K : Matrix Y.Label X.Label ℂ) (a : X.Ket) (b : Z.Ket) :
    (K ⊗ₖ (1 : Matrix Z.Label Z.Label ℂ)).submatrix
        (Equiv.arrowProdEquivProdArrow V Y.basis Z.basis)
        (Equiv.arrowProdEquivProdArrow V X.basis Z.basis) *ᵥ tensor a b =
      tensor (K *ᵥ a) b := by
  funext y
  let e := Equiv.arrowProdEquivProdArrow V X.basis Z.basis
  simp only [Matrix.mulVec, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [e, submatrix_apply, Equiv.apply_symm_apply, kronecker_apply, Matrix.one_apply,
    tensor, Equiv.arrowProdEquivProdArrow_apply, mulVec, dotProduct]
  simp [Finset.sum_mul, mul_assoc]

/-- A separate register at each site can be carried along. Its state
may depend on the input label. -/
theorem right (h : Implements x y) (w : A → Z.Ket) :
    Implements (fun a ↦ tensor (x a) (w a)) (fun i a ↦ tensor (y i a) (w a)) := by
  obtain ⟨c, hc, hq⟩ := h
  refine ⟨c.tensorRight Z.basis, Circuit.forall_isTP_tensorRight Z.basis hc, fun q ↦ ?_⟩
  obtain ⟨i, s, hs⟩ := hq (c.mapIndexEquiv (LayerMap.tensorRight Z.basis) q)
  refine ⟨i, s, fun a ↦ ?_⟩
  erw [Circuit.kraus_tensorRight, mul_tensor, hs]
  funext b
  simp [tensor, mul_assoc]

/-- An arbitrary tuple of local instruments is a single LOCC round. -/
theorem onsite (k : ∀ v, KrausFamily (X.basis v) (Y.basis v)) (hk : ∀ v, (k v).IsTP)
    (h : ∀ o : (v : V) → (k v).Index, ∃ i s, ∀ a,
      (piKronecker fun v ↦ (k v).op (o v)) *ᵥ x a = (s : ℂ) • y i a) :
    Implements x y := by
  let L : Layer (Geometry.sites V) KrausGate X.basis Y.basis := Layer.ofOnsite k
  refine ⟨Circuit.ofLayer L, ⟨Layer.forall_ofOnsite _ hk, fun _ ↦ trivial⟩, fun q ↦ ?_⟩
  rw [Circuit.kraus_ofLayer, Layer.kraus_ofOnsite]
  exact h _

end Implements

namespace Sends

variable {x : A → X.Ket} {y : A → Y.Ket} {z : A → Z.Ket}

theorem refl (x : A → X.Ket) : Sends x x := by
  refine ⟨Circuit.done X.basis, trivial, fun _ ↦ ⟨(), 1, fun a ↦ ?_⟩⟩
  rw [Circuit.kraus_done, Matrix.one_mulVec, one_smul]

theorem trans (h : Sends x y) (g : Sends y z) : Sends x z :=
  h.append fun _ ↦ g

theorem thenDo (h : Sends x y) {w : I → A → Z.Ket} (g : Implements y w) : Implements x w :=
  h.append fun _ ↦ g

end Sends


private theorem extend {C D : Type} [Finite C] [DecidableEq C] [Fintype D]
    [Nonempty D] [Fintype I] [Nonempty I] (x : A → C) (y : I → A → D → ℂ)
    (well : ∀ a b, x a = x b → ∀ i, y i a = y i b)
    (gram : ∀ a b, ∑ i, ∑ d, star (y i a d) * y i b d = if x a = x b then 1 else 0) :
    ∃ K : KrausFamily C D, K.IsTP ∧
      ∀ q : K.Index, ∃ i r, ∀ a d, K.op q d (x a) = (r : ℂ) * y i a d := by
  classical
  let _ := Fintype.ofFinite C
  let S := Set.range x
  let e : S ↪ C := ⟨Subtype.val, Subtype.val_injective⟩
  let f := Function.Embedding.refl D
  let t : S → A := fun a ↦ a.property.choose
  have ht (a : S) : x (t a) = a.val := a.property.choose_spec
  let K : KrausFamily S D := ⟨I, fun i ↦ of fun d a ↦ y i (t a) d⟩
  have hk : K.IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one]
    ext a b
    change (∑ i : I, (K.op i)ᴴ * K.op i) a b = _
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, K, of_apply,
      gram, ht, Subtype.val_inj, Matrix.one_apply]
  let d₀ := Classical.arbitrary D
  refine ⟨K.encode e f d₀, hk.encode e f d₀, fun q ↦ ?_⟩
  let c (a) : S := ⟨x a, a, rfl⟩
  rcases q with i | u
  · refine ⟨i, 1, fun a d ↦ ?_⟩
    have h := congrArg (fun M ↦ M (f d) (c a)) (K.encode_op_inl_mul e f d₀ i)
    rw [mul_basisInclusion_apply, basisInclusion_mul_apply_self] at h
    rw [one_mul, ← well (t (c a)) a (ht (c a)) i]
    exact h
  · refine ⟨Classical.arbitrary I, 0, fun a d ↦ ?_⟩
    have h := congrArg (fun M ↦ M d (c a)) (K.encode_op_inr_mul e f d₀ u)
    rw [mul_basisInclusion_apply, Matrix.zero_apply] at h
    rw [zero_mul]
    exact h

/-- Specify an onsite layer by its columns on the computational
configurations that can actually occur. The completion on unused
columns is local and introduces only zero branches there on the code. -/
theorem Implements.columns {O : V → Type} [∀ v, Fintype (O v)] [∀ v, Nonempty (O v)]
    (x : A → X.Label) (y : (v : V) → O v → A → Y.basis v → ℂ)
    (well : ∀ v a b, x a v = x b v → ∀ i, y v i a = y v i b)
    (gram : ∀ v a b, ∑ i, ∑ d, star (y v i a d) * y v i b d =
      if x a v = x b v then 1 else 0) :
    Implements (fun a ↦ ket (x a)) (Y := Y)
      (fun i : (v : V) → O v ↦ fun a w ↦ ∏ v, y v (i v) a (w v)) := by
  choose k htp hk using fun v ↦ extend (fun a ↦ x a v) (y v) (well v) (gram v)
  apply onsite k htp
  intro q
  choose i r hr using fun v ↦ hk v (q v)
  refine ⟨i, ∏ v, r v, fun a ↦ ?_⟩
  funext w
  simp only [Matrix.mulVec, dotProduct, ket, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte, piKronecker_apply, hr, prod_mul_distrib, Pi.smul_apply,
    smul_eq_mul]

/-- Computational data can be repacked freely if the local
indistinguishability relations are unchanged. -/
theorem Sends.relabel (x : A → X.Label) (y : A → Y.Label)
    (h : ∀ v a b, x a v = x b v ↔ y a v = y b v) :
    Sends (fun a ↦ ket (x a)) (fun a ↦ ket (y a)) := by
  let g (v : V) (_ : Unit) (a : A) (b : Y.basis v) : ℂ := if b = y a v then 1 else 0
  have hg := Implements.columns (Y := Y) x g
    (fun v a b he _ ↦ by simp only [g, (h v a b).mp he])
    (fun v a b ↦ by
      simp [h v, g, apply_ite star, eq_comm])
  apply hg.mono
  intro i
  refine ⟨(), 1, fun a ↦ ?_⟩
  rw [one_smul]
  funext b
  by_cases hb : b = y a
  · subst b
    simp [ket, g]
  have hh : ¬ ∀ v, b v = y a v := fun p ↦ hb (funext p)
  obtain ⟨v, hv⟩ := not_forall.mp hh
  rw [ket, ite_eq_right hb]
  exact prod_eq_zero (mem_univ v) (ite_eq_right hv)


section Tensor

omit [Fintype V] [DecidableEq V] in
theorem tensor_sum_left [Fintype I] (x : I → X.Ket) (y : Y.Ket) :
    tensor (∑ i, x i) y = ∑ i, tensor (x i) y := by
  funext b
  simp only [tensor, Finset.sum_apply, Finset.sum_mul]

omit [Fintype V] [DecidableEq V] in
theorem tensor_sum_right [Fintype I] (x : X.Ket) (y : I → Y.Ket) :
    tensor x (∑ i, y i) = ∑ i, tensor x (y i) := by
  funext b
  simp only [tensor, Finset.sum_apply, Finset.mul_sum]

omit [Fintype V] [DecidableEq V] in
theorem tensor_smul_left (r : ℂ) (x : X.Ket) (y : Y.Ket) :
    tensor (r • x) y = r • tensor x y := by
  funext b
  simp only [tensor, Pi.smul_apply, smul_eq_mul, mul_assoc]

omit [Fintype V] [DecidableEq V] in
theorem tensor_smul_right (r : ℂ) (x : X.Ket) (y : Y.Ket) :
    tensor x (r • y) = r • tensor x y := by
  funext b
  simp only [tensor, Pi.smul_apply, smul_eq_mul, mul_left_comm]

omit [DecidableEq V] in
theorem tensor_ket (a : X.Label) (b : Y.Label) :
    tensor (ket a) (ket b) = ket (pair a b) := by
  let e := Equiv.arrowProdEquivProdArrow V X.basis Y.basis
  funext c
  have hc : c = pair a b ↔ (e c).1 = a ∧ (e c).2 = b := by
    rw [← e.injective.eq_iff]
    exact Prod.ext_iff
  simp only [tensor, ket, hc, e, Equiv.arrowProdEquivProdArrow_apply]
  split_ifs <;> simp_all

theorem ket_expand (x : X.Ket) : ∑ a, x a • ket (X := X) a = x := by
  funext b
  simp [ket, Finset.sum_apply]

theorem Sends.swap (x : A → X.Ket) (y : A → Y.Ket) :
    Sends (fun a ↦ tensor (x a) (y a)) (fun a ↦ tensor (y a) (x a)) := by
  have h := Sends.relabel (fun w : X.Label × Y.Label ↦ pair w.1 w.2)
    (fun w ↦ pair w.2 w.1) (fun _ _ _ ↦ by simp [pair, and_comm])
  have g := h.linear (B := A) (D := fun _ ↦ X.Label × Y.Label)
    (fun a w ↦ x a w.1 * y a w.2) (fun _ ↦ id)
  have hxy (a : A) : (∑ w : X.Label × Y.Label,
        (x a w.1 * y a w.2) • ket (pair w.1 w.2)) = tensor (x a) (y a) := by
    conv_rhs => rw [← ket_expand (x a), ← ket_expand (y a)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [tensor_sum_left, tensor_sum_right, tensor_smul_left, tensor_smul_right,
      tensor_ket, Finset.smul_sum, smul_smul, mul_comm]
  have hyx (a : A) : (∑ w : X.Label × Y.Label,
        (x a w.1 * y a w.2) • ket (pair w.2 w.1)) = tensor (y a) (x a) := by
    conv_rhs => rw [← ket_expand (x a), ← ket_expand (y a)]
    simp only [Fintype.sum_prod_type, tensor_sum_left, tensor_sum_right, tensor_smul_left,
      tensor_smul_right, tensor_ket, Finset.smul_sum, smul_smul]
  simpa only [id_eq, hxy, hyx] using g

theorem Implements.left {x : A → X.Ket} {y : I → A → Y.Ket}
    (h : Implements x y) (w : A → Z.Ket) :
    Implements (fun a ↦ tensor (w a) (x a)) (fun i a ↦ tensor (w a) (y i a)) := by
  apply (Sends.swap w x).thenDo
  apply (h.right w).append
  intro i
  exact (Sends.swap (y i) w).mono (fun _ ↦ ⟨i, 1, fun _ ↦ (one_smul _ _).symm⟩)

theorem Implements.parallel {W : Bundle V} {x : A → X.Ket} {y : I → A → Y.Ket}
    {w : A → W.Ket} {z : J → A → Z.Ket} (h : Implements x y) (g : Implements w z) :
    Implements (fun a ↦ tensor (x a) (w a))
      (fun k : I × J ↦ fun a ↦ tensor (y k.1 a) (z k.2 a)) := by
  apply (h.right w).append
  intro i
  exact (g.left (y i)).mono fun j ↦ ⟨(i, j), 1, fun _ ↦ (one_smul _ _).symm⟩

theorem Sends.parallel {W : Bundle V} {x : A → X.Ket} {y : A → Y.Ket}
    {w : A → W.Ket} {z : A → Z.Ket} (h : Sends x y) (g : Sends w z) :
    Sends (fun a ↦ tensor (x a) (w a)) (fun a ↦ tensor (y a) (z a)) :=
  Sends.trans (h.right w) (g.left y)

end Tensor

end QuantumCircuit.PureLOCC
