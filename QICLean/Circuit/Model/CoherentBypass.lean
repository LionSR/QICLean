/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Model.PureLOCC
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Coherent control of a pure-state LOCC conversion

A pure-state protocol can be run on one sector of a locally flagged
superposition while the other sector stays untouched. In the idle
sector sample the same conditional distribution as on the active
state. A parallel measurement may have correlated outcomes, so first
serialize it. At the leaves only a relative phase remains.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.PureLOCC

open Matrix ManyBody Finset
open scoped Matrix Kronecker

namespace Bypass

open Function.Embedding

variable {V A B C I : Type}

/-- Euclidean length in coordinates. -/
def amplitude [Fintype A] (x : A → ℂ) : ℝ :=
  Real.sqrt (∑ a, Complex.normSq (x a))

theorem square [Fintype A] (x : A → ℂ) :
    ((amplitude x : ℂ) * amplitude x) = star x ⬝ᵥ x := by
  rw [← Complex.ofReal_mul, amplitude, Real.mul_self_sqrt
    (sum_nonneg (fun a _ ↦ Complex.normSq_nonneg _)), Complex.ofReal_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]

theorem amplitude_one [Fintype A] {x : A → ℂ} (hx : star x ⬝ᵥ x = 1) :
    (amplitude x : ℂ) = 1 := by
  have h := (square x).trans hx
  have h' : amplitude x * amplitude x = 1 := by exact_mod_cast h
  have hn : 0 ≤ amplitude x := Real.sqrt_nonneg _
  have he : amplitude x = 1 := by nlinarith
  rw [he, Complex.ofReal_one]

private theorem conservation [Fintype A] [DecidableEq A] [Fintype B] [Fintype I]
    (K : I → Matrix B A ℂ) (ht : Kraus.IsTP K) (x : A → ℂ) :
    ∑ i, Complex.normSq (amplitude (K i *ᵥ x) : ℂ) =
      Complex.normSq (amplitude x : ℂ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.mul_conj, Complex.conj_ofReal, square]
  have h (i : I) :
      star (K i *ᵥ x) ⬝ᵥ (K i *ᵥ x) = star x ⬝ᵥ ((K i)ᴴ * K i) *ᵥ x := by
    rw [← mulVec_mulVec, star_dotProduct_mulVec (K i)ᴴ, conjTranspose_conjTranspose]
  simp_rw [h]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, ht, Matrix.one_mulVec]

private theorem conditional [Fintype A] [DecidableEq A] [Fintype B] [Fintype I]
    [Nonempty I] (K : I → Matrix B A ℂ) (ht : Kraus.IsTP K) (x : A → ℂ) :
    ∃ t : I → ℂ, (∑ i, Complex.normSq (t i)) = 1 ∧
      ∀ i, (amplitude x : ℂ) * t i = amplitude (K i *ᵥ x) := by
  classical
  have h := conservation K ht x
  by_cases hx : (amplitude x : ℂ) = 0
  · obtain ⟨i⟩ := ‹Nonempty I›
    rw [hx, map_zero] at h
    refine ⟨fun j ↦ if j = i then 1 else 0, by simp, fun j ↦ ?_⟩
    rw [hx, zero_mul, eq_comm, ← Complex.normSq_eq_zero]
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)).mp h j (mem_univ _)
  refine ⟨fun i ↦ amplitude (K i *ᵥ x) / (amplitude x : ℂ), ?_, fun i ↦ ?_⟩
  · simp only [Complex.normSq_div, ← Finset.sum_div, h, div_self (mt Complex.normSq_eq_zero.mp hx)]
  rw [mul_div_cancel₀ _ hx]

section Blocks

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

private def block (K : Matrix B A ℂ) (t : ℂ) : Matrix (B ⊕ C) (A ⊕ C) ℂ :=
  fromBlocks K 0 0 (t • 1)

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
private theorem block_tp [Fintype I] [DecidableEq A] (K : I → Matrix B A ℂ)
    (hk : Kraus.IsTP K) {t : I → ℂ} (ht : ∑ i, Complex.normSq (t i) = 1) :
    Kraus.IsTP (fun i ↦ block (C := C) (K i) (t i)) := by
  have he : (∑ i, star (t i) * t i) = 1 := by
    simp only [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      ← Complex.ofReal_sum, ht, Complex.ofReal_one]
  unfold Kraus.IsTP at hk ⊢
  simp only [block, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_smul,
    conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  ext (a | a) (b | b)
  · simpa only [Matrix.sum_apply, fromBlocks_apply₁₁, Matrix.one_apply, Sum.inl.injEq] using
      congrArg (fun M ↦ M a b) hk
  · simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply]
  simp only [Matrix.sum_apply, fromBlocks_apply₂₂, Matrix.smul_apply, ← Finset.sum_smul, he,
    one_smul, Matrix.one_apply, Sum.inr.injEq]

private theorem block_left (K : Matrix B A ℂ) (t : ℂ) :
    block (C := C) K t * basisInclusion inl = basisInclusion inl * K := by
  ext (i | j) k
  · rw [mul_basisInclusion_apply]
    exact (basisInclusion_mul_apply_self inl K i k).symm
  simp [block, basisInclusion, Matrix.mul_apply, Matrix.one_apply]

omit [Fintype B] in
private theorem block_right (K : Matrix B A ℂ) (t : ℂ) :
    block (C := C) K t * basisInclusion inr = t • basisInclusion inr := by
  ext i k
  rw [mul_basisInclusion_apply]
  change block (C := C) K t i (Sum.inr k) = t * (1 : Matrix (B ⊕ C) (B ⊕ C) ℂ) i (Sum.inr k)
  cases i <;> simp [block, Matrix.one_apply]

end Blocks

variable [Fintype V] [DecidableEq V]
  {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)] {W : Bundle V}

/-- Use the two summands as a local flag at every party. -/
abbrev rooms (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (W : Bundle V) : Bundle V where
  basis v := X v ⊕ W.basis v

/-- All local flags are in the active sector. -/
def active (W : Bundle V) (x : Config X → ℂ) : (rooms X W).Ket :=
  (piKronecker fun v ↦ basisInclusion (inl : X v ↪ X v ⊕ W.basis v)) *ᵥ x

/-- All local flags are in the idle sector. -/
def idle (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (w : W.Ket) : (rooms X W).Ket :=
  (piKronecker fun v ↦ basisInclusion (inr : W.basis v ↪ X v ⊕ W.basis v)) *ᵥ w

/-- The idle sector carries the length of the active state at
each history. -/
def control (x : Config X → ℂ) (w : W.Ket) (b : Bool) : (rooms X W).Ket :=
  if b then active W x else (amplitude x : ℂ) • idle X w

private theorem action_active (K : ∀ v, Matrix (Y v) (X v) ℂ) (t : V → ℂ)
    (x : Config X → ℂ) :
    (piKronecker fun v ↦ block (C := W.basis v) (K v) (t v)) *ᵥ active W x =
      active W (piKronecker K *ᵥ x) := by
  rw [active, active, mulVec_mulVec, mulVec_mulVec, piKronecker_mul, piKronecker_mul]
  simp_rw [block_left]

private theorem action_idle (K : ∀ v, Matrix (Y v) (X v) ℂ) (t : V → ℂ) (w : W.Ket) :
    (piKronecker fun v ↦ block (C := W.basis v) (K v) (t v)) *ᵥ idle X w =
      (∏ v, t v) • idle Y w := by
  rw [idle, idle, mulVec_mulVec, piKronecker_mul]
  simp_rw [block_right]
  rw [piKronecker_pi_smul, Matrix.smul_mulVec]

private abbrev Trial (X Y : V → Type) := (v : V) → KrausFamily (X v) (Y v)

private abbrev Report (k : Trial X Y) := (v : V) → (k v).Index

private def op (k : Trial X Y) (o : Report k) : Matrix (Config Y) (Config X) ℂ :=
  piKronecker fun v ↦ (k v).op (o v)

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (Y v)] in
private theorem trial_tp (k : Trial X Y) (hk : ∀ v, (k v).IsTP) : Kraus.IsTP (op k) := by
  unfold Kraus.IsTP
  simp only [op, conjTranspose_piKronecker, piKronecker_mul]
  rw [sum_piKronecker (fun v i ↦ ((k v).op i)ᴴ * (k v).op i)]
  refine Eq.trans ?_ piKronecker_one
  exact congrArg piKronecker (funext fun v ↦ hk v)

private theorem layer (k : Trial X Y) (hk : ∀ v, (k v).IsTP)
    (x : Config X → ℂ) (w : W.Ket)
    (t : (v : V) → (k v).Index → ℂ) (ht : ∀ v, ∑ i, Complex.normSq (t v i) = 1)
    (hs : ∀ o, (amplitude x : ℂ) * ∏ v, t v (o v) = amplitude (op k o *ᵥ x)) :
    Implements (control x w) (fun o ↦ control (op k o *ᵥ x) w) := by
  let L : Trial (rooms X W).basis (rooms Y W).basis := fun v ↦
    KrausFamily.mk _ fun i ↦ block ((k v).op i) (t v i)
  refine Implements.onsite L (fun v ↦ block_tp _ (hk v) (ht v)) ?_
  intro o
  refine ⟨o, 1, fun b ↦ ?_⟩
  rw [one_smul]
  change (piKronecker fun v ↦ block (C := W.basis v) ((k v).op (o v)) (t v (o v))) *ᵥ _ = _
  cases b
  · simp only [control, Bool.false_eq_true, ↓reduceIte, mulVec_smul, action_idle,
      smul_smul, hs o]
  simp only [control, ↓reduceIte, action_active, op]

private theorem single [∀ v, Nonempty (X v)] (u : V)
    (k : Trial X Y) (hk : ∀ v, (k v).IsTP)
    (hs : ∀ v, v ≠ u → Subsingleton (k v).Index) (x : Config X → ℂ) (w : W.Ket) :
    Implements (control x w) (fun o ↦ control (op k o *ᵥ x) w) := by
  classical
  let o₀ : Report k := fun v ↦ (hk v).nonempty_index.some
  let _ : Nonempty (Report k) := ⟨o₀⟩
  let e : Report k ≃ (k u).Index :=
    { toFun o := o u
      invFun j := Function.update o₀ u j
      left_inv o := by
        funext v
        by_cases h : v = u
        · subst v
          exact Function.update_self _ _ _
        exact (hs v h).elim _ _
      right_inv j := Function.update_self _ _ _ }
  obtain ⟨t, ht, hp⟩ := conditional (op k) (trial_tp k hk) x
  let p : (v : V) → (k v).Index → ℂ := fun v i ↦ if h : v = u then t (e.symm (h ▸ i)) else 1
  apply layer k hk x w p
  · intro v
    by_cases h : v = u
    · subst v
      simpa only [p, ↓reduceDIte] using
        (e.symm.sum_comp (fun i ↦ Complex.normSq (t i))).trans ht
    let _ := hs v h
    let _ := uniqueOfSubsingleton (o₀ v)
    rw [Fintype.sum_unique]
    simp [p, h]
  intro o
  rw [Fintype.prod_eq_single u (fun v hv ↦ by simp [p, hv])]
  simp only [p, ↓reduceDIte]
  change _ * t (e.symm (e o)) = _
  rw [Equiv.symm_apply_apply, hp]

/-- Split a local instrument before or after a serialization step. -/
private structure Split [DecidableEq A] [Fintype B] (k : KrausFamily A B)
    (first : Prop) where
  mid : Type
  [fixed : Fintype mid]
  [dec : DecidableEq mid]
  left : KrausFamily A mid
  right : KrausFamily mid B
  tpL : left.IsTP
  tpR : right.IsTP
  subL : ¬first → Subsingleton left.Index
  subR : first ∨ Subsingleton k.Index → Subsingleton right.Index
  combine : left.Index → right.Index → k.Index
  combine_eq : ∀ i j, right.op j * left.op i = k.op (combine i j)

attribute [local instance] Split.fixed Split.dec

private theorem split_exists [Finite A] [DecidableEq A] [Fintype B]
    (k : KrausFamily A B) (hk : k.IsTP) (b : Prop) : Nonempty (Split k b) := by
  classical
  let _ := Fintype.ofFinite A
  by_cases h : b
  · exact ⟨{ mid := B, left := k, right := KrausFamily.single 1, tpL := hk
             tpR := by simp [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
             subL := fun hf ↦ (hf h).elim
             subR := fun _ ↦ inferInstanceAs (Subsingleton Unit)
             combine := fun i _ ↦ i
             combine_eq := fun _ _ ↦ Matrix.one_mul _ }⟩
  exact ⟨{ mid := A, left := KrausFamily.single 1, right := k, tpR := hk
           tpL := by simp [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
           subL := fun _ ↦ inferInstanceAs (Subsingleton Unit)
           subR := fun hs ↦ hs.resolve_left h
           combine := fun _ j ↦ j
           combine_eq := fun _ _ ↦ Matrix.mul_one _ }⟩

private theorem serial [∀ v, Nonempty (X v)] (u : V) (S : Finset V) (k : Trial X Y)
    (hk : ∀ v, (k v).IsTP) (hs : ∀ v, v ∉ S → Subsingleton (k v).Index)
    (x : Config X → ℂ) (w : W.Ket) :
    Implements (control x w) (fun o ↦ control (op k o *ᵥ x) w) := by
  induction S using Finset.induction_on generalizing X with
  | empty => exact single u k hk (fun v _ ↦ hs v (notMem_empty _)) x w
  | @insert a S _ ih =>
    let p := fun v ↦ (split_exists (k v) (hk v) (v = a)).some
    let Z := fun v ↦ (p v).mid
    let _ : ∀ v, Nonempty (Z v) := fun v ↦ (p v).tpL.nonempty_target
    let l : Trial X Z := fun v ↦ (p v).left
    let r : Trial Z Y := fun v ↦ (p v).right
    refine (single a l (fun v ↦ (p v).tpL) (fun v ↦ (p v).subL) x w).append fun i ↦ ?_
    have hg (v : V) (hv : v ∉ S) : Subsingleton (r v).Index := by
      apply (p v).subR
      by_cases h : v = a
      · exact Or.inl h
      exact Or.inr (hs v (by simpa [h] using hv))
    apply (ih r (fun v ↦ (p v).tpR) hg (op l i *ᵥ x)).mono
    intro j
    let o : Report k := fun v ↦ (p v).combine (i v) (j v)
    refine ⟨o, 1, fun b ↦ ?_⟩
    have he : op r j * op l i = op k o := by
      unfold op
      rw [piKronecker_mul]
      exact congrArg piKronecker (funext fun v ↦ (p v).combine_eq (i v) (j v))
    rw [one_smul, mulVec_mulVec, he]

private theorem sites (L : Layer (Geometry.sites V) KrausGate X Y)
    (h : L.Forall KrausGate.ev KrausFamily.IsTP) :
    ∃ k : Trial X Y, (∀ v, (k v).IsTP) ∧
      ∀ o, ∃ i, op k o = L.kraus KrausGate.ev i := by
  let k : Trial X Y := fun v ↦ if hv : v ∈ L.cells then
    (L.gateFamily KrausGate.ev ⟨v,hv⟩).reindex (siteEquiv X v).symm (siteEquiv Y v).symm
    else L.onsite ⟨v, by rwa [L.mem_biUnion_sites_iff]⟩
  refine ⟨k, ?_, fun o ↦ ?_⟩
  · intro v
    by_cases hv : v ∈ L.cells
    · rw [show k v = _ from dite_eq_left hv]
      exact (h.1 ⟨v,hv⟩).reindex _ _
    rw [show k v = _ from dite_eq_right hv]
    exact h.2 _
  have on (v : L.cells) : ∀ j : (k v).Index, ∃ i,
      (KrausGate.ev (L.gate v) i).submatrix (siteEquiv Y v).symm (siteEquiv X v).symm =
        (k v).op j := by
    rw [show k v = _ from dite_eq_left v.property]
    exact fun j ↦ ⟨j, rfl⟩
  have off (v : L.Free) : ∀ j : (k v).Index, ∃ i, (L.onsite v).op i = (k v).op j := by
    have hv := (L.mem_biUnion_sites_iff v).not.mp v.property
    rw [show k v = _ from dite_eq_right hv]
    exact fun j ↦ ⟨j, rfl⟩
  choose i hi using fun v : L.cells ↦ on v (o v)
  choose j hj using fun v : L.Free ↦ off v (o v)
  refine ⟨(i,j), ?_⟩
  rw [Layer.kraus_eq_piKronecker_siteKraus KrausGate.ev L (i,j)]
  refine congrArg piKronecker (funext fun v ↦ ?_)
  unfold Layer.siteKraus
  by_cases hv : v ∈ L.cells
  · rw [dite_eq_left hv]
    exact (hi ⟨v,hv⟩).symm
  rw [dite_eq_right hv]
  exact (hj ⟨v,(L.mem_biUnion_sites_iff v).not.mpr hv⟩).symm

private theorem phase [Fintype A] {y : A → ℂ} (hy : star y ⬝ᵥ y = 1) (z : ℂ) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ (amplitude (z • y) : ℂ) * c = z := by
  have hn : Complex.normSq (amplitude (z • y) : ℂ) = Complex.normSq z := by
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj, Complex.conj_ofReal, square, star_smul, smul_dotProduct,
      dotProduct_smul, hy, smul_eq_mul, smul_eq_mul, mul_one, Complex.star_def,
      mul_comm, Complex.mul_conj]
  by_cases h : (amplitude (z • y) : ℂ) = 0
  · rw [h, map_zero] at hn
    exact ⟨1, map_one _, by rw [h, zero_mul]; exact (Complex.normSq_eq_zero.mp hn.symm).symm⟩
  exact ⟨z / (amplitude (z • y) : ℂ), by
    rw [Complex.normSq_div, ← hn, div_self (mt Complex.normSq_eq_zero.mp h)],
    mul_div_cancel₀ _ h⟩

private theorem leaf (u : V) {y : Config X → ℂ} (hy : star y ⬝ᵥ y = 1)
    (z : ℂ) (w : W.Ket) :
    Sends (control (z • y) w) (control y w) := by
  obtain ⟨c, hc, he⟩ := phase hy z
  let t := fun v : V ↦ if v = u then c else 1
  have ht : ∏ v, t v = c := by
    rw [Fintype.prod_eq_single u (fun v hv ↦ by simp [t, hv])]
    simp [t]
  let K : Trial (rooms X W).basis (rooms X W).basis :=
    fun v ↦ KrausFamily.single (block (1 : Matrix (X v) (X v) ℂ) (t v))
  have hk (v : V) : (K v).IsTP := by
    apply block_tp (I := Unit) (K := fun _ ↦ (1 : Matrix (X v) (X v) ℂ)) (t := fun _ ↦ t v)
    · simp [Kraus.IsTP]
    by_cases h : v = u <;> simp [t, h, hc]
  refine Implements.onsite K hk fun _ ↦ ⟨(), z, fun b ↦ ?_⟩
  change (piKronecker fun v ↦ block (C := W.basis v) (1 : Matrix (X v) (X v) ℂ) (t v)) *ᵥ
    control (z • y) w b = z • control y w b
  cases b
  · simp only [control, Bool.false_eq_true, ↓reduceIte, mulVec_smul, action_idle, ht,
      smul_smul, he, amplitude_one hy, mul_one]
  simp only [control, ↓reduceIte, action_active, piKronecker_one, Matrix.one_mulVec]
  rw [active, active, mulVec_smul]

private theorem run (u : V) (w : W.Ket) :
    ∀ {X Y : V → Type} (c : Circuit (Geometry.sites V) KrausGate X Y)
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)] [∀ v, Nonempty (X v)],
    c.Forall KrausGate.ev KrausFamily.IsTP →
    ∀ (x : Config X → ℂ) (y : Config Y → ℂ), star y ⬝ᵥ y = 1 →
    (∀ i, ∃ z : ℂ, c.kraus KrausGate.ev i *ᵥ x = z • y) →
    Sends (control x w) (control y w) := by
  intro X Y c
  induction c with
  | done X =>
    intro f d f' d' hn
    obtain rfl : f = f' := Subsingleton.elim _ _
    obtain rfl : d = d' := Subsingleton.elim _ _
    intro _ x y hy h
    obtain ⟨z, hz⟩ := h ()
    change (1 : Matrix (Config X) (Config X) ℂ) *ᵥ x = z • y at hz
    rw [Matrix.one_mulVec] at hz
    rw [hz]
    exact leaf u hy z w
  | @step X Y Z _ _ L next ih =>
    intro _ _ _ _ _ hc x y hy h
    obtain ⟨k, hk, he⟩ := sites L hc.1
    let _ : ∀ v, Nonempty (Y v) := fun v ↦ (hk v).nonempty_target
    refine (serial u univ k hk (fun v hv ↦ (hv (mem_univ v)).elim) x w).append fun o ↦ ?_
    obtain ⟨i, hi⟩ := he o
    rw [hi]
    apply ih i (hc.2 i) _ _ hy
    intro j
    rw [mulVec_mulVec]
    exact h ⟨i,j⟩

/-- Coherently switch an arbitrary deterministic conversion of
pure states on or off. All parties carry the same flag and the
idle state can be entangled. The public records have the same
amplitudes in the two sectors. -/
theorem coherent {D R : Bundle V} (u : V) {x : D.Ket} {y : R.Ket}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (h : Sends (fun _ : Unit ↦ x) (fun _ ↦ y)) (w : W.Ket) :
    Sends (fun b : Bool ↦ if b then active W x else idle D.basis w)
      (fun b ↦ if b then active W y else idle R.basis w) := by
  obtain ⟨c, hc, he⟩ := h
  have hr := run u w c hc x y hy (fun i ↦ by
    obtain ⟨_, z, hz⟩ := he i
    exact ⟨z, hz ()⟩)
  unfold control at hr
  simpa only [amplitude_one hx, amplitude_one hy, one_smul] using hr

end Bypass

end QuantumCircuit.PureLOCC
