/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Model.CoherentBypass
public import QICLean.Channel.Entanglement.Repeater.Relays

/-!
# A pure catalyst from a deterministic multicopy LOCC conversion

The coherent sum of the successive input/output stocks can be
returned exactly. The active summand performs the multicopy
conversion. On all other summands only the local registers change
order. The catalyst is pure and can be entangled across all parties.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.PureLOCC

open Matrix ManyBody Finset
open scoped Matrix Kronecker

open QuantumInfo.Repeater Bypass

variable {V : Type} {X Y : Bundle V}

/-- A pure state with its expansion in distinct product basis
configurations. The terms can include zeros. -/
structure Expansion (V : Type) where
  space : Bundle V
  Index : Type
  [finite : Fintype Index]
  code : Index ↪ space.Label
  coeff : Index → ℂ

attribute [instance] Expansion.finite

namespace Expansion

/-- Expand any pure state in its entire computational basis. -/
def ofKet [Fintype V] [DecidableEq V] (x : X.Ket) : Expansion V where
  space := X
  Index := X.Label
  code := Function.Embedding.refl _
  coeff := x
  finite := by infer_instance

/-- Empty tensor product. -/
def vacuum (V : Type) : Expansion V where
  space := { basis := fun _ ↦ Unit }
  Index := Unit
  code := ⟨fun _ _ ↦ (), fun _ _ _ ↦ Subsingleton.elim _ _⟩
  coeff _ := 1

/-- Multiply the two expansions, grouping all systems by party. -/
def times (x y : Expansion V) : Expansion V where
  space := x.space.prod y.space
  Index := x.Index × y.Index
  code := ⟨fun i ↦ pair (x.code i.1) (y.code i.2), by
    intro i j h
    exact Prod.ext
      (x.code.injective (funext fun v ↦ congrArg Prod.fst (congrFun h v)))
      (y.code.injective (funext fun v ↦ congrArg Prod.snd (congrFun h v)))⟩
  coeff i := x.coeff i.1 * y.coeff i.2

/-- True tensor powers in the local product bases. -/
def copies (x : Expansion V) : ℕ → Expansion V
  | 0 => vacuum V
  | n + 1 => x.times (x.copies n)

/-- A coherent direct sum with a copy of the flag at each party. -/
def plus [Nonempty V] (x y : Expansion V) : Expansion V where
  space := rooms x.space.basis y.space
  Index := x.Index ⊕ y.Index
  code := ⟨Sum.elim (fun i v ↦ Sum.inl (x.code i v)) (fun j v ↦ Sum.inr (y.code j v)), by
    obtain ⟨u⟩ := ‹Nonempty V›
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (x.code.injective
        (funext fun v ↦ Sum.inl.inj (congrFun h v)))
    · exact (Sum.inl_ne_inr (congrFun h u)).elim
    · exact (Sum.inr_ne_inl (congrFun h u)).elim
    exact congrArg Sum.inr (y.code.injective
      (funext fun v ↦ Sum.inr.inj (congrFun h v)))⟩
  coeff := Sum.elim x.coeff y.coeff

/-- Squared length of the coefficient vector. -/
def mass (x : Expansion V) : ℝ := ∑ i, Complex.normSq (x.coeff i)

theorem mass_times (x y : Expansion V) : (x.times y).mass = x.mass * y.mass := by
  change (∑ i : x.Index × y.Index, Complex.normSq (x.coeff i.1 * y.coeff i.2)) = _
  simp only [Fintype.sum_prod_type, Complex.normSq_mul, ← Finset.mul_sum, ← Finset.sum_mul, mass]

theorem mass_plus [Nonempty V] (x y : Expansion V) : (x.plus y).mass = x.mass + y.mass := by
  change (∑ i : x.Index ⊕ y.Index, Complex.normSq (Sum.elim x.coeff y.coeff i)) = _
  rw [Fintype.sum_sum_type]
  rfl

theorem mass_copies {x : Expansion V} (hx : x.mass = 1) (n : ℕ) :
    (x.copies n).mass = 1 := by
  induction n with
  | zero =>
    change (∑ _ : Unit, Complex.normSq 1) = 1
    simp
  | succ n ih => rw [copies, mass_times, hx, ih, one_mul]

variable [Fintype V] [DecidableEq V]

/-- The distributed state vector represented by an expansion. -/
def state (x : Expansion V) : x.space.Ket :=
  ∑ i, x.coeff i • ket (x.code i)

theorem state_ofKet (x : X.Ket) : (ofKet x).state = x := ket_expand x

theorem norm (x : Expansion V) : star x.state ⬝ᵥ x.state = (x.mass : ℂ) := by
  classical
  have h (i j : x.Index) :
      star (ket (x.code i)) ⬝ᵥ ket (x.code j) = if j = i then 1 else 0 := by
    rw [dotProduct, sum_eq_single_of_mem (x.code i) (mem_univ _)]
    · simp [ket, x.code.injective.eq_iff, eq_comm]
    intro u _ hu
    simp [ket, hu]
  simp only [state, star_sum, star_smul, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, h, smul_eq_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ↓reduceIte, mass, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj]

theorem unit {x : Expansion V} (hx : x.mass = 1) : star x.state ⬝ᵥ x.state = 1 := by
  rw [norm, hx, Complex.ofReal_one]

omit [DecidableEq V] in
theorem state_times (x y : Expansion V) :
    (x.times y).state = tensor x.state y.state := by
  change (∑ i : x.Index × y.Index, (x.coeff i.1 * y.coeff i.2) • ket (pair (x.code i.1)
    (y.code i.2))) = _
  simp only [state, Fintype.sum_prod_type, tensor_sum_left, tensor_sum_right, tensor_smul_left,
    tensor_smul_right, tensor_ket, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp only [mul_comm]

private theorem enter (f : (v : V) → X.basis v ↪ Y.basis v) (a : X.Label) :
    (piKronecker fun v ↦ basisInclusion (f v)) *ᵥ ket a =
      ket (X := Y) (fun v ↦ f v (a v)) := by
  rw [piKronecker_basisInclusion]
  funext i
  simp only [ket, mulVec, dotProduct, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte, basisInclusion, submatrix_apply, id_eq, Matrix.one_apply]
  rfl

theorem state_plus [Nonempty V] (x y : Expansion V) :
    (x.plus y).state = active y.space x.state + idle x.space.basis y.state := by
  change (∑ i : x.Index ⊕ y.Index, Sum.elim x.coeff y.coeff i •
    ket ((x.plus y).code i)) = _
  rw [Fintype.sum_sum_type, active, idle, state, state, Matrix.mulVec_sum, Matrix.mulVec_sum]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_smul]
    exact congrArg (x.coeff i • ·) (enter (X := x.space) (Y := (x.plus y).space)
      (fun _ ↦ Function.Embedding.inl) (x.code i)).symm
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_smul]
  exact congrArg (y.coeff i • ·) (enter (X := y.space) (Y := (x.plus y).space)
    (fun _ ↦ Function.Embedding.inr) (y.code i)).symm

end Expansion

namespace Expansion

/-- Match coefficients by a bijection preserving exactly what
each individual party can distinguish in the local basis. -/
def Matches (x y : Expansion V) : Prop :=
  ∃ e : x.Index ≃ y.Index, (∀ i, x.coeff i = y.coeff (e i)) ∧
    ∀ v i j, x.code i v = x.code j v ↔ y.code (e i) v = y.code (e j) v

namespace Matches

variable {x y z w : Expansion V}

theorem refl (x : Expansion V) : x.Matches x :=
  ⟨Equiv.refl _, fun _ ↦ rfl, fun _ _ _ ↦ Iff.rfl⟩

theorem symm (h : x.Matches y) : y.Matches x := by
  obtain ⟨e, he, hf⟩ := h
  exact ⟨e.symm, fun i ↦ by rw [he, Equiv.apply_symm_apply], fun v i j ↦ by
    rw [hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩

theorem trans (h : x.Matches y) (g : y.Matches z) : x.Matches z := by
  obtain ⟨e, he, hf⟩ := h
  obtain ⟨f, ha, hb⟩ := g
  exact ⟨e.trans f, fun i ↦ (he i).trans (ha _), fun v i j ↦ (hf v i j).trans (hb v _ _)⟩

theorem sends [Fintype V] [DecidableEq V] (h : x.Matches y) :
    Sends (fun _ : Unit ↦ x.state) (fun _ ↦ y.state) := by
  obtain ⟨e, he, hf⟩ := h
  have p := (Sends.relabel x.code (fun i ↦ y.code (e i)) hf).linear
    (D := fun _ : Unit ↦ x.Index) (fun _ i ↦ x.coeff i) (fun _ i ↦ i)
  apply p.mono
  refine fun _ ↦ ⟨(), 1, fun _ ↦ ?_⟩
  rw [one_smul, state, ← e.sum_comp]
  simp only [he]

theorem times (h : x.Matches y) (k : z.Matches w) :
    (x.times z).Matches (y.times w) := by
  obtain ⟨e, he, hf⟩ := h
  obtain ⟨f, ha, hb⟩ := k
  refine ⟨e.prodCongr f, ?_, ?_⟩
  · rintro ⟨i,j⟩
    exact congrArg₂ (· * ·) (he i) (ha j)
  rintro v ⟨i,j⟩ ⟨r,s⟩
  change (x.code i v, z.code j v) = (x.code r v, z.code s v) ↔
    (y.code (e i) v, w.code (f j) v) = (y.code (e r) v, w.code (f s) v)
  simp only [Prod.mk.injEq, hf, hb]

theorem plus [Nonempty V] (h : x.Matches y) (k : z.Matches w) :
    (x.plus z).Matches (y.plus w) := by
  obtain ⟨e, he, hf⟩ := h
  obtain ⟨f, ha, hb⟩ := k
  refine ⟨e.sumCongr f, ?_, ?_⟩
  · rintro (i | j)
    · exact he i
    exact ha j
  rintro v (i | i) (j | j)
  · change (Sum.inl (x.code i v) : _ ⊕ z.space.basis v) = Sum.inl (x.code j v) ↔
      (Sum.inl (y.code (e i) v) : _ ⊕ w.space.basis v) = Sum.inl (y.code (e j) v)
    rw [Sum.inl.injEq, Sum.inl.injEq, hf]
  · exact iff_of_false (Sum.inl_ne_inr) (Sum.inl_ne_inr)
  · exact iff_of_false (Sum.inr_ne_inl) (Sum.inr_ne_inl)
  change (Sum.inr (z.code i v) : x.space.basis v ⊕ _) = Sum.inr (z.code j v) ↔
    (Sum.inr (w.code (f i) v) : y.space.basis v ⊕ _) = Sum.inr (w.code (f j) v)
  rw [Sum.inr.injEq, Sum.inr.injEq, hb]

end Matches

private theorem relabel (x y : Expansion V) (e : x.Index ≃ y.Index)
    (f : (v : V) → x.space.basis v ≃ y.space.basis v)
    (hw : ∀ i, x.coeff i = y.coeff (e i))
    (hc : ∀ i v, f v (x.code i v) = y.code (e i) v) : x.Matches y := by
  refine ⟨e, hw, fun v i j ↦ ?_⟩
  rw [← hc, ← hc, (f v).injective.eq_iff]

private def flipTimes (A B C : Type) : A × B × C ≃ B × A × C where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem flip_times (x y z : Expansion V) :
    (x.times (y.times z)).Matches (y.times (x.times z)) := by
  apply relabel _ _ (flipTimes _ _ _) (fun _ ↦ flipTimes _ _ _)
  · rintro ⟨i,j,k⟩
    exact mul_left_comm (x.coeff i) (y.coeff j) (z.coeff k)
  exact fun _ _ ↦ rfl

variable [Nonempty V]

private theorem swap (x y : Expansion V) : (x.plus y).Matches (y.plus x) := by
  apply relabel _ _ (Equiv.sumComm _ _) (fun _ ↦ Equiv.sumComm _ _)
  · rintro (i | i) <;> rfl
  rintro (i | i) v <;> rfl

private def flipPlus (A B C : Type) : A ⊕ B ⊕ C ≃ B ⊕ A ⊕ C :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (((Equiv.sumComm _ _).sumCongr (.refl _)).trans (Equiv.sumAssoc _ _ _))

private theorem flip_plus (x y z : Expansion V) :
    (x.plus (y.plus z)).Matches (y.plus (x.plus z)) := by
  apply relabel _ _ (flipPlus _ _ _) (fun _ ↦ flipPlus _ _ _)
  · rintro (i | (j | k)) <;> rfl
  rintro (i | (j | k)) v <;> rfl

private theorem distribute (x y z : Expansion V) :
    (x.times (y.plus z)).Matches ((x.times y).plus (x.times z)) := by
  apply relabel _ _ (Equiv.prodSumDistrib _ _ _) (fun _ ↦ Equiv.prodSumDistrib _ _ _)
  · rintro ⟨i,j | j⟩ <;> rfl
  rintro ⟨i,j | j⟩ v <;> rfl

/-- `stock x y n` consists of the `n+1` coherent sectors having
`n-i` input copies and `i` output copies. It is unnormalized. -/
def stock (x y : Expansion V) : ℕ → Expansion V
  | 0 => vacuum V
  | n + 1 => (x.copies (n + 1)).plus (y.times (stock x y n))

theorem mass_stock {x y : Expansion V} (hx : x.mass = 1) (hy : y.mass = 1) (n : ℕ) :
    (x.stock y n).mass = n + 1 := by
  induction n with
  | zero => simpa only [stock, copies, Nat.cast_zero, zero_add] using mass_copies hx 0
  | succ n ih =>
    rw [stock, mass_plus, mass_copies hx, mass_times, hy, ih, Nat.cast_succ]
    ring

/-- The same coherent stock can instead be split off from the
all-output end. -/
theorem rotate (x y : Expansion V) (n : ℕ) :
    (x.stock y (n + 1)).Matches ((y.copies (n + 1)).plus (x.times (x.stock y n))) := by
  induction n with
  | zero => exact swap (x.copies 1) (y.copies 1)
  | succ n ih =>
    rw [stock]
    refine ((Matches.refl _).plus ((Matches.refl _).times ih)).trans ?_
    refine ((Matches.refl _).plus (distribute _ _ _)).trans ?_
    refine (flip_plus _ _ _).trans ?_
    refine ((Matches.refl _).plus ?_)
    refine ((Matches.refl _).plus (flip_times _ _ _)).trans ?_
    exact (distribute x (x.copies (n + 1)) (y.times (x.stock y n))).symm

/-- Exact local dimension of the returned catalyst. It is the
divided difference of the `(n+1)`st power at the two local sizes. -/
theorem stock_card (x y : Expansion V) (v : V) (n : ℕ) :
    Fintype.card ((x.stock y n).space.basis v) =
      ∑ i ∈ range (n+1), Fintype.card (x.space.basis v) ^ i *
        Fintype.card (y.space.basis v) ^ (n-i) := by
  have hc (a : Expansion V) (k : ℕ) :
      Fintype.card ((a.copies k).space.basis v) = Fintype.card (a.space.basis v) ^ k := by
    induction k with
    | zero => exact Fintype.card_unit.trans (pow_zero _).symm
    | succ k ih =>
      exact (Fintype.card_prod (a.space.basis v) ((a.copies k).space.basis v)).trans
        (by rw [ih, pow_succ'])
  induction n with
  | zero =>
    simp only [zero_add, range_one, zero_tsub, pow_zero, mul_one, sum_singleton]
    exact Fintype.card_unit
  | succ n ih =>
    change Fintype.card (((x.copies (n+1)).space.basis v) ⊕
      (y.space.basis v × (x.stock y n).space.basis v)) = _
    rw [Fintype.card_sum, Fintype.card_prod, hc, sum_range_succ, ih, Nat.sub_self, pow_zero,
      mul_one, add_comm, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [Nat.succ_sub hi', pow_succ', mul_left_comm]

variable [Fintype V] [DecidableEq V]

private theorem activate (u : V) {x y : Expansion V} (hx : x.mass = 1) (hy : y.mass = 1)
    (h : Sends (fun _ : Unit ↦ x.state) (fun _ ↦ y.state)) (z : Expansion V) :
    Sends (fun _ : Unit ↦ (x.plus z).state) (fun _ ↦ (y.plus z).state) := by
  have g := (coherent u (unit hx) (unit hy) h z.state).linear (D := fun _ : Unit ↦ Bool)
    (fun _ _ ↦ 1) (fun _ b ↦ b)
  simpa only [Sends, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, one_smul, state_plus]
    using! g

private theorem switch (u : V) {x y : Expansion V} (hx : x.mass = 1) (hy : y.mass = 1)
    (n : ℕ) (h : Sends (fun _ : Unit ↦ (x.copies (n+1)).state)
      (fun _ ↦ (y.copies (n+1)).state)) :
    Sends (fun _ : Unit ↦ (x.times (x.stock y n)).state)
      (fun _ ↦ (y.times (x.stock y n)).state) := by
  cases n with
  | zero => exact h
  | succ n =>
    let z := y.times (x.times (x.stock y n))
    have hin : (x.times (x.stock y (n+1))).Matches ((x.copies (n+2)).plus z) :=
      (distribute x (x.copies (n+1)) (y.times (x.stock y n))).trans
        ((Matches.refl _).plus (flip_times x y _))
    have hout : (y.times (x.stock y (n+1))).Matches ((y.copies (n+2)).plus z) :=
      ((Matches.refl y).times (rotate x y n)).trans (distribute _ _ _)
    exact hin.sends.trans ((activate u (mass_copies hx _) (mass_copies hy _) h z).trans
      hout.symm.sends)

/-- The normalized coherent sum of the successive stocks. -/
def catalyst (x y : Expansion V) (n : ℕ) : (x.stock y n).space.Ket :=
  amp (n+1) • (x.stock y n).state

theorem catalyst_norm {x y : Expansion V} (hx : x.mass = 1) (hy : y.mass = 1) (n : ℕ) :
    star (x.catalyst y n) ⬝ᵥ x.catalyst y n = 1 := by
  rw [catalyst, star_smul, star_amp, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, amp_sq, norm, mass_stock hx hy]
  rw [show (((n : ℝ) + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) by norm_cast]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

/-- A deterministic finite-round LOCC conversion of `n+1` copies
gives a one-copy conversion with an exact pure multipartite
catalyst. The catalyst is returned in product with the output. -/
theorem catalysis (u : V) {x y : Expansion V} (hx : x.mass = 1) (hy : y.mass = 1)
    (n : ℕ) (h : Sends (fun _ : Unit ↦ (x.copies (n+1)).state)
      (fun _ ↦ (y.copies (n+1)).state)) :
    Sends (fun _ : Unit ↦ tensor x.state (x.catalyst y n))
      (fun _ ↦ tensor y.state (x.catalyst y n)) := by
  have g := (switch u hx hy n h).linear (D := fun _ : Unit ↦ Unit)
    (fun _ _ ↦ amp (n+1)) (fun _ _ ↦ ())
  simpa only [Sends, Fintype.sum_unique, state_times, catalyst, tensor_smul_right] using! g

end Expansion

end QuantumCircuit.PureLOCC
