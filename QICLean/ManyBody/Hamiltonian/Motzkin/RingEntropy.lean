/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.RingZeroModes
public import QICLean.ManyBody.Hamiltonian.Motzkin.RingCut
import QICLean.ManyBody.Sites.BlockedCutEntropy

/-!
# Half-ring entropy of the zero modes of the chiral ring

A zero mode of the ring `Motzkin.ringChain` on `6 p + 1` sites is a superposition over the
position `x` of the first wall. For a fixed interval of `3 p` sites, one of the two Motzkin states
at labels tagged by `x` is cut away from its centre by at least `p - 1` sites: the two layers are
read from sites at distance `2 p`, and a Motzkin state has little entropy only when an end of the
interval lies symmetrically to its wall. The superposition is therefore a sum of sixteen
pieces, according to the layer, the side of the cut that contains the wall, the longer of the
outer parts, and whether the word is high at the cut. In each piece the shared colours label
blocks of weight at most `2⁻ᵏ`.

## Main results

* `Motzkin.exists_fits` — one of the layers is cut away from its centre.
* `Motzkin.regionEntropy_ring_ge` — the entropy bound `(k - 8) log 2` for `2 k + 1 ≤ p`.
-/

public section

open Matrix ManyBody

namespace Motzkin

open Letter
open Fin.CommRing

variable {p : ℕ}

/-! ### Geometry -/

/-- The site from which a layer is read. -/
def layerStart (layer : Bool) (x : Fin (ringLength p)) : Fin (ringLength p) :=
  if layer then x + ((2 * p : ℕ) : Fin (ringLength p)) else x

/-- The length of the first part of a word read from `z`: up to the end of the side of the cut
that contains `z`. -/
def lenA (p : ℕ) (side : Bool) (z : ℕ) : ℕ := if side then 3 * p - z else 6 * p + 1 - z

/-- The length of the middle part: the other side of the cut. -/
def lenB (p : ℕ) (side : Bool) : ℕ := if side then 3 * p + 1 else 3 * p

/-- The length of the last part. -/
def lenC (p : ℕ) (side : Bool) (z : ℕ) : ℕ := if side then z else z - 3 * p

/-- The bond before `z` lies inside the given side of the cut. -/
def Inside (p : ℕ) (side : Bool) (z : ℕ) : Prop :=
  if side then 1 ≤ z ∧ z < 3 * p else 3 * p + 1 ≤ z ∧ z < 6 * p + 1

/-- A layer, a side and a direction fit a wall position when the layer is cut away from its
centre. -/
def Fits (k : ℕ) (t : Bool × Bool × Bool) (x : Fin (ringLength p)) : Prop :=
  Inside p t.2.1 (layerStart t.1 x).val ∧
    CutLengths t.2.2 (lenA p t.2.1 (layerStart t.1 x).val) (lenB p t.2.1)
      (lenC p t.2.1 (layerStart t.1 x).val) k

theorem val_add_natCast {N : ℕ} [NeZero N] (z : Fin N) {i : ℕ} (hi : i < N) :
    (z + (i : Fin N)).val = if z.val + i < N then z.val + i else z.val + i - N := by
  have := z.isLt
  rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hi]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- For every position of the wall, one of the layers is cut away from its centre. -/
theorem exists_fits {k : ℕ} (hk : 2 * k + 1 ≤ p) (x : Fin (ringLength p)) :
    ∃ t, Fits k t x := by
  have hL : ringLength p = 6 * p + 1 := rfl
  have hx := x.isLt
  have hz := val_add_natCast x (i := 2 * p) (by omega)
  by_contra hcon
  push Not at hcon
  have h1 := hcon (false, true, true)
  have h2 := hcon (false, true, false)
  have h3 := hcon (false, false, true)
  have h4 := hcon (false, false, false)
  have h5 := hcon (true, true, true)
  have h6 := hcon (true, true, false)
  have h7 := hcon (true, false, true)
  have h8 := hcon (true, false, false)
  simp only [Fits, Inside, CutLengths, lenA, lenB, lenC, layerStart, ite_true, ite_false,
    Bool.false_eq_true] at h1 h2 h3 h4 h5 h6 h7 h8
  split_ifs at hz <;> omega

theorem lengths_add {side : Bool} {z : ℕ} (h : Inside p side z) :
    ringLength p = lenA p side z + lenB p side + lenC p side z := by
  have hL : ringLength p = 6 * p + 1 := rfl
  cases side <;> simp only [Inside, lenA, lenB, lenC, ite_true, ite_false, Bool.false_eq_true]
    at h ⊢ <;> omega

/-- The side of the cut covered by the middle part. -/
def MiddleSite (p : ℕ) (side : Bool) (v : Fin (ringLength p)) : Prop :=
  if side then 3 * p ≤ v.val else v.val < 3 * p

/-- The middle part of a word is read from the sites of the middle side, in an order that does not
depend on the starting site. -/
theorem middle_eq {side : Bool} {z z' : Fin (ringLength p)} (h : Inside p side z.val)
    (h' : Inside p side z'.val) {ℓ ℓ' : Fin (ringLength p) → Letter}
    (heq : ∀ v, MiddleSite p side v → ℓ v = ℓ' v) :
    ((List.ofFn (readFrom z ℓ)).drop (lenA p side z.val)).take (lenB p side) =
      ((List.ofFn (readFrom z' ℓ')).drop (lenA p side z'.val)).take (lenB p side) := by
  have hL : ringLength p = 6 * p + 1 := rfl
  have hN := lengths_add h
  have hN' := lengths_add h'
  refine List.ext_getElem ?_ fun i hi hi' ↦ ?_
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · simp only [List.length_take, List.length_drop, List.length_ofFn] at hi hi'
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, readFrom]
    have hsite (z : Fin (ringLength p)) (h : Inside p side z.val)
        (hlt : lenA p side z.val + i < ringLength p) :
        (z + (⟨lenA p side z.val + i, hlt⟩ : Fin (ringLength p))).val =
          (if side then 3 * p + i else i) := by
      have h1 := val_add_natCast z hlt
      have h2 : ((lenA p side z.val + i : ℕ) : Fin (ringLength p)) =
          ⟨lenA p side z.val + i, hlt⟩ :=
        Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt hlt])
      rw [h2] at h1
      rw [h1]
      cases side <;> simp only [Inside, lenA, lenB, ite_true, ite_false, Bool.false_eq_true]
        at h hi ⊢ <;> split_ifs <;> omega
    have h1 := hsite z h (by omega)
    have h2 := hsite z' h' (by omega)
    rw [show z + (⟨lenA p side z.val + i, by omega⟩ : Fin (ringLength p)) =
      z' + ⟨lenA p side z'.val + i, by omega⟩ from Fin.ext (h1.trans h2.symm)]
    refine heq _ ?_
    rw [MiddleSite, h2]
    cases side <;> simp only [lenB, ite_true, ite_false, Bool.false_eq_true] at hi ⊢ <;> omega

/-- The outer parts of a word are read from the sites of the other side. -/
theorem outer_eq {side : Bool} {z : Fin (ringLength p)} (h : Inside p side z.val)
    {ℓ ℓ' : Fin (ringLength p) → Letter} (heq : ∀ v, ¬ MiddleSite p side v → ℓ v = ℓ' v) :
    (List.ofFn (readFrom z ℓ)).take (lenA p side z.val) =
        (List.ofFn (readFrom z ℓ')).take (lenA p side z.val) ∧
      (List.ofFn (readFrom z ℓ)).drop (lenA p side z.val + lenB p side) =
        (List.ofFn (readFrom z ℓ')).drop (lenA p side z.val + lenB p side) := by
  have hL : ringLength p = 6 * p + 1 := rfl
  have hsite (i : ℕ) (hlt : i < ringLength p)
      (hi : i < lenA p side z.val ∨ lenA p side z.val + lenB p side ≤ i) :
      ¬ MiddleSite p side (z + (⟨i, hlt⟩ : Fin (ringLength p))) := by
    have h1 := val_add_natCast z hlt
    have h2 : ((i : ℕ) : Fin (ringLength p)) = ⟨i, hlt⟩ :=
      Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt hlt])
    rw [h2] at h1
    rw [MiddleSite, h1]
    cases side <;> simp only [Inside, lenA, lenB, ite_true, ite_false, Bool.false_eq_true]
      at h hi ⊢ <;> split_ifs <;> omega
  constructor
  · refine List.ext_getElem (by simp) fun i hi hi' ↦ ?_
    simp only [List.length_take, List.length_ofFn] at hi
    simp only [List.getElem_take, List.getElem_ofFn, readFrom]
    exact heq _ (hsite i (by omega) (Or.inl (by omega)))
  · refine List.ext_getElem (by simp) fun i hi hi' ↦ ?_
    simp only [List.length_drop, List.length_ofFn] at hi
    simp only [List.getElem_drop, List.getElem_ofFn, readFrom]
    exact heq _ (hsite _ (by omega) (Or.inr (by omega)))

/-- The type changes at the wall of a layer. -/
theorem IsTagged.type_at_wall (hp : 1 ≤ p) {e : Fin (ringLength p) → RingLabel}
    {x : Fin (ringLength p)} (h : IsTagged e x) (layer : Bool) :
    (e (layerStart layer x - 1)).d = !layer ∧ (e (layerStart layer x)).d = layer := by
  cases layer with
  | true =>
    have h1 := h.wall_fst hp (layerStart true x - 1)
    simp only [sub_add_cancel, layerStart, ite_true, decide_true, Bool.and_eq_true,
      Bool.not_eq_true'] at h1 ⊢
    exact h1
  | false =>
    have h1 := h.wall_snd hp (layerStart false x - 1)
    simp only [sub_add_cancel, layerStart, Bool.false_eq_true, ite_false, decide_true,
      Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
    exact h1

/-- Tags are determined by the types on the two sites of one wall. -/
theorem IsTagged.eq_of_wall (hp : 1 ≤ p) {e e' : Fin (ringLength p) → RingLabel}
    {x y : Fin (ringLength p)} (h : IsTagged e x) (h' : IsTagged e' y) (layer : Bool)
    (h1 : e (layerStart layer x - 1) = e' (layerStart layer x - 1))
    (h2 : e (layerStart layer x) = e' (layerStart layer x)) : x = y := by
  obtain ⟨h3, h4⟩ := h.type_at_wall hp layer
  rw [h1] at h3
  rw [h2] at h4
  cases layer with
  | true =>
    have h5 := h'.wall_fst hp (layerStart true x - 1)
    rw [sub_add_cancel, h3, h4] at h5
    have h6 : layerStart true x = y + ((2 * p : ℕ) : Fin (ringLength p)) := by simpa using h5
    exact add_right_cancel h6
  | false =>
    have h5 := h'.wall_snd hp (layerStart false x - 1)
    rw [sub_add_cancel, h3, h4] at h5
    have h6 : layerStart false x = y := by simpa using h5
    exact h6

/-! ### Weights -/

/-- The letters of a layer. -/
def layerLetters (layer : Bool) (u : Fin (ringLength p) → Letter × Letter) :
    Fin (ringLength p) → Letter :=
  fun v ↦ if layer then (u v).1 else (u v).2

/-- The word of a layer at labels tagged by `x`. -/
def layerWord (layer : Bool) (x : Fin (ringLength p)) (u : Fin (ringLength p) → Letter × Letter) :
    Fin (ringLength p) → Letter :=
  readFrom (layerStart layer x) (layerLetters layer u)

theorem sum_readFrom (z : Fin (ringLength p)) (G : (Fin (ringLength p) → Letter) → ℝ) :
    ∑ σ, G (readFrom z σ) = ∑ w, G w :=
  Fintype.sum_equiv (Equiv.arrowCongr (Equiv.addLeft z).symm (Equiv.refl Letter)) _ _
    fun _ ↦ rfl

/-- A condition on the word of one layer that carries the fraction `2⁻ᵏ` of the weight of the
words carries at most this fraction of the weight of both layers. -/
theorem two_pow_mul_sum_layerWord_le {k : ℕ} (layer : Bool) (x : Fin (ringLength p))
    (C : (Fin (ringLength p) → Letter) → Prop) [DecidablePred C]
    (hC : 2 ^ k * ∑ w, (if C w then amp [] (List.ofFn w) ^ 2 else 0) ≤ wordMass (ringLength p)) :
    2 ^ k * ∑ u : Fin (ringLength p) → Letter × Letter, (if C (layerWord layer x u) then
      ringAmp x (fun v ↦ (u v).1) (fun v ↦ (u v).2) ^ 2 else 0) ≤
        wordMass (ringLength p) * wordMass (ringLength p) := by
  have hpair (G : (Fin (ringLength p) → Letter × Letter) → ℝ) :
      ∑ u, G u = ∑ a : Fin (ringLength p) → Letter, ∑ b : Fin (ringLength p) → Letter,
        G fun v ↦ (a v, b v) := by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin (ringLength p)) (fun _ ↦ Letter)
      (fun _ ↦ Letter)).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  have hmass (z : Fin (ringLength p)) :
      ∑ a, amp [] (List.ofFn (readFrom z a)) ^ 2 = wordMass (ringLength p) :=
    sum_readFrom z fun w ↦ amp [] (List.ofFn w) ^ 2
  have hcond (z : Fin (ringLength p)) : ∑ a, (if C (readFrom z a) then
      amp [] (List.ofFn (readFrom z a)) ^ 2 else 0) =
        ∑ w, (if C w then amp [] (List.ofFn w) ^ 2 else 0) :=
    sum_readFrom z fun w ↦ if C w then amp [] (List.ofFn w) ^ 2 else 0
  have hle := mul_le_mul_of_nonneg_right hC (wordMass_nonneg (ringLength p))
  rw [hpair]
  cases layer with
  | true =>
    have h1 (a b : Fin (ringLength p) → Letter) :
        (if C (layerWord true x fun v ↦ (a v, b v)) then ringAmp x a b ^ 2 else 0) =
        (if C (readFrom (layerStart true x) a) then
          amp [] (List.ofFn (readFrom (layerStart true x) a)) ^ 2 else 0) *
            amp [] (List.ofFn (readFrom x b)) ^ 2 := by
      have : layerWord true x (fun v ↦ (a v, b v)) = readFrom (layerStart true x) a := rfl
      rw [this, ringAmp, mul_pow, ite_mul, zero_mul]
      rfl
    calc _ = 2 ^ k * ((∑ w, (if C w then amp [] (List.ofFn w) ^ 2 else 0)) *
          wordMass (ringLength p)) := by
          rw [← hcond (layerStart true x), ← hmass x, Finset.sum_mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ h1 a b)
      _ ≤ _ := by rw [← mul_assoc]; exact hle
  | false =>
    have h1 (a b : Fin (ringLength p) → Letter) :
        (if C (layerWord false x fun v ↦ (a v, b v)) then ringAmp x a b ^ 2 else 0) =
        (if C (readFrom x b) then amp [] (List.ofFn (readFrom x b)) ^ 2 else 0) *
          amp [] (List.ofFn (readFrom (layerStart true x) a)) ^ 2 := by
      have : layerWord false x (fun v ↦ (a v, b v)) = readFrom x b := rfl
      rw [this, ringAmp, mul_pow, ite_mul, zero_mul, mul_comm]
      rfl
    calc _ = 2 ^ k * ((∑ w, (if C w then amp [] (List.ofFn w) ^ 2 else 0)) *
          wordMass (ringLength p)) := by
          rw [← hcond x, ← hmass (layerStart true x), Finset.sum_mul_sum, Finset.sum_comm]
          exact congrArg _ (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ h1 a b)
      _ ≤ _ := by rw [← mul_assoc]; exact hle

/-! ### The entropy bound -/

private theorem sum_ringAmp_sq (x : Fin (ringLength p)) :
    ∑ u : Fin (ringLength p) → Letter × Letter,
      ringAmp x (fun v ↦ (u v).1) (fun v ↦ (u v).2) ^ 2 =
        wordMass (ringLength p) * wordMass (ringLength p) := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin (ringLength p)) (fun _ ↦ Letter)
    (fun _ ↦ Letter)).symm.sum_comp, Fintype.sum_prod_type]
  calc _ = ∑ a : Fin (ringLength p) → Letter, ∑ b : Fin (ringLength p) → Letter,
        amp [] (List.ofFn (readFrom (layerStart true x) a)) ^ 2 *
          amp [] (List.ofFn (readFrom x b)) ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_pow _ _ _
    _ = _ := by
        rw [← Finset.sum_mul_sum,
          sum_readFrom (layerStart true x) fun w ↦ amp [] (List.ofFn w) ^ 2,
          sum_readFrom x fun w ↦ amp [] (List.ofFn w) ^ 2]
        rfl

private theorem not_middleSite_of_wall (hp : 1 ≤ p) {side : Bool} {z : Fin (ringLength p)}
    (hin : Inside p side z.val) {v : Fin (ringLength p)} (hv : v = z - 1 ∨ v = z) :
    ¬ MiddleSite p side v := by
  have hzlt := z.isLt
  have hz1 : (z - 1).val + 1 = z.val := by
    have h3 := val_add_one_sub (two_le_ringLength hp) (z - 1) 0
    simp only [sub_add_cancel, sub_zero] at h3
    have h4 : z.val ≠ 0 := by
      cases side <;> simp only [Inside, ite_true, ite_false, Bool.false_eq_true] at hin <;> omega
    split_ifs at h3 with h5
    · omega
    · exact absurd h3 h4
  rcases hv with rfl | rfl <;> rw [MiddleSite] <;> cases side <;>
    simp only [Inside, ite_true, ite_false, Bool.false_eq_true] at hin ⊢ <;> omega

private theorem exists_ringAmp_factor
    {Ω : EuclideanSpace ℂ (Config fun _ : Fin (ringLength p) ↦ RingSite)}
    (h : ∀ e : Fin (ringLength p) → RingLabel,
      (∃ x, IsTagged e x ∧ ∀ a b : Fin (ringLength p) → Letter,
        Ω (fun v ↦ ((a v, b v), e v)) = ringAmp x a b * Ω fun v ↦ ((flat, flat), e v)) ∨
      ∀ u : Fin (ringLength p) → Letter × Letter, Ω (fun v ↦ (u v, e v)) = 0) :
    ∃ (X : (Fin (ringLength p) → RingLabel) → Fin (ringLength p))
      (φ : (Fin (ringLength p) → RingLabel) → ℂ),
      (∀ e (u : Fin (ringLength p) → Letter × Letter), Ω (fun v ↦ (u v, e v)) =
        ringAmp (X e) (fun v ↦ (u v).1) (fun v ↦ (u v).2) * φ e) ∧
      ∀ e, φ e ≠ 0 → IsTagged e (X e) := by
  have h' (e : Fin (ringLength p) → RingLabel) : ∃ (x : Fin (ringLength p)) (z : ℂ),
      (∀ u : Fin (ringLength p) → Letter × Letter, Ω (fun v ↦ (u v, e v)) =
        ringAmp x (fun v ↦ (u v).1) (fun v ↦ (u v).2) * z) ∧ (z ≠ 0 → IsTagged e x) := by
    rcases h e with ⟨x, hx, h1⟩ | h1
    · exact ⟨x, _, fun u ↦ h1 (fun v ↦ (u v).1) fun v ↦ (u v).2, fun _ ↦ hx⟩
    · exact ⟨0, 0, fun u ↦ by rw [h1, mul_zero], fun h0 ↦ absurd rfl h0⟩
  choose X φ hXφ using h'
  exact ⟨X, φ, fun e ↦ (hXφ e).1, fun e ↦ (hXφ e).2⟩

open Classical in
/-- **Extensive entropy of the zero modes of the ring.** Let `2 k + 1 ≤ p`, and let a unit vector on
the ring of `6 p + 1` sites be, at labels tagged by `x`, the product of the two Motzkin
amplitudes times a function of the labels, and zero at the other labels. Its entropy on the
first `3 p` sites is at least `(k - 8) log 2`. -/
theorem regionEntropy_ring_ge {k : ℕ} (hk : 2 * k + 1 ≤ p)
    {Ω : EuclideanSpace ℂ (Config fun _ : Fin (ringLength p) ↦ RingSite)} (hΩ : ‖Ω‖ = 1)
    (h : ∀ e : Fin (ringLength p) → RingLabel,
      (∃ x, IsTagged e x ∧ ∀ a b : Fin (ringLength p) → Letter,
        Ω (fun v ↦ ((a v, b v), e v)) = ringAmp x a b * Ω fun v ↦ ((flat, flat), e v)) ∨
      ∀ u : Fin (ringLength p) → Letter × Letter, Ω (fun v ↦ (u v, e v)) = 0) :
    (k - 8 : ℝ) * Real.log 2 ≤ regionEntropy Ω (interval (ringLength p) 0 (3 * p)) := by
  have hp : 1 ≤ p := by omega
  obtain ⟨X, φ, hform, htag⟩ := exists_ringAmp_factor h
  choose T hT using fun e ↦ exists_fits hk (X e)
  -- the word and the lengths of its parts
  set W : Bool × Bool × Bool → (Fin (ringLength p) → RingSite) → Fin (ringLength p) → Letter :=
    fun t σ ↦ layerWord t.1 (X fun v ↦ (σ v).2) fun v ↦ (σ v).1 with hW
  set zs : Bool × Bool × Bool → (Fin (ringLength p) → RingLabel) → ℕ :=
    fun t e ↦ (layerStart t.1 (X e)).val with hzs
  set High : Bool × Bool × Bool → (Fin (ringLength p) → RingLabel) →
      (Fin (ringLength p) → Letter) → Prop := fun t e w ↦
    IsHigh t.2.2 (lenA p t.2.1 (zs t e)) (lenB p t.2.1) (lenC p t.2.1 (zs t e)) k w with hHigh
  set Φ : (Bool × Bool × Bool) × Bool → (Fin (ringLength p) → RingSite) → ℂ := fun i σ ↦
    if T (fun v ↦ (σ v).2) = i.1 ∧ decide (High i.1 (fun v ↦ (σ v).2) (W i.1 σ)) = i.2 then
      Ω σ else 0 with hΦ
  set κ : (Bool × Bool × Bool) × Bool → (Fin (ringLength p) → RingSite) →
      Option (List Bool) := fun i σ ↦ if i.2 then
    cutColours i.1.2.2 (lenA p i.1.2.1 (zs i.1 fun v ↦ (σ v).2)) (lenB p i.1.2.1) k (W i.1 σ)
      else none with hκ
  -- what a nonzero coefficient of a piece implies
  have hne (i σ) (h0 : Φ i σ ≠ 0) : Fits k i.1 (X fun v ↦ (σ v).2) ∧
      IsTagged (fun v ↦ (σ v).2) (X fun v ↦ (σ v).2) ∧ amp [] (List.ofFn (W i.1 σ)) ≠ 0 ∧
      (i.2 = true → High i.1 (fun v ↦ (σ v).2) (W i.1 σ)) := by
    simp only [hΦ] at h0
    split_ifs at h0 with h1
    · have h2 := hform (fun v ↦ (σ v).2) fun v ↦ (σ v).1
      have h3 : Ω σ = _ := h2
      rw [h3] at h0
      have h4 : ringAmp (X fun v ↦ (σ v).2) (fun v ↦ (σ v).1.1) (fun v ↦ (σ v).1.2) ≠ 0 := by
        have := left_ne_zero_of_mul h0
        exact_mod_cast this
      refine ⟨h1.1 ▸ hT _, htag _ (right_ne_zero_of_mul h0), ?_, fun h5 ↦ ?_⟩
      · rw [ringAmp] at h4
        obtain ⟨⟨layer, side, dir⟩, g⟩ := i
        cases layer with
        | true => exact left_ne_zero_of_mul h4
        | false => exact right_ne_zero_of_mul h4
      · have := h1.2
        rw [h5] at this
        exact of_decide_eq_true this
    · exact absurd rfl h0
  -- the shared colours are determined by the middle side
  have hmid (i σ τ) (h1 : Φ i σ ≠ 0) (h2 : Φ i τ ≠ 0)
      (heq : ∀ v, MiddleSite p i.1.2.1 v → σ v = τ v) : κ i σ = κ i τ := by
    obtain ⟨hf, -, ha, hh⟩ := hne i σ h1
    obtain ⟨hf', -, ha', hh'⟩ := hne i τ h2
    obtain ⟨⟨layer, side, dir⟩, g⟩ := i
    cases g with
    | false => simp [hκ]
    | true =>
      simp only [hκ, ite_true]
      refine cutColours_eq_of_middle dir (lengths_add hf.1) (lengths_add hf'.1) ha ha'
        (hh rfl) (hh' rfl) (middle_eq hf.1 hf'.1 fun v hv ↦ ?_)
      simp only [layerLetters, heq v hv]
  -- the shared colours are determined by the other side
  have hout (i σ τ) (h1 : Φ i σ ≠ 0) (h2 : Φ i τ ≠ 0)
      (heq : ∀ v, ¬ MiddleSite p i.1.2.1 v → σ v = τ v) : κ i σ = κ i τ := by
    obtain ⟨hf, ht, ha, -⟩ := hne i σ h1
    obtain ⟨hf', ht', ha', -⟩ := hne i τ h2
    obtain ⟨⟨layer, side, dir⟩, g⟩ := i
    have hXeq : X (fun v ↦ (σ v).2) = X fun v ↦ (τ v).2 :=
      ht.eq_of_wall hp ht' layer
        (by rw [heq _ (not_middleSite_of_wall hp hf.1 (Or.inl rfl))])
        (by rw [heq _ (not_middleSite_of_wall hp hf.1 (Or.inr rfl))])
    cases g with
    | false => simp [hκ]
    | true =>
      simp only [hκ, ite_true, hzs]
      have h3 := outer_eq (ℓ := layerLetters layer fun v ↦ (σ v).1)
        (ℓ' := layerLetters layer fun v ↦ (τ v).1) hf.1 fun v hv ↦ by
          simp only [layerLetters, heq v hv]
      have hwτ : W (layer, side, dir) τ = readFrom (layerStart layer (X fun v ↦ (σ v).2))
          (layerLetters layer fun v ↦ (τ v).1) := by rw [hXeq]; rfl
      rw [← hXeq, hwτ]
      rw [hwτ] at ha'
      exact cutColours_eq_of_outer dir ha ha' h3.1 h3.2
  -- the weights
  have hsumσ (F : (Fin (ringLength p) → RingSite) → ℝ) :
      ∑ σ, F σ = ∑ e : Fin (ringLength p) → RingLabel,
        ∑ u : Fin (ringLength p) → Letter × Letter, F fun v ↦ (u v, e v) := by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin (ringLength p)) (fun _ ↦ Letter × Letter)
      (fun _ ↦ RingLabel)).symm.sum_comp, Fintype.sum_prod_type_right]
    rfl
  have hval (e : Fin (ringLength p) → RingLabel)
      (u : Fin (ringLength p) → Letter × Letter) : ‖Ω (fun v ↦ (u v, e v))‖ ^ 2 =
      ringAmp (X e) (fun v ↦ (u v).1) (fun v ↦ (u v).2) ^ 2 * ‖φ e‖ ^ 2 := by
    rw [hform, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm : wordMass (ringLength p) * wordMass (ringLength p) * ∑ e, ‖φ e‖ ^ 2 = 1 := by
    have h1 : ∑ σ, ‖Ω σ‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hΩ, one_pow]
    rw [hsumσ] at h1
    simp only [hval, ← Finset.sum_mul, sum_ringAmp_sq] at h1
    rw [← h1, Finset.mul_sum]
  have hweight (i s) : ∑ σ, (if κ i σ = s then ‖Φ i σ‖ ^ 2 else 0) ≤ (2 ^ k)⁻¹ := by
    obtain ⟨t, g⟩ := i
    -- the condition on the word in this piece
    set C : (Fin (ringLength p) → RingLabel) → (Fin (ringLength p) → Letter) → Prop := fun e w ↦
      if g then High t e w ∧
        cutColours t.2.2 (lenA p t.2.1 (zs t e)) (lenB p t.2.1) k w = s else ¬ High t e w with hC
    have hCweight (e : Fin (ringLength p) → RingLabel) (hfit : Fits k t (X e)) :
        2 ^ k * ∑ w, (if C e w then amp [] (List.ofFn w) ^ 2 else 0) ≤
          wordMass (ringLength p) := by
      cases g with
      | true =>
        simp only [hC, ite_true]
        exact sum_cutColours_le t.2.2 (lengths_add hfit.1) s
      | false =>
        simp only [hC, Bool.false_eq_true, ite_false]
        exact sum_notHigh_le t.2.2 (lengths_add hfit.1) hfit.2
    have hterm (e : Fin (ringLength p) → RingLabel)
        (u : Fin (ringLength p) → Letter × Letter) : (if κ (t, g) (fun v ↦ (u v, e v)) = s then
        ‖Φ (t, g) fun v ↦ (u v, e v)‖ ^ 2 else 0) ≤
        if T e = t then (if C e (layerWord t.1 (X e) u) then
          ringAmp (X e) (fun v ↦ (u v).1) (fun v ↦ (u v).2) ^ 2 else 0) * ‖φ e‖ ^ 2 else 0 := by
      have hWe : W t (fun v ↦ (u v, e v)) = layerWord t.1 (X e) u := rfl
      simp only [hκ, hΦ, hWe]
      by_cases h1 : T e = t
      · simp only [h1, true_and, ite_true]
        by_cases h2 : C e (layerWord t.1 (X e) u)
        · rw [ite_eq_left h2, ← hval]
          split_ifs <;> simp
        · rw [ite_eq_right h2, zero_mul]
          refine le_of_eq ?_
          cases g with
          | true =>
            simp only [hC, ite_true, not_and] at h2 ⊢
            split_ifs with h3 h4
            · exact absurd h3 (h2 (of_decide_eq_true h4))
            · simp
            · rfl
          | false =>
            simp only [hC, Bool.false_eq_true, ite_false, not_not] at h2 ⊢
            simp [h2]
      · simp [h1]
    rw [hsumσ]
    have hbound (e : Fin (ringLength p) → RingLabel) :
        ∑ u : Fin (ringLength p) → Letter × Letter, (if κ (t, g) (fun v ↦ (u v, e v)) = s then
        ‖Φ (t, g) fun v ↦ (u v, e v)‖ ^ 2 else 0) ≤
        (2 ^ k)⁻¹ * (wordMass (ringLength p) * wordMass (ringLength p) * ‖φ e‖ ^ 2) := by
      refine (Finset.sum_le_sum fun u _ ↦ hterm e u).trans ?_
      by_cases h1 : T e = t
      · simp only [h1, ite_true]
        rw [← Finset.sum_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
        exact two_pow_mul_sum_layerWord_le t.1 (X e) (C e) (hCweight e (by rw [← h1]; exact hT e))
      · simp only [h1, ite_false, Finset.sum_const_zero]
        have := wordMass_nonneg (ringLength p)
        positivity
    refine (Finset.sum_le_sum fun e _ ↦ hbound e).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum, hnorm, mul_one]
  have hsumΦ (σ) : Ω σ = ∑ i, Φ i σ := by
    rw [Finset.sum_eq_single (T fun v ↦ (σ v).2,
      decide (High (T fun v ↦ (σ v).2) (fun v ↦ (σ v).2) (W (T fun v ↦ (σ v).2) σ)))]
    · simp [hΦ]
    · rintro ⟨t, g⟩ - hi
      refine ite_eq_right ?_
      rintro ⟨h1, h2⟩
      simp only at h1 h2
      subst h1
      exact hi (Prod.ext rfl h2.symm)
    · simp
  have hD (v : Fin (ringLength p)) : v ∈ interval (ringLength p) 0 (3 * p) ↔ v.val < 3 * p :=
    mem_interval_zero_iff
  have key := neg_log_le_regionEntropy_of_pieces hΩ (D := interval (ringLength p) 0 (3 * p)) Φ
    hsumΦ κ (fun i σ τ h1 h2 heq ↦ ?_) (fun i σ τ h1 h2 heq ↦ ?_)
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 ^ k)) hweight
  · refine le_trans (le_of_eq ?_) key
    have hcard : ((Fintype.card ((Bool × Bool × Bool) × Bool) : ℕ) : ℝ) ^ 2 = 2 ^ 8 := by
      simp; norm_num
    rw [hcard, Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow,
      Real.log_pow]
    push_cast
    ring
  · by_cases hside : i.1.2.1 = true
    · refine hmid i σ τ h1 h2 fun v hv ↦ heq v ?_
      rw [MiddleSite, hside, ite_eq_left rfl] at hv
      rw [hD]; omega
    · refine hout i σ τ h1 h2 fun v hv ↦ heq v ?_
      rw [MiddleSite, ite_eq_right hside] at hv
      rw [hD]; exact hv
  · by_cases hside : i.1.2.1 = true
    · refine hout i σ τ h1 h2 fun v hv ↦ heq v ?_
      rw [MiddleSite, hside, ite_eq_left rfl] at hv
      rw [hD]; omega
    · refine hmid i σ τ h1 h2 fun v hv ↦ heq v ?_
      rw [MiddleSite, ite_eq_right hside] at hv
      rw [hD]; exact hv

end Motzkin
