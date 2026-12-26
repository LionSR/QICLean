/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.Chain
public import QICLean.ManyBody.Sites.Lattice.Ring
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The Motzkin chain on a ring opened at one bond

On a ring, the Motzkin moves act on every bond except one, the wall. On the wall the closing
bracket after it and the opening bracket before it are penalized. The kernel is spanned by the
area-weighted Motzkin state of the word read around the ring from the wall.

The file also treats operators that conserve a label at every site: at fixed labels they act as
operators on the remaining degrees of freedom that depend on the labels.

## Main results

* `ManyBody.placeAlong_fibred_mulVec` — an operator that conserves labels, at fixed labels.
* `Motzkin.ring_eq_amp`, `Motzkin.placeAlong_bond_mulVec_amp`,
  `Motzkin.placeAlong_wall_mulVec_amp` — the kernel on the ring with one wall.

## References

* Z. Zhang, A. Ahmadain and I. Klich, arXiv:1606.07795, Theorem `Main model`: the open chain.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace ManyBody

/-! ### Operators that conserve labels -/

section Fibred

variable {P X Y : Type*} [DecidableEq Y] {W : Type*} [Fintype W]

/-- The operator on the sites `W` that conserves the label `(θ ·).2` at every site and acts on the
other part `(θ ·).1` by a matrix that depends on the labels. -/
def fibred (θ : P ≃ X × Y) (K : (W → Y) → Matrix (W → X) (W → X) ℂ) :
    Matrix (W → P) (W → P) ℂ :=
  fun x y ↦ if (fun u ↦ (θ (x u)).2) = fun u ↦ (θ (y u)).2 then
    K (fun u ↦ (θ (x u)).2) (fun u ↦ (θ (x u)).1) (fun u ↦ (θ (y u)).1) else 0

variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype X]
  [DecidableEq X] [Finite Y]

/-- **An operator that conserves labels, at fixed labels.** -/
theorem placeAlong_fibred_mulVec (θ : P ≃ X × Y) (K : (W → Y) → Matrix (W → X) (W → X) ℂ)
    (w : W ↪ V) (Ψ : (V → P) → ℂ) (p : V → X) (e : V → Y) :
    (placeAlong (X := fun _ : V ↦ P) w (fibred θ K) *ᵥ Ψ) (fun v ↦ θ.symm (p v, e v)) =
      (placeAlong (X := fun _ : V ↦ X) w (K fun u ↦ e (w u)) *ᵥ
        fun p' ↦ Ψ fun v ↦ θ.symm (p' v, e v)) p := by
  have := Fintype.ofFinite Y
  set ζ : (V → X) × (V → Y) ≃ (V → P) :=
    (Equiv.arrowProdEquivProdArrow V (fun _ ↦ X) (fun _ ↦ Y)).symm.trans
      (Equiv.arrowCongr (Equiv.refl V) θ.symm) with hζ
  have hζa (p' : V → X) (e' : V → Y) : ζ (p', e') = fun v ↦ θ.symm (p' v, e' v) := rfl
  have hentry (p' : V → X) (e' : V → Y) :
      placeAlong (X := fun _ : V ↦ P) w (fibred θ K) (fun v ↦ θ.symm (p v, e v))
        (fun v ↦ θ.symm (p' v, e' v)) =
      if e = e' then placeAlong (X := fun _ : V ↦ X) w (K fun u ↦ e (w u)) p p' else 0 := by
    rw [placeAlong_apply (X := fun _ : V ↦ P), placeAlong_apply (X := fun _ : V ↦ X)]
    simp only [fibred, Equiv.apply_symm_apply, θ.symm.injective.eq_iff, Prod.mk.injEq]
    by_cases he : e = e'
    · subst he
      simp
    · rw [ite_eq_right he]
      split_ifs with h1 h2
      · refine absurd (funext fun v ↦ ?_) he
        by_cases hv : ∃ u, w u = v
        · obtain ⟨u, rfl⟩ := hv
          exact congrFun h2 u
        · exact (h1 v (not_exists.mp hv)).2
      · rfl
      · rfl
  simp only [mulVec, dotProduct]
  rw [← ζ.sum_comp, Fintype.sum_prod_type]
  simp only [hζa, hentry, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq P] [Fintype P] [DecidableEq X] [Fintype X] [Finite Y] in
/-- An operator that acts on one part of each site by a fixed positive semidefinite matrix is
positive semidefinite. -/
theorem posSemidef_fibred_const [Finite X] [Finite Y] (θ : P ≃ X × Y) {K : Matrix (W → X) (W → X) ℂ}
    (hK : K.PosSemidef) : (fibred θ fun _ ↦ K).PosSemidef := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have h : (fibred θ fun _ ↦ K) = (K ⊗ₖ (1 : Matrix (W → Y) (W → Y) ℂ)).submatrix
      (fun x ↦ (fun u ↦ (θ (x u)).1, fun u ↦ (θ (x u)).2))
      fun x ↦ (fun u ↦ (θ (x u)).1, fun u ↦ (θ (x u)).2) := by
    ext x y
    exact (mul_boole ((fun u ↦ (θ (x u)).2) = fun u ↦ (θ (y u)).2)
      (K (fun u ↦ (θ (x u)).1) fun u ↦ (θ (y u)).1)).symm
  rw [h]
  exact (hK.kronecker PosSemidef.one).submatrix _

omit [DecidableEq P] [Fintype P] [DecidableEq X] [Fintype X] [Finite Y] in
/-- Hermitian matrices at all labels give a Hermitian operator. -/
theorem isHermitian_fibred (θ : P ≃ X × Y) {K : (W → Y) → Matrix (W → X) (W → X) ℂ}
    (hK : ∀ e, (K e).IsHermitian) : (fibred θ K).IsHermitian := by
  ext x y
  rw [conjTranspose_apply]
  unfold fibred
  by_cases h : (fun u ↦ (θ (x u)).2) = fun u ↦ (θ (y u)).2
  · rw [ite_eq_left h, ite_eq_left h.symm, ← h]
    exact (hK _).apply _ _
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

end Fibred

end ManyBody

namespace Motzkin

open Letter ManyBody
open Fin.CommRing

/-! ### Moves on an arbitrary bond -/

/-- The sum of the projections of the local relations. -/
def moveMatrix : Matrix (Fin 2 → Letter) (Fin 2 → Letter) ℂ :=
  ∑ μ : Move, vecMulVec μ.vec (star μ.vec)

/-- The boundary terms of the open chain on the bond that joins its last to its first site: no
opening bracket at the last site and no closing bracket at the first. -/
def wallMatrix : Matrix (Fin 2 → Letter) (Fin 2 → Letter) ℂ :=
  diagonal fun x ↦ (if (x 0).isUp then 1 else 0) + if (x 1).isDown then 1 else 0

theorem posSemidef_moveMatrix : moveMatrix.PosSemidef := posSemidef_sum_move

theorem posSemidef_wallMatrix : wallMatrix.PosSemidef :=
  PosSemidef.diagonal fun x ↦ by
    dsimp only
    exact add_nonneg (by split_ifs <;> simp) (by split_ifs <;> simp)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A word with two letters replaced. -/
def replacePair (w : Fin 2 ↪ V) (σ : V → Letter) (c : Letter × Letter) : V → Letter :=
  fun v ↦ if v = w 0 then c.1 else if v = w 1 then c.2 else σ v

theorem placeAlong_move_mulVec' (w : Fin 2 ↪ V) (μ : Move) (f : (V → Letter) → ℂ)
    (σ : V → Letter) :
    (placeAlong (X := fun _ : V ↦ Letter) w (vecMulVec μ.vec (star μ.vec)) *ᵥ f) σ =
      μ.vec (fun u ↦ σ (w u)) *
        (f (replacePair w σ μ.hi) - μ.coef * f (replacePair w σ μ.lo)) := by
  have hw : w 1 ≠ w 0 := fun h ↦ by simpa using w.injective h
  rw [placeAlong_mulVec_apply_of (X := fun _ : V ↦ Letter) w _ f σ
    (fun x ↦ replacePair w σ (x 0, x 1))]
  · simp only [vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp only [Pi.star_apply, Move.vec, star_sub, apply_ite (star : ℂ → ℂ), star_one,
      star_zero, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero,
      Complex.star_def, Complex.conj_ofReal]
    rfl
  · intro x u
    fin_cases u
    · simp [replacePair]
    · simp [replacePair, hw]
  · intro x v hv
    simp [replacePair, Ne.symm (hv 0), Ne.symm (hv 1)]

/-- The moves on a bond annihilate a function of words exactly when it satisfies the local
relations there. -/
theorem placeAlong_moveMatrix_mulVec_eq_zero_iff (w : Fin 2 ↪ V) (f : (V → Letter) → ℂ) :
    placeAlong (X := fun _ : V ↦ Letter) w moveMatrix *ᵥ f = 0 ↔
      ∀ (μ : Move) (σ : V → Letter),
        f (replacePair w σ μ.hi) = μ.coef * f (replacePair w σ μ.lo) := by
  have hw : w 1 ≠ w 0 := fun h ↦ by simpa using w.injective h
  rw [moveMatrix, placeAlong_sum]
  constructor
  · intro h μ σ
    have h1 := PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero_of_mem
      (fun μ _ ↦ posSemidef_placeAlong (X := fun _ : V ↦ Letter) w
        (posSemidef_vecMulVec_self_star _)) h (Finset.mem_univ μ)
    have h2 := congrFun h1 (replacePair w σ μ.hi)
    have hx : (fun u ↦ replacePair w σ μ.hi (w u)) = ![μ.hi.1, μ.hi.2] := by
      funext u
      fin_cases u
      · simp [replacePair]
      · simp [replacePair, hw]
    have hr (c : Letter × Letter) : replacePair w (replacePair w σ μ.hi) c = replacePair w σ c := by
      funext v
      simp only [replacePair]
      split_ifs <;> rfl
    rw [placeAlong_move_mulVec', hx, Move.vec_hi, one_mul, hr, hr, Pi.zero_apply] at h2
    exact sub_eq_zero.mp h2
  · intro h
    rw [sum_mulVec]
    refine Finset.sum_eq_zero fun μ _ ↦ funext fun σ ↦ ?_
    rw [placeAlong_move_mulVec', h, sub_self, mul_zero, Pi.zero_apply]

/-- The wall annihilates a function of words exactly when it vanishes on the penalized words. -/
theorem placeAlong_wallMatrix_mulVec_eq_zero_iff (w : Fin 2 ↪ V) (f : (V → Letter) → ℂ) :
    placeAlong (X := fun _ : V ↦ Letter) w wallMatrix *ᵥ f = 0 ↔
      ∀ σ, ((σ (w 0)).isUp ∨ (σ (w 1)).isDown) → f σ = 0 := by
  rw [wallMatrix, placeAlong_diagonal (X := fun _ : V ↦ Letter), funext_iff]
  refine forall_congr' fun σ ↦ ?_
  rw [mulVec_diagonal, Pi.zero_apply, mul_eq_zero]
  by_cases h0 : (σ (w 0)).isUp <;> by_cases h1 : (σ (w 1)).isDown <;>
    simp [h0, h1, one_add_one_eq_two]

/-! ### The ring opened at one bond -/

variable {N : ℕ} [NeZero N]

/-- The word read around the ring from the site `x`. -/
def readFrom (x : Fin N) (σ : Fin N → Letter) : Fin N → Letter := fun i ↦ σ (x + i)

/-- The function of lists that corresponds to a function of the words on the ring read from `x`. -/
noncomputable def onRing (x : Fin N) (f : (Fin N → Letter) → ℂ) (l : List Letter) : ℂ :=
  if h : l.length = N then f fun v ↦ l[(v - x).val]'(by omega) else 0

theorem onRing_readFrom (x : Fin N) (f : (Fin N → Letter) → ℂ) (σ : Fin N → Letter) :
    onRing x f (List.ofFn (readFrom x σ)) = f σ := by
  rw [onRing, dite_eq_left (by simp)]
  congr 1
  funext v
  simp [readFrom]

/-- The bond `{x + i, x + i + 1}` of the ring. -/
abbrev ringBond (hN : 2 ≤ N) (j : Fin N) : Fin 2 ↪ Fin N := ringWindow hN j

theorem ringBond_zero (hN : 2 ≤ N) (j : Fin N) : ringBond hN j 0 = j := by
  have : Fin.castLE hN 0 = (0 : Fin N) := Fin.ext (by simp)
  simp [ringBond, this]

theorem ringBond_one (hN : 2 ≤ N) (j : Fin N) : ringBond hN j 1 = j + 1 := by
  have : Fin.castLE hN 1 = (1 : Fin N) := Fin.ext (by simp [Nat.mod_eq_of_lt hN])
  simp [ringBond, this]

theorem sub_eq_iff_val {x v : Fin N} {i : ℕ} (hi : i < N) :
    (v - x).val = i ↔ v = x + (i : Fin N) := by
  constructor
  · intro h
    have h1 : v - x = (i : Fin N) := Fin.ext (by rw [h, Fin.val_natCast, Nat.mod_eq_of_lt hi])
    rw [← h1, add_sub_cancel]
  · rintro rfl
    rw [add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hi]

/-- Two consecutive letters of a list. -/
private theorem getElem_append_pair (a b : List Letter) (c c' : Letter × Letter) (k : ℕ)
    (hk : k < (a ++ c.1 :: c.2 :: b).length) (hk' : k < (a ++ c'.1 :: c'.2 :: b).length) :
    (a ++ c.1 :: c.2 :: b)[k] = if k = a.length then c.1 else if k = a.length + 1 then c.2 else
      (a ++ c'.1 :: c'.2 :: b)[k] := by
  split_ifs with h0 h1
  · subst h0; simp
  · subst h1; simp
  · simp only [List.getElem_append]
    split_ifs with h2
    · rfl
    · obtain ⟨m, hm⟩ : ∃ m, k - a.length = m + 2 := ⟨k - a.length - 2, by omega⟩
      simp [hm]

/-- **The kernel on a ring with one wall.** If the moves annihilate `f` on every bond except the
one that ends at the site `x`, and the wall annihilates it there, then `f` is a multiple of the
area-weighted Motzkin amplitude of the word read from `x`. -/
theorem ring_eq_amp (hN : 2 ≤ N) (x : Fin N) {f : (Fin N → Letter) → ℂ}
    (hmove : ∀ j, j + 1 ≠ x →
      placeAlong (X := fun _ : Fin N ↦ Letter) (ringBond hN j) moveMatrix *ᵥ f = 0)
    (hwall : ∀ j, j + 1 = x →
      placeAlong (X := fun _ : Fin N ↦ Letter) (ringBond hN j) wallMatrix *ᵥ f = 0)
    (σ : Fin N → Letter) :
    f σ = amp [] (List.ofFn (readFrom x σ)) * f fun _ ↦ flat := by
  have hlast : x + ((N - 1 : ℕ) : Fin N) + 1 = x := by
    have : ((N - 1 : ℕ) : Fin N) + 1 = 0 := by
      have h1 : ((N - 1 + 1 : ℕ) : Fin N) = 0 := by
        rw [Nat.sub_add_cancel (by omega)]; exact Fin.natCast_self N
      simpa using h1
    rw [add_assoc, this, add_zero]
  have hzero : IsZeroMode N (onRing x f) := by
    refine ⟨fun a b μ hab ↦ ?_, fun c b hb ↦ ?_, fun c a ha ↦ ?_⟩
    · have hi : a.length + 1 < N := by omega
      have hne : x + (a.length : Fin N) + 1 ≠ x := by
        intro h
        have h1 : ((a.length + 1 : ℕ) : Fin N) = 0 := by
          push_cast
          rw [add_assoc] at h
          exact add_eq_left.mp h
        have h2 := congrArg Fin.val h1
        rw [Fin.val_natCast, Nat.mod_eq_of_lt hi] at h2
        simp at h2
      have h1 := (placeAlong_moveMatrix_mulVec_eq_zero_iff _ f).mp (hmove _ hne) μ
        fun v ↦ (a ++ flat :: flat :: b)[(v - x).val]'(by simp; omega)
      have hrep (c : Letter × Letter) (hl : (a ++ c.1 :: c.2 :: b).length = N) :
          replacePair (ringBond hN (x + (a.length : Fin N)))
            (fun v ↦ (a ++ flat :: flat :: b)[(v - x).val]'(by simp; omega)) c =
          fun v ↦ (a ++ c.1 :: c.2 :: b)[(v - x).val]'(by omega) := by
        funext v
        rw [replacePair, ringBond_zero, ringBond_one]
        have e0 : v = x + (a.length : Fin N) ↔ (v - x).val = a.length :=
          (sub_eq_iff_val (by omega)).symm
        have e1 : v = x + (a.length : Fin N) + 1 ↔ (v - x).val = a.length + 1 := by
          rw [sub_eq_iff_val hi]; push_cast; rw [add_assoc]
        simp only [e0, e1]
        exact (getElem_append_pair a b c (flat, flat) _ _ _).symm
      have hl1 : (a ++ μ.hi.1 :: μ.hi.2 :: b).length = N := by simp; omega
      have hl2 : (a ++ μ.lo.1 :: μ.lo.2 :: b).length = N := by simp; omega
      rw [hrep _ hl1, hrep _ hl2] at h1
      rw [onRing, onRing, dite_eq_left hl1, dite_eq_left hl2]
      exact h1
    · have hl : (down c :: b).length = N := hb
      rw [onRing, dite_eq_left hl]
      refine (placeAlong_wallMatrix_mulVec_eq_zero_iff _ f).mp (hwall _ hlast) _ (Or.inr ?_)
      rw [ringBond_one, hlast]
      simp [Letter.isDown]
    · have hl : (a ++ [up c]).length = N := by simpa using ha
      rw [onRing, dite_eq_left hl]
      refine (placeAlong_wallMatrix_mulVec_eq_zero_iff _ f).mp (hwall _ hlast) _ (Or.inl ?_)
      rw [ringBond_zero]
      have h1 : (x + ((N - 1 : ℕ) : Fin N) - x).val = a.length := by
        rw [add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : (a ++ [up c])[(x + ((N - 1 : ℕ) : Fin N) - x).val]'(by omega) = up c := by
        simp only [h1, List.getElem_concat_length]
      rw [h2, Letter.isUp]
  have h1 := hzero.eq_amp (List.ofFn (readFrom x σ)) (by simp)
  have h2 : onRing x f (List.replicate N flat) = f fun _ ↦ flat := by
    rw [onRing, dite_eq_left (by simp)]
    simp
  rw [onRing_readFrom, h2] at h1
  rw [h1, mul_comm]

/-- The amplitudes read from `x` are annihilated by the moves on every bond except the wall. -/
theorem placeAlong_bond_mulVec_amp (hN : 2 ≤ N) (x j : Fin N) (hj : j + 1 ≠ x) (z : ℂ) :
    placeAlong (X := fun _ : Fin N ↦ Letter) (ringBond hN j) moveMatrix *ᵥ
      (fun σ ↦ z * amp [] (List.ofFn (readFrom x σ))) = 0 := by
  rw [placeAlong_moveMatrix_mulVec_eq_zero_iff]
  intro μ σ
  set i : ℕ := (j - x).val with hi
  have hji : j = x + (i : Fin N) := (sub_eq_iff_val (j - x).isLt).mp rfl
  have hiN : i + 1 < N := by
    by_contra h
    have h1 : i = N - 1 := by have := (j - x).isLt; omega
    apply hj
    have h2 : ((N - 1 : ℕ) : Fin N) + 1 = 0 := by
      have h3 : ((N - 1 + 1 : ℕ) : Fin N) = 0 := by
        rw [Nat.sub_add_cancel (by omega)]; exact Fin.natCast_self N
      simpa using h3
    rw [hji, h1, add_assoc, h2, add_zero]
  have hword (c : Letter × Letter) :
      List.ofFn (readFrom x (replacePair (ringBond hN j) σ c)) =
        (List.ofFn (readFrom x σ)).take i ++ c.1 :: c.2 ::
          (List.ofFn (readFrom x σ)).drop (i + 2) := by
    refine List.ext_getElem (by simp; omega) fun k hk hk' ↦ ?_
    have hkN : k < N := by simpa using hk
    rw [List.getElem_ofFn, readFrom, replacePair, ringBond_zero, ringBond_one]
    have ek : (⟨k, hkN⟩ : Fin N) = (k : Fin N) :=
      Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt hkN])
    have e0 : x + (⟨k, hkN⟩ : Fin N) = j ↔ k = i := by
      rw [hji, add_right_inj, Fin.ext_iff, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have e1 : x + (⟨k, hkN⟩ : Fin N) = j + 1 ↔ k = i + 1 := by
      have : (i : Fin N) + 1 = ((i + 1 : ℕ) : Fin N) := by push_cast; rfl
      rw [hji, add_assoc, add_right_inj, this, Fin.ext_iff, Fin.val_natCast, Nat.mod_eq_of_lt hiN]
    set l := List.ofFn (readFrom x σ) with hl
    have hlen : l.length = N := by simp [hl]
    have hsplit : l = l.take i ++ l[i]'(by omega) :: l[i + 1]'(by omega) :: l.drop (i + 2) := by
      rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
    have htake : (l.take i).length = i := by simp [hlen]; omega
    have h1 := getElem_append_pair (l.take i) (l.drop (i + 2)) c
      (l[i]'(by omega), l[i + 1]'(by omega)) k (by simp [hlen]; omega) (by simp [hlen]; omega)
    rw [h1, htake]
    simp only [e0, e1, ← hsplit]
    simp [hl, readFrom]
  rw [hword, hword, amp_move]
  push_cast
  ring

/-- The amplitudes read from `x` are annihilated by the wall at the bond that ends at `x`. -/
theorem placeAlong_wall_mulVec_amp (hN : 2 ≤ N) (x j : Fin N) (hj : j + 1 = x) (z : ℂ) :
    placeAlong (X := fun _ : Fin N ↦ Letter) (ringBond hN j) wallMatrix *ᵥ
      (fun σ ↦ z * amp [] (List.ofFn (readFrom x σ))) = 0 := by
  rw [placeAlong_wallMatrix_mulVec_eq_zero_iff]
  intro σ hσ
  rw [ringBond_zero, ringBond_one, hj] at hσ
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rcases hσ with h | h
  · have h1 : readFrom x σ (Fin.last M) = σ j := by
      rw [readFrom, ← hj]
      congr 1
      have : (1 : Fin (M + 1)) + Fin.last M = 0 := 
        Fin.ext (by simp [Fin.val_add, Nat.add_comm])
      rw [add_assoc, this, add_zero]
    cases hc : σ j with
    | up c =>
      rw [List.ofFn_succ', List.concat_eq_append, h1, hc, amp_append_up]
      simp
    | _ => simp [hc, Letter.isUp] at h
  · have h1 : readFrom x σ 0 = σ x := by simp [readFrom]
    cases hc : σ x with
    | down c => rw [List.ofFn_succ, h1, hc]; simp [amp, step]
    | _ => simp [hc, Letter.isDown] at h

end Motzkin
