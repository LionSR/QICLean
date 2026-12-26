/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.RingChain
public import QICLean.ManyBody.Hamiltonian.Motzkin.ChiralZeroModes
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# Zero modes and symmetries of the chiral ring

For all but finitely many field strengths, every zero mode of the ring `Motzkin.ringChain` is
supported on labels with equal signs and one interval of `2 p` sites of type `0`, starting at some
site `x`. There it is the product of the Motzkin state of the first layer read from `x + 2 p`, the
Motzkin state of the second layer read from `x`, and a function of the labels. The disorder bits
change the strengths of the terms and not the kernel.

The Hamiltonian anticommutes with the flip of the sign at every site and commutes with the
rotation of the ring and with the reversal of the ring combined with one permutation of the site
basis, the same at every site.

## Main results

* `Motzkin.exists_finite_ringChain_zeroMode` — the zero modes, for all but finitely many field
  strengths.
* `Motzkin.two_pow_le_finrank_ringChain` — the dimension of the nullspace.
* `Motzkin.chiral_ringChain`, `Motzkin.reflection_ringChain` — the symmetries.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder

namespace Motzkin

open Letter
open Fin.CommRing

variable {p : ℕ}

/-! ### The Hamiltonian at fixed labels -/

theorem two_le_ringLength (hp : 1 ≤ p) : 2 ≤ ringLength p := by
  have : ringLength p = 6 * p + 1 := rfl
  omega

/-- The signed sum of the Motzkin terms of the two layers at fixed labels. -/
noncomputable def ringSector (hp : 1 ≤ p) (e : Fin (ringLength p) → RingLabel) :
    Matrix (Fin (ringLength p) → Letter × Letter) (Fin (ringLength p) → Letter × Letter) ℂ :=
  ∑ j, ((bondSign (e j) (e (j + 1)) * strength (e j).q (e (j + 1)).q : ℝ) : ℂ) •
    placeAlong (X := fun _ ↦ Letter × Letter) (ringBond (two_le_ringLength hp) j)
      (twoLayers (e j).d (e (j + 1)).d)

/-- The Hamiltonian of the ring at fixed labels. -/
theorem ringChain_mulVec (hp : 1 ≤ p) (t : ℝ) (Ψ : (Fin (ringLength p) → RingSite) → ℂ)
    (u : Fin (ringLength p) → Letter × Letter) (e : Fin (ringLength p) → RingLabel) :
    ((ringChain p t).hamiltonian *ᵥ Ψ) (fun v ↦ (u v, e v)) =
      (ringSector hp e *ᵥ (fun u' ↦ Ψ fun v ↦ (u' v, e v)) +
        (ringEnergy e).eval (t : ℂ) •
          fun u' : Fin (ringLength p) → Letter × Letter ↦ Ψ fun v ↦ (u' v, e v)) u := by
  have hN := two_le_ringLength hp
  rw [ringChain, Interaction.hamiltonian_translationInvariant_of_le _ hN, sum_mulVec,
    Finset.sum_apply]
  have hj (j : Fin (ringLength p)) :
      (placeAlong (X := fun _ : Fin (ringLength p) ↦ RingSite) (ringWindow hN j)
        (ringMatrix p t) *ᵥ Ψ) (fun v ↦ (u v, e v)) =
      ((((bondSign (e j) (e (j + 1)) * strength (e j).q (e (j + 1)).q : ℝ) : ℂ) •
        placeAlong (X := fun _ ↦ Letter × Letter) (ringBond hN j)
          (twoLayers (e j).d (e (j + 1)).d)) *ᵥ fun u' ↦ Ψ fun v ↦ (u' v, e v)) u +
        (ringDiagonal p t (e j) (e (j + 1)) : ℂ) * Ψ fun v ↦ (u v, e v) := by
    have h := placeAlong_fibred_mulVec (Equiv.refl RingSite) (fun e : Fin 2 → RingLabel ↦
      ((bondSign (e 0) (e 1) * strength (e 0).q (e 1).q : ℝ) : ℂ) • twoLayers (e 0).d (e 1).d +
        (ringDiagonal p t (e 0) (e 1) : ℂ) • 1) (ringWindow hN j) Ψ u e
    refine h.trans ?_
    have h0 : ringWindow hN j 0 = j := ringBond_zero hN j
    have h1 : ringWindow hN j 1 = j + 1 := ringBond_one hN j
    beta_reduce
    rw [h0, h1, placeAlong_add, placeAlong_smul, placeAlong_smul, placeAlong_one, add_mulVec,
      Pi.add_apply, smul_mulVec (_ : ℂ) (1 : Matrix _ _ ℂ), one_mulVec, Pi.smul_apply,
      smul_eq_mul]
    rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_add_distrib, ← Finset.sum_mul,
    Pi.add_apply, ringSector, sum_mulVec, Finset.sum_apply, eval_ringEnergy, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_sum]

/-- The labels in which zero modes live: equal signs, and type `0` exactly on the `2 p` sites from
`x` on. -/
def IsTagged (e : Fin (ringLength p) → RingLabel) (x : Fin (ringLength p)) : Prop :=
  (∀ u v, (e u).s = (e v).s) ∧ ∀ v, (e v).d = decide (2 * p ≤ (v - x).val)

theorem val_add_one_sub {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j x : Fin N) :
    (j + 1 - x).val = if (j - x).val + 1 < N then (j - x).val + 1 else 0 := by
  have h1 : (1 : Fin N).val = 1 := by simp [Nat.mod_eq_of_lt hN]
  have h2 := (j - x).isLt
  rw [show j + 1 - x = (j - x) + 1 by ring, Fin.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show (j - x).val + 1 = N by omega, Nat.mod_self]

/-- The wall of the first layer ends at `x + 2 p`. -/
theorem IsTagged.wall_fst (hp : 1 ≤ p) {e : Fin (ringLength p) → RingLabel}
    {x : Fin (ringLength p)} (h : IsTagged e x) (j : Fin (ringLength p)) :
    (!(e j).d && (e (j + 1)).d) = decide (j + 1 = x + ((2 * p : ℕ) : Fin (ringLength p))) := by
  have hL : ringLength p = 6 * p + 1 := rfl
  have h1 := val_add_one_sub (two_le_ringLength hp) j x
  have h2 := (j - x).isLt
  have h0 := sub_eq_iff_val (x := x) (v := j + 1) (i := 2 * p) (by omega)
  rw [h.2, h.2, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    ← h0]
  split_ifs at h1 <;> omega

/-- The wall of the second layer ends at `x`. -/
theorem IsTagged.wall_snd (hp : 1 ≤ p) {e : Fin (ringLength p) → RingLabel}
    {x : Fin (ringLength p)} (h : IsTagged e x) (j : Fin (ringLength p)) :
    ((e j).d && !(e (j + 1)).d) = decide (j + 1 = x) := by
  have hL : ringLength p = 6 * p + 1 := rfl
  have h1 := val_add_one_sub (two_le_ringLength hp) j x
  have h2 := (j - x).isLt
  have h0 : j + 1 = x ↔ (j + 1 - x).val = 0 := by
    rw [sub_eq_iff_val (by omega)]; simp
  rw [h.2, h.2, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, h0]
  split_ifs at h1 <;> omega

/-- The product of the two Motzkin amplitudes at labels tagged by `x`. -/
noncomputable def ringAmp (x : Fin (ringLength p)) (a b : Fin (ringLength p) → Letter) : ℝ :=
  amp [] (List.ofFn (readFrom (x + ((2 * p : ℕ) : Fin (ringLength p))) a)) *
    amp [] (List.ofFn (readFrom x b))

/-- At tagged labels, the kernel of the sum of the Motzkin terms is spanned by the product of the
two Motzkin states. -/
theorem ringSector_mulVec_eq_zero_iff (hp : 1 ≤ p) {e : Fin (ringLength p) → RingLabel}
    {x : Fin (ringLength p)} (h : IsTagged e x)
    (f : (Fin (ringLength p) → Letter × Letter) → ℂ) :
    ringSector hp e *ᵥ f = 0 ↔
      ∀ a b : Fin (ringLength p) → Letter, f (fun v ↦ (a v, b v)) =
        ringAmp x a b * f fun _ ↦ (flat, flat) := by
  have hN := two_le_ringLength hp
  -- the two layers of one term
  have hterm (j : Fin (ringLength p)) :
      placeAlong (X := fun _ ↦ Letter × Letter) (ringBond hN j)
        (twoLayers (e j).d (e (j + 1)).d) *ᵥ f = 0 ↔
      (∀ b : Fin (ringLength p) → Letter, placeAlong (X := fun _ ↦ Letter) (ringBond hN j)
        (layerMatrix (decide (j + 1 = x + ((2 * p : ℕ) : Fin (ringLength p))))) *ᵥ
          (fun a : Fin (ringLength p) → Letter ↦ f fun v ↦ (a v, b v)) = 0) ∧
      ∀ a : Fin (ringLength p) → Letter, placeAlong (X := fun _ ↦ Letter) (ringBond hN j)
        (layerMatrix (decide (j + 1 = x))) *ᵥ
          (fun b : Fin (ringLength p) → Letter ↦ f fun v ↦ (a v, b v)) = 0 := by
    rw [twoLayers, h.wall_fst hp, h.wall_snd hp, placeAlong_add]
    have p1 := posSemidef_placeAlong (X := fun _ : Fin (ringLength p) ↦ Letter × Letter)
      (ringBond hN j) (posSemidef_fibred_const (Equiv.refl (Letter × Letter))
        (posSemidef_layerMatrix (decide (j + 1 = x + ((2 * p : ℕ) : Fin (ringLength p))))))
    have p2 := posSemidef_placeAlong (X := fun _ : Fin (ringLength p) ↦ Letter × Letter)
      (ringBond hN j) (posSemidef_fibred_const (Equiv.prodComm Letter Letter)
        (posSemidef_layerMatrix (decide (j + 1 = x))))
    have e1 (a b : Fin (ringLength p) → Letter) := placeAlong_fibred_mulVec
      (Equiv.refl (Letter × Letter)) (fun _ ↦ layerMatrix
        (decide (j + 1 = x + ((2 * p : ℕ) : Fin (ringLength p))))) (ringBond hN j) f a b
    have e2 (a b : Fin (ringLength p) → Letter) := placeAlong_fibred_mulVec
      (Equiv.prodComm Letter Letter) (fun _ ↦ layerMatrix (decide (j + 1 = x)))
        (ringBond hN j) f b a
    constructor
    · intro h0
      have h1 := PosSemidef.mulVec_eq_zero_left p1 p2 _ h0
      have h2 := PosSemidef.mulVec_eq_zero_left p2 p1 _ (by rw [add_comm]; exact h0)
      exact ⟨fun b ↦ funext fun a ↦ (e1 a b).symm.trans (congrFun h1 _),
        fun a ↦ funext fun b ↦ (e2 a b).symm.trans (congrFun h2 _)⟩
    · rintro ⟨h1, h2⟩
      rw [add_mulVec]
      funext σ
      have h3 := (e1 (fun v ↦ (σ v).1) fun v ↦ (σ v).2).trans (congrFun (h1 _) _)
      have h4 := (e2 (fun v ↦ (σ v).1) fun v ↦ (σ v).2).trans (congrFun (h2 _) _)
      exact (congrArg₂ (· + ·) h3 h4).trans (add_zero 0)
  -- the common sign
  have hsign (j : Fin (ringLength p)) : bondSign (e j) (e (j + 1)) = sg (e x).s := by
    rw [bondSign, ite_eq_left (h.1 _ _), h.1 j x]
  have hs0 : ((sg (e x).s : ℤ) : ℂ) ≠ 0 := by cases (e x).s <;> simp [sg]
  have hfactor : ringSector hp e = ((sg (e x).s : ℤ) : ℂ) • ∑ j,
      ((strength (e j).q (e (j + 1)).q : ℝ) : ℂ) •
        placeAlong (X := fun _ ↦ Letter × Letter) (ringBond hN j)
          (twoLayers (e j).d (e (j + 1)).d) := by
    rw [ringSector, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsign, smul_smul]
    push_cast
    rfl
  rw [hfactor, smul_mulVec, smul_eq_zero_iff_right hs0]
  constructor
  · intro h0
    have hall (j) := (hterm j).mp (by
      have h1 := PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero_of_mem
        (fun j _ ↦ (posSemidef_placeAlong (X := fun _ : Fin (ringLength p) ↦ Letter × Letter)
          (ringBond hN j) (posSemidef_twoLayers (e j).d (e (j + 1)).d)).smul
            (show (0 : ℂ) ≤ ((strength (e j).q (e (j + 1)).q : ℝ) : ℂ) by
              exact_mod_cast (strength_pos _ _).le)) h0 (Finset.mem_univ j)
      rw [smul_mulVec] at h1
      exact (smul_eq_zero_iff_right (by exact_mod_cast (strength_pos _ _).ne')).mp h1)
    intro a b
    have hA (b : Fin (ringLength p) → Letter) :=
      ring_eq_amp hN (x + ((2 * p : ℕ) : Fin (ringLength p)))
        (f := fun a : Fin (ringLength p) → Letter ↦ f fun v ↦ (a v, b v))
        (fun j hj ↦ by
          simpa only [layerMatrix, hj, decide_false, Bool.false_eq_true, ite_false] using
            (hall j).1 b)
        (fun j hj ↦ by simpa only [layerMatrix, hj, decide_true, ite_true] using (hall j).1 b) a
    have hB := ring_eq_amp hN x
      (f := fun b : Fin (ringLength p) → Letter ↦ f fun v ↦ (flat, b v))
      (fun j hj ↦ by
        simpa only [layerMatrix, hj, decide_false, Bool.false_eq_true, ite_false] using
          (hall j).2 fun _ ↦ flat)
      (fun j hj ↦ by
        simpa only [layerMatrix, hj, decide_true, ite_true] using (hall j).2 fun _ ↦ flat) b
    simp only at hA hB
    rw [hA b, hB, ringAmp]
    push_cast
    ring
  · intro h0
    rw [sum_mulVec]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_mulVec, (hterm j).mpr ⟨fun b ↦ ?_, fun a ↦ ?_⟩, smul_zero]
    · have hf : (fun a : Fin (ringLength p) → Letter ↦ f fun v ↦ (a v, b v)) = fun a ↦
          (amp [] (List.ofFn (readFrom x b)) * f fun _ ↦ (flat, flat)) *
            amp [] (List.ofFn (readFrom (x + ((2 * p : ℕ) : Fin (ringLength p))) a)) := by
        funext a
        rw [h0, ringAmp]; push_cast; ring
      rw [hf]
      by_cases hj : j + 1 = x + ((2 * p : ℕ) : Fin (ringLength p))
      · simpa only [layerMatrix, hj, decide_true, ite_true] using
          placeAlong_wall_mulVec_amp hN _ j hj _
      · simpa only [layerMatrix, hj, decide_false, Bool.false_eq_true, ite_false] using
          placeAlong_bond_mulVec_amp hN _ j hj _
    · have hf : (fun b : Fin (ringLength p) → Letter ↦ f fun v ↦ (a v, b v)) = fun b ↦
          (amp [] (List.ofFn (readFrom (x + ((2 * p : ℕ) : Fin (ringLength p))) a)) *
            f fun _ ↦ (flat, flat)) * amp [] (List.ofFn (readFrom x b)) := by
        funext b
        rw [h0, ringAmp]; push_cast; ring
      rw [hf]
      by_cases hj : j + 1 = x
      · simpa only [layerMatrix, hj, decide_true, ite_true] using
          placeAlong_wall_mulVec_amp hN _ j hj _
      · simpa only [layerMatrix, hj, decide_false, Bool.false_eq_true, ite_false] using
          placeAlong_bond_mulVec_amp hN _ j hj _

/-! ### Zero modes -/

/-- Labels of vanishing diagonal energy are tagged. -/
theorem exists_isTagged_of_ringEnergy_eq_zero (hp : 1 ≤ p)
    {e : Fin (ringLength p) → RingLabel} (h : ringEnergy e = 0) : ∃ x, IsTagged e x := by
  have hL : (2 * ((ringLength p : ℕ) : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : 6 * p + 1 ≠ 0))
  have h1 := congrArg (fun P : Polynomial ℂ ↦ P.coeff 1) h
  have h2 := congrArg (fun P : Polynomial ℂ ↦ P.coeff 2) h
  simp only [ringEnergy, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, mul_one, OfNat.one_ne_ofNat, show (2 : ℕ) ≠ 1 by decide, ite_false,
    mul_zero, add_zero, Polynomial.coeff_X, ite_true, zero_add,
    div_eq_zero_iff, hL, or_false, Int.cast_eq_zero] at h1 h2
  obtain ⟨hs, x, hx⟩ := tags_of_ringEnergy_eq_zero hp (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  exact ⟨x, hs, hx⟩

/-- **The zero modes of the ring.** For all but finitely many real `t`, a vector in the kernel
vanishes at labels that are not tagged, and at labels tagged by `x` it is the product of the two
Motzkin amplitudes times its value at the word `0 … 0`. -/
theorem exists_finite_ringChain_zeroMode (hp : 1 ≤ p) : ∃ F : Set ℝ, F.Finite ∧ ∀ t ∉ F,
    ∀ Ψ : (Fin (ringLength p) → RingSite) → ℂ, (ringChain p t).hamiltonian *ᵥ Ψ = 0 →
      ∀ e : Fin (ringLength p) → RingLabel,
        (∃ x, IsTagged e x ∧ ∀ a b : Fin (ringLength p) → Letter,
          Ψ (fun v ↦ ((a v, b v), e v)) = ringAmp x a b * Ψ fun v ↦ ((flat, flat), e v)) ∨
        ∀ u : Fin (ringLength p) → Letter × Letter, Ψ (fun v ↦ (u v, e v)) = 0 := by
  classical
  set Q : (Fin (ringLength p) → RingLabel) → Polynomial ℂ := fun e ↦
    if ringEnergy e ≠ 0 then (-ringSector hp e).charpoly.comp (ringEnergy e) else 1 with hQ
  have hne (e) : Q e ≠ 0 := by
    simp only [hQ]
    split_ifs with he
    · intro h0
      rcases Polynomial.comp_eq_zero_iff.mp h0 with h1 | h1
      · exact (Matrix.charpoly_monic _).ne_zero h1
      · refine he ?_
        rw [h1.2]
        simp [ringEnergy]
    · exact one_ne_zero
  have hprod : ∏ e, Q e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ ↦ hne e
  refine ⟨(fun t : ℝ ↦ (t : ℂ)) ⁻¹' (∏ e, Q e).roots.toFinset,
    (Finset.finite_toSet _).preimage Complex.ofReal_injective.injOn, fun t hroot Ψ hΨ e ↦ ?_⟩
  rw [Set.mem_preimage, Finset.mem_coe] at hroot
  have hker : ringSector hp e *ᵥ (fun u' ↦ Ψ fun v ↦ (u' v, e v)) +
      (ringEnergy e).eval (t : ℂ) •
        (fun u' : Fin (ringLength p) → Letter × Letter ↦ Ψ fun v ↦ (u' v, e v)) = 0 := by
    funext u
    exact (ringChain_mulVec hp t Ψ u e).symm.trans (congrFun hΨ _)
  by_cases he : ringEnergy e = 0
  · obtain ⟨x, hx⟩ := exists_isTagged_of_ringEnergy_eq_zero hp he
    left
    refine ⟨x, hx, fun a b ↦ ?_⟩
    rw [he, Polynomial.eval_zero, zero_smul, add_zero] at hker
    exact (ringSector_mulVec_eq_zero_iff hp hx _).mp hker a b
  · right
    have hdet : (Matrix.scalar _ ((ringEnergy e).eval (t : ℂ)) - -ringSector hp e).det ≠ 0 := by
      intro h0
      refine hroot ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hprod, Polynomial.IsRoot.def,
        Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      simp only [hQ]
      rw [ite_eq_left he, Polynomial.eval_comp, Matrix.eval_charpoly, h0]
    have hz : (fun u' : Fin (ringLength p) → Letter × Letter ↦ Ψ fun v ↦ (u' v, e v)) = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
      rw [sub_neg_eq_add, add_mulVec, ← hker, add_comm (ringSector hp e *ᵥ _)]
      congr 1
      funext w
      rw [Matrix.scalar_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    exact fun u ↦ congrFun hz u

/-- The zero modes of the ring for some `t` between `0` and `1`. -/
theorem exists_ringChain_zeroMode (hp : 1 ≤ p) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    ∀ Ψ : (Fin (ringLength p) → RingSite) → ℂ, (ringChain p t).hamiltonian *ᵥ Ψ = 0 →
      ∀ e : Fin (ringLength p) → RingLabel,
        (∃ x, IsTagged e x ∧ ∀ a b : Fin (ringLength p) → Letter,
          Ψ (fun v ↦ ((a v, b v), e v)) = ringAmp x a b * Ψ fun v ↦ ((flat, flat), e v)) ∨
        ∀ u : Fin (ringLength p) → Letter × Letter, Ψ (fun v ↦ (u v, e v)) = 0 := by
  obtain ⟨F, hF, h⟩ := exists_finite_ringChain_zeroMode hp
  obtain ⟨t, ht, htF⟩ := (Set.Ioo_infinite (zero_lt_one (α := ℝ))).exists_notMem_finite hF
  exact ⟨t, ht.1, ht.2, h t htF⟩

/-- At tagged labels the diagonal energy vanishes. -/
theorem IsTagged.ringEnergy_eq_zero (hp : 1 ≤ p) {e : Fin (ringLength p) → RingLabel}
    {x : Fin (ringLength p)} (h : IsTagged e x) : ringEnergy e = 0 := by
  have hL : ringLength p = 6 * p + 1 := rfl
  set s₀ := sg (e x).s with hs₀
  have hsum : ∑ i : Fin (ringLength p), (if 2 * p ≤ i.val then 0 else s₀) = 2 * p * s₀ := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if 2 * p ≤ i then 0 else s₀) (ringLength p),
      Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range (ringLength p)).filter (fun i ↦ ¬ 2 * p ≤ i) = Finset.range (2 * p) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
    push_cast; ring
  have hshift (g : Fin (ringLength p) → ℤ) : ∑ v, g (v - x) = ∑ i, g i :=
    Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ ↦ rfl
  have hfalse : signedCount false e = 2 * p * s₀ := by
    rw [← hsum, ← hshift fun i ↦ if 2 * p ≤ i.val then 0 else s₀, signedCount]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [h.2, h.1 v x]
    by_cases hv : 2 * p ≤ (v - x).val <;> simp [hv, hs₀]
  have htrue : signedCount true e = (4 * p + 1) * s₀ := by
    have : signedCount false e + signedCount true e = (6 * p + 1) * s₀ := by
      rw [signedCount, signedCount, ← Finset.sum_add_distrib]
      calc _ = ∑ _v : Fin (ringLength p), s₀ := Finset.sum_congr rfl fun v _ ↦ by
            rw [h.1 v x]; cases (e v).d <;> simp [hs₀]
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp
    linarith
  have hchange : signedChanges e = 2 * s₀ := by
    have hone (c : Fin (ringLength p)) : ∑ j, (if j + 1 = c then s₀ else 0) = s₀ := by
      rw [Fintype.sum_equiv (Equiv.addRight 1) (fun j ↦ if j + 1 = c then s₀ else 0)
        (fun j ↦ if j = c then s₀ else 0) fun _ ↦ rfl]
      simp
    calc signedChanges e =
        ∑ j, ((if j + 1 = x + ((2 * p : ℕ) : Fin (ringLength p)) then s₀ else 0) +
          if j + 1 = x then s₀ else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 := h.wall_fst hp j
          have h2 := h.wall_snd hp j
          rw [bondChange, bondSign, ite_eq_left (h.1 _ _), h.1 j x]
          by_cases h3 : j + 1 = x + ((2 * p : ℕ) : Fin (ringLength p)) <;>
            by_cases h4 : j + 1 = x <;>
            simp only [h3, h4, decide_true, decide_false, ite_true, ite_false] at h1 h2 ⊢ <;>
            cases h5 : (e j).d <;> cases h6 : (e (j + 1)).d <;> simp_all
      _ = 2 * s₀ := by rw [Finset.sum_add_distrib, hone, hone]; ring
  rw [ringEnergy, hfalse, htrue, hchange]
  have h1 : (2 * (2 * (p : ℤ) * s₀) - 2 * p * (2 * s₀)) = 0 := by ring
  have h2 : (2 * ((4 * (p : ℤ) + 1) * s₀) - (4 * p + 1) * (2 * s₀)) = 0 := by ring
  rw [h1, h2]
  simp

/-- The labels with all signs `+`, tagged by the site `0`, with given disorder bits. -/
def taggedLabels (p : ℕ) (q : Fin (ringLength p) → Bool) : Fin (ringLength p) → RingLabel :=
  fun v ↦ ⟨true, decide (2 * p ≤ v.val), q v⟩

theorem isTagged_taggedLabels (q : Fin (ringLength p) → Bool) :
    IsTagged (taggedLabels p q) 0 :=
  ⟨fun _ _ ↦ rfl, fun v ↦ by simp [taggedLabels]⟩

/-- **The dimension of the nullspace.** The disorder bits are arbitrary in a zero mode, so the
nullspace on `N = 6 p + 1` sites has dimension at least `2 ^ N`. -/
theorem two_pow_le_finrank_ringChain (hp : 1 ≤ p) (t : ℝ) :
    2 ^ ringLength p ≤ Module.finrank ℂ (groundSpace (ringChain p t).hamiltonian 0) := by
  classical
  let F : ((Fin (ringLength p) → Bool) → ℂ) →ₗ[ℂ]
      EuclideanSpace ℂ (Config fun _ : Fin (ringLength p) ↦ RingSite) :=
    { toFun := fun φ ↦ WithLp.toLp 2 fun σ ↦
        if (fun v ↦ (σ v).2) = taggedLabels p fun v ↦ (σ v).2.q then
          ringAmp 0 (fun v ↦ (σ v).1.1) (fun v ↦ (σ v).1.2) * φ fun v ↦ (σ v).2.q else 0
      map_add' := fun φ φ' ↦ by ext σ; simp only [PiLp.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun z φ ↦ by
        ext σ
        simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hF (φ) (a b : Fin (ringLength p) → Letter) (e : Fin (ringLength p) → RingLabel) :
      F φ (fun v ↦ ((a v, b v), e v)) = if e = taggedLabels p fun v ↦ (e v).q then
        ringAmp 0 a b * φ fun v ↦ (e v).q else 0 := rfl
  have hflat : ringAmp (p := p) 0 (fun _ ↦ flat) (fun _ ↦ flat) = 1 := by
    have h1 (x : Fin (ringLength p)) : amp [] (List.ofFn (readFrom x fun _ ↦ flat)) = 1 := by
      rw [show readFrom x (fun _ ↦ flat) = fun _ ↦ flat from rfl, List.ofFn_const,
        amp_replicate_flat]
    rw [ringAmp, h1, h1, mul_one]
  have hinj : Function.Injective F := by
    intro φ φ' h
    funext q
    have h1 := congrArg (fun Ψ : EuclideanSpace ℂ (Config fun _ : Fin (ringLength p) ↦ RingSite) ↦
      Ψ fun v ↦ ((flat, flat), taggedLabels p q v)) h
    have h2 (φ : (Fin (ringLength p) → Bool) → ℂ) :
        F φ (fun v ↦ ((flat, flat), taggedLabels p q v)) = φ q := by
      rw [hF φ (fun _ ↦ flat) (fun _ ↦ flat) (taggedLabels p q)]
      refine (ite_eq_left rfl).trans ?_
      rw [hflat, Complex.ofReal_one, one_mul]
      rfl
    exact (h2 φ).symm.trans (h1.trans (h2 φ'))
  have hmem (φ) : F φ ∈ groundSpace (ringChain p t).hamiltonian 0 := by
    rw [mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul]
    funext σ
    refine (ringChain_mulVec hp t (WithLp.ofLp (F φ)) (fun v ↦ (σ v).1) fun v ↦ (σ v).2).trans ?_
    by_cases he : (fun v ↦ (σ v).2) = taggedLabels p fun v ↦ (σ v).2.q
    · have htag : IsTagged (fun v ↦ (σ v).2) 0 := by rw [he]; exact isTagged_taggedLabels _
      rw [htag.ringEnergy_eq_zero hp, Polynomial.eval_zero, zero_smul, add_zero,
        (ringSector_mulVec_eq_zero_iff hp htag _).mpr]
      · rfl
      · intro a b
        have h1 := hF φ a b fun v ↦ (σ v).2
        have h2 := hF φ (fun _ ↦ flat) (fun _ ↦ flat) fun v ↦ (σ v).2
        rw [ite_eq_left he] at h1 h2
        rw [hflat, Complex.ofReal_one, one_mul] at h2
        exact h1.trans (congrArg _ h2.symm)
    · have hz : (fun u' : Fin (ringLength p) → Letter × Letter ↦
          WithLp.ofLp (F φ) fun v ↦ (u' v, (σ v).2)) = 0 := by
        funext u'
        exact (hF φ (fun v ↦ (u' v).1) (fun v ↦ (u' v).2) fun v ↦ (σ v).2).trans (ite_eq_right he)
      rw [hz, mulVec_zero, smul_zero, add_zero]
      rfl
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := F.codRestrict (groundSpace (ringChain p t).hamiltonian 0) hmem)
    fun φ φ' h ↦ hinj (congrArg Subtype.val h)
  simpa using h

end Motzkin
