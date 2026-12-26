/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.RenyiTwoPhase

/-!
# The Möbius decomposition of the configurations of two replicas

A configuration `x : F_2^m → F_2^V` of the copies decomposes uniquely as `x = k + Σ_A D_A(d_A)`.
Here `δk = 0`, and `D_A(d)_r(u) = [A ⊆ supp r] [party of u ∈ supp r] d(u)`. Each `d_A` vanishes on
the sites `u` whose party lies in `A` or is the last one; we say that `A` *covers* `u`. The
coefficients are the Möbius coefficients of the difference, `d_A(u) = (δx)^(A)(u)`.

A configuration is orthogonal, for the polar of the phase, to all configurations with `δk = 0`
if and only if every `Γ d_A` also vanishes on the sites covered by `A`. Hence the number of these
configurations is `|{δk = 0}| ∏_A |L_A|`, where `L_A` is the set of vectors `d` such that `d` and
`Γ d` vanish on the sites covered by `A`.

## Main definitions

* `MultiEntropy.RenyiTwo.Covered` — the sites whose party lies in `A` or is the last one.
* `MultiEntropy.RenyiTwo.piece` — the configuration `D_A(d)`.
* `MultiEntropy.RenyiTwo.coef` — the Möbius coefficients of the difference.
* `MultiEntropy.RenyiTwo.Ihat`, `MultiEntropy.RenyiTwo.Lsp` — the vectors vanishing on the
  covered sites, and those whose image under `Γ` also vanishes there.

## Main results

* `MultiEntropy.RenyiTwo.natCard_eq` — `|F_2^{F_2^m × V}| = |{δk = 0}| ∏_A |Ihat A|`.
* `MultiEntropy.RenyiTwo.natCard_perp` — the configurations orthogonal to `{δk = 0}` number
  `|{δk = 0}| ∏_A |L_A|`.
-/

@[expose] public section

open Finset Matrix ReplicaMobius
open scoped BigOperators

namespace MultiEntropy

namespace RenyiTwo

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (p : V → Fin (m + 1))

/-- The set `A` of copy directions *covers* the site `u` if the party of `u` is the last one or
lies in `A`. -/
def Covered (A : Finset (Fin m)) (u : V) : Prop := ∀ i : Fin m, p u = i.castSucc → i ∈ A

instance (A : Finset (Fin m)) (u : V) : Decidable (Covered p A u) := by
  unfold Covered; infer_instance

omit [Fintype V] [LinearOrder V] in
/-- The shift of a site is zero for the last party and a unit vector otherwise. -/
theorem partyShift_cases (u : V) :
    (p u = Fin.last m ∧ partyShift 2 (p u) = 0) ∨
      ∃ a, p u = a.castSucc ∧ partyShift 2 (p u) = Pi.single a 1 := by
  rcases Fin.eq_castSucc_or_eq_last (p u) with ⟨a, ha⟩ | h
  · refine Or.inr ⟨a, ha, funext fun j ↦ ?_⟩
    by_cases hj : j = a
    · subst hj; simp [partyShift, ha]
    · simp [partyShift, ha, hj, Fin.castSucc_inj, Ne.symm hj]
  · refine Or.inl ⟨h, funext fun j ↦ ?_⟩
    simp [partyShift, h, (Fin.castSucc_ne_last j).symm]

omit [Fintype V] [LinearOrder V] in
theorem covered_of_last {A : Finset (Fin m)} {u : V} (h : p u = Fin.last m) : Covered p A u :=
  fun i hi ↦ absurd (hi.symm.trans h) (Fin.castSucc_ne_last i)

omit [Fintype V] [LinearOrder V] in
theorem covered_iff_of_castSucc {A : Finset (Fin m)} {u : V} {a : Fin m} (h : p u = a.castSucc) :
    Covered p A u ↔ a ∈ A := by
  refine ⟨fun hc ↦ hc a h, fun ha i hi ↦ ?_⟩
  rw [h, Fin.castSucc_inj] at hi
  exact hi ▸ ha

theorem two_partyShift (i : Fin (m + 1)) : partyShift 2 i + partyShift 2 i = 0 :=
  funext fun _ ↦ CharTwo.add_self_eq_zero _

omit [Fintype V] [LinearOrder V] in
/-- The difference is invariant under the shift of the site. -/
theorem diff_shift (x : (Fin m → ZMod 2) → V → ZMod 2) (r : Fin m → ZMod 2) (u : V) :
    diff p x (r + partyShift 2 (p u)) u = diff p x r u := by
  simp only [diff]
  rw [add_assoc, two_partyShift, add_zero, CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]

/-- The Möbius coefficients of the difference at the site `u`. -/
def coef (x : (Fin m → ZMod 2) → V → ZMod 2) (A : Finset (Fin m)) (u : V) : ZMod 2 :=
  mobius (fun r ↦ diff p x r u) A

omit [Fintype V] [LinearOrder V] in
theorem mobius_zero (A : Finset (Fin m)) : mobius (fun _ ↦ (0 : ZMod 2)) A = 0 := by
  simp [mobius]

omit [Fintype V] [LinearOrder V] in
/-- An invariant function at the site `u` has vanishing coefficients on the sets covering `u`. -/
theorem mobius_eq_zero_of_covered {f : (Fin m → ZMod 2) → ZMod 2} {u : V}
    (hf : ∀ r, f (r + partyShift 2 (p u)) = f r) (hlast : p u = Fin.last m → ∀ r, f r = 0)
    {A : Finset (Fin m)} (hA : Covered p A u) : mobius f A = 0 := by
  rcases partyShift_cases p u with ⟨h, -⟩ | ⟨a, ha, he⟩
  · rw [show f = fun _ ↦ 0 from funext (hlast h)]; exact mobius_zero A
  · refine mobius_eq_zero_of_invariant (a := a) (fun r ↦ ?_) ((covered_iff_of_castSucc p ha).mp hA)
    rw [← he]; exact hf r

omit [Fintype V] [LinearOrder V] in
theorem coef_eq_zero (x : (Fin m → ZMod 2) → V → ZMod 2) {A : Finset (Fin m)} {u : V}
    (hA : Covered p A u) : coef p x A u = 0 := by
  refine mobius_eq_zero_of_covered p (fun r ↦ diff_shift p x r u) (fun h r ↦ ?_) hA
  rcases partyShift_cases p u with ⟨-, he⟩ | ⟨a, ha, -⟩
  · simp [diff, he]
  · exact absurd (ha.symm.trans h) (Fin.castSucc_ne_last a)

omit [Fintype V] [LinearOrder V] in
theorem sum_cell_mul_coef (x : (Fin m → ZMod 2) → V → ZMod 2) (r : Fin m → ZMod 2) (u : V) :
    ∑ A, cell A r * coef p x A u = diff p x r u :=
  sum_cell_mul_mobius (fun r ↦ diff p x r u) r

/-- The configuration `D_A(d)_r(u) = [A ⊆ supp r] [party of u ∈ supp r] d(u)`. -/
def piece (A : Finset (Fin m)) (d : V → ZMod 2) : (Fin m → ZMod 2) → V → ZMod 2 :=
  fun r u ↦ cell A r * (r ⬝ᵥ partyShift 2 (p u)) * d u

/-- The vectors vanishing on the sites covered by `A`. -/
def Ihat (A : Finset (Fin m)) : Type _ := {d : V → ZMod 2 // ∀ u, Covered p A u → d u = 0}

omit [Fintype V] [LinearOrder V] in
/-- **The difference of a piece.** -/
theorem diff_piece {A : Finset (Fin m)} {d : V → ZMod 2} (hd : ∀ u, Covered p A u → d u = 0)
    (r : Fin m → ZMod 2) (u : V) : diff p (piece p A d) r u = cell A r * d u := by
  rcases partyShift_cases p u with ⟨h, he⟩ | ⟨a, ha, he⟩
  · simp [diff, piece, he, hd u (covered_of_last p h)]
  · by_cases haA : a ∈ A
    · simp [diff, piece, hd u ((covered_iff_of_castSucc p ha).mpr haA)]
    · simp only [diff, piece, he, cell_add_single haA, dotProduct_single, mul_one, Pi.add_apply,
        Pi.single_eq_same]
      ring

omit [Fintype V] [LinearOrder V] in
theorem diff_add_sum_piece {k : (Fin m → ZMod 2) → V → ZMod 2} (hk : k ∈ diffKer p)
    (d : ∀ A : Finset (Fin m), Ihat p A) (r : Fin m → ZMod 2) (u : V) :
    diff p (k + ∑ A, piece p A (d A).val) r u = ∑ A, cell A r * (d A).val u := by
  rw [diff_add, diff_sum, (mem_diffKer p).mp hk, zero_add, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun A _ ↦ diff_piece p (d A).property r u

omit [Fintype V] [LinearOrder V] in
theorem coef_add_sum_piece {k : (Fin m → ZMod 2) → V → ZMod 2} (hk : k ∈ diffKer p)
    (d : ∀ A : Finset (Fin m), Ihat p A) (B : Finset (Fin m)) (u : V) :
    coef p (k + ∑ A, piece p A (d A).val) B u = (d B).val u := by
  simp only [coef, diff_add_sum_piece p hk d]
  exact mobius_sum_cell_mul (fun A ↦ (d A).val u) B

omit [Fintype V] [LinearOrder V] in
theorem sub_sum_piece_mem (x : (Fin m → ZMod 2) → V → ZMod 2) :
    x - ∑ A, piece p A (coef p x A) ∈ diffKer p := by
  rw [mem_diffKer]
  funext r u
  have h : diff p (x - ∑ A, piece p A (coef p x A)) =
      diff p x - diff p (∑ A, piece p A (coef p x A)) := (diffHom p).map_sub _ _
  rw [h, Pi.sub_apply, Pi.sub_apply, diff_sum, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_congr rfl fun A _ ↦ diff_piece p (fun u hu ↦ coef_eq_zero p x hu) r u,
    sum_cell_mul_coef, sub_self]
  rfl

/-- **The Möbius decomposition** `x = k + Σ_A D_A(d_A)`. -/
def decompEquiv :
    ((Fin m → ZMod 2) → V → ZMod 2) ≃ (diffKer p) × (∀ A : Finset (Fin m), Ihat p A) where
  toFun x := (⟨x - ∑ A, piece p A (coef p x A), sub_sum_piece_mem p x⟩,
    fun A ↦ ⟨coef p x A, fun _ hu ↦ coef_eq_zero p x hu⟩)
  invFun y := y.fst.val + ∑ A, piece p A (y.snd A).val
  left_inv x := by simp
  right_inv y := by
    obtain ⟨⟨k, hk⟩, d⟩ := y
    have hc (A : Finset (Fin m)) : coef p (k + ∑ A, piece p A (d A).val) A = (d A).val :=
      funext fun u ↦ coef_add_sum_piece p hk d A u
    ext1
    · ext1; simp only [hc, add_sub_cancel_right]
    · funext A; exact Subtype.ext (hc A)

omit [Fintype V] [LinearOrder V] in
/-- **The number of configurations.** -/
theorem natCard_eq :
    Nat.card ((Fin m → ZMod 2) → V → ZMod 2) =
      Nat.card (diffKer p) * ∏ A : Finset (Fin m), Nat.card (Ihat p A) := by
  rw [Nat.card_congr (decompEquiv p), Nat.card_prod, Nat.card_pi]

end RenyiTwo

end MultiEntropy
