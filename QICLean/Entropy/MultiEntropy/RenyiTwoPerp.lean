/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.RenyiTwoDecomp

/-!
# The configurations orthogonal to the kernel of the difference

A configuration `x` is orthogonal, for the polar of the phase of the Rényi-2 replica contraction, to
every configuration `k` with `δk = 0` if and only if every `Γ d_A` vanishes on the sites covered by
`A`, where `d_A` are the Möbius coefficients of `δx`. The proof tests the polar against the
configurations supported on one site and on the copies `r` with `supp r ⊆ A`.

## Main definitions

* `MultiEntropy.RenyiTwo.Lsp` — the vectors `d` such that `d` and `Γ d` vanish on the sites covered
  by `A`.

## Main results

* `MultiEntropy.RenyiTwo.mem_perp_iff` — the characterization of the orthogonal configurations.
* `MultiEntropy.RenyiTwo.natCard_perp` — their number `|{δk = 0}| ∏_A |Lsp A|`.
-/

@[expose] public section

open Finset Matrix ReplicaMobius
open scoped BigOperators

namespace MultiEntropy

namespace RenyiTwo

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (p : V → Fin (m + 1))

/-- **Orthogonality to the kernel of the difference** in terms of Möbius coefficients. -/
theorem forall_diffKer_iff (c : (Fin m → ZMod 2) → V → ZMod 2) :
    (∀ k ∈ diffKer p, ∑ u, ∑ r, k r u * c r u = 0) ↔
      ∀ A u, Covered p A u → mobius (fun r ↦ c r u) A = 0 := by
  constructor
  · intro h A u hu
    let k : (Fin m → ZMod 2) → V → ZMod 2 :=
      fun r v ↦ if v = u then (if supp r ⊆ A then 1 else 0) else 0
    have hk : k ∈ diffKer p := by
      rw [mem_diffKer]
      funext r v
      by_cases hv : v = u
      · subst hv
        have hs : supp (r + partyShift 2 (p v)) ⊆ A ↔ supp r ⊆ A := by
          rcases partyShift_cases p v with ⟨-, he⟩ | ⟨a, ha, he⟩
          · rw [he, add_zero]
          · rw [he]; exact supp_add_single_subset_iff ((covered_iff_of_castSucc p ha).mp hu)
        simp only [diff, k, hs, ite_true, sub_self, Pi.zero_apply]
      · simp [diff, k, hv]
    have := h k hk
    rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [k, hv]) (by simp)] at this
    simpa [k, mobius, ite_mul] using this
  · intro h k hk
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rcases partyShift_cases p u with ⟨hl, -⟩ | ⟨a, ha, he⟩
    · have hc (r : Fin m → ZMod 2) : c r u = 0 :=
        eq_zero_of_mobius_eq_zero (fun A ↦ h A u (covered_of_last p hl)) r
      simp [hc]
    · rw [sum_eq_mobius_univ (fun r ↦ k r u * c r u)]
      refine mobius_eq_zero_of_invariant (a := a) (fun r ↦ ?_) (Finset.mem_univ a)
      have hk' : k (r + Pi.single a 1) u = k r u := by
        have := congrFun (congrFun ((mem_diffKer p).mp hk) r) u
        simpa only [diff, he, Pi.zero_apply, sub_eq_zero] using this
      have hc' : c (r + Pi.single a 1) u = c r u :=
        invariant_of_mobius_eq_zero (f := fun r ↦ c r u)
          (fun A haA ↦ h A u ((covered_iff_of_castSucc p ha).mpr haA)) r
      simp only [hk', hc']

omit [LinearOrder V] in
theorem mobius_adjApply (x : (Fin m → ZMod 2) → V → ZMod 2) (A : Finset (Fin m)) (u : V) :
    mobius (fun r ↦ adjApply G (diff p x r) u) A = adjApply G (coef p x A) u := by
  simp only [adjApply]
  rw [mobius_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : G.Adj u v
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]; exact mobius_zero A

/-- **The orthogonal configurations.** `x` is orthogonal to every `k` with `δk = 0` if and only if
`Γ d_A` vanishes on the sites covered by `A`, for every `A`. -/
theorem mem_perp_iff (x : (Fin m → ZMod 2) → V → ZMod 2) :
    x ∈ BinaryGaussSum.perp (twoPhase G p) (diffKer p) ↔
      ∀ A u, Covered p A u → adjApply G (coef p x A) u = 0 := by
  rw [BinaryGaussSum.mem_perp]
  have h := forall_diffKer_iff (V := V) p
    (fun (r : Fin m → ZMod 2) (u : V) ↦ adjApply G (diff p x r) u)
  simp only [mobius_adjApply] at h
  rw [← h]
  exact forall₂_congr fun k hk ↦ by rw [polar_twoPhase_of_mem G p x hk]

/-- The vectors `d` such that `d` and `Γ d` vanish on the sites covered by `A`. -/
def Lsp (A : Finset (Fin m)) : Type _ :=
  {d : V → ZMod 2 // ∀ u, Covered p A u → d u = 0 ∧ adjApply G d u = 0}

/-- The orthogonal configurations are `k + Σ_A D_A(d_A)` with `d_A ∈ Lsp A`. -/
noncomputable def perpEquiv :
    BinaryGaussSum.perp (twoPhase G p) (diffKer p) ≃
      (diffKer p) × (∀ A : Finset (Fin m), Lsp G p A) where
  toFun x := ((decompEquiv p x.val).fst, fun A ↦ ⟨coef p x.val A, fun _ hu ↦
    ⟨coef_eq_zero p x.val hu, (mem_perp_iff G p x.val).mp x.property A _ hu⟩⟩)
  invFun y := ⟨y.fst.val + ∑ A, piece p A (y.snd A).val, by
    rw [mem_perp_iff]
    intro A u hu
    rw [show coef p (y.fst.val + ∑ A, piece p A (y.snd A).val) A = (y.snd A).val from funext fun v ↦
      coef_add_sum_piece p y.fst.property
        (fun A ↦ ⟨(y.snd A).val, fun u hu ↦ ((y.snd A).property u hu).1⟩) A v]
    exact ((y.snd A).property u hu).2⟩
  left_inv x := by
    ext1
    simp [decompEquiv]
  right_inv y := by
    obtain ⟨⟨k, hk⟩, d⟩ := y
    have hc (A : Finset (Fin m)) : coef p (k + ∑ A, piece p A (d A).val) A = (d A).val :=
      funext fun v ↦ coef_add_sum_piece p hk
        (fun A ↦ ⟨(d A).val, fun u hu ↦ ((d A).property u hu).1⟩) A v
    ext1
    · ext1; simp only [decompEquiv, Equiv.coe_fn_mk, hc, add_sub_cancel_right]
    · funext A; exact Subtype.ext (hc A)

/-- **The number of orthogonal configurations.** -/
theorem natCard_perp :
    (BinaryGaussSum.perp (twoPhase G p) (diffKer p)).card =
      Nat.card (diffKer p) * ∏ A : Finset (Fin m), Nat.card (Lsp G p A) := by
  rw [← Nat.card_eq_finsetCard, Nat.card_congr (perpEquiv G p), Nat.card_prod, Nat.card_pi]

end RenyiTwo

end MultiEntropy
