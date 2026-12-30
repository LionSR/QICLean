/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.Shitov.ColumnSpaces
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import QICLean.Algebra.Module.ImageDimension

/-!
# Growth of a space of right multiples

For a left multiplier `P` and a generating subspace `S` let `L(P,n) = P S^n`.
A relation `P R = T Q` with `R ∈ S` transports `L(Q,n)` into `L(P,n+1)`.
If `P R` generates the same right ideal as `P`, the codimension in that
ideal is at most the preceding codimension for `Q`. Equality forces the
inclusion to be an equality of spaces, which persists on multiplying on
the right by any further power of `S`.
-/

@[expose] public section

namespace Wielandt

open Module

variable {F V W Z : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]

/-- Right multiples of `P` by words of length exactly `n`. -/
def suffixSpace (S : Submodule F (End F V)) (P : V →ₗ[F] W) (n : ℕ) :
    Submodule F (V →ₗ[F] W) :=
  (S ^ n).map (postcomp V P)

variable {S : Submodule F (End F V)} {P : V →ₗ[F] W} {Q : V →ₗ[F] Z}

private theorem suffixSpace_le_add {P' : V →ₗ[F] W} {n m : ℕ}
    (h : suffixSpace S P n ≤ suffixSpace S P' m) (k : ℕ) :
    suffixSpace S P (n + k) ≤ suffixSpace S P' (m + k) := by
  unfold suffixSpace at *
  rw [pow_add, pow_add]
  rintro _ ⟨f, hf, rfl⟩
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro a ha b hb
    obtain ⟨c, hc, he⟩ := h ⟨a, ha, rfl⟩
    exact ⟨c * b, Submodule.mul_mem_mul hc hb, congrArg (fun g : V →ₗ[F] W ↦ g.comp b) he⟩
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

private theorem suffixSpace_map_le {R : End F V} {T : Z →ₗ[F] W}
    (hR : R ∈ S) (h : T.comp Q = P.comp R) (n : ℕ) :
    (suffixSpace S Q n).map (postcomp V T) ≤ suffixSpace S P (n + 1) := by
  unfold suffixSpace
  rw [← Submodule.map_comp, postcomp_comp, h, pow_succ']
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨R * a, Submodule.mul_mem_mul hR ha, by ext; rfl⟩

variable [Module.Finite F V]

/-- The space of right multiples has at most `dim V · rank P` dimensions. -/
theorem finrank_range_postcomp_le (P : V →ₗ[F] W) :
    finrank F (LinearMap.range (postcomp V P)) ≤ finrank F V * finrank F (LinearMap.range P) := by
  have h : LinearMap.range (postcomp V P) ≤
      LinearMap.range (postcomp V (LinearMap.range P).subtype) := by
    rintro _ ⟨f, rfl⟩
    exact ⟨P.rangeRestrict.comp f, by ext; rfl⟩
  apply (Submodule.finrank_mono h).trans
  simpa only [finrank_linearMap] using
    (postcomp V (LinearMap.range P).subtype).finrank_range_le

/-- A nonzero left multiplier already gives a nonzero space at length zero. -/
theorem one_le_finrank_suffixSpace_zero [Module.Finite F W]
    (S : Submodule F (End F V)) (hP : P ≠ 0) :
    1 ≤ finrank F (suffixSpace S P 0) := by
  apply Submodule.one_le_finrank_iff.mpr
  have hmem : P ∈ suffixSpace S P 0 :=
    ⟨1, by rw [pow_zero]; exact Submodule.one_le.mp le_rfl, by ext; rfl⟩
  intro h
  rw [h] at hmem
  exact hP hmem

variable [Module.Finite F W] [Module.Finite F Z]

/-- Transport of the dimension deficit between two consecutive right orbits.
If no deficit is lost, the opposite dimension estimate holds at all later steps. -/
theorem suffixSpace_growth {R : End F V} {T : Z →ₗ[F] W}
    (hR : R ∈ S) (h : T.comp Q = P.comp R)
    (hfull : LinearMap.range (postcomp V (P.comp R)) = LinearMap.range (postcomp V P))
    (n : ℕ) :
    finrank F (LinearMap.range (postcomp V P)) + finrank F (suffixSpace S Q n) ≤
        finrank F (LinearMap.range (postcomp V Q)) + finrank F (suffixSpace S P (n + 1)) ∧
      (finrank F (LinearMap.range (postcomp V P)) + finrank F (suffixSpace S Q n) =
        finrank F (LinearMap.range (postcomp V Q)) + finrank F (suffixSpace S P (n + 1)) →
        ∀ m ≥ n, finrank F (suffixSpace S P (m + 1)) ≤ finrank F (suffixSpace S Q m)) := by
  have hi := suffixSpace_map_le hR h n
  have hle := Submodule.finrank_map_add_le_of_le (show suffixSpace S Q n ≤
    LinearMap.range (postcomp V Q) from LinearMap.map_le_range) (postcomp V T)
  rw [← LinearMap.range_comp, postcomp_comp, h, hfull] at hle
  refine ⟨hle.trans (Nat.add_le_add_left (Submodule.finrank_mono hi) _), ?_⟩
  intro he m hm
  have hrev : suffixSpace S P (n + 1) ≤ suffixSpace S (P.comp R) n := by
    have heq := Submodule.eq_of_le_of_finrank_le hi (by omega)
    rw [← heq]
    unfold suffixSpace
    rw [← Submodule.map_comp, postcomp_comp, h]
  have hnext := suffixSpace_le_add hrev (m - n)
  rw [show n + 1 + (m - n) = m + 1 by omega, Nat.add_sub_of_le hm, ← h] at hnext
  have heq : suffixSpace S (T.comp Q) m = (suffixSpace S Q m).map (postcomp V T) := by
    unfold suffixSpace
    rw [← Submodule.map_comp, postcomp_comp]
  rw [heq] at hnext
  exact (Submodule.finrank_mono hnext).trans (Submodule.finrank_map_le _ _)

end Wielandt
