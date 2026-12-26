/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.Shitov.ColumnSpaces
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Shortening powers on an orbit quotient

The common kernel of the maps `M ∘ R^j` is invariant under `R`. On
the quotient by this kernel, extra powers of `R` can be moved to the
left of the quotient map. A dimension comparison then allows one to
remove those powers from a spanning family of left multiples.

Adapted from TNLean, `TNLean/Wielandt/Shitov/OrbitQuotient.lean`, at commit
`314cfa264f6e8cb7ec1cc4d99526c266e83267fd` (Apache-2.0); the two basic
`postcomp` lemmas moved to `QICLean.Kraus.Wielandt.Shitov.ColumnSpaces`.
-/

@[expose] public section

namespace Wielandt

variable {F V W : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- The common kernel of the maps obtained by precomposing with powers
of an endomorphism. -/
def orbitKernel (M : V →ₗ[F] W) (R : Module.End F V) : Submodule F V :=
  ⨅ j : ℕ, LinearMap.ker (M.comp (R ^ j))

/-- The orbit kernel lies inside the kernel of the base map `M`. -/
theorem orbitKernel_le_ker (M : V →ₗ[F] W) (R : Module.End F V) :
    orbitKernel M R ≤ LinearMap.ker M := by
  have h := iInf_le (fun j : ℕ => LinearMap.ker (M.comp (R ^ j))) 0
  simpa [orbitKernel, Module.End.one_eq_id] using h

/-- The orbit kernel is invariant under the endomorphism `R`. -/
theorem orbitKernel_invariant (M : V →ₗ[F] W) (R : Module.End F V) :
    orbitKernel M R ≤ (orbitKernel M R).comap R := by
  intro x hx
  rw [orbitKernel, Submodule.mem_iInf] at hx
  change R x ∈ orbitKernel M R
  rw [orbitKernel, Submodule.mem_iInf]
  intro j
  have h := hx (j + 1)
  simpa [pow_succ, Module.End.mul_eq_comp] using h

/-- If all powers annihilate a second map after applying `M`, that map
is annihilated by the orbit quotient. -/
theorem orbitKernel_mkQ_comp_eq_zero (M : V →ₗ[F] W) (R P : Module.End F V)
    (h : ∀ j : ℕ, (M.comp (R ^ j)).comp P = 0) :
    (orbitKernel M R).mkQ.comp P = 0 := by
  ext x
  change (orbitKernel M R).mkQ (P x) = 0
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ, orbitKernel, Submodule.mem_iInf]
  intro j
  exact LinearMap.congr_fun (h j) x

private theorem comp_pow_of_intertwines (Q : V →ₗ[F] W)
    (R : Module.End F V) (T : Module.End F W) (h : Q.comp R = T.comp Q) (n : ℕ) :
    Q.comp (R ^ n) = (T ^ n).comp Q := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    calc
      _ = (Q.comp R).comp (R ^ n) := rfl
      _ = T.comp (Q.comp (R ^ n)) := by rw [h, LinearMap.comp_assoc]
      _ = _ := by rw [ih]; rfl

/-- A spanning statement at a larger power can be transferred to an earlier
power if the comparison is made in the invariant orbit quotient. -/
theorem map_postcomp_pow_shorten [Module.Finite F V]
    (M : V →ₗ[F] W) (R : Module.End F V) (S : Submodule F (Module.End F V)) {b m : ℕ}
    (hbm : b ≤ m)
    (hlarge : S.map (postcomp V ((orbitKernel M R).mkQ.comp (R ^ m))) =
      LinearMap.range (postcomp V ((orbitKernel M R).mkQ.comp (R ^ b)))) :
    S.map (postcomp V (M.comp (R ^ b))) =
      LinearMap.range (postcomp V (M.comp (R ^ b))) := by
  let K := orbitKernel M R
  let Q := K.mkQ
  let T := K.mapQ K R (orbitKernel_invariant M R)
  have hQT : Q.comp R = T.comp Q := (Submodule.mapQ_mkQ K K R).symm
  let L := postcomp V (T ^ (m - b))
  let P := Q.comp (R ^ b)
  have hcomm : (T ^ (m - b)).comp P = Q.comp (R ^ m) := by
    change (T ^ (m - b)).comp (Q.comp (R ^ b)) = _
    rw [← LinearMap.comp_assoc, ← comp_pow_of_intertwines Q R T hQT, LinearMap.comp_assoc]
    change Q.comp (R ^ (m - b) * R ^ b) = _
    rw [← pow_add, Nat.sub_add_cancel hbm]
  have heq : (S.map (postcomp V P)).map L = LinearMap.range (postcomp V P) := by
    rw [← Submodule.map_comp, show L = postcomp V (T ^ (m - b)) from rfl, postcomp_comp, hcomm]
    exact hlarge
  have hdim := Submodule.finrank_map_le L (S.map (postcomp V P))
  rw [heq] at hdim
  have hshort : S.map (postcomp V P) = LinearMap.range (postcomp V P) :=
    Submodule.eq_of_le_of_finrank_le LinearMap.map_le_range hdim
  let G := K.liftQ M (orbitKernel_le_ker M R)
  have hG : G.comp P = M.comp (R ^ b) := by
    rw [← LinearMap.comp_assoc]
    rfl
  have hm := congrArg (Submodule.map (postcomp V G)) hshort
  rwa [← Submodule.map_comp, ← LinearMap.range_comp, postcomp_comp, hG] at hm

end Wielandt
