/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.ScaledMonic
public import QICLean.Algebra.Polynomial.SeparableReduction
public import QICLean.Algebra.MatrixPencil.ResidueThirteen
public import QICLean.Algebra.MatrixPencil.ResidueNineteen

/-!
# The integral degree-twenty polynomial of the pencil

The four integer matrices are from the dimension-ten construction in
OpenAI, *Entanglement with zero distillable secret key in local dimension ten*
(27 September 2026), github.com/openai/math, commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`, Apache 2.0. The coefficients below
give the primitive polynomial for the first affine coordinate of its
singular directions. Scaling by the leading coefficient gives a monic
polynomial with smaller coefficients than scaling by the full denominator
of the multiplication tables. We verify existence directly at its roots.
-/

@[expose] public section

open Polynomial Polynomial.NatHorner Equiv

namespace MatrixPencil

open IntHorner

/-- Leading coefficient of the primitive equation. -/
def leading : ℤ := 1368744124433736235929751611421

/-- Negatives of the lower coefficients, in increasing degree order. -/
def lowerTerms : List ℤ :=
  [10009077389414273200419072,
    -29155038524576397316257408,
    -10880715441768968305599818112,
    179380465448412031755021660672,
    -148426501123749568642853241312,
    -17745024052430431583669590647456,
    181347364929786481498569603686388,
    -867843657964040812853660939116134,
    2275088909974508143980962170640325,
    -2841660952432805516533182830952822,
    -923739007376715287512325196179717,
    9434785263622344073138797653307862,
    -15868151149459249589248086551477034,
    13485211839580125323880549850412472,
    -5448599140670879725160262828008967,
    -136874205983726762860476077737170,
    1062939102499822903314048623709277,
    -358824439625910496986589847853842,
    14322839847174468733336462117779,
    11090948930521594093553904614516]

/-- Integral equation in the scaled variable. -/
noncomputable def eliminant : ℤ[X] := monicPolynomial leading lowerTerms

/-- The polynomial is monic. -/
theorem eliminant_monic : eliminant.Monic := monic_monicPolynomial _ _

/-- Degree twenty, unchanged under base extension. -/
theorem eliminant_degree : eliminant.natDegree = 20 :=
  (natDegree_monicPolynomial _ _).trans rfl

/-- Reduction in any field of characteristic thirteen. -/
theorem eliminant_mod13 {R : Type*} [CommRing R] [CharP R 13] :
    eliminant.map (Int.castRingHom R) = relation residue13 :=
  map_monicPolynomial 13 (d := leading) (v := lowerTerms) (by decide +kernel)

/-- Reduction in any field of characteristic nineteen. -/
theorem eliminant_mod19 {R : Type*} [CommRing R] [CharP R 19] :
    eliminant.map (Int.castRingHom R) = relation residue19 :=
  map_monicPolynomial 19 (d := leading) (v := lowerTerms) (by decide +kernel)

/-- The roots are simple over any field of characteristic zero. -/
theorem eliminant_separable {K : Type*} [Field K] [CharZero K] :
    (eliminant.map (algebraMap ℤ K)).Separable := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply eliminant_monic.separable_of_reduction (Int.castRingHom (ZMod 13))
    (algebraMap ℤ K) (by simpa using (Int.cast_injective (α := K)))
  rw [eliminant_mod13]
  exact separable_residue13

/-- Descend from a root of the integral equation to the primitive relation. -/
theorem equation_of_root {K : Type*} [Field K] [CharZero K] {z : K}
    (hz : z ∈ eliminant.rootSet K) :
    (leading : K) * (z / leading) ^ 20 = IntHorner.value (z / leading) lowerTerms :=
  relation_of_root (v := lowerTerms) (by decide : leading ≠ 0) hz

end MatrixPencil
