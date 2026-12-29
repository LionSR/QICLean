/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.MessagePassing

/-!
# Exact recovery by a single receiver

A record-dependent isometry on several output systems need not be
invertible by separated parties. With a single receiver its inverse is
local. The corrected channel equals the identity on all operators with
any finite reference, including the zero-cost case of a one-letter input.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.MessagePassing

open Matrix ManyBody DimensionFlow Finset Filter
open scoped Matrix Kronecker

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
  {G : E → V × V} {d : E → ℕ+} {s t : V} {m : ℕ+}

/-- Only the register at `s` has more than one possible basis letter. -/
abbrev Terminal (s : V) (m : ℕ+) := Wires (Pi.mulSingle s m)

/-- A local basis identification for a system with a single active register. -/
def letters (s : V) (m : ℕ+) : Fin m ≃ Config (Terminal s m) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_pi]
    simp only [Terminal, Wires, Fintype.card_fin]
    rw [prod_eq_single_of_mem s (mem_univ _), Pi.mulSingle_eq_same]
    intro v _ hv
    simp [hv])

/-- The input at `s` is transmitted exactly to `t`, including against a
reference. All nonlocal gates are paid for by the budget. The only
conditional operation is a final unitary on `t`. -/
def Delivers (G : E → V × V) (d : E → ℕ+) (s t : V) (m : ℕ+) : Prop :=
  ∃ c : Circuit (geometry G) KrausGate (Terminal s m) (Terminal t m),
    c.Forall KrausGate.ev KrausFamily.IsTP ∧ c.IsUnbranched ∧ Fits G c d ∧
      ∃ U : c.Index → Matrix (Fin m) (Fin m) ℂ, (∀ i, U i ∈ unitaryGroup (Fin m) ℂ) ∧
        ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Matrix (Fin m × R) (Fin m × R) ℂ),
          (∑ i, let K := U i * (c.kraus KrausGate.ev i).submatrix (letters t m) (letters s m)
                let L := K ⊗ₖ (1 : Matrix R R ℂ)
                L * ρ * Lᴴ) = ρ

private theorem undo {I : Type} [Fintype I] (K : I → Matrix (Fin m) (Fin m) ℂ)
    (ht : Kraus.IsTP K) (z : I → ℂ) (W : I → Matrix (Fin m) (Fin m) ℂ)
    (hw : ∀ i, (W i).IsIsometry) (he : ∀ i, K i = z i • W i)
    (R : Type) [Fintype R] [DecidableEq R] (ρ : Matrix (Fin m × R) (Fin m × R) ℂ) :
    (∑ i, let L := ((W i)ᴴ * K i) ⊗ₖ (1 : Matrix R R ℂ)
          L * ρ * Lᴴ) = ρ := by
  have hsq (i : I) : (K i)ᴴ * K i = (star (z i) * z i) •
      (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [he, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hw i, smul_smul]
  have hz : ∑ i, star (z i) * z i = 1 := by
    unfold Kraus.IsTP at ht
    simp_rw [hsq] at ht
    rw [← sum_smul] at ht
    let x : Fin m := ⟨0, m.pos⟩
    simpa using congrArg (fun M ↦ M x x) ht
  have hcorr (i : I) :
      (((W i)ᴴ * K i) ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
        (((W i)ᴴ * K i) ⊗ₖ (1 : Matrix R R ℂ))ᴴ = (star (z i) * z i) • ρ := by
    rw [he, Matrix.mul_smul, hw i, smul_kronecker, one_kronecker_one, conjTranspose_smul,
      conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
  simp only [hcorr, ← sum_smul, hz, one_smul]

/-- Correcting every recorded isometry at the receiver gives the
identity channel on the payload tensored with every reference. -/
theorem Transfer.delivers (h : Transfer G d (Terminal s m) (Terminal t m)) :
    Delivers G d s t m := by
  obtain ⟨c, ht, hu, hb, ho⟩ := h
  choose z W hw he using ho
  let J (i : c.Index) := (W i).submatrix (letters t m) (letters s m)
  let K (i : c.Index) := (c.kraus KrausGate.ev i).submatrix (letters t m) (letters s m)
  have hj (i : c.Index) : (J i).IsIsometry :=
    (hw i).reindex _ (letters t m).symm (letters s m).symm
  have hk (i : c.Index) : K i = z i • J i := by
    dsimp only [K]
    rw [he]
    rfl
  have htp : Kraus.IsTP K :=
    (c.isTP_krausFamily KrausGate.ev ht).reindex (letters s m) (letters t m)
  refine ⟨c, ht, hu, hb, fun i ↦ (J i)ᴴ, fun i ↦ ?_, undo K htp z J hj hk⟩
  exact (isUnitaryBetween_iff_mem_unitaryGroup _).mp
    (((hj i).isUnitaryBetween_of_card_eq _ rfl).conjTranspose _)

/-- For all sufficiently large `j` the entire minimum-cut alphabet
of the power network reaches the receiver without error. -/
theorem eventually_delivers [Fintype E] (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ j : ℕ in atTop, Delivers G (d ^ j) s t (minCut G d hst ^ j) :=
  (eventually_isGreatest G d hst).mono fun _ hj ↦ (transfer_of_route hj.1).delivers

end QuantumCircuit.MessagePassing
