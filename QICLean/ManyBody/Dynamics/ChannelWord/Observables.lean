/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ChannelWord.WeightedRow

/-!
# Observables evolved along finite words of physical channels

A list of event labels is read chronologically: appending a label applies its spectator root
channel to the current observable. The evolution along a word of positive contractions does not
increase the operator norm.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`09-amplification.tex`, lines 139–173, at revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.
-/

@[expose] public section

open QuantumCircuit Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {q : ℕ} {ι κ Aux : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype Aux] [DecidableEq Aux]

/-- The physical observable after the events in `w`, in chronological order,
with the identity on the spectator system. Source: area law,
`09-amplification.tex`, lines 161–173. -/
noncomputable def spectatorRootChannelWord
    (k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ) (w : List κ)
    (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ) :
    Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ :=
  w.foldl (fun B i => spectatorRootChannel (k i) B) B

/-- Relabelling a chronological word evaluates exactly the same physical
channels in the same order. In particular, forgetting membership in a retained
family preserves the observable. Source: area law, `09-amplification.tex`,
lines 161–173. -/
theorem spectatorRootChannelWord_map {η : Type*} (f : η → κ)
    (k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ) (w : List η)
    (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ) :
    spectatorRootChannelWord k (w.map f) B =
      spectatorRootChannelWord (k ∘ f) w B :=
  List.foldl_map

/-- The empty chronological word leaves the initial observable unchanged. -/
@[simp] theorem spectatorRootChannelWord_nil
    (k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ)
    (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ) :
    spectatorRootChannelWord k [] B = B := rfl

/-- Appending an event applies its channel after all earlier events. -/
@[simp] theorem spectatorRootChannelWord_append_singleton
    (k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ) (w : List κ) (i : κ)
    (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ) :
    spectatorRootChannelWord k (w ++ [i]) B =
      spectatorRootChannel (k i) (spectatorRootChannelWord k w B) := by
  simp only [spectatorRootChannelWord, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Every finite chronological composition is an operator-norm contraction,
uniformly in the word and spectator dimension. Source: area law,
`09-amplification.tex`, lines 161–173, using `03-quasilocal.tex`, lines 355–357. -/
theorem norm_spectatorRootChannelWord_le
    (k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ)
    (hk₀ : ∀ i, 0 ≤ k i) (hk₁ : ∀ i, k i ≤ 1) (w : List κ)
    (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ) :
    ‖spectatorRootChannelWord k w B‖ ≤ ‖B‖ := by
  induction w generalizing B with
  | nil => exact le_rfl
  | cons i w ih =>
    exact (ih (spectatorRootChannel (k i) B)).trans
      (norm_spectatorRootChannel_le (hk₀ i) (hk₁ i) B)

end ManyBody
