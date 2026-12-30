/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.IPTChannel
public import QICLean.Channel.Entanglement.MatchedChoi

/-!
# IPT channels with breaking index three in dimension ten and above

Applying three-block folding to the pencil of Correia gives a single
channel on ten levels. The construction of the ten-dimensional witness
is due to Tomás Correia, *A Rational IPT Quantum Channel in Dimension 10
with Entanglement-Breaking Index Three over Both Real and Complex Scalars*,
2026, doi:10.5281/zenodo.25113569. Here we prove existence over complex
matrices by continuity and normalization. We do not assert rationality
of the final channel or minimality of the dimension.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder

namespace QuantumInfo

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- Each of the first three possible indices is realized by a strictly
positivity-improving IPT channel with full Choi rank. -/
theorem exists_iptChannel_index_of_ten_le (hd : 10 ≤ d) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    ∃ S : Module.End ℂ Mat, IsChannel S ∧ IsIPTMap S ∧ (choiMatrix S).PosDef ∧
      (∀ X, X.PosSemidef → X ≠ 0 → (S X).PosDef) ∧
      ∀ n : ℕ, IsEntanglementBreaking (S ^ n) ↔ j ≤ n := by
  obtain ⟨T, -, hi, hn⟩ := MatrixPencil.Line.exists_ipt_square_ten
  have hb : ¬ IsEntanglementBreaking (T ^ (j - 1)) := fun he =>
    hn (isEntanglementBreaking_pow_mono hi.cp (by omega) he)
  obtain ⟨S, h, hi', hp, hs, he⟩ := hi.exists_channel_exact_index hd hb
  exact ⟨S, h, hi', hp, hs, fun n => (he n).trans (by omega)⟩

/-- In every dimension at least ten a single trace-preserving IPT map
can preserve entanglement through its square and lose it at its cube. -/
theorem exists_iptChannel_index_three (hd : 10 ≤ d) :
    ∃ S : Module.End ℂ Mat, IsChannel S ∧ IsIPTMap S ∧ (choiMatrix S).PosDef ∧
      (∀ X, X.PosSemidef → X ≠ 0 → (S X).PosDef) ∧
      ∀ n : ℕ, IsEntanglementBreaking (S ^ n) ↔ 3 ≤ n :=
  exists_iptChannel_index_of_ten_le hd (by decide) le_rfl

/-- The single-channel PPT squared statement fails already on ten levels. -/
theorem not_pptChannelSquare_of_ten_le (hd : 10 ≤ d) : ¬ PPTChannelSquare d := by
  obtain ⟨S, hs, hi, -, -, he⟩ := exists_iptChannel_index_three hd
  intro h
  have h₂ := he 2
  rw [pow_two, Module.End.mul_eq_comp] at h₂
  exact absurd (h₂.mp (h S hs hi.copositive)) (by decide)

end QuantumInfo
