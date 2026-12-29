/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.SeparableOverlap
public import QICLean.Channel.Entanglement.Repeater.Network
public import QICLean.Circuit.Model.Distillation

/-!
# The source cut of the two-relay network

An upper bound can allow the two relays and the receiver to operate
jointly. Across the resulting cut the input dimension on the source
side is six. Even limits of finite-round bipartite LOCC protocols cannot
produce a maximally entangled pair of larger dimension.

**Corrected (false-source):** In arXiv:1602.00401v1, Theorem 10,
equation (13), the value five for `N₃` must be replaced by six.
See `QuantumInfo.Repeater.shared_six` for the attaining protocol and
`docs/paper-gaps/cjyz16_qutrit_repeater.tex` for the identification
of the source cut in Figure 1.
-/

@[expose] public section

noncomputable section
open Matrix Filter QuantumInfo
open scoped ComplexOrder Topology
namespace QuantumCircuit

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {d : ℕ} {ρ : Matrix (A × B) (A × B) ℂ}
    {Φ : BipartiteSuperoperator A B (Fin d) (Fin d)}

/-- The overlap bound is closed under pointwise limits of separable channels. -/
theorem IsSeparableTPChannelClosure.omega_overlap_le (h : IsSeparableTPChannelClosure Φ)
    (hd : 0 < d) (hρ : ρ.PosSemidef) :
    (d : ℝ) * (trace (omegaProj d * Φ ρ)).re ≤
      (min (Fintype.card A) (Fintype.card B) : ℕ) * (trace ρ).re := by
  obtain ⟨Ψ, hΨ, ht⟩ := h
  have hc : Continuous (fun X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ ↦
      (d : ℝ) * (trace (omegaProj d * X)).re) :=
    continuous_const.mul (Complex.continuous_re.comp
      ((continuous_const.matrix_mul continuous_id).matrix_trace))
  refine le_of_tendsto ((hc.tendsto _).comp (ht ρ)) (Eventually.of_forall fun m ↦ ?_)
  obtain ⟨S, hS, he⟩ := hΨ m
  have hp := S.omega_overlap_le hd hρ
  have hs : trace (S.map ρ) = trace ρ := KrausFamily.trace_map (K := S.toKrausFamily) hS ρ
  rw [hs, he] at hp
  exact hp

/-- The size of an exact pair crossing a bipartite cut is bounded by
the local input dimensions. This also applies to limits of LOCC protocols. -/
theorem IsBipartiteLOCCClosure.le_card_of_eq_omegaProj (h : IsBipartiteLOCCClosure Φ)
    (hd : 0 < d) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (he : Φ ρ = omegaProj d) :
    d ≤ min (Fintype.card A) (Fintype.card B) := by
  have hp := (classLe_isBipartiteLOCCClosure_isSeparableTPChannelClosure h).omega_overlap_le hd hρ
  rw [he, omegaProj_mul_self, trace_omegaProj hd, ht, Complex.one_re, mul_one, mul_one] at hp
  exact_mod_cast hp

/-- Across the cut of Figure 1(a) at the source, only a qutrit and
a qubit are initially held at the source. The other side is unrestricted. -/
theorem repeater_source_cut {τ : Matrix (Repeater.Input × B) (Repeater.Input × B) ℂ}
    {Ψ : BipartiteSuperoperator Repeater.Input B (Fin d) (Fin d)}
    (h : IsBipartiteLOCCClosure Ψ) (hd : 0 < d) (hτ : τ.PosSemidef)
    (ht : τ.trace = 1) (he : Ψ τ = omegaProj d) :
    d ≤ 6 := by
  have hp := (h.le_card_of_eq_omegaProj hd hτ ht he).trans (min_le_left _ _)
  exact hp.trans_eq (by decide : Fintype.card Repeater.Input = 6)

end QuantumCircuit
