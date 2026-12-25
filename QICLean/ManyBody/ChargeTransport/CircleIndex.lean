/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.ChargeTransport.Transport
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.PatchClustering
public import QICLean.ManyBody.Sites.CircleCoordinate
import QICLean.Analysis.Exponential.ProjectionCompression
import QICLean.ManyBody.ChargeTransport.PatchIndex
import QICLean.ManyBody.Dynamics.RapidDecay

/-!
# The index of charge transport along a circle

Let a map `π` from the sites of a finite graph to the circle `ℤ_L` not increase distances. The half
circle `{0 ≤ π < L / 2}` has two boundaries, at `0` and at `L / 2`, and a set of small diameter lies
inside it, outside it, or in a strip around one of the boundaries. The rational index theorem then
applies to every charge transport through strips of half width `L / 8`. The torus with one of its
coordinates, and every graph with a translation along a circle, are of this kind.

## Main results

* `ManyBody.exists_hasRapidDecay_trace_transportedCharge_circle` — the index theorem for a graph
  with a map to a circle.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Theorem `thm:Index`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- **The rational index along a circle.** Fix a gap `γ`, a width `w` with `γ > 2 w`, a rank
`p ≥ 1`, the constants of a uniformly local interaction, a range `R_q` and a bound `m` on the norms
of the charges `q_Z`, a function `f` of rapid decay, constants `C` and `C₁` and an exponent `D`.
There is a function `g` of rapid decay such that the following holds for every length `L`, every
graph with at most `C (1 + L)^D` sites, every map `π` from its sites to the circle `ℤ_L` that does
not increase distances, and every spin system on the graph. Let `P` be a low-energy patch of rank
`p` and width `w` below the gap `γ` of the Hamiltonian of such an interaction with Hermitian terms,
each conserving the total charge, and let the charges have range `R_q`. Let `U` transport the charge
of the half circle `{0 ≤ π < L / 2}` by `T₋` and `T₊` through the strips of half width `L / 8`
around `0` and `L / 2`, see `IsChargeTransport`. Then `tr(P T₋)` is within `g(L)` of an integer.
Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Theorem `thm:Index`.

**Scope restriction (spin systems):** the source treats spin systems and lattice fermions on the
same footing; this is the statement for spin systems, with the charges of Section `sec:charge`. See
`docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_trace_transportedCharge_circle {w γ : ℝ} (hγ0 : 0 < γ)
    (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ) (kg Rq : ℕ)
    {f : ℕ → ℝ} (hf : HasRapidDecay f) (C C₁ : ℝ) (D : ℕ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L}
      {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T}
      {q : Finset V → Matrix (Config X) (Config X) ℂ}
      {P U Tm Tp : Matrix (Config X) (Config X) ℂ},
      (∀ x y, ((π y - π x).valMinAbs.natAbs : ℕ∞) ≤ G.edist x y) →
      (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators X) q → HasChargeRange G q Rq →
      (∀ Z, ‖q Z‖ ≤ m) → (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      IsChargeTransport G (totalCharge q (circleHalf π 0)) (circleStrip π 0 (L / 8))
        (circleStrip π ((L / 2 : ℕ) : ZMod L) (L / 8)) f L C₁ P U Tm Tp →
      ∃ k : ℤ, ‖(P * Tm).trace - k‖ ≤ g L := by
  obtain ⟨F, hF, hFanti, -, -, hfF, -⟩ := hf.exists_antitone_majorant
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_transportedCharge_of_hasChargeRange hγ0 hγ hp1 R
    vR b₀ Kg m kg Rq hF (|C| * 4 ^ D + |C₁|) D
  set R' := R + 2 * Rq with hR'
  refine ⟨fun L ↦ (if L < 16 * (R' + 1) then 1 else 0) + |g (L / 4)|,
    (hasRapidDecay_ite _).add (hg.div_two_pow 2).abs, ?_⟩
  intro L _ V _ _ G π X _ _ ι _ T Φ q P U Tm Tp hπ hV hΦ hHerm hq hqR hm hcons hP hp hU
  beta_reduce
  rcases Nat.lt_or_ge L (16 * (R' + 1)) with hL | hL
  · obtain ⟨k, hk⟩ := exists_int_norm_trace_mul_sub_le_one hP.isStarProjection hU.isHermitian_minus
    refine ⟨k, hk.trans ?_⟩
    rw [ite_eq_left hL]
    linarith [abs_nonneg (g (L / 4))]
  rw [ite_eq_right (by omega), zero_add]
  have hwide (a : ZMod L) : circleStrip π a (2 * R') ⊆ circleStrip π a (L / 8) :=
    circleStrip_subset (by rw [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero]; omega)
  have hcard : (Fintype.card V : ℝ) ≤ (|C| * 4 ^ D + |C₁|) * (1 + (L / 4 : ℕ)) ^ D := by
    have h1 : 1 + (L : ℝ) ≤ 4 * (1 + (L / 4 : ℕ)) := by
      exact_mod_cast (show 1 + L ≤ 4 * (1 + L / 4) by omega)
    calc (Fintype.card V : ℝ) ≤ |C| * (4 * (1 + (L / 4 : ℕ))) ^ D :=
          hV.trans (by gcongr; exact le_abs_self C)
      _ = |C| * 4 ^ D * (1 + (L / 4 : ℕ)) ^ D := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (abs_nonneg C₁)
  obtain ⟨k, hk⟩ := h (ℓ := L / 4) hΦ hHerm hq hqR hm hcons hP hp hcard
    (fun i ↦ by
      rcases subset_circleHalf_or_subset_circleStrip hπ
        (edist_le_of_mem_graphNeighborhood (r := Rq) (hΦ.edist_le i)) with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (h.mono_left subset_graphNeighborhood))
      · exact .inr (.inr (.inl ((subset_graphNeighborhood.trans h).trans (hwide _))))
      · exact .inr (.inr (.inr ((subset_graphNeighborhood.trans h).trans (hwide _)))))
    (fun x hx y hy ↦ le_trans (by
      have := le_natAbs_valMinAbs_sub_of_mem_circleStrip hx hy
      exact_mod_cast (show L / 4 ≤ _ by omega)) (hπ x y))
    (hU.mono subset_graphNeighborhood subset_graphNeighborhood
      (fun n ↦ (le_abs_self _).trans (hfF n))
      ((le_abs_self _).trans ((hfF L).trans (hFanti (Nat.div_le_self L 4))))
      ((le_abs_self C₁).trans (le_add_of_nonneg_left (by positivity))))
  exact ⟨k, hk.trans (le_abs_self _)⟩

end ManyBody
