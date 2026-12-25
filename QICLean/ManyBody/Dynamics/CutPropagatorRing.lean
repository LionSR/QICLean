/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CutPropagator
public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.ManyBody.Sites.Lattice.Ring
import QICLean.ManyBody.Dynamics.CutPropagatorDecay
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Cutting an evolution on a ring at the two ends of an arc

On the cycle graph with `N` sites the boundary of an arc has two parts, its two ends `a` and `b`.
When the balls of radius `l` around the ends are disjoint, the evolution by an interaction with
stretched-exponential decay is, up to `2 b C e^{-c' l^α}`, a product of a unitary on the arc, a
unitary on its complement, and two unitaries supported on the balls around the ends.

## Main results

* `ManyBody.card_edist_eq_cycleGraph_le`: a sphere of the cycle graph has at most two sites.
* `ManyBody.exists_cut_factorization_cycleGraph`: the factorization for an arc, with a constant
  independent of the length of the ring.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Theorem `thm:lrbpe`, for the
  locality of the evolution used here.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {N : ℕ} [NeZero N]

open Fin.CommRing in
/-- A sphere of the cycle graph has at most two sites. -/
theorem card_edist_eq_cycleGraph_le (x : Fin N) (d : ℕ) :
    (Finset.univ.filter fun y ↦ (SimpleGraph.cycleGraph N).edist x y = d).card ≤ 2 := by
  refine (Finset.card_le_card (t := {x + ((d : ℤ) : Fin N), x + ((-(d : ℤ) : ℤ) : Fin N)})
    fun y hy ↦ ?_).trans Finset.card_le_two
  have hy := (Finset.mem_filter.mp hy).2
  obtain ⟨x', hx', m, hm, rfl⟩ := mem_graphNeighborhood_cycleGraph.mp
    (mem_graphNeighborhood.mpr ⟨x, Finset.mem_singleton_self x, hy.le⟩)
  rw [Finset.mem_singleton] at hx'
  subst hx'
  -- the distance is at most `|m|`, so that `|m| = d`
  have h : x' + (m : Fin N) ∈
      graphNeighborhood (SimpleGraph.cycleGraph N) {x'} m.natAbs :=
    mem_graphNeighborhood_cycleGraph.mpr ⟨x', Finset.mem_singleton_self x', m, by simp, rfl⟩
  rw [graphNeighborhood_singleton, mem_graphBall, hy] at h
  have hd : d ≤ m.natAbs := by exact_mod_cast h
  have hm' : m = d ∨ m = -d := by
    have := abs_le.mp hm
    omega
  rcases hm' with rfl | rfl <;> simp

omit [NeZero N] in
/-- An edge of the cycle graph between the arc from `a` to `b` and its complement has an endpoint
in `{a, b}`. -/
theorem mem_ends_of_adj_cycleGraph {a b u v : Fin N} (hu : u ∈ Finset.Icc a b)
    (hv : v ∉ Finset.Icc a b) (h : (SimpleGraph.cycleGraph N).Adj u v) :
    u ∈ ({a} ∪ {b} : Finset (Fin N)) := by
  simp only [Finset.mem_Icc, Fin.le_def, Finset.mem_union, Finset.mem_singleton,
    Fin.ext_iff] at *
  have h' := SimpleGraph.cycleGraph_adj'.mp h
  simp only [Fin.sub_def] at h'
  have hu' := u.isLt
  have hv' := v.isLt
  rcases h' with h' | h'
  · rcases lt_or_ge u.val v.val with hlt | hge
    · rw [Nat.mod_eq_of_lt (by omega)] at h'
      omega
    · rw [show N - v.val + u.val = (u.val - v.val) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h'
      omega
  · rcases lt_or_ge v.val u.val with hlt | hge
    · rw [Nat.mod_eq_of_lt (by omega)] at h'
      omega
    · rw [show N - u.val + v.val = (v.val - u.val) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h'
      omega

universe uX uk

/-- **Cutting an evolution at the ends of an arc.** Let `I` be the arc from `a` to `b` on a ring
of `N` sites, or its complement, and let the two arcs between `a` and `b` have at least `2 l` inner
sites each. There are unitaries `U_I`, `U_{Iᶜ}` on the two arcs and unitaries `K₁`, `K₂` on the
balls of radius `l` around `a` and `b`, solving the equations of `ManyBody.IsCutPropagator`, such
that `U` differs from `U_I U_{Iᶜ} K₁ K₂` by at most `b C e^{-c' l^α}`, with a constant independent
of `N` and of the arc. The four factors commute with every product of on-site unitaries that
commutes with all terms. -/
theorem exists_cut_factorization_cycleGraph (b₁ : ℝ) {c c' α : ℝ} (hc' : 0 ≤ c')
    (hc : 2 ^ α * c' < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] {X : Fin N → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ]
      {T : κ → Finset (Fin N)},
      ∀ (Φ : ℝ → Interaction X T) (β : κ → ℝ) (b : ℝ), 0 ≤ b → b ≤ b₁ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) →
      HasDecayBound (SimpleGraph.cycleGraph N) T β (stretchedDecayFunction c α 2) b →
      ∀ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t) →
      ∀ (I : Finset (Fin N)) (a b' : Fin N) (l : ℕ),
      I = Finset.Icc a b' ∨ I = (Finset.Icc a b')ᶜ →
      a.val + 1 + 2 * l ≤ b'.val → b'.val + 1 + 2 * l ≤ a.val + N →
      ∃ UI UC K₁ K₂ : ℝ → Matrix (Config X) (Config X) ℂ,
        IsCutPropagator Φ I (nearCrossingTerms (SimpleGraph.cycleGraph N) T I {a} (l / 2))
          (nearCrossingTerms (SimpleGraph.cycleGraph N) T I {b'} (l / 2))
          (graphBall (SimpleGraph.cycleGraph N) a l) (graphBall (SimpleGraph.cycleGraph N) b' l)
          UI UC K₁ K₂ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          (UI t ∈ unitaryGroup (Config X) ℂ ∧ UC t ∈ unitaryGroup (Config X) ℂ ∧
            K₁ t ∈ unitaryGroup (Config X) ℂ ∧ K₂ t ∈ unitaryGroup (Config X) ℂ) ∧
          (UI t ∈ supportedOperators X I ∧ UC t ∈ supportedOperators X Iᶜ ∧
            K₁ t ∈ supportedOperators X (graphBall (SimpleGraph.cycleGraph N) a l) ∧
            K₂ t ∈ supportedOperators X (graphBall (SimpleGraph.cycleGraph N) b' l)) ∧
          ‖U t - UI t * UC t * (K₁ t * K₂ t)‖ ≤
            b * (C * Real.exp (-(c' * (l : ℝ) ^ α)))) ∧
        ∀ w : (v : _) → Matrix (X v) (X v) ℂ, (∀ v, w v ∈ unitaryGroup (X v) ℂ) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, Commute (piKronecker w) ((Φ t).term k)) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, Commute (piKronecker w) (UI t) ∧
            Commute (piKronecker w) (UC t) ∧ Commute (piKronecker w) (K₁ t) ∧
            Commute (piKronecker w) (K₂ t) := by
  obtain ⟨C, hC, h⟩ := exists_cut_factorization.{0, uX, uk} 2 0 b₁ hc' hc hα hα1
  refine ⟨2 * C, by positivity, ?_⟩
  intro N _ X _ _ κ _ T Φ β b hb0 hb₁ hHerm hcont hβ hb U hU0 hU I a b' l hI hab hba
  have hZ : Disjoint (graphBall (SimpleGraph.cycleGraph N) a l)
      (graphBall (SimpleGraph.cycleGraph N) b' l) := by
    simpa only [graphNeighborhood_singleton] using
      (isGraphSeparated_cycleGraph_of_val_bounds (X := {a}) (Y := {b'}) (a := a.val) (w := 1)
        (b := b'.val) (w' := 1) (s := 2 * l) (by simp) (by simp) hab
        hba).disjoint_graphNeighborhood
  replace hb : HasDecayBound (SimpleGraph.cycleGraph N) T β
      (stretchedDecayFunction c α ((0 : ℕ) + 2)) b := by simpa using hb
  have hD : ∀ u ∈ I, ∀ v ∉ I, (SimpleGraph.cycleGraph N).Adj u v →
      u ∈ ({a} ∪ {b'} : Finset (Fin N)) ∨ v ∈ ({a} ∪ {b'} : Finset (Fin N)) := by
    rintro u hu v hv huv
    rcases hI with rfl | rfl
    · exact Or.inl (mem_ends_of_adj_cycleGraph hu hv huv)
    · rw [Finset.mem_compl] at hu
      rw [Finset.mem_compl, not_not] at hv
      exact Or.inr (mem_ends_of_adj_cycleGraph hv hu huv.symm)
  obtain ⟨UI, UC, K₁, K₂, hK, hbd, hsymm⟩ := h (SimpleGraph.cycleGraph N)
    (fun x d ↦ by simpa using card_edist_eq_cycleGraph_le x d) Φ β b hb0 hb₁ hHerm hcont hβ hb U hU0
    hU I {a} {b'} _ _ l hD (graphNeighborhood_singleton _).subset
    (graphNeighborhood_singleton _).subset hZ
  refine ⟨UI, UC, K₁, K₂, hK, fun t ht ↦ ⟨(hbd t ht).1, (hbd t ht).2.1,
    (hbd t ht).2.2.trans_eq ?_⟩, hsymm⟩
  simp only [Finset.card_singleton, Nat.cast_one]
  ring

end ManyBody
