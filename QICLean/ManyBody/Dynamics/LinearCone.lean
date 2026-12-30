/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LinearCone.Localization
public import QICLean.ManyBody.Dynamics.DrivenStatic
public import QICLean.ManyBody.Sites.GraphBall

/-!
# Ballistic propagation for stretched-exponential interactions

For pair decay `exp(-c r^α)`, `0 < α ≤ 1`, the localization error
beyond distance `l` is at most a constant times

`min(1,L) exp(-a max(l - v L, 0)^α)`

for any `0 < a < c`, times the operator norm and the smaller region
size. Here `L` is the integrated interaction strength, or `|t| b` in
the static case. The speed is independent of arbitrary one-site fields.
The assumptions neither restrict the interaction order nor include an
extra power in the pair kernel.
-/

@[expose] public section

open Matrix Finset Real.LinearCone
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe u v w

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {G : SimpleGraph V} {F : ℕ∞ → ℝ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Localization and Lieb–Robinson estimates at integrated cost `L`.
The same constants apply to both arbitrary separated sets and graph balls. -/
structure HasLinearCone (G : SimpleGraph V) (X : V → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (Ψ : Matrix (Config X) (Config X) ℂ →
      Matrix (Config X) (Config X) ℂ) (a α v C L : ℝ) : Prop where
  /-- Error of the actual regional expectation. -/
  localization : ∀ {S D : Finset V}, S ⊆ D → ∀ A ∈ supportedOperators X S,
    ∀ l : ℕ, (∀ x ∈ S, ∀ y ∈ Dᶜ, (l : ℕ∞) ≤ G.edist x y) →
      ‖Ψ A - regionExpectation D (Ψ A)‖ ≤
        C * ‖A‖ * (min S.card Dᶜ.card : ℕ) * min 1 L * profile a α (v * L) l
  /-- Commutator estimate for disjoint supports. -/
  commutator : ∀ {S D : Finset V}, Disjoint S D → ∀ A ∈ supportedOperators X S,
    ∀ B ∈ supportedOperators X D, ∀ l : ℕ, (∀ x ∈ S, ∀ y ∈ D, (l : ℕ∞) ≤ G.edist x y) →
      ‖Ψ A * B - B * Ψ A‖ ≤
        2 * C * ‖A‖ * ‖B‖ * (min S.card D.card : ℕ) * min 1 L * profile a α (v * L) l

variable {a c α m N : ℝ}

/-- On a closed neighborhood of radius `l` the first possible missing site
has distance `l+1`. -/
theorem HasLinearCone.neighborhood {Ψ : Op → Op} {v C L : ℝ} {S : Finset V}
    (h : HasLinearCone G X Ψ a α v C L) {A : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X S) (l : ℕ) :
    ‖Ψ A - regionExpectation (graphNeighborhood G S l) (Ψ A)‖ ≤
      C * ‖A‖ * (min S.card (graphNeighborhood G S l)ᶜ.card : ℕ) * min 1 L *
        profile a α (v * L) (l + 1) := by
  rw [show (l : ℝ) + 1 = ↑(l+1 : ℕ) by simp]
  refine h.localization subset_graphNeighborhood A hA (l + 1) fun x hx y hy ↦ ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact (ENat.add_one_le_iff (ENat.natCast_ne_top l)).mpr
    (lt_edist_of_notMem_graphNeighborhood (mem_compl.mp hy) hx)

/-- Linear cone for all continuous drives with a common integrated row estimate.
Any nonnegative summable power of graph distance suffices. -/
theorem exists_driven_linear_cone (ha : 0 < a) (hc : a < c) (hα : 0 < α)
    (hα' : α ≤ 1) (hm : 0 ≤ m) (hN : 0 < N) :
    ∃ v₀ C : ℝ, 0 < v₀ ∧ 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), (∀ x, ∑ z, stretchedDecayFunction 0 1 m (G.edist x z) ≤ N) →
      ∀ {X : V → Type v} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        {ι : Type w} [Fintype ι] {T : ι → Finset V}
        (P : DrivenInteraction G X T (stretchedDecayFunction c α 0)),
        HasLinearCone G X P.evolve a α v₀ C P.length := by
  obtain ⟨v₀, K, hv, hK, h⟩ := exists_hasCone.{u, v, w} ha hc hα hα' hm hN
  refine ⟨v₀, max 2 (4 * K * N), hv, by positivity, ?_⟩
  intro V _ _ G hs X _ _ ι _ T P
  have hP := h G hs P
  exact ⟨fun hSD _ hA ↦ hP.norm_sub_le hα hK hs hSD hA,
    fun hSD _ hA _ hB ↦ hP.norm_commutator_le hα hK hs hSD hA hB⟩

/-- Uniform constants under a polynomial upper bound on sphere sizes.
The exponent need not be an integer. -/
theorem exists_linear_cone_of_growth (K k : ℝ) (ha : 0 < a) (hc : a < c)
    (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ v₀ C : ℝ, 0 < v₀ ∧ 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V),
      (∀ x (r : ℕ), ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
        K * ((r : ℝ) + 1) ^ k) →
      ∀ {X : V → Type v} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        {ι : Type w} [Fintype ι] {T : ι → Finset V}
        (P : DrivenInteraction G X T (stretchedDecayFunction c α 0)),
        HasLinearCone G X P.evolve a α v₀ C P.length := by
  obtain ⟨v₀, C, hv, hC, h⟩ := exists_driven_linear_cone.{u, v, w} ha hc hα hα'
    (by positivity : (0 : ℝ) ≤ ⌈k⌉₊ + 2) (by positivity : 0 < 2 * |K| + 1)
  refine ⟨v₀, C, hv, hC, fun G hs ↦ h G (fun x ↦ ?_)⟩
  have hG (y) (r : ℕ) : ((univ.filter fun z ↦ G.edist y z = r).card : ℝ) ≤
      |K| * ((r : ℝ) + 1) ^ ⌈k⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (hs y r).trans (mul_le_mul (le_abs_self _)
      (Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil _)) (by positivity) (abs_nonneg _))
  refine (sum_stretchedDecayFunction_le le_rfl hG x).trans ?_
  rw [abs_abs]
  exact le_add_of_nonneg_right zero_le_one

/-- All signed times under a static Hamiltonian, with no contribution to
the velocity from arbitrary terms acting on at most one site. -/
theorem exists_static_linear_cone (K k : ℝ) (ha : 0 < a) (hc : a < c)
    (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ v₀ C : ℝ, 0 < v₀ ∧ 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V),
      (∀ x (r : ℕ), ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
        K * ((r : ℝ) + 1) ^ k) →
      ∀ {X : V → Type v} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        {ι : Type w} [Fintype ι] {T : ι → Finset V} (Φ : Interaction X T) {b : ℝ},
      (∀ i, (Φ.term i).IsHermitian) → 0 ≤ b →
      HasDecayBound G T Φ.multiWeight (stretchedDecayFunction c α 0) b → ∀ t : ℝ,
        HasLinearCone G X (heisenbergEvolution Φ.hamiltonian t) a α v₀ C (|t| * b) := by
  obtain ⟨v₀, C, hv, hC, h⟩ := exists_linear_cone_of_growth.{u, v, w} K k ha hc hα hα'
  refine ⟨v₀, C, hv, hC, ?_⟩
  intro V _ _ G hs X _ _ ι _ T Φ b hΦ hb hd t
  obtain ⟨P, hl, he⟩ := DrivenInteraction.exists_static hΦ hb hd t
  rw [← hl, ← funext he]
  exact h G hs P

end ManyBody
