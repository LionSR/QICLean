/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Hamiltonian.Stability.Defs
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.ManyBody.Hamiltonian.KroneckerSum
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection

/-!
# Neither condition for gap stability can be dropped

The spins `0` and `1` sit on the vertices of a connected graph. Neighbouring spins that differ cost
energy one, and a spin `1` at the site `v` costs `w v`, where the weights are nonnegative with sum
one. The state with all spins `0` is the only ground state, and the gap is one. Lowering all fields
by the reciprocal of the number of sites gives the state with all spins `1` the energy zero as well.

* If all weights are equal, the ground state of every ball is unique, so there is local topological
  quantum order with error zero. The gaps of the balls are not bounded below uniformly in the
  system.
* If the field acts at one site only, every ball has gap at least one, but the balls away from that
  site have two ground states that a single spin distinguishes.

In both cases perturbations of norm `1 / |V|` at every site make the ground state degenerate.

## Main results

* `ManyBody.exists_unstable_of_hasLocalTQO` — an unstable family without uniform local gaps.
* `ManyBody.exists_unstable_of_hasLocalGap` — an unstable family without local topological order.

## References

* Michalakis and Zwolak, arXiv:1109.1588, the second counterexample after Definition
  `def:local_tqo`, and the example after Definition `def:local_gap`. The source has the field at one
  site of `ℤ²` for the first case, and a chain with alternating weak terms for the second.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

namespace FieldIsing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The energy of one term: `w v` for a spin `1` at `v`, and one for a pair of neighbours with
different spins. -/
def cost (G : SimpleGraph V) (w : V → ℝ) :
    V ⊕ {p : V × V // G.Adj p.1 p.2} → Config (fun _ : V ↦ Bool) → ℝ
  | .inl v, σ => if σ v then w v else 0
  | .inr p, σ => if σ p.val.1 = σ p.val.2 then 0 else 1

/-- The support of one term. -/
def supp (G : SimpleGraph V) : V ⊕ {p : V × V // G.Adj p.1 p.2} → Finset V
  | .inl v => {v}
  | .inr p => {p.val.1, p.val.2}

/-- The Ising interaction on a graph with the field `w`. -/
noncomputable def interaction (G : SimpleGraph V) (w : V → ℝ) :
    Interaction (fun _ : V ↦ Bool) (supp G) where
  term i := diagonal fun σ ↦ (cost G w i σ : ℂ)
  mem i := diagonal_mem_supportedOperators fun σ τ h ↦ by
    cases i with
    | inl v => simp only [cost, h v (by simp [supp])]
    | inr p => simp only [cost, h p.val.1 (by simp [supp]), h p.val.2 (by simp [supp])]

/-- The field of strength `-c` at every site. -/
noncomputable def field (G : SimpleGraph V) (c : ℝ) :
    Interaction (fun _ : V ↦ Bool) (fun k : V × Fin 1 ↦ graphBall G k.1 (k.2 : ℕ)) where
  term k := diagonal fun σ ↦ ((-(if σ k.1 then c else 0) : ℝ) : ℂ)
  mem k := diagonal_mem_supportedOperators fun σ τ h ↦ by
    simp only [h k.1 (mem_graphBall.mpr (by simp))]

variable {G : SimpleGraph V} {w : V → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem cost_nonneg (hw : ∀ v, 0 ≤ w v) (i) (σ : Config (fun _ : V ↦ Bool)) :
    0 ≤ cost G w i σ := by
  cases i <;> simp only [cost] <;> split_ifs <;> first | exact hw _ | norm_num

/-- The energy of a configuration in a region. -/
noncomputable def energy (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (B : Finset V)
    (σ : Config (fun _ : V ↦ Bool)) : ℝ :=
  ∑ i with supp G i ⊆ B, cost G w i σ

variable [DecidableRel G.Adj]

theorem partialHamiltonian_eq (B : Finset V) :
    (interaction G w).partialHamiltonian {i | supp G i ⊆ B} =
      diagonal fun σ ↦ (energy G w B σ : ℂ) := by
  ext σ τ
  rw [LocalInteraction.partialHamiltonian, Matrix.sum_apply]
  by_cases h : σ = τ
  · subst h
    simp [interaction, energy]
  · simp [interaction, diagonal_apply_ne _ h]

theorem regionGroundProjection_eq (B : Finset V) :
    (interaction G w).regionGroundProjection B =
      diagonal fun σ ↦ if energy G w B σ = 0 then 1 else 0 := by
  rw [Interaction.regionGroundProjection, partialHamiltonian_eq, kernelProjection,
    cfc_diagonal _ _ ((Set.finite_range _).continuousOn _)]
  congr 1
  ext σ
  split_ifs <;> simp

theorem energy_nonneg (hw : ∀ v, 0 ≤ w v) (B : Finset V) (σ : Config (fun _ : V ↦ Bool)) :
    0 ≤ energy G w B σ :=
  Finset.sum_nonneg fun i _ ↦ cost_nonneg hw i σ

theorem cost_le_energy (hw : ∀ v, 0 ≤ w v) {B : Finset V} {i} (hi : supp G i ⊆ B)
    (σ : Config (fun _ : V ↦ Bool)) : cost G w i σ ≤ energy G w B σ :=
  Finset.single_le_sum (fun i _ ↦ cost_nonneg hw i σ)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

theorem energy_eq_zero_of_forall {B : Finset V} {σ : Config (fun _ : V ↦ Bool)}
    (h : ∀ v ∈ B, σ v = false) : energy G w B σ = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi := (Finset.mem_filter.mp hi).2
  cases i with
  | inl v => simp [cost, h v (hi (by simp [supp]))]
  | inr p => simp [cost, h _ (hi (show p.val.1 ∈ supp G (.inr p) by simp [supp])),
      h _ (hi (show p.val.2 ∈ supp G (.inr p) by simp [supp]))]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Along a walk between different spins, two neighbours have different spins. -/
theorem exists_adj_ne_of_walk {σ : V → Bool} {u x : V} (p : G.Walk u x) (h : σ u ≠ σ x) :
    ∃ y z, G.Adj y z ∧ σ y ≠ σ z ∧ y ∈ p.support ∧ z ∈ p.support := by
  induction p with
  | nil => exact absurd rfl h
  | @cons u v x huv p ih =>
    by_cases h1 : σ u = σ v
    · obtain ⟨y, z, hyz, hne, hy, hz⟩ := ih (h1 ▸ h)
      exact ⟨y, z, hyz, hne, List.mem_cons_of_mem _ hy, List.mem_cons_of_mem _ hz⟩
    · exact ⟨u, v, huv, h1, List.mem_cons_self, List.mem_cons_of_mem _ p.start_mem_support⟩

/-- Two different spins in a ball cost energy at least one. -/
theorem one_le_energy_graphBall (hw : ∀ v, 0 ≤ w v) {u x y : V} {r : ℕ}
    {σ : Config (fun _ : V ↦ Bool)} (hx : x ∈ graphBall G u r) (hy : y ∈ graphBall G u r)
    (h : σ x ≠ σ y) : 1 ≤ energy G w (graphBall G u r) σ := by
  obtain ⟨x, hx, hux⟩ : ∃ x ∈ graphBall G u r, σ u ≠ σ x := by
    by_cases h1 : σ u = σ x
    · exact ⟨y, hy, h1 ▸ h⟩
    · exact ⟨x, hx, h1⟩
  rw [← graphNeighborhood_singleton, mem_graphNeighborhood_iff_exists_walk] at hx
  obtain ⟨u', hu, p, hp⟩ := hx
  obtain rfl := Finset.mem_singleton.mp hu
  have hsupp {z : V} (hz : z ∈ p.support) : z ∈ graphBall G u' r := by
    rw [← graphNeighborhood_singleton, mem_graphNeighborhood_iff_exists_walk]
    exact ⟨_, hu, p.takeUntil z hz, (p.length_takeUntil_le_length hz).trans hp⟩
  obtain ⟨y, z, hyz, hne, hy, hz⟩ := exists_adj_ne_of_walk p hux
  refine le_trans ?_ (cost_le_energy hw (i := .inr ⟨(y, z), hyz⟩) (fun v hv ↦ ?_) σ)
  · simp [cost, hne]
  · rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hsupp hy
    · rw [Finset.mem_singleton.mp hv]; exact hsupp hz

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem exists_graphBall_eq_univ (hG : G.Connected) (u : V) :
    ∃ r, graphBall G u r = Finset.univ := by
  refine ⟨Finset.univ.sup (G.dist u), ?_⟩
  rw [graphBall_eq_componentFinset G u le_rfl]
  ext x
  simpa [mem_componentFinset] using hG.preconnected u x

/-- The energy of the state with all spins `1` is the sum of the fields. -/
theorem energy_univ_true : energy G w Finset.univ (fun _ ↦ true) = ∑ v, w v := by
  simp [energy, cost, Fintype.sum_sum_type]

/-- Every configuration except the one with all spins `0` has energy at least one. -/
theorem one_le_energy_univ (hG : G.Connected) (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    {σ : Config (fun _ : V ↦ Bool)} (hσ : σ ≠ fun _ ↦ false) : 1 ≤ energy G w Finset.univ σ := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hσ
  by_cases h : ∃ y, σ x ≠ σ y
  · obtain ⟨y, hy⟩ := h
    obtain ⟨r, hr⟩ := exists_graphBall_eq_univ hG x
    rw [← hr]
    exact one_le_energy_graphBall hw (hr ▸ Finset.mem_univ x) (hr ▸ Finset.mem_univ y) hy
  · push Not at h
    have : σ = fun _ ↦ true := funext fun y ↦ by rw [← h y]; simpa using hx
    rw [this, energy_univ_true, hw1]

/-- An energy bound for the configurations outside the ground space is an operator inequality. -/
theorem smul_one_sub_le {B : Finset V} (h : ∀ σ, energy G w B σ = 0 ∨ 1 ≤ energy G w B σ) :
    ((1 : ℝ) : ℂ) • (1 - (interaction G w).regionGroundProjection B) ≤
      (interaction G w).partialHamiltonian {i | supp G i ⊆ B} := by
  rw [Complex.ofReal_one, one_smul, Matrix.le_iff, partialHamiltonian_eq,
    regionGroundProjection_eq, ← diagonal_one, diagonal_sub, diagonal_sub, posSemidef_diagonal_iff]
  intro σ
  rcases h σ with h | h
  · simp [h]
  · have h0 : energy G w B σ ≠ 0 := by linarith
    simpa [h0] using Complex.real_le_real.mpr h

omit [DecidableRel G.Adj] in
theorem term_posSemidef (hw : ∀ v, 0 ≤ w v) (i) : ((interaction G w).term i).PosSemidef :=
  posSemidef_diagonal_iff.mpr fun σ ↦ by exact_mod_cast cost_nonneg hw i σ

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cost_le_one (hw1 : ∀ v, w v ≤ 1) (i) (σ : Config (fun _ : V ↦ Bool)) :
    cost G w i σ ≤ 1 := by
  cases i <;> simp only [cost] <;> split_ifs <;> first | exact hw1 _ | norm_num

theorem isUniformlyLocal {Kg : ℝ} {kg : ℕ}
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (hw : ∀ v, 0 ≤ w v) (hw1 : ∀ v, w v ≤ 1) :
    IsUniformlyLocal G (interaction G w) 1 2 (1 + 2 * (Kg * 2 ^ kg)) Kg kg where
  nonempty i := by cases i <;> simp [supp]
  edist_le i x hx y hy := by
    cases i with
    | inl v => simp [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    | inr p =>
      have h1 : G.edist p.val.1 p.val.2 ≤ 1 := (SimpleGraph.edist_eq_one_iff_adj.mpr p.prop).le
      simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [h1, SimpleGraph.edist_comm ▸ h1]
  card_le i := by
    cases i with
    | inl v => simp [supp]
    | inr p => exact Finset.card_le_two
  sum_norm_le x := by
    have hn (i) : ‖(interaction G w).term i‖ ≤ 1 := by
      rw [interaction, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro σ
      rw [Complex.norm_real, Real.norm_of_nonneg (cost_nonneg hw i σ)]
      exact cost_le_one hw1 i σ
    have hdeg (f : {p : V × V // G.Adj p.1 p.2} → V) (g : {p : V × V // G.Adj p.1 p.2} → V)
        (hfg : ∀ p, G.Adj (f p) (g p)) (hinj : ∀ p q, f p = f q → g p = g q → p = q) :
        ((Finset.univ.filter fun p ↦ f p = x).card : ℝ) ≤ Kg * 2 ^ kg := by
      have h1 := hG x 1
      norm_num at h1
      refine le_trans ?_ h1
      exact_mod_cast Finset.card_le_card_of_injOn g (fun p hp ↦ by
          have hp : f p = x := by simpa using hp
          simpa using hp ▸ hfg p) fun p hp q hq h ↦ by
        have hp : f p = x := by simpa using hp
        have hq : f q = x := by simpa using hq
        exact hinj p q (hp.trans hq.symm) h
    calc ∑ i with x ∈ supp G i, ‖(interaction G w).term i‖
        ≤ ((Finset.univ.filter fun i ↦ x ∈ supp G i).card : ℝ) := by
          simpa using Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ hn i
      _ ≤ (({.inl x} ∪ ((Finset.univ.filter fun p : {p : V × V // G.Adj p.1 p.2} ↦
            p.val.1 = x).map .inr ∪ (Finset.univ.filter fun p : {p : V × V // G.Adj p.1 p.2} ↦
            p.val.2 = x).map .inr) : Finset (V ⊕ {p : V × V // G.Adj p.1 p.2})).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
          have hi := (Finset.mem_filter.mp hi).2
          cases i with
          | inl v => simp [Finset.mem_singleton.mp hi]
          | inr p =>
            simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> simp
      _ ≤ 1 + (Kg * 2 ^ kg + Kg * 2 ^ kg) := by
          have h2 := hdeg (fun p ↦ p.val.1) (fun p ↦ p.val.2) (fun p ↦ p.prop) fun p q h h' ↦
            Subtype.ext (Prod.ext h h')
          have h3 := hdeg (fun p ↦ p.val.2) (fun p ↦ p.val.1) (fun p ↦ p.prop.symm)
            fun p q h h' ↦ Subtype.ext (Prod.ext h' h)
          refine le_trans (Nat.cast_le.mpr ((Finset.card_union_le _ _).trans
            (add_le_add_right (Finset.card_union_le _ _) _))) ?_
          push_cast
          simp only [Finset.card_map, Finset.card_singleton, Nat.cast_one]
          linarith
      _ = _ := by ring
  card_sphere_le := hG

/-- The configuration with all spins `0` spans the ground space. -/
theorem trace_regionGroundProjection_univ (hG : G.Connected) (hw : ∀ v, 0 ≤ w v)
    (hw1 : ∑ v, w v = 1) : ((interaction G w).regionGroundProjection Finset.univ).trace = 1 := by
  rw [regionGroundProjection_eq, trace_diagonal,
    Finset.sum_eq_single (fun _ : V ↦ false : Config fun _ : V ↦ Bool)]
  · rw [energy_eq_zero_of_forall fun _ _ ↦ rfl, ite_eq_left rfl]
  · intro σ _ hσ
    have := one_le_energy_univ hG hw hw1 hσ
    exact ite_eq_right (by linarith)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

omit [DecidableRel G.Adj] in
/-- The state with all spins `0` is annihilated by every term. -/
theorem zeroSpace_ne_bot : (interaction G w).zeroSpace ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).mpr ⟨EuclideanSpace.single (fun _ ↦ false) 1,
    Interaction.mem_zeroSpace_iff.mpr fun i ↦ ?_, by simp⟩
  have h : cost G w i (fun _ ↦ false) = 0 := by cases i <;> simp [cost]
  ext σ
  rw [interaction, mulVec_diagonal, PiLp.single_apply]
  split_ifs with hσ
  · simp [hσ, h]
  · simp

/-- If the compression of an operator to the ground space of a region is a multiple of the ground
projection, it is the multiple in the condition of local topological order. -/
theorem sub_trace_div_smul_eq_zero (B : Finset V) {O : Matrix (Config fun _ : V ↦ Bool) _ ℂ}
    {c : ℂ} (h : (interaction G w).regionGroundProjection B * O *
      (interaction G w).regionGroundProjection B = c • (interaction G w).regionGroundProjection B) :
    (interaction G w).regionGroundProjection B * O * (interaction G w).regionGroundProjection B -
      (((interaction G w).regionGroundProjection B * O).trace /
        ((interaction G w).regionGroundProjection B).trace) •
          (interaction G w).regionGroundProjection B = 0 := by
  set P := (interaction G w).regionGroundProjection B with hP
  have hPs : IsStarProjection P := (interaction G w).isStarProjection_regionGroundProjection _
  have htr : (P * O).trace = c * P.trace := by
    have h1 := congrArg trace h
    rwa [trace_mul_comm (P * O), ← Matrix.mul_assoc, hPs.isIdempotentElem.eq, trace_smul,
      smul_eq_mul] at h1
  have hne : P.trace ≠ 0 := by
    intro h0
    have h1 := (nonneg_iff_posSemidef.mp hPs.nonneg).trace_eq_zero_iff.mp h0
    have h2 := congrFun (congrFun h1 fun _ ↦ false) fun _ ↦ false
    rw [hP, regionGroundProjection_eq, diagonal_apply_eq,
      energy_eq_zero_of_forall fun _ _ ↦ rfl] at h2
    simp at h2
  rw [h, htr, mul_div_cancel_right₀ _ hne, sub_self]

/-- With a field at every site, every ball has a unique ground state, and compressions to it are
scalar. -/
theorem hasLocalTQO_zero (hw : ∀ v, 0 < w v) (M : ℕ) :
    (interaction G w).HasLocalTQO G (fun _ ↦ 0) M := by
  intro u r l _ _ _ O hO P
  have hzero (σ : Config (fun _ : V ↦ Bool)) : energy G w (graphBall G u (r + l)) σ = 0 ↔
      ∀ v ∈ graphBall G u (r + l), σ v = false := by
    refine ⟨fun h v hv ↦ ?_, energy_eq_zero_of_forall⟩
    have h1 := cost_le_energy (G := G) (fun v ↦ (hw v).le) (i := .inl v)
      (by simpa [supp] using hv) σ
    rw [h] at h1
    by_contra hσ
    rw [Bool.not_eq_false] at hσ
    simp only [cost, hσ, ite_true] at h1
    exact absurd (hw v) (not_lt.mpr h1)
  have hP : P = diagonal fun σ ↦ if energy G w (graphBall G u (r + l)) σ = 0 then 1 else 0 :=
    regionGroundProjection_eq _
  set c := O (fun _ ↦ false) (fun _ ↦ false) with hc
  have hPOP : P * O * P = c • P := by
    ext σ τ
    rw [hP, mul_diagonal, diagonal_mul, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    by_cases hσ : energy G w (graphBall G u (r + l)) σ = 0
    swap
    · simp [hσ]
    by_cases hτ : energy G w (graphBall G u (r + l)) τ = 0
    swap
    · have : σ ≠ τ := fun h ↦ hτ (h ▸ hσ)
      simp [hτ, this]
    rw [ite_eq_left hσ, ite_eq_left hτ, one_mul, mul_one]
    have hsub := graphBall_mono G u (Nat.le_add_right r l)
    by_cases h : σ = τ
    · subst h
      rw [ite_eq_left rfl, mul_one]
      exact (mem_supportedOperators_iff.mp hO).2 _ _ _ _ (fun v hv ↦ (hzero σ).mp hσ v (hsub hv))
        (fun v hv ↦ (hzero σ).mp hσ v (hsub hv)) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
    · rw [ite_eq_right h, mul_zero]
      obtain ⟨v, hv⟩ := Function.ne_iff.mp h
      refine apply_eq_zero_of_mem_supportedOperators hO (v := v) (fun hvr ↦ hv ?_) hv
      rw [(hzero σ).mp hσ v (hsub hvr), (hzero τ).mp hτ v (hsub hvr)]
  rw [sub_trace_div_smul_eq_zero _ hPOP, norm_zero, mul_zero]

/-- If every field is zero or at least one, every ball has gap at least one. -/
theorem hasLocalGap_one (hw1 : ∀ v, w v = 0 ∨ 1 ≤ w v) (M : ℕ) :
    (interaction G w).HasLocalGap G (fun _ ↦ 1) M := by
  have hw (v : V) : 0 ≤ w v := by rcases hw1 v with h | h <;> linarith
  refine fun u r _ ↦ smul_one_sub_le fun σ ↦ ?_
  by_cases h : ∃ x ∈ graphBall G u r, ∃ y ∈ graphBall G u r, σ x ≠ σ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    exact .inr (one_le_energy_graphBall hw hx hy hxy)
  push Not at h
  by_cases h1 : ∃ v ∈ graphBall G u r, w v ≠ 0 ∧ σ v = true
  · obtain ⟨v, hv, hv0, hσ⟩ := h1
    refine .inr (le_trans ?_ (cost_le_energy hw (i := .inl v) (by simpa [supp] using hv) σ))
    simpa [cost, hσ] using (hw1 v).resolve_left hv0
  refine .inl (Finset.sum_eq_zero fun i hi ↦ ?_)
  have hi := (Finset.mem_filter.mp hi).2
  cases i with
  | inl v =>
    by_cases hv : w v = 0
    · simp [cost, hv]
    · have : σ v ≠ true := fun h2 ↦ h1 ⟨v, hi (by simp [supp]), hv, h2⟩
      simp [cost, this]
  | inr p =>
    simp [cost, h _ (hi (show p.val.1 ∈ supp G (.inr p) by simp [supp])) _
      (hi (show p.val.2 ∈ supp G (.inr p) by simp [supp]))]

theorem hamiltonian_add_field_eq (c : ℝ) :
    (interaction G w).hamiltonian + (field G c).hamiltonian =
      diagonal fun σ ↦ ((energy G w Finset.univ σ - ∑ v, if σ v then c else 0 : ℝ) : ℂ) := by
  have h1 : (interaction G w).hamiltonian = diagonal fun σ ↦ (energy G w Finset.univ σ : ℂ) := by
    rw [← partialHamiltonian_eq]
    simp [LocalInteraction.partialHamiltonian, LocalInteraction.hamiltonian]
  have h2 : (field G c).hamiltonian =
      diagonal fun σ ↦ ((-∑ v, if σ v then c else 0 : ℝ) : ℂ) := by
    ext σ τ
    rw [LocalInteraction.hamiltonian, Matrix.sum_apply, Fintype.sum_prod_type]
    by_cases h : σ = τ
    · subst h
      simp [field]
    · simp [field, diagonal_apply_ne _ h]
  rw [h1, h2, diagonal_add]
  congr 1
  ext σ
  push_cast
  ring

/-- Lowering every field by `1 / |V|` makes the ground state degenerate. -/
theorem not_isGapped_add_field (hG : G.Connected) (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    {δ : ℝ} (hδ : 0 < δ) : ¬ ∃ E : ℝ,
      IsGapped ((interaction G w).hamiltonian + (field G (Fintype.card V : ℝ)⁻¹).hamiltonian) E δ ∧
      Module.finrank ℂ (groundSpace ((interaction G w).hamiltonian +
        (field G (Fintype.card V : ℝ)⁻¹).hamiltonian) E) = 1 := by
  have := hG.nonempty
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set F : Config (fun _ : V ↦ Bool) → ℝ := fun σ ↦
    energy G w Finset.univ σ - ∑ v, if σ v then (Fintype.card V : ℝ)⁻¹ else 0 with hF
  have hF0 : F (fun _ ↦ false) = 0 := by
    simp [hF, energy_eq_zero_of_forall (G := G) (w := w) (B := Finset.univ)
      (σ := fun _ : V ↦ false) fun _ _ ↦ rfl]
  have hF1 : F (fun _ ↦ true) = 0 := by
    simp [hF, energy_univ_true, hw1, hV.ne']
  have hFn (σ) : 0 ≤ F σ := by
    by_cases hσ : σ = fun _ ↦ false
    · rw [hσ, hF0]
    have h1 := one_le_energy_univ hG hw hw1 hσ
    have h2 : (∑ v, if σ v then (Fintype.card V : ℝ)⁻¹ else 0) ≤ 1 := by
      calc _ ≤ ∑ _v : V, (Fintype.card V : ℝ)⁻¹ :=
            Finset.sum_le_sum fun v _ ↦ by split_ifs; exacts [le_rfl, by positivity]
        _ = 1 := by simp [hV.ne']
    simp only [hF]
    linarith
  rw [hamiltonian_add_field_eq]
  rintro ⟨E, hE, hE1⟩
  obtain ⟨⟨k, hk⟩, hk'⟩ := (isGapped_diagonal_iff F).mp hE
  have hE0 : E = 0 := by
    refine le_antisymm ?_ (hk ▸ hFn k)
    rcases hk' fun _ ↦ false with h | h <;> linarith
  subst hE0
  have hmem {τ : Config (fun _ : V ↦ Bool)} (hτ : F τ = 0) :
      EuclideanSpace.single τ (1 : ℂ) ∈
        groundSpace (diagonal fun σ ↦ (F σ : ℂ)) 0 := by
    rw [mem_groundSpace_diagonal_iff]
    intro σ hσ
    have : σ ≠ τ := fun h ↦ hσ (by rw [h, hτ])
    simp [this]
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp hE1
  obtain ⟨a, ha⟩ := hv ⟨_, hmem hF0⟩
  obtain ⟨b, hb⟩ := hv ⟨_, hmem hF1⟩
  have hne : (fun _ : V ↦ false) ≠ fun _ ↦ true := fun h ↦ by
    simpa using congrFun h (Classical.arbitrary V)
  have ha0 := congrArg (fun x ↦ x.val (fun _ ↦ false)) ha
  have hb0 := congrArg (fun x ↦ x.val (fun _ ↦ false)) hb
  have hb1 := congrArg (fun x ↦ x.val (fun _ ↦ true)) hb
  have ha0 : a * v.val (fun _ ↦ false) = 1 := by simpa using ha0
  have hb0 : b * v.val (fun _ ↦ false) = 0 := by simpa [hne] using hb0
  have hb1 : b * v.val (fun _ ↦ true) = 1 := by simpa using hb1
  rcases mul_eq_zero.mp hb0 with h | h
  · rw [h, zero_mul] at hb1
    exact zero_ne_one hb1
  · rw [h, mul_zero] at ha0
    exact zero_ne_one ha0

omit [DecidableRel G.Adj] in
theorem field_isHermitian (c : ℝ) (k) : ((field G c).term k).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (by ext σ; simp [Complex.conj_ofReal])

omit [DecidableRel G.Adj] in
theorem norm_field_le {c : ℝ} (hc : 0 ≤ c) (k) : ‖(field G c).term k‖ ≤ c := by
  rw [field, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc]
  intro σ
  rw [Complex.norm_real, norm_neg]
  split_ifs
  · exact (Real.norm_of_nonneg hc).le
  · simpa using hc

end FieldIsing

open FieldIsing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Kg : ℝ} {kg : ℕ}

/-- **Local topological order without uniform local gaps does not give stability.** On every
connected graph whose spheres of radius `d` have at most `Kg (d + 1) ^ kg` sites there is an
interaction of positive terms with a unique ground state, gap one and local topological order with
error zero at all scales, and a perturbation by terms at the sites of norm at most `1 / |V|`, after
which no gapped unique ground state is left. The number of sites is arbitrary, for instance on
rings, so no `J₀ > 0` as in `exists_gap_stability_of_unique` exists without the condition on local
gaps. Michalakis and Zwolak, arXiv:1109.1588, the example after Definition `def:local_gap`; the
source has a chain with alternating weak terms, here a weak field acts at every site. -/
theorem exists_unstable_of_hasLocalTQO (hG : G.Connected)
    (hGs : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) :
    ∃ Φ : Interaction (fun _ : V ↦ Bool) (supp G),
      IsUniformlyLocal G Φ 1 2 (1 + 2 * (Kg * 2 ^ kg)) Kg kg ∧ (∀ i, (Φ.term i).PosSemidef) ∧
      Φ.zeroSpace ≠ ⊥ ∧ (Φ.regionGroundProjection Finset.univ).trace = 1 ∧
      ((1 : ℝ) : ℂ) • (1 - Φ.regionGroundProjection Finset.univ) ≤ Φ.hamiltonian ∧
      (∀ M, Φ.HasLocalTQO G (fun _ ↦ 0) M) ∧
      ∃ Ψ : Interaction (fun _ : V ↦ Bool) (fun k : V × Fin 1 ↦ graphBall G k.1 (k.2 : ℕ)),
        (∀ k, (Ψ.term k).IsHermitian) ∧ (∀ k, ‖Ψ.term k‖ ≤ (Fintype.card V : ℝ)⁻¹) ∧
        ∀ δ : ℝ, 0 < δ → ¬ ∃ E : ℝ, IsGapped (Φ.hamiltonian + Ψ.hamiltonian) E δ ∧
          Module.finrank ℂ (groundSpace (Φ.hamiltonian + Ψ.hamiltonian) E) = 1 := by
  have := hG.nonempty
  have hV : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hw (v : V) : 0 < (fun _ ↦ (Fintype.card V : ℝ)⁻¹ : V → ℝ) v := by positivity
  have hw1 : ∑ v, (fun _ ↦ (Fintype.card V : ℝ)⁻¹ : V → ℝ) v = 1 := by
    simp [(zero_lt_one.trans_le hV).ne']
  refine ⟨interaction G _, isUniformlyLocal hGs (fun v ↦ (hw v).le)
    fun _ ↦ inv_le_one_of_one_le₀ hV,
    term_posSemidef fun v ↦ (hw v).le, zeroSpace_ne_bot,
    trace_regionGroundProjection_univ hG (fun v ↦ (hw v).le) hw1, ?_, hasLocalTQO_zero hw,
    field G _, field_isHermitian _, norm_field_le (by positivity),
    fun δ hδ ↦ not_isGapped_add_field hG (fun v ↦ (hw v).le) hw1 hδ⟩
  simpa [LocalInteraction.partialHamiltonian, LocalInteraction.hamiltonian] using
    smul_one_sub_le (G := G) (B := Finset.univ) fun σ ↦ by
      by_cases hσ : σ = fun _ ↦ false
      · exact .inl (energy_eq_zero_of_forall fun _ _ ↦ by rw [hσ])
      · exact .inr (one_le_energy_univ hG (fun v ↦ (hw v).le) hw1 hσ)

/-- **Uniform local gaps without local topological order do not give stability.** On every connected
graph whose spheres of radius `d` have at most `Kg (d + 1) ^ kg` sites there is an interaction of
positive terms with a unique ground state, gap one and gap at least one on all balls, and a
perturbation by terms at the sites of norm at most `1 / |V|`, after which no gapped unique ground
state is left. The interaction is the Ising interaction with a field at one site. Michalakis and
Zwolak, arXiv:1109.1588, the second counterexample after Definition `def:local_tqo`, there on
`ℤ²`. -/
theorem exists_unstable_of_hasLocalGap (hG : G.Connected)
    (hGs : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) :
    ∃ Φ : Interaction (fun _ : V ↦ Bool) (supp G),
      IsUniformlyLocal G Φ 1 2 (1 + 2 * (Kg * 2 ^ kg)) Kg kg ∧ (∀ i, (Φ.term i).PosSemidef) ∧
      Φ.zeroSpace ≠ ⊥ ∧ (Φ.regionGroundProjection Finset.univ).trace = 1 ∧
      ((1 : ℝ) : ℂ) • (1 - Φ.regionGroundProjection Finset.univ) ≤ Φ.hamiltonian ∧
      (∀ M, Φ.HasLocalGap G (fun _ ↦ 1) M) ∧
      ∃ Ψ : Interaction (fun _ : V ↦ Bool) (fun k : V × Fin 1 ↦ graphBall G k.1 (k.2 : ℕ)),
        (∀ k, (Ψ.term k).IsHermitian) ∧ (∀ k, ‖Ψ.term k‖ ≤ (Fintype.card V : ℝ)⁻¹) ∧
        ∀ δ : ℝ, 0 < δ → ¬ ∃ E : ℝ, IsGapped (Φ.hamiltonian + Ψ.hamiltonian) E δ ∧
          Module.finrank ℂ (groundSpace (Φ.hamiltonian + Ψ.hamiltonian) E) = 1 := by
  have := hG.nonempty
  let v₀ : V := Classical.arbitrary V
  have hw (v : V) : (0 : ℝ) ≤ (Pi.single v₀ 1 : V → ℝ) v := by
    rw [Pi.single_apply]; split_ifs <;> norm_num
  have hw' (v : V) : (Pi.single v₀ 1 : V → ℝ) v ≤ 1 := by
    rw [Pi.single_apply]; split_ifs <;> norm_num
  have hw1 : ∑ v, (Pi.single v₀ 1 : V → ℝ) v = 1 := by simp
  refine ⟨interaction G _, isUniformlyLocal hGs hw hw', term_posSemidef hw,
    zeroSpace_ne_bot, trace_regionGroundProjection_univ hG hw hw1, ?_,
    hasLocalGap_one (fun v ↦ by rw [Pi.single_apply]; split_ifs <;> simp), field G _,
    field_isHermitian _, norm_field_le (by positivity),
    fun δ hδ ↦ not_isGapped_add_field hG hw hw1 hδ⟩
  simpa [LocalInteraction.partialHamiltonian, LocalInteraction.hamiltonian] using
    smul_one_sub_le (G := G) (B := Finset.univ) fun σ ↦ by
      by_cases hσ : σ = fun _ ↦ false
      · exact .inl (energy_eq_zero_of_forall fun _ _ ↦ by rw [hσ])
      · exact .inr (one_le_energy_univ hG hw hw1 hσ)

end ManyBody
