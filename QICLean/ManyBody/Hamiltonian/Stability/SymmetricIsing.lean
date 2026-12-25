/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Hamiltonian.Stability.Counterexamples
import QICLean.ManyBody.Hamiltonian.Stability.GapStability
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection

/-!
# The ferromagnetic Ising model under symmetric perturbations

The ferromagnetic Ising model on a connected graph has the two ground states with all spins equal.
A field that distinguishes them, however weak, splits their energies by an amount proportional to
the number of sites. The two ground spaces do not have local topological quantum order, because the
spin at one site distinguishes the ground states.

An operator on a ball that commutes with the simultaneous flip of all spins has equal expectations
in the two states. If the ball is not the whole system, its matrix element between them vanishes, so
the condition holds for symmetric operators with error zero. Hence the two lowest energies stay
together, below a gap, under perturbations each of whose terms commutes with the flip. The
condition fails for balls that contain all sites: the flip itself is symmetric and exchanges the
ground states.

## Main results

* `ManyBody.IsingFlip.hasSymmetricLocalTQO` — topological order for symmetric operators.
* `ManyBody.exists_ising_symmetric_stability` — stability under symmetric perturbations.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:discussion`, the remark on
  symmetry-protected sectors, and the example of the Ising model after Definition `def:local_tqo`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

namespace IsingFlip

open FieldIsing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The flip of one spin. -/
def spinFlip : Matrix Bool Bool ℂ := of fun a b ↦ if a = !b then 1 else 0

theorem spinFlip_mem_unitaryGroup : spinFlip ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext a b
  cases a <;> cases b <;> simp [spinFlip, Matrix.mul_apply, star_apply]

omit [DecidableEq V] in
theorem piKronecker_spinFlip_apply (σ τ : Config (fun _ : V ↦ Bool)) :
    piKronecker (fun _ : V ↦ spinFlip) σ τ = if σ = (fun v ↦ !τ v) then 1 else 0 := by
  simp only [piKronecker_apply, spinFlip, of_apply, Fintype.prod_boole, funext_iff]

/-- An operator commutes with the flip of all spins exactly when its matrix elements are
invariant. -/
theorem commute_flip_iff {O : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ} :
    Commute (piKronecker fun _ : V ↦ spinFlip) O ↔
      ∀ σ τ, O (fun v ↦ !σ v) (fun v ↦ !τ v) = O σ τ := by
  have hinv (σ τ : Config (fun _ : V ↦ Bool)) :
      σ = (fun v ↦ !τ v) ↔ (fun v ↦ !σ v) = τ := by
    constructor <;> rintro rfl <;> simp
  have hl (σ τ) : (piKronecker (fun _ : V ↦ spinFlip) * O) σ τ = O (fun v ↦ !σ v) τ := by
    simp only [Matrix.mul_apply, piKronecker_spinFlip_apply, hinv, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hr (σ τ) : (O * piKronecker (fun _ : V ↦ spinFlip)) σ τ = O σ (fun v ↦ !τ v) := by
    simp only [Matrix.mul_apply, piKronecker_spinFlip_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨fun h σ τ ↦ ?_, fun h ↦ ?_⟩
  · rw [← hl, h.eq, hr]
    simp
  · ext σ τ
    rw [hl, hr, ← h σ]
    simp

variable {G : SimpleGraph V}

omit [DecidableEq V] in
/-- A ball that is not the whole connected graph is smaller than the next one. -/
theorem exists_mem_graphBall_succ (hG : G.Connected) {u : V} {r : ℕ}
    (h : graphBall G u r ≠ Finset.univ) :
    ∃ x ∈ graphBall G u (r + 1), x ∉ graphBall G u r := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, x ∉ graphBall G u r := by simpa [Finset.eq_univ_iff_forall] using h
  obtain ⟨p⟩ := hG.preconnected u x
  have hu : u ∈ graphBall G u r := mem_graphBall.mpr (by simp)
  obtain ⟨y, z, hyz, hne, -, -⟩ := exists_adj_ne_of_walk
    (σ := fun v ↦ decide (v ∈ graphBall G u r)) p (by simp [hx, hu])
  have hstep {y z : V} (hyz : G.Adj y z) (hy : y ∈ graphBall G u r) :
      z ∈ graphBall G u (r + 1) := by
    rw [mem_graphBall] at hy ⊢
    calc G.edist u z ≤ G.edist u y + G.edist y z := G.edist_triangle
      _ ≤ r + 1 := add_le_add hy (SimpleGraph.edist_eq_one_iff_adj.mpr hyz).le
      _ = _ := by push_cast; rfl
  by_cases hy : y ∈ graphBall G u r <;> by_cases hz : z ∈ graphBall G u r
  · simp [hy, hz] at hne
  · exact ⟨z, hstep hyz hy, hz⟩
  · exact ⟨y, hstep hyz.symm hz, hy⟩
  · simp [hy, hz] at hne

variable [DecidableRel G.Adj]

/-- Without a field, the ground states of a region are constant on every ball in it. -/
theorem energy_zero_eq_zero_iff {u : V} {r : ℕ} {σ : Config (fun _ : V ↦ Bool)} :
    energy G 0 (graphBall G u r) σ = 0 ↔
      ∀ x ∈ graphBall G u r, ∀ y ∈ graphBall G u r, σ x = σ y := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h ↦ Finset.sum_eq_zero fun i hi ↦ ?_⟩
  · by_contra hne
    have := one_le_energy_graphBall (G := G) (w := 0) (fun _ ↦ le_rfl) hx hy hne
    linarith
  · have hi := (Finset.mem_filter.mp hi).2
    cases i with
    | inl v => simp [cost]
    | inr p =>
      simp [cost, h _ (hi (show p.val.1 ∈ supp G (.inr p) by simp [supp])) _
        (hi (show p.val.2 ∈ supp G (.inr p) by simp [supp]))]

/-- **Topological order for symmetric operators.** The Ising model without a field satisfies the
condition of local topological order for the operators that commute with the flip of all spins, with
error zero, as long as the balls do not contain all sites. -/
theorem hasSymmetricLocalTQO (hG : G.Connected) {M : ℕ}
    (hM : ∀ u, graphBall G u M ≠ Finset.univ) :
    (interaction G 0).HasSymmetricLocalTQO {fun _ ↦ spinFlip} G (fun _ ↦ 0) M := by
  intro u r l hr hl _ O hO hOs P
  have hOs := commute_flip_iff.mp (hOs _ rfl)
  have hsub := graphBall_mono G u (Nat.le_add_right r l)
  obtain ⟨z, hz, hzr⟩ := exists_mem_graphBall_succ hG (u := u) (r := r) fun h ↦
    hM u (Finset.eq_univ_of_forall fun x ↦ graphBall_mono G u hr (h ▸ Finset.mem_univ x))
  have hz := graphBall_mono G u (Nat.add_le_add_left hl r) hz
  have hP : P = diagonal fun σ ↦
      if energy G 0 (graphBall G u (r + l)) σ = 0 then 1 else 0 := regionGroundProjection_eq _
  have hdiag (b : Bool) : O (fun _ ↦ b) (fun _ ↦ b) = O (fun _ ↦ false) (fun _ ↦ false) := by
    cases b
    · rfl
    · simpa using hOs (fun _ ↦ false) fun _ ↦ false
  have hPOP : P * O * P = O (fun _ ↦ false) (fun _ ↦ false) • P := by
    ext σ τ
    rw [hP, mul_diagonal, diagonal_mul, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    by_cases hσ : energy G 0 (graphBall G u (r + l)) σ = 0
    swap
    · simp [hσ]
    by_cases hτ : energy G 0 (graphBall G u (r + l)) τ = 0
    swap
    · have : σ ≠ τ := fun h ↦ hτ (h ▸ hσ)
      simp [hτ, this]
    rw [ite_eq_left hσ, ite_eq_left hτ, one_mul, mul_one]
    have hσ := energy_zero_eq_zero_iff.mp hσ
    have hτ := energy_zero_eq_zero_iff.mp hτ
    by_cases h : σ = τ
    · subst h
      rw [ite_eq_left rfl, mul_one, ← hdiag (σ z)]
      exact (mem_supportedOperators_iff.mp hO).2 _ _ _ _ (fun v hv ↦ hσ v (hsub hv) z hz)
        (fun v hv ↦ hσ v (hsub hv) z hz) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
    · rw [ite_eq_right h, mul_zero]
      by_contra h0
      have hout (v : V) (hv : v ∉ graphBall G u r) : σ v = τ v := by
        by_contra hne
        exact h0 (apply_eq_zero_of_mem_supportedOperators hO hv hne)
      refine h (funext fun v ↦ ?_)
      by_cases hv : v ∈ graphBall G u r
      · rw [hσ v (hsub hv) z hz, hτ v (hsub hv) z hz, hout z hzr]
      · exact hout v hv
  rw [sub_trace_div_smul_eq_zero _ hPOP, norm_zero, mul_zero]

/-- The Hamiltonian without a field commutes with the flip of all spins. -/
theorem commute_flip_hamiltonian :
    Commute (piKronecker fun _ : V ↦ spinFlip) (interaction G 0).hamiltonian := by
  refine Commute.sum_right _ _ _ fun i _ ↦ commute_flip_iff.mpr fun σ τ ↦ ?_
  have h : cost G 0 i (fun v ↦ !σ v) = cost G 0 i σ := by cases i <;> simp [cost]
  have h' : (fun v ↦ !σ v) = (fun v ↦ !τ v) ↔ σ = τ := by simp [funext_iff]
  simp only [interaction, diagonal_apply, h, h']

/-- Without a field the ground space of a connected graph has dimension two. -/
theorem trace_regionGroundProjection_univ (hG : G.Connected) :
    ((interaction G 0).regionGroundProjection Finset.univ).trace = 2 := by
  have := hG.nonempty
  obtain ⟨r, hr⟩ := exists_graphBall_eq_univ hG (Classical.arbitrary V)
  have hset : (Finset.univ.filter fun σ : Config (fun _ : V ↦ Bool) ↦
      energy G 0 Finset.univ σ = 0) = {fun _ ↦ false, fun _ ↦ true} := by
    ext σ
    have h := energy_zero_eq_zero_iff (G := G) (u := Classical.arbitrary V) (r := r) (σ := σ)
    simp only [hr, Finset.mem_univ, true_imp_iff] at h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      cases h0 : σ (Classical.arbitrary V)
      · exact .inl (funext fun x ↦ (h x _).trans h0)
      · exact .inr (funext fun x ↦ (h x _).trans h0)
    · rintro (rfl | rfl) x y <;> rfl
  have hne : (fun _ : V ↦ false : Config fun _ : V ↦ Bool) ≠ fun _ ↦ true := fun h ↦ by
    simpa using congrFun h (Classical.arbitrary V)
  rw [regionGroundProjection_eq, trace_diagonal, ← Finset.sum_filter, hset, Finset.sum_const,
    Finset.card_pair hne]
  norm_num

end IsingFlip

open FieldIsing IsingFlip

universe uV

/-- **The ferromagnetic Ising model is stable under symmetric perturbations.** On connected graphs
whose spheres of radius `d` have at most `Kg (d + 1)^{kg}` sites, perturb the Ising model without a
field by terms on balls of norm at most `J f r`, with `f` of rapid decay and `J ≤ J₀`, each of
which commutes with the flip of all spins. A two-dimensional spectral subspace has energies within
`ε M` of a number `e`, where `ε` decays rapidly, and all other energies are at least `e + 1 / 2`.
The scale `M` measures the size of the system, and no ball of radius `M` contains all sites.
Michalakis and Zwolak, arXiv:1109.1588, Section `sec:discussion`. Fields that are not symmetric
split the two energies by an amount proportional to the number of sites. -/
theorem exists_ising_symmetric_stability (Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} (hf : HasRapidDecay f)
    (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ ε : ℕ → ℝ, HasRapidDecay ε ∧ ∃ M₀ : ℕ,
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
          Kg * ((d : ℝ) + 1) ^ kg) →
        ∀ M ≥ M₀, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ kg →
        (∀ u, graphBall G u M ≠ Finset.univ) →
        ∀ (N : ℕ) (Ψ : Interaction (fun _ : V ↦ Bool)
          (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        (∀ k, Commute (piKronecker fun _ : V ↦ spinFlip) (Ψ.term k)) →
        ∃ (P : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ) (e : ℝ),
          IsStarProjection P ∧ P.trace = 2 ∧
          Commute ((interaction G 0).hamiltonian + Ψ.hamiltonian) P ∧
          ‖((interaction G 0).hamiltonian + Ψ.hamiltonian - (e : ℂ) • 1) * P‖ ≤ ε M ∧
          ((e + 1 / 2 : ℝ) : ℂ) • (1 - P) ≤
            ((interaction G 0).hamiltonian + Ψ.hamiltonian) * (1 - P) := by
  have h0 : HasRapidDecay fun _ : ℕ ↦ (0 : ℝ) := fun k ↦ ⟨0, fun _ ↦ by simp⟩
  obtain ⟨J₀, hJ₀, c₁, -, ε, hε, -, M₀, h⟩ :=
    exists_symmetric_band_stability.{uV, 0, uV} 1 2 (1 + 2 * (Kg * 2 ^ kg)) Kg kg 0 one_pos one_pos
      h0 hf hf0 one_half_pos one_half_lt_one le_rfl
  refine ⟨J₀, hJ₀, ε, hε, M₀, ?_⟩
  intro V _ _ G _ hG hGs M hM hV hMu N Ψ J hJ hJ1 hΨh hΨ hΨs
  have hgap := hasLocalGap_one (G := G) (w := 0) (fun _ ↦ .inl rfl)
  obtain ⟨u⟩ := hG.nonempty
  obtain ⟨R, hR⟩ := exists_graphBall_eq_univ hG u
  obtain ⟨P, e, hP, hc, htr, h1, h2, -⟩ := h G (interaction G 0)
    (isUniformlyLocal hGs (fun _ ↦ le_rfl) fun _ ↦ zero_le_one)
    (term_posSemidef fun _ ↦ le_rfl) zeroSpace_ne_bot
    (by simpa [hR, LocalInteraction.partialHamiltonian, LocalInteraction.hamiltonian] using
      hgap R u R le_rfl) M hM hV {fun _ ↦ spinFlip}
    (by rintro _ rfl _; exact spinFlip_mem_unitaryGroup)
    (by rintro _ rfl; exact commute_flip_hamiltonian) (hasSymmetricLocalTQO hG hMu)
    (by simpa using hgap M) N Ψ J hJ hJ1 hΨh hΨ (by rintro _ rfl; exact hΨs)
  exact ⟨P, e, hP, htr.trans (trace_regionGroundProjection_univ hG), hc, h1, h2⟩

end ManyBody
