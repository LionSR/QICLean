/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ContinuousTransport
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# Transport by static interactions on tori

Allow arbitrary rapid pair kernels and both signs of time. The
relevant evolution length is the strength times `|t|`. Comparing
the currents gains one more power of the strength.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section Static

/-- The propagator of the constant generator `-t M` at time `1` conjugates as the Heisenberg
evolution of `M` for the time `t`. -/
theorem conjTranspose_hermitianUnitaryPath_neg_smul_mul_mul {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℂ} (hM : M.IsHermitian) (t : ℝ) (A : Matrix n n ℂ) :
    (hermitianUnitaryPath ((-t) • M) 1)ᴴ * A * hermitianUnitaryPath ((-t) • M) 1 =
      heisenbergEvolution M t A := by
  have h : hermitianUnitaryPath ((-t) • M) 1 = hermitianUnitaryPath M (-t) := by
    simp only [hermitianUnitaryPath, one_smul, smul_comm (-t) Complex.I M]
  rw [h, SpectralFilter.hermitianUnitaryPath_conjTranspose hM, neg_neg, heisenbergEvolution]

/-- The exponential `s ↦ e^{isM}` solves `∂_s U = i M U`. -/
theorem hasDerivWithinAt_hermitianUnitaryPath {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (S : Set ℝ) (u : ℝ) :
    HasDerivWithinAt (hermitianUnitaryPath M) (Complex.I • (M * hermitianUnitaryPath M u)) S u := by
  have h : HasDerivAt (hermitianUnitaryPath M) ((Complex.I • M) * hermitianUnitaryPath M u) u :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • M) u
  exact h.hasDerivWithinAt.congr_deriv (smul_mul_assoc _ _ _)

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V}

/-- The terms of `c • Ψ` inside a region are `c` times those of `Ψ`. -/
theorem Interaction.hamiltonian_restrict_smul (Ψ : Interaction X T) (c : ℝ) (p : κ → Prop)
    [DecidablePred p] : ((c • Ψ).restrict p).hamiltonian = c • (Ψ.restrict p).hamiltonian := by
  simp only [LocalInteraction.hamiltonian_restrict, LocalInteraction.partialHamiltonian,
    LocalInteraction.smul_term, Finset.smul_sum]

omit [Fintype κ] in
/-- The current of a term of `c • Ψ` is `c` times that of `Ψ`. -/
theorem chargeCurrent_smul (Ψ : Interaction X T) (c : ℝ)
    (Q : Finset V → Matrix (Config X) (Config X) ℂ) (Γ : Finset V) (k : κ) :
    chargeCurrent (c • Ψ) Q Γ k = c • chargeCurrent Ψ Q Γ k := by
  simp only [chargeCurrent, LocalInteraction.smul_term, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    smul_comm c (-Complex.I)]

end Static

variable {d L : ℕ} {F : ℕ∞ → ℝ} {b b₁ m t α : ℝ}

variable [NeZero L] {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset (Fin d → ZMod L)}
  {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}

/-- The three explicit torus estimates, for any signed time with
bounded evolution length. -/
theorem norm_regionTransport_le_rapid (j : Fin d) {Ψ : Interaction X T}
    (hF : HasRapidDecay (fun r : ℕ ↦ F r)) (htop : F ⊤ = 0)
    (hb0 : 0 ≤ b) (hb₁ : b * |t| ≤ b₁) (hHerm : ∀ k, (Ψ.term k).IsHermitian)
    (hb : HasDecayBound (torusGraph d L) T Ψ.multiWeight F b)
    (hq : IsOnSiteCharge q) (hm : ∀ v, ‖q v‖ ≤ m)
    (hcons : ∀ k, Commute (Ψ.term k) (regionCharge q Finset.univ)) :
    (∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
      ‖heisenbergEvolution Ψ.hamiltonian t A -
        regionExpectation (graphNeighborhood (torusGraph d L) S n)
          (heisenbergEvolution Ψ.hamiltonian t A)‖ ≤
            b * |t| * ‖A‖ * S.card * torusPropagation d F b₁ n) ∧
    ‖heisenbergEvolution Ψ.hamiltonian t (regionCharge q (halfTorus j)) -
        regionCharge q (halfTorus j) -
        regionTransport Ψ q (halfTorus j) (torusStrip j 0 (L / 8)) t -
        regionTransport Ψ q (halfTorus j) (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) t‖ ≤
        b * |t| / 2 * torusTransport d F b₁ m L ∧
    ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
      ‖heisenbergEvolution (Ψ.restrict fun k ↦ T k ⊆ torusStrip j a (L / 8)).hamiltonian t
          (∑ k with T k ⊆ torusStrip j a (L / 8),
            chargeCurrent Ψ (regionCharge q) (halfTorus j) k) -
        heisenbergEvolution Ψ.hamiltonian t
          (∑ k with T k ⊆ torusStrip j a (L / 8),
            chargeCurrent Ψ (regionCharge q) (halfTorus j) k)‖ ≤
        b ^ 2 * |t| * torusTransport d F b₁ m L := by
  let K (a : ZMod L) := (Ψ.restrict fun k ↦ T k ⊆ torusStrip j a (L / 8)).hamiltonian
  have hH := Ψ.isHermitian_hamiltonian hHerm
  have hKh (a : ZMod L) : (K a).IsHermitian := Interaction.isHermitian_hamiltonian fun k ↦
    LocalInteraction.isHermitian_restrict_term (hHerm k)
  let Φ : ℝ → Interaction X T := fun _ ↦ (-t) • Ψ
  have hdecay (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) :
      HasDecayBound (torusGraph d L) T (Φ s).multiWeight F (b * |t|) := by
    have he (k : κ) : (Φ s).multiWeight k = |t| * Ψ.multiWeight k := by
      simp only [Φ, Interaction.multiWeight, LocalInteraction.norm_smul_term, abs_neg,
        mul_ite, mul_zero]
    intro x y
    simp only [he, ← Finset.mul_sum]
    rw [mul_comm b, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb x y) (abs_nonneg t)
  have hΦ : IsChargeDrive Φ q (hermitianUnitaryPath ((-t) • Ψ.hamiltonian)) :=
    ⟨hq, fun _ _ k ↦ LocalInteraction.isHermitian_smul_term (-t) (hHerm k),
      fun _ ↦ continuousOn_const,
      fun _ _ k ↦ by
        simp only [Φ, LocalInteraction.smul_term]
        exact (hcons k).smul_left _,
      hermitianUnitaryPath_zero _, fun s _ ↦ by
        simp only [Φ, LocalInteraction.hamiltonian_smul]
        exact hasDerivWithinAt_hermitianUnitaryPath _ _ s⟩
  have hYa (a : ZMod L) (_ : a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L)) :
      IsRegionalFlow Φ (torusStrip j a (L / 8)) (hermitianUnitaryPath ((-t) • K a)) :=
    ⟨hermitianUnitaryPath_zero _, fun s _ ↦ by
      simp only [Φ, Interaction.hamiltonian_restrict_smul]
      exact hasDerivWithinAt_hermitianUnitaryPath _ _ s⟩
  obtain ⟨h1, h2, h3⟩ := hΦ.torus j hF htop (mul_nonneg hb0 (abs_nonneg t)) hb₁ hm hdecay
    (Ua := fun a ↦ hermitianUnitaryPath ((-t) • K a)) hYa ⟨zero_le_one, le_rfl⟩
  simp only [chargeIncrement, regionalCurrent,
    conjTranspose_hermitianUnitaryPath_neg_smul_mul_mul hH,
    conjTranspose_hermitianUnitaryPath_neg_smul_mul_mul (hKh _)] at h1 h2 h3
  refine ⟨h1, h2, fun a ha ↦ ?_⟩
  have h := h3 a ha
  simp only [Φ, chargeCurrent_smul, ← Finset.smul_sum, heisenbergEvolution,
    mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg] at h
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [heisenbergEvolution]
  refine le_of_mul_le_mul_left ?_ (abs_pos.mpr ht0)
  refine h.trans_eq ?_
  ring

end ManyBody
