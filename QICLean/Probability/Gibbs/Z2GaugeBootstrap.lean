/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.Gibbs.Z2GaugeLoops
import Mathlib.Algebra.BigOperators.Field

/-!
# The Wilson-loop bootstrap of the `ℤ₂` lattice gauge theory on a torus

The bootstrap of arXiv:2404.17071 (Sections 2.2 and 3.1) treats the Wilson loop averages
`W[𝒞] = ⟨σ_𝒞⟩` of closed paths of length at most `L_max` as unknowns, subject to:

* the link-flip equations (eq. `flipeq`, tex line 381): flipping the link `ℓ` in the path integral
  gives `⟨σ_𝒞⟩ = ⟨(σ_𝒞 ∘ flip_ℓ) exp (-2J σ_ℓ w_ℓ)⟩`, and `σ_𝒞 ∘ flip_ℓ = (1 - 2χ_𝒞(σ_ℓ)) σ_𝒞`
  (`Z2Gauge.IsLoopSolution`);
* square positivity (eq. `sqmatrix`, tex line 459): for Wilson lines `𝒲_i` sharing their end
  points, the matrix `⟨𝒲_i^* 𝒲_j⟩` is positive semidefinite (`Z2Gauge.IsSquarePositive`).

The unknowns are encoded as a linear functional `ω` on the span of the Wilson loops of length at
most `n`; equal functions of the configuration get equal values. A flip equation is imposed when
both of its sides lie in that span.

* `Z2Gauge.isBootstrapFeasible_gibbs`: the Gibbs state is feasible at every cutoff.
* `Z2Gauge.eq_gibbs_of_isLoopSolution`: from the cutoff `n ≥ |links| (2DL + 1)` on, every
  normalized solution of the link-flip equations is the Gibbs state on all Wilson loops of length
  at most `n`. Positivity is not needed for this.
* `Z2Gauge.bootstrap_exact`: hence from that cutoff on, the two-sided bootstrap bounds on every
  Wilson loop coincide with its Gibbs value.

**Scope restriction (finite torus):** the source's line 1000 expects the bootstrap bounds to
converge as `L_max → ∞` for the lattice theory, by implication in infinite volume. Here the lattice
is the finite torus `(ℤ/L)^D` and the conclusion is exactness from a cutoff of order
`D L^D (2DL + 1)`, which grows with the volume and far exceeds the cutoffs `L_max = 12, 16` the
source reaches; no rate uniform in `L` is proved. The reflection-positivity constraints of the
source's Section 3.1 are not part of the constraint set here. Documented in
`docs/paper-gaps/lz24_z2_bootstrap_finite_torus.tex`.
-/

@[expose] public section

open Finset

namespace Z2Gauge

open FlipEquations (signReal signReal_mul_self signReal_mul)

variable {D L : ℕ}

/-! ### Gauge invariance of the action -/

theorem plaq_gaugeAct (g : Gauge D L) (σ : Config D L) (x : Site D L) (μ ν : Fin D) :
    plaq (gaugeAct g σ) x μ ν = plaq σ x μ ν := by
  have hc : x + e ν + e μ = x + e μ + e ν := add_right_comm _ _ _
  simp only [plaq, sv_gaugeAct, hc]
  have h1 := signReal_mul_self (g x)
  have h2 := signReal_mul_self (g (x + e μ))
  have h3 := signReal_mul_self (g (x + e ν))
  have h4 := signReal_mul_self (g (x + e μ + e ν))
  calc _ = plaq σ x μ ν * ((signReal (g x) * signReal (g x)) *
        (signReal (g (x + e μ)) * signReal (g (x + e μ))) *
        (signReal (g (x + e ν)) * signReal (g (x + e ν))) *
        (signReal (g (x + e μ + e ν)) * signReal (g (x + e μ + e ν)))) := by
        simp only [plaq]; ring
    _ = plaq σ x μ ν := by rw [h1, h2, h3, h4]; ring

theorem weight_gaugeAct [NeZero L] (J : ℝ) (g : Gauge D L) (σ : Config D L) :
    weight J (gaugeAct g σ) = weight J σ := by
  simp only [weight, plaqSum, plaq_gaugeAct]

/-- The factor `exp (-2J σ_ℓ w_ℓ)` of the link-flip equation. -/
noncomputable def flipFactor (J : ℝ) (ℓ : Link D L) (σ : Config D L) : ℝ :=
  Real.exp (-2 * J * sv σ ℓ * staple σ ℓ)

theorem flipFactor_eq [NeZero L] (hL : (1 : ZMod L) ≠ 0) (J : ℝ) (ℓ : Link D L)
    (σ : Config D L) : flipFactor J ℓ σ = weight J (flip ℓ σ) / weight J σ :=
  (weight_flip hL J σ ℓ).symm

theorem flipFactor_gaugeAct [NeZero L] (hL : (1 : ZMod L) ≠ 0) (J : ℝ) (ℓ : Link D L)
    (g : Gauge D L) (σ : Config D L) : flipFactor J ℓ (gaugeAct g σ) = flipFactor J ℓ σ := by
  rw [flipFactor_eq hL, flipFactor_eq hL, ← gaugeAct_flip, weight_gaugeAct, weight_gaugeAct]

/-! ### The bootstrap problem -/

/-- The span of the Wilson loops of closed paths of length at most `n`. -/
abbrev LoopSpace (D L n : ℕ) : Submodule ℝ (Config D L → ℝ) :=
  Submodule.span ℝ (wilsonLoops D L n)

theorem wilson_mem_loopSpace {n : ℕ} {x : Site D L} {p : List (Step D)}
    (hp : endpoint x p = x) (hl : p.length ≤ n) :
    (fun σ ↦ wilson σ x p) ∈ LoopSpace D L n :=
  Submodule.subset_span ⟨x, p, hp, hl, rfl⟩

theorem one_mem_loopSpace (n : ℕ) (x : Site D L) : (1 : Config D L → ℝ) ∈ LoopSpace D L n :=
  wilson_mem_loopSpace (p := []) (x := x) rfl (Nat.zero_le n)

/-- The right side `(σ_𝒞 ∘ flip_ℓ) exp (-2J σ_ℓ w_ℓ)` of the link-flip equation of the closed path
`𝒞 = (x, p)` and the link `ℓ` (arXiv:2404.17071, eq. `flipeq`, tex line 381). -/
noncomputable def flipSide (J : ℝ) (ℓ : Link D L) (x : Site D L) (p : List (Step D)) :
    Config D L → ℝ :=
  fun σ ↦ wilson (flip ℓ σ) x p * flipFactor J ℓ σ

/-- **The link-flip equations at cutoff `n`** (arXiv:2404.17071, eq. `flipeq`, tex line 381): the
functional `ω` on the Wilson loops of length at most `n` is normalized, `W[∅] = 1`, and
`W[𝒞] = ⟨(σ_𝒞 ∘ flip_ℓ) exp (-2J σ_ℓ w_ℓ)⟩` for every closed path `𝒞` of length at most `n` and
every link `ℓ` for which the right side lies in the span of these Wilson loops. Since
`σ_𝒞 ∘ flip_ℓ = (1 - 2χ_𝒞(σ_ℓ)) σ_𝒞` with `(1 - 2χ)² = 1`, this is the source's
`(1 - 2χ_𝒞(σ_ℓ)) W[𝒞] = ⟨σ_𝒞 exp (-2J σ_ℓ w_ℓ)⟩`, with `χ_𝒞(σ_ℓ)` the parity of the number of
times `𝒞` crosses `ℓ`. -/
structure IsLoopSolution (J : ℝ) (n : ℕ) (ω : LoopSpace D L n →ₗ[ℝ] ℝ) : Prop where
  one : ω ⟨1, one_mem_loopSpace n 0⟩ = 1
  flip : ∀ (x : Site D L) (p : List (Step D)) (ℓ : Link D L) (hp : endpoint x p = x)
    (hl : p.length ≤ n) (hR : flipSide J ℓ x p ∈ LoopSpace D L n),
    ω ⟨fun σ ↦ wilson σ x p, wilson_mem_loopSpace hp hl⟩ = ω ⟨flipSide J ℓ x p, hR⟩

/-- The product `𝒲_i^* 𝒲_j` of two Wilson lines from `x₁` to `x₂` is the Wilson loop of the
closed path `x₂ → 𝒞_i^* → x₁ → 𝒞_j → x₂` (arXiv:2404.17071, tex line 463). -/
theorem wilson_mul_wilson (σ : Config D L) (x : Site D L) (p q : List (Step D)) :
    wilson σ x p * wilson σ x q = wilson σ (endpoint x p) (revPath p ++ q) := by
  rw [wilson_append, wilson_revPath, endpoint_revPath]

theorem endpoint_revPath_append (x : Site D L) (p q : List (Step D))
    (hpq : endpoint x p = endpoint x q) :
    endpoint (endpoint x p) (revPath p ++ q) = endpoint x p := by
  rw [endpoint_append, endpoint_revPath, hpq]

theorem wilsonLine_mul_mem_loopSpace {n : ℕ} {x : Site D L} {p q : List (Step D)}
    (hpq : endpoint x p = endpoint x q) (hl : p.length + q.length ≤ n) :
    (fun σ ↦ wilson σ x p * wilson σ x q) ∈ LoopSpace D L n := by
  have := wilson_mem_loopSpace (n := n) (endpoint_revPath_append x p q hpq)
    (by rw [List.length_append, length_revPath]; exact hl)
  simpa only [wilson_mul_wilson _ x p q] using this

/-- **Square positivity at cutoff `n`** (arXiv:2404.17071, eq. `sqmatrix`, tex line 459): for Wilson
lines `𝒲_1, …, 𝒲_k` from `x₁` to a common end point, of lengths with `|𝒞_i| + |𝒞_j| ≤ n`, the
matrix `⟨𝒲_i^* 𝒲_j⟩` is positive semidefinite. The field is real, so `𝒲_i^* = 𝒲_i`. -/
def IsSquarePositive (n : ℕ) (ω : LoopSpace D L n →ₗ[ℝ] ℝ) : Prop :=
  ∀ (k : ℕ) (x : Site D L) (p : Fin k → List (Step D))
    (hend : ∀ i j, endpoint x (p i) = endpoint x (p j))
    (hlen : ∀ i j, (p i).length + (p j).length ≤ n) (c : Fin k → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j *
      ω ⟨fun σ ↦ wilson σ x (p i) * wilson σ x (p j), wilsonLine_mul_mem_loopSpace (hend i j)
        (hlen i j)⟩

/-- A feasible point of the bootstrap at cutoff `n`: a normalized solution of the link-flip
equations with square positivity. -/
def IsBootstrapFeasible (J : ℝ) (n : ℕ) (ω : LoopSpace D L n →ₗ[ℝ] ℝ) : Prop :=
  IsLoopSolution J n ω ∧ IsSquarePositive n ω

/-! ### The Gibbs state is feasible -/

/-- The Gibbs state, restricted to the Wilson loops of length at most `n`. -/
noncomputable def gibbsLoop [NeZero L] (J : ℝ) (n : ℕ) : LoopSpace D L n →ₗ[ℝ] ℝ :=
  (FlipEquations.gibbs (weight J)).comp (LoopSpace D L n).subtype

theorem gibbs_flip [NeZero L] (hL : (1 : ZMod L) ≠ 0) (J : ℝ) (ℓ : Link D L)
    (F : Config D L → ℝ) :
    FlipEquations.gibbs (weight J) F =
      FlipEquations.gibbs (weight J) fun σ ↦ F (flip ℓ σ) * flipFactor J ℓ σ := by
  rw [FlipEquations.gibbs_satisfiesFlip (weight_pos J) (flip ℓ) F]
  simp only [flipFactor_eq hL]

theorem gibbs_nonneg_of_nonneg [NeZero L] (J : ℝ) {F : Config D L → ℝ} (hF : ∀ σ, 0 ≤ F σ) :
    0 ≤ FlipEquations.gibbs (weight J) F := by
  rw [FlipEquations.gibbs_apply]
  exact div_nonneg (sum_nonneg fun σ _ ↦ mul_nonneg (weight_pos J σ).le (hF σ))
    (sum_nonneg fun σ _ ↦ (weight_pos J σ).le)

theorem gibbs_one [NeZero L] (J : ℝ) : FlipEquations.gibbs (weight J) (1 : Config D L → ℝ) = 1 := by
  rw [FlipEquations.gibbs_apply]
  simp only [Pi.one_apply, mul_one]
  exact div_self (sum_pos (fun σ _ ↦ weight_pos J σ) (univ_nonempty (α := Config D L))).ne'

/-- The Gibbs state is a feasible point of the bootstrap at every cutoff. -/
theorem isBootstrapFeasible_gibbs [NeZero L] (hL : (1 : ZMod L) ≠ 0) (J : ℝ) (n : ℕ) :
    IsBootstrapFeasible (D := D) (L := L) J n (gibbsLoop J n) := by
  refine ⟨⟨?_, fun x p ℓ hp hl hR ↦ gibbs_flip hL J ℓ _⟩, ?_⟩
  · exact gibbs_one J
  intro k x p hend hlen c
  simp only [gibbsLoop, LinearMap.comp_apply, Submodule.subtype_apply]
  have : ∑ i, ∑ j, c i * c j * FlipEquations.gibbs (weight J)
      (fun σ ↦ wilson σ x (p i) * wilson σ x (p j)) =
      FlipEquations.gibbs (weight J) fun σ ↦ (∑ i, c i * wilson σ x (p i)) ^ 2 := by
    have hlin : (fun σ ↦ (∑ i, c i * wilson σ x (p i)) ^ 2) =
        ∑ i, ∑ j, (c i * c j) • fun σ ↦ wilson σ x (p i) * wilson σ x (p j) := by
      funext σ
      simp only [sq, sum_mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    rw [hlin, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [this]
  exact gibbs_nonneg_of_nonneg J fun σ ↦ sq_nonneg _

/-! ### Uniqueness above the spanning length -/

theorem gaugeAct_mul (g h : Gauge D L) (σ : Config D L) :
    gaugeAct g (gaugeAct h σ) = gaugeAct (g * h) σ := by
  funext ℓ
  simp only [gaugeAct, Pi.mul_apply]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem isGaugeInvariant_flipSide [NeZero L] (hL : (1 : ZMod L) ≠ 0) (J : ℝ) (ℓ : Link D L)
    {F : Config D L → ℝ} (hF : IsGaugeInvariant F) :
    IsGaugeInvariant fun σ ↦ F (flip ℓ σ) * flipFactor J ℓ σ := by
  intro g σ
  simp only
  rw [← gaugeAct_flip, hF, flipFactor_gaugeAct hL]

variable [NeZero L]

/-- The gauge average `F ↦ |𝒢|⁻¹ ∑_g F ∘ g`. -/
noncomputable def gaugeAvg : (Config D L → ℝ) →ₗ[ℝ] (Config D L → ℝ) where
  toFun F σ := (∑ g : Gauge D L, F (gaugeAct g σ)) / Fintype.card (Gauge D L)
  map_add' F G := by funext σ; simp [sum_add_distrib, add_div]
  map_smul' c F := by funext σ; simp [← mul_sum, mul_div_assoc]

theorem isGaugeInvariant_gaugeAvg (F : Config D L → ℝ) : IsGaugeInvariant (gaugeAvg F) := by
  intro h σ
  simp only [gaugeAvg, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  simp only [gaugeAct_mul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ rfl

theorem gaugeAvg_of_isGaugeInvariant {F : Config D L → ℝ} (hF : IsGaugeInvariant F) :
    gaugeAvg F = F := by
  funext σ
  simp only [gaugeAvg, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_congr rfl fun g _ ↦ hF g σ, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem gaugeAvg_flip (hL : (1 : ZMod L) ≠ 0) (J : ℝ) (ℓ : Link D L)
    (F : Config D L → ℝ) :
    gaugeAvg (fun σ ↦ F (flip ℓ σ) * flipFactor J ℓ σ) =
      fun σ ↦ gaugeAvg F (flip ℓ σ) * flipFactor J ℓ σ := by
  funext σ
  simp only [gaugeAvg, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [← gaugeAct_flip, flipFactor_gaugeAct hL, ← sum_mul, div_mul_eq_mul_div]

/-- **Uniqueness.** From the cutoff `n ≥ |links| (2DL + 1)` on, a normalized solution of the
link-flip equations is the Gibbs state on every Wilson loop of length at most `n`. -/
theorem eq_gibbs_of_isLoopSolution (hL : (1 : ZMod L) ≠ 0) {J : ℝ} {n : ℕ}
    (hn : spanLength D L ≤ n) {ω : LoopSpace D L n →ₗ[ℝ] ℝ} (hω : IsLoopSolution J n ω)
    (H : LoopSpace D L n) : ω H = gibbsLoop J n H := by
  have hV : LoopSpace D L n = invariants D L := span_wilsonLoops_eq_invariants hn
  have hmem : ∀ F : Config D L → ℝ, IsGaugeInvariant F → F ∈ LoopSpace D L n := fun F hF ↦ by
    rw [hV]; exact hF
  -- the flip map on the loop space
  let Φ : Link D L → LoopSpace D L n →ₗ[ℝ] LoopSpace D L n := fun ℓ ↦
    { toFun := fun H ↦ ⟨fun σ ↦ H.val (flip ℓ σ) * flipFactor J ℓ σ,
        hmem _ (isGaugeInvariant_flipSide hL J ℓ
          (span_wilsonLoops_le_invariants n H.property))⟩
      map_add' := fun H K ↦ by ext σ; simp [add_mul]
      map_smul' := fun c H ↦ by ext σ; simp [mul_assoc] }
  -- the flip equations hold on the whole loop space
  have hflip : ∀ ℓ (H : LoopSpace D L n), ω H = ω (Φ ℓ H) := by
    intro ℓ H
    have hzero : (ω - ω.comp (Φ ℓ)) H = 0 := by
      obtain ⟨F, hF⟩ := H
      induction hF using Submodule.span_induction with
      | mem F hF =>
        obtain ⟨x, p, hp, hl, rfl⟩ := hF
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
        exact hω.flip x p ℓ hp hl _
      | zero =>
        rw [show (⟨0, Submodule.zero_mem _⟩ : LoopSpace D L n) = 0 from rfl, map_zero]
      | add F G hF hG ihF ihG =>
        have := congrArg₂ (· + ·) ihF ihG
        simp only [add_zero] at this
        rw [← this, ← map_add]; rfl
      | smul c F hF ih =>
        have := congrArg (c * ·) ih
        simp only [mul_zero] at this
        rw [← this, ← smul_eq_mul, ← map_smul]; rfl
    simpa [sub_eq_zero] using hzero
  -- the extension `ω̃ = ω ∘ gaugeAvg` to all functions
  let A : (Config D L → ℝ) →ₗ[ℝ] LoopSpace D L n :=
    LinearMap.codRestrict _ gaugeAvg fun F ↦ hmem _ (isGaugeInvariant_gaugeAvg F)
  let ω' : (Config D L → ℝ) →ₗ[ℝ] ℝ := ω.comp A
  have hA : ∀ H : LoopSpace D L n, A H.val = H := fun H ↦ by
    apply Subtype.ext
    exact gaugeAvg_of_isGaugeInvariant (span_wilsonLoops_le_invariants n H.property)
  have hω' : ∀ ℓ, FlipEquations.SatisfiesFlip (weight J) (flip ℓ) ω' := by
    intro ℓ F
    have h := hflip ℓ (A F)
    have hΦ : Φ ℓ (A F) = A fun σ ↦ F (flip ℓ σ) * (weight J (flip ℓ σ) / weight J σ) := by
      apply Subtype.ext
      change (fun σ ↦ gaugeAvg F (flip ℓ σ) * flipFactor J ℓ σ) = gaugeAvg _
      rw [← gaugeAvg_flip hL J ℓ F]
      simp only [flipFactor_eq hL]
    change ω (A F) = ω (A _)
    rw [h, hΦ]
  have hconn : ∀ σ τ : Config D L, Relation.ReflTransGen (fun a b ↦ ∃ ℓ, flip ℓ a = b) σ τ := by
    intro σ τ
    induction FlipEquations.reflTransGen_mulUpdate σ τ with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      obtain ⟨⟨ℓ, u⟩, rfl⟩ := hbc
      rcases Int.units_eq_one_or u with hu | hu
      · subst hu
        have : FlipEquations.mulUpdate ℓ (1 : ℤˣ) b = b := by
          funext ℓ'
          simp only [FlipEquations.mulUpdate_apply, one_mul, Function.update_eq_self]
        rw [this]; exact ih
      · subst hu; exact .tail ih ⟨ℓ, rfl⟩
  have huniq := FlipEquations.eq_smul_gibbs (weight_pos J) (fun ℓ ↦ flip ℓ) hconn ω' hω' H.val
  have h1 : ω' 1 = 1 := by
    change ω (A 1) = 1
    rw [show A 1 = ⟨1, one_mem_loopSpace n 0⟩ from hA ⟨1, one_mem_loopSpace n 0⟩]
    exact hω.one
  rw [h1, one_mul] at huniq
  change ω H = FlipEquations.gibbs (weight J) H.val
  rw [← huniq]
  change ω H = ω (A H.val)
  rw [hA]

/-- **The bootstrap bounds are exact from the cutoff `|links| (2DL + 1)` on.** The set of values
of a Wilson-loop combination `H` over the feasible points of the bootstrap at cutoff `n` is the
single Gibbs value: the upper and lower bounds coincide with it. -/
theorem bootstrap_exact (hL : (1 : ZMod L) ≠ 0) (J : ℝ) {n : ℕ} (hn : spanLength D L ≤ n)
    (H : LoopSpace D L n) :
    {v | ∃ ω, IsBootstrapFeasible J n ω ∧ ω H = v} = {gibbsLoop J n H} := by
  ext v
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact eq_gibbs_of_isLoopSolution hL hn hω.1 H
  · rintro rfl
    exact ⟨gibbsLoop J n, isBootstrapFeasible_gibbs hL J n, rfl⟩

end Z2Gauge
