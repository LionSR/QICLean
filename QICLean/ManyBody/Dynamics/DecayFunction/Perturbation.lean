/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched

/-!
# Decay bounds for a perturbed interaction

A uniformly local interaction has a decay bound for every stretched-exponential function, and two
interactions on the same system have together the sum of their decay bounds. Hence a uniformly local
interaction with a perturbation on balls of stretched-exponential decay satisfies the hypotheses of
the propagation bounds, with constants independent of the system and of the strength `J ≤ 1` of the
perturbation. If the perturbation only has rapid decay, there is a decay bound for every power of
the distance.

## Main results

* `ManyBody.HasDecayBound.sumElim`, `ManyBody.HasDecayBound.append_smul` — two interactions on the
  same system.
* `ManyBody.IsUniformlyLocal.hasDecayBound` — an interaction of finite range has a decay bound.
* `ManyBody.exists_hasDecayBound_append`,
  `ManyBody.exists_hasDecayBound_append_of_hasRapidDecay` — a uniformly local interaction with a
  perturbation.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:ham` and Definition `defn:perturbation`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section Bounds

variable {V : Type*} [DecidableEq V] {κ κ' : Type*} [Fintype κ] [Fintype κ'] {T : κ → Finset V}
  {T' : κ' → Finset V} {G : SimpleGraph V} {F : ℕ∞ → ℝ} {b b' : ℝ}

/-- Two families of weighted supports have together the sum of their decay bounds. -/
theorem HasDecayBound.sumElim {β : κ → ℝ} {β' : κ' → ℝ} (h : HasDecayBound G T β F b)
    (h' : HasDecayBound G T' β' F b') :
    HasDecayBound G (Sum.elim T T') (Sum.elim β β') F (b + b') := fun x y ↦ by
  have h1 := h x y
  have h2 := h' x y
  rw [Finset.sum_filter] at h1 h2 ⊢
  rw [Fintype.sum_sum_type, add_mul]
  exact add_le_add h1 h2

variable [Fintype V] {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {Φ : Interaction X T} {Ψ : Interaction X T'}

/-- A decay bound is inherited by restrictions of the interaction. -/
theorem HasDecayBound.restrict (h : HasDecayBound G T (fun k ↦ ‖Φ.term k‖) F b) (p : κ → Prop)
    [DecidablePred p] : HasDecayBound G T (fun k ↦ ‖(Φ.restrict p).term k‖) F b := fun x y ↦
  (Finset.sum_le_sum fun k _ ↦ Φ.norm_restrict_term_le p k).trans (h x y)

/-- The interactions `Φ + s Ψ`, `|s| ≤ 1`, have the sum of the decay bounds of `Φ` and `Ψ`. -/
theorem HasDecayBound.append_smul (hΦ : HasDecayBound G T (fun k ↦ ‖Φ.term k‖) F b)
    (hΨ : HasDecayBound G T' (fun k ↦ ‖Ψ.term k‖) F b') {s : ℝ} (hs : |s| ≤ 1) :
    HasDecayBound G (Sum.elim T T') (fun k ↦ ‖(Φ.append (s • Ψ)).term k‖) F (b + b') := by
  have hΨs : HasDecayBound G T' (fun k ↦ ‖(s • Ψ).term k‖) F b' := fun x y ↦
    (Finset.sum_le_sum fun k _ ↦ (Interaction.norm_smul_term s Ψ k).trans_le
      (mul_le_of_le_one_left (norm_nonneg _) hs)).trans (hΨ x y)
  convert hΦ.sumElim hΨs using 1
  ext k
  cases k <;> rfl

/-- An interaction of finite range satisfies a decay bound for every stretched-exponential decay
function, with a strength that depends only on its constants. -/
theorem IsUniformlyLocal.hasDecayBound {R vR kg : ℕ} {b₀ Kg c α : ℝ}
    (hΦ : IsUniformlyLocal G Φ R vR b₀ Kg kg) (hc : 0 ≤ c) (hα : 0 ≤ α) (k : ℕ) :
    HasDecayBound G T (fun i ↦ ‖Φ.term i‖) (stretchedDecayFunction c α k)
      (|b₀| * (Real.exp (c * (R : ℝ) ^ α) * ((R : ℝ) + 1) ^ k)) := by
  intro x y
  have hF := stretchedDecayFunction_nonneg c α k (G.edist x y)
  by_cases h : ∃ i, x ∈ T i ∧ y ∈ T i
  · obtain ⟨i, hx, hy⟩ := h
    have hd := hΦ.edist_le i x hx y hy
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hd)
    have hnR : n ≤ R := by rw [← hn] at hd; exact_mod_cast hd
    have h1 : 1 ≤ Real.exp (c * (R : ℝ) ^ α) * ((R : ℝ) + 1) ^ k *
        stretchedDecayFunction c α k (G.edist x y) := by
      rw [← hn, stretchedDecayFunction_natCast, Real.exp_neg, inv_eq_one_div, div_div, mul_one_div,
        le_div_iff₀ (by positivity), one_mul]
      gcongr
    calc _ ≤ ∑ i with x ∈ T i, ‖Φ.term i‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.monotone_filter_right _ fun _ _ h ↦ h.1) fun _ _ _ ↦ norm_nonneg _
      _ ≤ |b₀| * 1 := by rw [mul_one]; exact (hΦ.sum_norm_le x).trans (le_abs_self _)
      _ ≤ |b₀| * _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = _ := by ring
  · rw [Finset.sum_eq_zero fun i hi ↦ absurd ⟨i, (Finset.mem_filter.mp hi).2⟩ h]
    positivity

end Bounds

universe uV uX uk

/-- `2^α (c / 4) < c` for `0 < α ≤ 1`: the loss of rate that `exists_hasDecayBound_graphBall`
admits. -/
theorem two_rpow_mul_quarter_lt {c α : ℝ} (hc : 0 < c) (hα1 : α ≤ 1) :
    (2 : ℝ) ^ α * (c / 4) < c := by
  calc (2 : ℝ) ^ α * (c / 4) ≤ 2 * (c / 4) := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2)
    _ < c := by linarith

/-- **Decay bound of a perturbed interaction.** Let `Φ` be uniformly local and let `Ψ` have terms on
the balls `B_r(u)` of norm at most `J f r` with `J ≤ 1` and `f` of stretched-exponential decay. The
interactions `Φ + s Ψ`, `|s| ≤ 1`, have a stretched-exponential decay bound whose constants depend
on the parameters of `Φ` and `f` only. -/
theorem exists_hasDecayBound_append (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hf : HasStretchedRate f α) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ 1 → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) → ∀ s : ℝ, |s| ≤ 1 →
        HasDecayBound G (Sum.elim T fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))
          (fun k ↦ ‖(Φ.append (s • Ψ)).term k‖) (stretchedDecayFunction c α (kg + 2)) b := by
  obtain ⟨Cf, cf, hCf, hcf, hf⟩ := hf
  have hc4 : 0 ≤ cf / 4 := by positivity
  obtain ⟨C, hC, h⟩ := exists_hasDecayBound_graphBall.{uV} Kg kg hCf hα hα1 hc4
    (two_rpow_mul_quarter_lt hcf hα1)
  refine ⟨|b₀| * (Real.exp (cf / 4 * (R : ℝ) ^ α) * ((R : ℝ) + 1) ^ (kg + 2)) + C, cf / 4,
    by positivity, by positivity, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ N Ψ J hJ hJ1 hΨ s hs
  refine (hΦ.hasDecayBound hc4 hα.le _).append_smul ?_ hs
  have hΨd := h G hΦ.card_sphere_le 1 zero_le_one N (fun k ↦ ‖Ψ.term k‖) fun k ↦
    calc ‖Ψ.term k‖ ≤ J * f k.2 := hΨ k
      _ ≤ J * (Cf * Real.exp (-(cf * ((k.2 : ℕ) : ℝ) ^ α))) := by
          gcongr
          exact (le_abs_self _).trans (hf k.2)
      _ ≤ _ := by gcongr
  rwa [mul_one] at hΨd

/-- **Decay bounds of an interaction with a perturbation of rapid decay.** Let `Φ` be uniformly
local and let `Ψ` have terms on the balls `B_r(u)` of norm at most `J f r` with `J ≤ 1` and `f` of
rapid decay. The interactions `Φ + s Ψ`, `|s| ≤ 1`, have a decay bound for every power of the
distance, with constants that depend on the parameters of `Φ` and on `f` only. -/
theorem exists_hasDecayBound_append_of_hasRapidDecay (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ}
    (hf : HasRapidDecay f) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ B : ℕ → ℝ,
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ 1 → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) → ∀ s : ℝ, |s| ≤ 1 → ∀ q : ℕ,
        HasDecayBound G (Sum.elim T fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))
          (fun k ↦ ‖(Φ.append (s • Ψ)).term k‖) (stretchedDecayFunction 0 1 q) (B q) := by
  choose C hC h using fun q ↦
    exists_hasDecayBound_graphBall_of_hasRapidDecay.{uV} Kg kg q hf hf0
  refine ⟨fun q ↦ |b₀| * (Real.exp (0 * (R : ℝ) ^ (1 : ℝ)) * ((R : ℝ) + 1) ^ q) + C q, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ N Ψ J hJ hJ1 hΨ s hs q
  refine (hΦ.hasDecayBound le_rfl zero_le_one _).append_smul ?_ hs
  have hΨd := h q G hΦ.card_sphere_le 1 zero_le_one N (fun k ↦ ‖Ψ.term k‖) fun k ↦
    (hΨ k).trans (mul_le_mul_of_nonneg_right hJ1 (hf0 _))
  rwa [mul_one] at hΨd

end ManyBody
