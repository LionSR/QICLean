/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CollarFluctuation

/-!
# Two neutral boundary corrections from global conservation

The symmetry average restores termwise conservation without changing
the Hamiltonian, supports, or increasing the site moment. The two
boundary regions can overlap. The strength budget is shared across
the two corrections.
-/

@[expose] public section

open Matrix Real Telegraph SineStrip
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {Γ D : Finset V}
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T} {i : ι}
  {m : ℝ} {c : V → ℂ} {z : ι → ℂ} {w : ι → ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

variable [Fintype ι] {I I₁ I₂ : Finset ι} {G : SimpleGraph V} {W : ℕ → ℝ}
  {l : ℕ} {v M L r κ δ E τ : ℝ} {μ : Window τ}
  {U : ι → Finset V} {P : Matrix (Config X) (Config X) ℂ}

variable {B₁ B₂ : Finset V} {K K₁ K₂ : Matrix (Config X) (Config X) ℂ}

/-- A self-adjoint local operator commuting with the total charge. -/
structure IsNeutralOn (q : V → Op) (D : Finset V) (K : Op) : Prop where
  /-- Locality is exact. -/
  mem : K ∈ supportedOperators X D
  /-- A correction can be used as a generator. -/
  isHermitian : K.IsHermitian
  /-- The correction preserves the total charge. -/
  commute : Commute K (regionCharge q Finset.univ)

theorem HasSiteMoment.symmetrize (h : HasSiteMoment G T Φ.multiWeight W M)
    (hW : IsRadialWeight W) (s : Set Op) :
    HasSiteMoment G T (Interaction.multiWeight (Φ.symmetrize s)) W M := by
  refine h.mono (fun _ ↦ (hW.pos _).le) fun i ↦ ?_
  unfold Interaction.multiWeight
  split
  · exact Φ.norm_symmetrize_le _ i
  exact le_rfl

omit [Fintype V] [DecidableEq V] [Fintype ι] in
private theorem split_cover [Finite ι] (T : ι → Finset V)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    ∃ I₁ I₂ : Finset ι, Disjoint I₁ I₂ ∧ (∀ i ∈ I₁, T i ⊆ B₁) ∧
      (∀ i ∈ I₂, T i ⊆ B₂) ∧ (∀ i, i ∉ I₁ → i ∉ I₂ → T i ⊆ Γ ∨ Disjoint (T i) Γ) := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨Finset.univ.filter (fun i ↦ T i ⊆ B₁),
    Finset.univ.filter (fun i ↦ T i ⊆ B₂ ∧ ¬ T i ⊆ B₁),
    Finset.disjoint_filter.mpr (fun _ _ h h' ↦ h'.2 h),
    fun i hi ↦ (Finset.mem_filter.mp hi).2, fun i hi ↦ (Finset.mem_filter.mp hi).2.1, ?_⟩
  intro i hi hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hi hj
  rcases hgeo i with h | h | h | h
  exacts [Or.inl h, Or.inr h, absurd h hi, absurd (hj h) hi]

namespace IsOnSiteObservable

/-- Joint budget for the norms of disjoint groups, even with overlapping supports. -/
theorem norm_add_norm_collarFluctuation_le
    (hq : IsOnSiteObservable q) (hc : ∀ i, Commute (Φ.term i) (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hw : ∀ i, ‖Φ.term i - z i • 1‖ ≤ w i)
    (hm₀ : 0 ≤ m) (hH : ∀ i, (Φ.term i).IsHermitian)
    (ht : μ.avg (fun t ↦ |t|) ≤ L) (Γ : Finset V) (U : ι → Finset V)
    (hI : Disjoint I₁ I₂) :
    ‖collarFluctuation Φ μ q Γ U I₁‖ + ‖collarFluctuation Φ μ q Γ U I₂‖ ≤
      L * (2 * m * cutMoment T Γ w 1) := by
  classical
  refine (add_le_add (norm_collarFluctuation_le hH) (norm_collarFluctuation_le hH)).trans ?_
  rw [← mul_add, ← Finset.sum_union hI]
  exact mul_le_mul ht (hq.sum_norm_chargeCurrent_le hc hm hw hm₀ _ _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ((μ.avg_nonneg fun _ _ ↦ abs_nonneg _).trans ht)

/-- **Two neutral corrections with only global conservation.** The error
is measured before projection on the left, so the correction also
preserves the original compression to the specified tolerance. -/
theorem exists_neutralCorrections_of_filter
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hw : ∀ i, ‖Φ.term i - z i • 1‖ ≤ w i)
    (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian) (hW : IsRadialWeight W)
    (hM : 0 ≤ M) (h : HasSiteMoment G T Φ.multiWeight W M) (hv : 0 < v) (hMv : 2 * M ≤ v)
    (hP : IsStarProjection P) (hr : 0 ≤ r)
    (hf : μ.HasFilterBounds Φ.hamiltonian P v L (r * W (l + 1)) r)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    ∃ K₁ K₂ : Op, IsNeutralOn q (graphNeighborhood G B₁ l) K₁ ∧
      IsNeutralOn q (graphNeighborhood G B₂ l) K₂ ∧
      ‖K₁‖ + ‖K₂‖ ≤ L * (2 * m * cutMoment T Γ w 1) ∧
      ‖(regionCharge q Γ - K₁ - K₂) * P - P * regionCharge q Γ * P‖ ≤
        r * (‖(1 - P) * regionCharge q Γ * P‖ +
          2 * m * cutMoment T Γ (fun i ↦ (T i).card * w i) 1 / v) := by
  classical
  let Ψ : Interaction X T := Φ.symmetrize {Φ.hamiltonian}
  have he : Ψ.hamiltonian = Φ.hamiltonian := Φ.hamiltonian_symmetrize _ rfl
  have hs : ∀ i, (Ψ.term i).IsHermitian := fun i ↦ Φ.isHermitian_symmetrize _ (hH i)
  have hb : ∀ i, ‖Ψ.term i - z i • 1‖ ≤ w i := fun i ↦
    (Φ.norm_symmetrize_sub_scalar_le _ i _).trans (hw i)
  have hc' : ∀ i, Commute (Ψ.term i) (regionCharge q Finset.univ) :=
    hq.commute_symmetrize_singleton hc
  have hf' : μ.HasFilterBounds Ψ.hamiltonian P v L (r * W (l + 1)) r := by rw [he]; exact hf
  let U := fun i ↦ graphNeighborhood G (T i) l
  let F := collarFluctuation Ψ μ q Γ U
  obtain ⟨I₁, I₂, hI, h₁, h₂, hx⟩ := split_cover T hgeo
  have hn (D : Finset V) (I : Finset ι) (hD : ∀ i ∈ I, T i ⊆ D) :
      IsNeutralOn q (graphNeighborhood G D l) (F I) :=
    ⟨hq.collarFluctuation_mem (fun _ _ ↦ subset_graphNeighborhood)
        (fun i hi ↦ graphNeighborhood_mono_left (hD i hi)),
      hq.isHermitian_collarFluctuation hs, hq.commute_collarFluctuation hc'⟩
  refine ⟨F I₁, F I₂, hn _ _ h₁, hn _ _ h₂, hq.norm_add_norm_collarFluctuation_le
    hc' hm hb hm₀ hs hf.duration Γ U hI, ?_⟩
  unfold F
  rw [sub_sub, ← collarFluctuation_union hI]
  exact hq.collarFluctuation_le hc' hm hb hm₀ hs hW hM (h.symmetrize hW _) hv hMv
    hP hr hf' (fun i hi ↦ hx i (fun h₁ ↦ hi (Finset.mem_union_left _ h₁))
      (fun h₂ ↦ hi (Finset.mem_union_right _ h₂))) (fun _ _ ↦ Finset.Subset.refl _)

/-- At any fraction `κ` of the analytic exponent, both norms remain bounded
by a surface sum independent of width, volume and local dimension. -/
theorem exists_neutralCorrections
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hw : ∀ i, ‖Φ.term i - z i • 1‖ ≤ w i)
    (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian) (hW : IsRadialWeight W)
    (hM : 0 ≤ M) (h : HasSiteMoment G T Φ.multiWeight W M) (hv : 0 < v) (hMv : 2 * M ≤ v)
    (hP : IsLowEnergyPatch Φ.hamiltonian P 0 δ) (hδ : 0 < δ)
    (hκ : 0 ≤ κ) (hκ' : κ < 1) (l : ℕ)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    ∃ K₁ K₂ : Op, IsNeutralOn q (graphNeighborhood G B₁ l) K₁ ∧
      IsNeutralOn q (graphNeighborhood G B₂ l) K₂ ∧
      ‖K₁‖ + ‖K₂‖ ≤ durationCost δ κ * (2 * m * cutMoment T Γ w 1) ∧
      ‖(regionCharge q Γ - K₁ - K₂) * P - P * regionCharge q Γ * P‖ ≤
        4 * (1 / W (l + 1)) ^ (κ * stripPower δ v) *
          (‖(1 - P) * regionCharge q Γ * P‖ +
            2 * m * cutMoment T Γ (fun i ↦ (T i).card * w i) 1 / v) := by
  obtain ⟨τ, -, μ, -, hf⟩ := hP.exists_rateFilter (Φ.isHermitian_hamiltonian hH)
    hδ hv.le hκ hκ' (hW.one_le (l + 1))
  have := hW.pos (l + 1)
  exact hq.exists_neutralCorrections_of_filter hc hm hw hm₀ hH hW hM h hv hMv
    hP.isStarProjection (by positivity) hf hgeo

end IsOnSiteObservable

end ManyBody
