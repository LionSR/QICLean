/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.VectorVariance
public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator
import QICLean.ManyBody.Hamiltonian.SpectralFlow.GroundProjection
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Locality
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Projection

/-!
# Local charge fluctuations in a unique gapped ground state

The charge `Q` of a region of a system with a charge-conserving Hamiltonian `H` changes in time only
through the terms of `H` that cross the boundary of the region. In a unique ground state with a
spectral gap, the operator `K = D(H, -i [H, Q])`, with `D(H, ·)` the generator of the spectral flow,
has the same fluctuations as `Q`: the ground state is an eigenvector of `Q - K`. The operator `K` is
a sum over the crossing terms of operators localized near them.

## Main definitions

* `ManyBody.chargeCurrent` — the charge current `-i [Φ_i, Q]` of a term of the interaction.
* `ManyBody.localFluctuation` — the operator `K` of a family of terms, cut off at a distance.

## Main results

* `ManyBody.exists_apply_eq_smul_of_commute` — a unique ground state is an eigenvector of every
  conserved quantity.
* `ManyBody.exists_apply_sub_spectralFlowGenerator_eq_smul` — the ground state is an eigenvector of
  `Q - D(H, -i [H, Q])`.
* `ManyBody.exists_norm_spectralFlowGenerator_sub_localFluctuation_le` — the generator of the charge
  is close to a sum of local fluctuation operators.
* `ManyBody.exists_vectorVariance_sub_localFluctuation_le` — local charge fluctuations.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: case of gapped` and
  Proposition `prop:Ks`.
-/

@[expose] public section

open Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} {δ E : ℝ}

/-- **Conserved quantities of a unique ground state.** A matrix commuting with `H` has the vector
spanning the ground space of `H` as an eigenvector. -/
theorem exists_apply_eq_smul_of_commute {H A : Matrix n n ℂ} (hA : Commute A H)
    {Ω : EuclideanSpace ℂ n} (hline : groundSpace H E = Submodule.span ℂ {Ω}) :
    ∃ a : ℂ, toEuclideanCLM (𝕜 := ℂ) A Ω = a • Ω := by
  have h : WithLp.toLp 2 (A *ᵥ WithLp.ofLp Ω) ∈ groundSpace H E := by
    rw [mem_groundSpace_iff_mulVec, WithLp.ofLp_toLp, mulVec_mulVec, ← hA.eq, ← mulVec_mulVec,
      mulVec_eq_of_groundSpace_eq_span hline, mulVec_smul]
  rw [hline] at h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  exact ⟨a, by rw [ha]; rfl⟩

/-- The part of a Hermitian operator that is not resolved by the commutator with a gapped `H` has
the unique ground state as an eigenvector: `(Q - D(H, -i [H, Q])) Ω` is a multiple of `Ω`. Bachmann,
Bols, De Roeck and Fraas, arXiv:1810.07351, proof of Proposition `prop:Ks`. -/
theorem exists_apply_sub_spectralFlowGenerator_eq_smul (hp : 1 ≤ p) (hδ : 0 < δ)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (hgap : IsGapped H E δ) {Ω : EuclideanSpace ℂ n}
    (hline : groundSpace H E = Submodule.span ℂ {Ω}) (Q : Matrix n n ℂ) :
    ∃ a : ℂ, toEuclideanCLM (𝕜 := ℂ)
      (Q - spectralFlowGenerator p δ H (-Complex.I • (H * Q - Q * H))) Ω = a • Ω := by
  have h1 : Q - spectralFlowGenerator p δ H (-Complex.I • (H * Q - Q * H)) =
      filterIntegral p δ H Q := by
    rw [spectralFlowGenerator_smul, spectralFlowGenerator_commutator hp hδ hH, smul_smul,
      neg_mul, Complex.I_mul_I, neg_neg, one_smul, sub_sub_cancel]
  rw [h1]
  have h2 := (groundProjection_mulVec_eq_self_iff hH (v := WithLp.ofLp Ω)).mpr
    (hline ▸ Submodule.mem_span_singleton_self Ω)
  have h3 := (commute_filterIntegral hp hδ hH (isSpectralPatch_groundProjection hH hgap) Q).eq
  have h4 : WithLp.toLp 2 (filterIntegral p δ H Q *ᵥ WithLp.ofLp Ω) ∈ groundSpace H E := by
    refine (groundProjection_mulVec_eq_self_iff hH).mp ?_
    rw [mulVec_mulVec, ← h3, ← mulVec_mulVec, h2]
  rw [hline] at h4
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h4
  exact ⟨a, by rw [ha]; rfl⟩

end Matrices

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} {T : ι → Finset V}

/-- **The charge current** `-i [Φ_i, Q_Γ]` of the term `Φ_i` of an interaction out of the region
`Γ`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: case of gapped`, where
`J_±` are the sums of these operators over the terms at the two boundaries of `Γ`. -/
noncomputable def chargeCurrent (Φ : Interaction X T) (q : V → Matrix (Config X) (Config X) ℂ)
    (Γ : Finset V) (i : ι) : Matrix (Config X) (Config X) ℂ :=
  -Complex.I • (Φ.term i * regionCharge q Γ - regionCharge q Γ * Φ.term i)

section Current

variable {Φ : Interaction X T} {q : V → Matrix (Config X) (Config X) ℂ} {Γ : Finset V}

theorem isHermitian_chargeCurrent (hΦ : ∀ i, (Φ.term i).IsHermitian) (hq : IsOnSiteCharge q)
    (Γ : Finset V) (i : ι) : (chargeCurrent Φ q Γ i).IsHermitian := by
  have hQ := hq.isHermitian_regionCharge Γ
  rw [chargeCurrent, IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, (hΦ i).eq, hQ.eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    ← neg_sub, smul_neg, neg_smul]

/-- Only the charge on the support of the term contributes to its current. -/
theorem chargeCurrent_eq_inter (hq : IsOnSiteCharge q) (Γ : Finset V) (i : ι) :
    chargeCurrent Φ q Γ i = chargeCurrent Φ q (Γ ∩ T i) i := by
  have h1 : regionCharge q Γ = regionCharge q (Γ ∩ T i) + regionCharge q (Γ \ T i) := by
    rw [← regionCharge_union _ (Finset.disjoint_sdiff_inter Γ (T i)).symm, Finset.union_comm,
      Finset.sdiff_union_inter]
  have h2 := (commute_of_mem_supportedOperators_of_disjoint (Φ.mem i)
    (hq.regionCharge_mem (Γ \ T i)) Finset.disjoint_sdiff).eq
  rw [chargeCurrent, chargeCurrent, h1, mul_add, add_mul, h2, add_sub_add_right_eq_sub]

/-- The current of a term is supported on the support of the term. -/
theorem chargeCurrent_mem (hq : IsOnSiteCharge q) (Γ : Finset V) (i : ι) :
    chargeCurrent Φ q Γ i ∈ supportedOperators X (T i) := by
  have hQ := supportedOperators_mono Finset.inter_subset_right (hq.regionCharge_mem (Γ ∩ T i))
  rw [chargeCurrent_eq_inter hq]
  exact SMulMemClass.smul_mem _ (sub_mem (mul_mem (Φ.mem i) hQ) (mul_mem hQ (Φ.mem i)))

/-- The norm of a region's charge is at most the number of sites times the bound at one site. -/
theorem norm_regionCharge_le {m : ℝ} (hm : ∀ v, ‖q v‖ ≤ m) (D : Finset V) :
    ‖regionCharge q D‖ ≤ D.card * m := by
  refine (norm_sum_le_of_le D fun v _ ↦ hm v).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The norm of the current of a term on at most `v_R` sites is at most `2 v_R m ‖Φ_i‖`. -/
theorem norm_chargeCurrent_le (hq : IsOnSiteCharge q) {m : ℝ} (hm : ∀ v, ‖q v‖ ≤ m) (hm0 : 0 ≤ m)
    {vR : ℕ} {i : ι} (hT : (T i).card ≤ vR) (Γ : Finset V) :
    ‖chargeCurrent Φ q Γ i‖ ≤ 2 * vR * m * ‖Φ.term i‖ := by
  have h1 : ‖regionCharge q (Γ ∩ T i)‖ ≤ vR * m := by
    refine (norm_regionCharge_le hm _).trans ?_
    gcongr
    exact (Finset.card_le_card Finset.inter_subset_right).trans hT
  rw [chargeCurrent_eq_inter hq, chargeCurrent, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (Φ.term i))]

/-- The current of a term inside the region or outside it vanishes when the term conserves the
total charge. -/
theorem chargeCurrent_eq_zero (hq : IsOnSiteCharge q) {i : ι}
    (hcons : Commute (Φ.term i) (regionCharge q Finset.univ))
    (hT : T i ⊆ Γ ∨ Disjoint (T i) Γ) : chargeCurrent Φ q Γ i = 0 := by
  have hzero {D : Finset V} (h : Commute (Φ.term i) (regionCharge q D)) :
      chargeCurrent Φ q D i = 0 := by rw [chargeCurrent, h.eq, sub_self, smul_zero]
  rcases hT with hT | hT
  · rw [chargeCurrent_eq_inter hq, Finset.inter_eq_right.mpr hT,
      ← Finset.univ_inter (T i), ← chargeCurrent_eq_inter hq]
    exact hzero hcons
  · exact hzero (commute_of_mem_supportedOperators_of_disjoint (Φ.mem i) (hq.regionCharge_mem Γ) hT)

variable [Fintype ι]

/-- The sum of the currents is `-i [H, Q_Γ]`. -/
theorem sum_chargeCurrent (Φ : Interaction X T) (q : V → Matrix (Config X) (Config X) ℂ)
    (Γ : Finset V) : ∑ i, chargeCurrent Φ q Γ i =
      -Complex.I • (Φ.hamiltonian * regionCharge q Γ - regionCharge q Γ * Φ.hamiltonian) := by
  simp only [chargeCurrent, LocalInteraction.hamiltonian, Finset.sum_mul, Finset.mul_sum,
    ← Finset.smul_sum, Finset.sum_sub_distrib]

end Current

variable [Fintype ι]

/-- **The local fluctuation operator.** The sum over a set `I` of terms of the operators
`D(H, -i [Φ_i, Q_Γ])`, each cut off at distance `l` from the support of its term; `D(H, ·)` is the
generator of the spectral flow with exponent `1` and gap `δ`. For the terms crossing one boundary of
`Γ` it is the operator `K_±` of Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, eq. `Ks`, with
the cutoff that makes it strictly local. -/
noncomputable def localFluctuation (G : SimpleGraph V) (Φ : Interaction X T)
    (q : V → Matrix (Config X) (Config X) ℂ) (Γ : Finset V) (δ : ℝ) (l : ℕ) (I : Finset ι) :
    Matrix (Config X) (Config X) ℂ :=
  ∑ i ∈ I, regionExpectation (graphNeighborhood G (T i) l)
    (spectralFlowGenerator 1 δ Φ.hamiltonian (chargeCurrent Φ q Γ i))

section LocalFluctuation

variable {G : SimpleGraph V} {Φ : Interaction X T} {q : V → Matrix (Config X) (Config X) ℂ}
  {Γ : Finset V} {δ : ℝ} {l : ℕ} {I : Finset ι}

theorem isHermitian_localFluctuation (hΦ : ∀ i, (Φ.term i).IsHermitian) (hq : IsOnSiteCharge q) :
    (localFluctuation G Φ q Γ δ l I).IsHermitian :=
  isSelfAdjoint_sum _ fun i _ ↦ isHermitian_regionExpectation
    (isHermitian_spectralFlowGenerator 1 δ (Φ.isHermitian_hamiltonian hΦ)
      (isHermitian_chargeCurrent hΦ hq Γ i))

/-- The local fluctuation operator of terms supported on `B` is supported near `B`. -/
theorem localFluctuation_mem {B : Finset V} (hI : ∀ i ∈ I, T i ⊆ B) :
    localFluctuation G Φ q Γ δ l I ∈ supportedOperators X (graphNeighborhood G B l) :=
  sum_mem fun i hi ↦ supportedOperators_mono
    (Finset.biUnion_subset_biUnion_of_subset_left _ (hI i hi))
    (regionExpectation_mem_supportedOperators _ _)

end LocalFluctuation

/-- The norms of the terms of a uniformly local interaction sum to at most `b₀ |V|`. -/
theorem IsUniformlyLocal.sum_norm_term_le {G : SimpleGraph V} {Φ : Interaction X T} {R vR : ℕ}
    {b₀ Kg : ℝ} {kg : ℕ} (hΦ : IsUniformlyLocal G Φ R vR b₀ Kg kg) :
    ∑ i, ‖Φ.term i‖ ≤ b₀ * Fintype.card V := by
  calc ∑ i, ‖Φ.term i‖ ≤ ∑ i, ∑ x ∈ T i, ‖Φ.term i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact le_mul_of_one_le_left (norm_nonneg _)
          (by exact_mod_cast Finset.card_pos.mpr (hΦ.nonempty i))
    _ = ∑ x, ∑ i with x ∈ T i, ‖Φ.term i‖ := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ ∑ _x : V, b₀ := Finset.sum_le_sum fun x _ ↦ hΦ.sum_norm_le x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

universe uV uX uk

/-- **Local charge fluctuations.** For a gap parameter `δ`, the constants of a uniformly local
interaction and a bound `m` on the on-site charges there are `C, c > 0` with the following property.
Let `H` be the Hamiltonian of such an interaction with Hermitian terms, each conserving the total
charge. Let `Γ` be a region and `I₁`, `I₂` disjoint sets of terms such that every other term is
supported inside `Γ` or outside `Γ`. For every cutoff `l` the local fluctuation operators `K₁`, `K₂`
of `I₁` and `I₂` have norm at most `C |V|`, and `K₁ + K₂` is within `C |V| e^{-c √l}` of the
spectral flow generator `D(H, -i [H, Q_Γ])`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351,
Section `sec: case of gapped`. -/
theorem exists_norm_spectralFlowGenerator_sub_localFluctuation_le {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ Kg m : ℝ) (kg : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] [DecidableEq ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : Interaction X T}
      {q : V → Matrix (Config X) (Config X) ℂ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) → ∀ (Γ : Finset V) (l : ℕ),
      (∀ I : Finset ι, ‖localFluctuation G Φ q Γ δ l I‖ ≤ C * Fintype.card V) ∧
      ∀ {I₁ I₂ : Finset ι}, Disjoint I₁ I₂ →
        (∀ i, i ∉ I₁ → i ∉ I₂ → T i ⊆ Γ ∨ Disjoint (T i) Γ) →
        ‖spectralFlowGenerator 1 δ Φ.hamiltonian (-Complex.I •
          (Φ.hamiltonian * regionCharge q Γ - regionCharge q Γ * Φ.hamiltonian)) -
          (localFluctuation G Φ q Γ δ l I₁ + localFluctuation G Φ q Γ δ l I₂)‖ ≤
          C * Fintype.card V * Real.exp (-(c * √l)) := by
  obtain ⟨C₀, c, hC₀, hc, hloc⟩ :=
    exists_norm_spectralFlowGenerator_sub_graphNeighborhood_le.{uV, uX, uk} le_rfl hδ R vR b₀ Kg kg
  set W : ℝ := ∫ t, |spectralFlowKernel 1 δ t| with hW
  have hW0 : 0 ≤ W := MeasureTheory.integral_nonneg fun t ↦ abs_nonneg _
  set B : ℝ := 2 * vR * |m| * |b₀| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B * W + B * C₀ + 1, c, by positivity, hc, ?_⟩
  intro V _ _ X _ _ ι _ _ T G Φ q hΦ hHerm hq hm hcons Γ l
  have hH := Φ.isHermitian_hamiltonian hHerm
  have hcur (i : ι) : ‖chargeCurrent Φ q Γ i‖ ≤ 2 * vR * |m| * ‖Φ.term i‖ :=
    norm_chargeCurrent_le hq (fun v ↦ (hm v).trans (le_abs_self m)) (abs_nonneg m) (hΦ.card_le i) Γ
  have hsum (I : Finset ι) : ∑ i ∈ I, ‖chargeCurrent Φ q Γ i‖ ≤ B * Fintype.card V := by
    calc ∑ i ∈ I, ‖chargeCurrent Φ q Γ i‖ ≤ ∑ i, 2 * vR * |m| * ‖Φ.term i‖ :=
          (Finset.sum_le_univ_sum_of_nonneg fun i ↦ norm_nonneg _).trans
            (Finset.sum_le_sum fun i _ ↦ hcur i)
      _ = 2 * vR * |m| * ∑ i, ‖Φ.term i‖ := by rw [Finset.mul_sum]
      _ ≤ 2 * vR * |m| * (|b₀| * Fintype.card V) := by
          gcongr
          exact hΦ.sum_norm_term_le.trans (by gcongr; exact le_abs_self b₀)
      _ = _ := by rw [hB]; ring
  refine ⟨fun I ↦ ?_, ?_⟩
  · calc ‖localFluctuation G Φ q Γ δ l I‖ ≤ ∑ i ∈ I, W * ‖chargeCurrent Φ q Γ i‖ :=
          norm_sum_le_of_le _ fun i _ ↦ (norm_regionExpectation_le _).trans
            (norm_spectralFlowGenerator_le le_rfl hδ hH _)
      _ = W * ∑ i ∈ I, ‖chargeCurrent Φ q Γ i‖ := by rw [Finset.mul_sum]
      _ ≤ W * (B * Fintype.card V) := by gcongr; exact hsum I
      _ ≤ (B * W + B * C₀ + 1) * Fintype.card V := by
          have : 0 ≤ (B * C₀ + 1) * (Fintype.card V : ℝ) := by positivity
          linarith
  · intro I₁ I₂ hI hcross
    -- the generator is a sum over the crossing terms
    have hgen : spectralFlowGenerator 1 δ Φ.hamiltonian (-Complex.I •
        (Φ.hamiltonian * regionCharge q Γ - regionCharge q Γ * Φ.hamiltonian)) =
        ∑ i ∈ I₁ ∪ I₂, spectralFlowGenerator 1 δ Φ.hamiltonian (chargeCurrent Φ q Γ i) := by
      rw [← sum_chargeCurrent, ← spectralFlowGenerator_sum le_rfl hδ hH]
      congr 1
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      rw [Finset.mem_union, not_or] at hi
      exact chargeCurrent_eq_zero hq (hcons i) (hcross i hi.1 hi.2)
    rw [hgen, localFluctuation, localFluctuation, ← Finset.sum_union hI, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ I₁ ∪ I₂, ‖chargeCurrent Φ q Γ i‖ * (C₀ * Real.exp (-(c * √l))) := by
          refine norm_sum_le_of_le _ fun i _ ↦ ?_
          have h := hloc G Φ hΦ hHerm (T i) (hΦ.card_le i) _ (chargeCurrent_mem (Φ := Φ) hq Γ i) l
          rw [show ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
          exact h
      _ = (∑ i ∈ I₁ ∪ I₂, ‖chargeCurrent Φ q Γ i‖) * (C₀ * Real.exp (-(c * √l))) := by
          rw [Finset.sum_mul]
      _ ≤ B * Fintype.card V * (C₀ * Real.exp (-(c * √l))) := by gcongr; exact hsum _
      _ ≤ _ := by
          have : 0 ≤ (B * W + 1) * (Fintype.card V : ℝ) * Real.exp (-(c * √l)) := by positivity
          linarith

/-- **Local charge fluctuations in a unique gapped ground state.** For a gap `δ`, the constants of a
uniformly local interaction and a bound `m` on the on-site charges there are `C, c > 0` with the
following property. Let `H` be the Hamiltonian of such an interaction with Hermitian terms, each
conserving the total charge, and let `H` have a unique ground state `Ω` with a gap at least `δ`. Let
`Γ` be a region and `I₁`, `I₂` disjoint sets of terms such that every other term is supported
inside `Γ` or outside `Γ`. For every cutoff `l` the local fluctuation operators `K₁`, `K₂` of `I₁`
and `I₂` have norm at most `C |V|`, and the variance of `Q_Γ - K₁ - K₂` in `Ω` is at most
`(C |V| e^{-c √l})²`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Proposition
`prop:Ks`. -/
theorem exists_vectorVariance_sub_localFluctuation_le {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ Kg m : ℝ) (kg : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] [DecidableEq ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : Interaction X T}
      {q : V → Matrix (Config X) (Config X) ℂ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) → ∀ (Γ : Finset V) (l : ℕ),
      (∀ I : Finset ι, ‖localFluctuation G Φ q Γ δ l I‖ ≤ C * Fintype.card V) ∧
      ∀ {E : ℝ} {Ω : EuclideanSpace ℂ (Config X)}, ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
        groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
        ∀ {I₁ I₂ : Finset ι}, Disjoint I₁ I₂ →
          (∀ i, i ∉ I₁ → i ∉ I₂ → T i ⊆ Γ ∨ Disjoint (T i) Γ) →
          vectorVariance Ω (regionCharge q Γ - localFluctuation G Φ q Γ δ l I₁ -
              localFluctuation G Φ q Γ δ l I₂) ≤
            (C * Fintype.card V * Real.exp (-(c * √l))) ^ 2 := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    exists_norm_spectralFlowGenerator_sub_localFluctuation_le.{uV, uX, uk} hδ R vR b₀ Kg m kg
  refine ⟨C, c, hC, hc, ?_⟩
  intro V _ _ X _ _ ι _ _ T G Φ q hΦ hHerm hq hm hcons Γ l
  obtain ⟨hn, hd⟩ := h hΦ hHerm hq hm hcons Γ l
  refine ⟨hn, ?_⟩
  intro E Ω hΩ hgap hline I₁ I₂ hI hcross
  have hdiff := hd hI hcross
  obtain ⟨a, ha⟩ := exists_apply_sub_spectralFlowGenerator_eq_smul le_rfl hδ
    (Φ.isHermitian_hamiltonian hHerm) hgap hline (regionCharge q Γ)
  refine (vectorVariance_le hΩ _ a).trans ?_
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [← ha, ← _root_.sub_apply, ← map_sub]
  refine ((toEuclideanCLM (𝕜 := ℂ) _).le_opNorm Ω).trans ?_
  rw [hΩ, mul_one]
  refine le_of_eq_of_le (congrArg norm ?_) hdiff
  refine congrArg (toEuclideanCLM (𝕜 := ℂ)) ?_
  abel

end ManyBody
