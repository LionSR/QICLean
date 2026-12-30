/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.VectorVariance
public import QICLean.ManyBody.ChargeTransport.ContinuousSymmetry
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.LocalExpectation
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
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

variable {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} {ι : Type*} {T : ι → Finset V}

/-- **The charge current** `-i [Φ_i, Q_Γ]` of the term `Φ_i` of an interaction out of the region
`Γ`, where `Q` assigns to each region its charge: `regionCharge q` for on-site charges `q` and
`totalCharge q` for local charges `q_Z`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351,
Section `sec: case of gapped`, where `J_±` are the sums of these operators over the terms at the two
boundaries of `Γ`; arXiv:2001.06458, eq. `QbarP`, for the charges of Section `sec:charge`. -/
noncomputable def chargeCurrent (Φ : LocalInteraction 𝓡 T)
    (Q : Finset V → Matrix n n ℂ) (Γ : Finset V) (i : ι) : Matrix n n ℂ :=
  -Complex.I • (Φ.term i * Q Γ - Q Γ * Φ.term i)

section Current

variable {Φ : Interaction X T} {q : V → Matrix (Config X) (Config X) ℂ} {Γ : Finset V}

omit [Fintype V] [DecidableEq V] in
theorem isHermitian_chargeCurrent {Φ : LocalInteraction 𝓡 T} {Q : Finset V → Matrix n n ℂ}
    (hΦ : ∀ i, (Φ.term i).IsHermitian) (hQ : (Q Γ).IsHermitian)
    (i : ι) : (chargeCurrent Φ Q Γ i).IsHermitian := by
  rw [chargeCurrent, IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, (hΦ i).eq, hQ.eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    ← neg_sub, smul_neg, neg_smul]

/-- Only the charge on the support of the term contributes to its current. -/
theorem IsOnSiteObservable.chargeCurrent_eq_inter (hq : IsOnSiteObservable q)
    (Γ : Finset V) (i : ι) :
    chargeCurrent Φ (regionCharge q) Γ i = chargeCurrent Φ (regionCharge q) (Γ ∩ T i) i := by
  have h1 : regionCharge q Γ = regionCharge q (Γ ∩ T i) + regionCharge q (Γ \ T i) := by
    rw [← regionCharge_union _ (Finset.disjoint_sdiff_inter Γ (T i)).symm, Finset.union_comm,
      Finset.sdiff_union_inter]
  have h2 := (commute_of_mem_supportedOperators_of_disjoint (Φ.mem i)
    (hq.regionCharge_mem (Γ \ T i)) Finset.disjoint_sdiff).eq
  rw [chargeCurrent, chargeCurrent, h1, mul_add, add_mul, h2, add_sub_add_right_eq_sub]

theorem chargeCurrent_eq_inter (hq : IsOnSiteCharge q) (Γ : Finset V) (i : ι) :
    chargeCurrent Φ (regionCharge q) Γ i = chargeCurrent Φ (regionCharge q) (Γ ∩ T i) i :=
  hq.observable.chargeCurrent_eq_inter Γ i

/-- The current of a term is supported on the support of the term. -/
theorem IsOnSiteObservable.chargeCurrent_mem (hq : IsOnSiteObservable q) (Γ : Finset V) (i : ι) :
    chargeCurrent Φ (regionCharge q) Γ i ∈ supportedOperators X (T i) := by
  have hQ := supportedOperators_mono Finset.inter_subset_right (hq.regionCharge_mem (Γ ∩ T i))
  rw [hq.chargeCurrent_eq_inter]
  exact SMulMemClass.smul_mem _ (sub_mem (mul_mem (Φ.mem i) hQ) (mul_mem hQ (Φ.mem i)))

theorem chargeCurrent_mem (hq : IsOnSiteCharge q) (Γ : Finset V) (i : ι) :
    chargeCurrent Φ (regionCharge q) Γ i ∈ supportedOperators X (T i) :=
  hq.observable.chargeCurrent_mem Γ i

/-- The norm of a region's charge is at most the number of sites times the bound at one site. -/
theorem norm_regionCharge_le {m : ℝ} (hm : ∀ v, ‖q v‖ ≤ m) (D : Finset V) :
    ‖regionCharge q D‖ ≤ D.card * m := by
  refine (norm_sum_le_of_le D fun v _ ↦ hm v).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The norm of the current of a term on at most `v_R` sites is at most `2 v_R m ‖Φ_i‖`. -/
theorem norm_chargeCurrent_le (hq : IsOnSiteCharge q) {m : ℝ} (hm : ∀ v, ‖q v‖ ≤ m) (hm0 : 0 ≤ m)
    {vR : ℕ} {i : ι} (hT : (T i).card ≤ vR) (Γ : Finset V) :
    ‖chargeCurrent Φ (regionCharge q) Γ i‖ ≤ 2 * vR * m * ‖Φ.term i‖ := by
  have h1 : ‖regionCharge q (Γ ∩ T i)‖ ≤ vR * m := by
    refine (norm_regionCharge_le hm _).trans ?_
    gcongr
    exact (Finset.card_le_card Finset.inter_subset_right).trans hT
  rw [chargeCurrent_eq_inter hq, chargeCurrent, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (Φ.term i))]

/-- The current of a term inside the region or outside it vanishes when the term conserves the
total charge. -/
theorem IsOnSiteObservable.chargeCurrent_eq_zero (hq : IsOnSiteObservable q) {i : ι}
    (hcons : Commute (Φ.term i) (regionCharge q Finset.univ))
    (hT : T i ⊆ Γ ∨ Disjoint (T i) Γ) : chargeCurrent Φ (regionCharge q) Γ i = 0 := by
  have hzero {D : Finset V} (h : Commute (Φ.term i) (regionCharge q D)) :
      chargeCurrent Φ (regionCharge q) D i = 0 := by rw [chargeCurrent, h.eq, sub_self, smul_zero]
  rcases hT with hT | hT
  · rw [hq.chargeCurrent_eq_inter, Finset.inter_eq_right.mpr hT,
      ← Finset.univ_inter (T i), ← hq.chargeCurrent_eq_inter]
    exact hzero hcons
  · exact hzero (commute_of_mem_supportedOperators_of_disjoint (Φ.mem i) (hq.regionCharge_mem Γ) hT)

theorem chargeCurrent_eq_zero (hq : IsOnSiteCharge q) {i : ι}
    (hcons : Commute (Φ.term i) (regionCharge q Finset.univ))
    (hT : T i ⊆ Γ ∨ Disjoint (T i) Γ) : chargeCurrent Φ (regionCharge q) Γ i = 0 :=
  hq.observable.chargeCurrent_eq_zero hcons hT

end Current

section RangeCurrent

/-! ### The current of a local charge of finite range -/

variable [IsLocalNet 𝓡] {Φ : LocalInteraction 𝓡 T} {q : Finset V → Matrix n n ℂ} {Γ : Finset V}
  {G : SimpleGraph V} {Rq : ℕ}

omit [Fintype V] in
/-- Only the charges `q_Z` meeting the support of a term contribute to its current. -/
theorem chargeCurrent_totalCharge_eq_sum (hq : IsLocalCharge 𝓡 q)
    (Γ : Finset V) (i : ι) : chargeCurrent Φ (totalCharge q) Γ i =
      -Complex.I • ∑ Z ∈ Γ.powerset with ¬Disjoint (T i) Z, (Φ.term i * q Z - q Z * Φ.term i) := by
  rw [chargeCurrent, totalCharge, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_filter_of_ne (p := fun Z ↦ ¬Disjoint (T i) Z) fun Z _ h hZ ↦ h ?_]
  rw [(IsLocalNet.commute_of_disjoint hZ (Φ.mem i) (hq.mem Z)).eq, sub_self]

/-- **The current of a charge of range `R`** is supported on the `R`-neighbourhood of the support
of the term. -/
theorem chargeCurrent_totalCharge_mem (hq : IsLocalCharge 𝓡 q)
    (hqR : HasChargeRange G q Rq) (Γ : Finset V) (i : ι) :
    chargeCurrent Φ (totalCharge q) Γ i ∈ 𝓡 (graphNeighborhood G (T i) Rq) := by
  rw [chargeCurrent_totalCharge_eq_sum hq]
  refine SMulMemClass.smul_mem _ (sum_mem fun Z hZ ↦ ?_)
  by_cases h0 : q Z = 0
  · rw [h0, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
    exact zero_mem _
  have hS := IsLocalNet.mono (region := 𝓡) (hqR.subset_graphNeighborhood h0
    fun h ↦ (Finset.mem_filter.mp hZ).2 h.symm) (hq.mem Z)
  have hT := IsLocalNet.mono (region := 𝓡) (subset_graphNeighborhood (G := G) (l := Rq)) (Φ.mem i)
  exact sub_mem (mul_mem hT hS) (mul_mem hS hT)

/-- The current of a charge of range `R`, with terms of norm at most `m`, has norm at most
`2^{N + 1} m ‖Φ_i‖`, where `N` is the number of sites of the `R`-neighbourhood of the term. -/
theorem norm_chargeCurrent_totalCharge_le (hq : IsLocalCharge 𝓡 q)
    (hqR : HasChargeRange G q Rq) {m : ℝ} (hm : ∀ Z, ‖q Z‖ ≤ m) (Γ : Finset V) (i : ι) :
    ‖chargeCurrent Φ (totalCharge q) Γ i‖ ≤
      2 * 2 ^ (graphNeighborhood G (T i) Rq).card * m * ‖Φ.term i‖ := by
  set N := graphNeighborhood G (T i) Rq
  set f : Finset V → ℝ := fun Z ↦ ‖Φ.term i * q Z - q Z * Φ.term i‖
  have hf (Z : Finset V) : f Z ≤ 2 * m * ‖Φ.term i‖ :=
    (_root_.norm_commutator_le _ _).trans (by gcongr; exact hm Z)
  rw [chargeCurrent_totalCharge_eq_sum hq, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ Z ∈ Γ.powerset with ¬Disjoint (T i) Z, f Z
      = ∑ Z ∈ (Γ.powerset.filter fun Z ↦ ¬Disjoint (T i) Z) with q Z ≠ 0, f Z := by
        exact (Finset.sum_filter_of_ne (p := fun Z ↦ q Z ≠ 0) fun Z _ h h0 ↦
          h (by simp [f, h0])).symm
    _ ≤ ∑ Z ∈ N.powerset, f Z := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun Z hZ ↦ ?_) fun Z _ _ ↦ norm_nonneg _
        rw [Finset.mem_filter, Finset.mem_filter] at hZ
        exact Finset.mem_powerset.mpr
          (hqR.subset_graphNeighborhood hZ.2 fun h ↦ hZ.1.2 h.symm)
    _ ≤ ∑ _Z ∈ N.powerset, 2 * m * ‖Φ.term i‖ := Finset.sum_le_sum fun Z _ ↦ hf Z
    _ = _ := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring

omit [Fintype V] [DecidableEq V] in
/-- The current of a term outside the region vanishes. -/
theorem chargeCurrent_totalCharge_eq_zero_of_disjoint (hq : IsLocalCharge 𝓡 q)
    {i : ι} (hT : Disjoint (T i) Γ) : chargeCurrent Φ (totalCharge q) Γ i = 0 := by
  rw [chargeCurrent, (IsLocalNet.commute_of_disjoint hT (Φ.mem i)
    (hq.totalCharge_mem inferInstance Γ)).eq, sub_self, smul_zero]

/-- The current of a term conserving the total charge vanishes when the `R`-neighbourhood of the
term lies inside the region. -/
theorem chargeCurrent_totalCharge_eq_zero_of_subset (hq : IsLocalCharge 𝓡 q)
    (hqR : HasChargeRange G q Rq) {i : ι}
    (hcons : Commute (Φ.term i) (totalCharge q Finset.univ))
    (hT : graphNeighborhood G (T i) Rq ⊆ Γ) : chargeCurrent Φ (totalCharge q) Γ i = 0 := by
  have hsplit : totalCharge q Finset.univ =
      ∑ Z ∈ Finset.univ.powerset \ Γ.powerset, q Z + totalCharge q Γ :=
    (Finset.sum_sdiff (Finset.powerset_mono.mpr (Finset.subset_univ Γ))).symm
  have hrest : Commute (Φ.term i) (∑ Z ∈ Finset.univ.powerset \ Γ.powerset, q Z) :=
    Commute.sum_right _ _ _ fun Z hZ ↦ by
      by_cases h0 : q Z = 0
      · rw [h0]
        exact Commute.zero_right _
      refine IsLocalNet.commute_of_disjoint ?_ (Φ.mem i) (hq.mem Z)
      by_contra hd
      exact (Finset.mem_sdiff.mp hZ).2 (Finset.mem_powerset.mpr
        ((hqR.subset_graphNeighborhood h0 fun h ↦ hd h.symm).trans hT))
  have h := hcons
  rw [hsplit] at h
  have h2 := h.sub_right hrest
  rw [add_sub_cancel_left] at h2
  rw [chargeCurrent, h2.eq, sub_self, smul_zero]

end RangeCurrent

section Sum

variable [Fintype ι]

omit [Fintype V] [DecidableEq V] in
/-- The sum of the currents is `-i [H, Q_Γ]`. -/
theorem sum_chargeCurrent (Φ : LocalInteraction 𝓡 T) (Q : Finset V → Matrix n n ℂ)
    (Γ : Finset V) : ∑ i, chargeCurrent Φ Q Γ i =
      -Complex.I • (Φ.hamiltonian * Q Γ - Q Γ * Φ.hamiltonian) := by
  simp only [chargeCurrent, LocalInteraction.hamiltonian, Finset.sum_mul, Finset.mul_sum,
    ← Finset.smul_sum, Finset.sum_sub_distrib]

end Sum

variable [Fintype ι]

/-- **The local fluctuation operator.** The sum over a set `I` of terms of the operators
`D(H, -i [Φ_i, Q_Γ])`, each cut off at distance `l` from the support of its term; `D(H, ·)` is the
generator of the spectral flow with exponent `1` and gap `δ`. For the terms crossing one boundary of
`Γ` it is the operator `K_±` of Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, eq. `Ks`, with
the cutoff that makes it strictly local. -/
noncomputable def localFluctuation {E : Finset V → Matrix n n ℂ → Matrix n n ℂ}
    [IsLocalExpectation 𝓡 𝓕 E] (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (Q : Finset V → Matrix n n ℂ) (Γ : Finset V) (δ : ℝ) (l : ℕ) (I : Finset ι) : Matrix n n ℂ :=
  ∑ i ∈ I, E (graphNeighborhood G (T i) l)
    (spectralFlowGenerator 1 δ Φ.hamiltonian (chargeCurrent Φ Q Γ i))

section LocalFluctuation

variable {E : Finset V → Matrix n n ℂ → Matrix n n ℂ} [IsLocalExpectation 𝓡 𝓕 E]
  {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 T} {Q : Finset V → Matrix n n ℂ}
  {Γ : Finset V} {δ : ℝ} {l : ℕ} {I : Finset ι}

theorem isHermitian_localFluctuation (hΦ : ∀ i, (Φ.term i).IsHermitian) (hQ : (Q Γ).IsHermitian) :
    (localFluctuation G Φ Q Γ δ l I).IsHermitian :=
  isSelfAdjoint_sum _ fun i _ ↦ IsLocalExpectation.isHermitian (𝓡 := 𝓡) _
    (isHermitian_spectralFlowGenerator 1 δ (Φ.isHermitian_hamiltonian hΦ)
      (isHermitian_chargeCurrent hΦ hQ i))

/-- The local fluctuation operator of terms localized in `B` is localized near `B`, when the charge
is an observable. For a system of sites every operator is. -/
theorem localFluctuation_mem [IsLocalNet 𝓡] {B : Finset V} (hI : ∀ i ∈ I, T i ⊆ B)
    (hQ : Q Γ ∈ 𝓡 Finset.univ := by simp) :
    localFluctuation G Φ Q Γ δ l I ∈ 𝓡 (graphNeighborhood G B l) := by
  have hu {D : Finset V} : 𝓡 D ≤ 𝓡 Finset.univ := IsLocalNet.mono (Finset.subset_univ D)
  refine sum_mem fun i hi ↦ IsLocalNet.mono (region := 𝓡)
    (Finset.biUnion_subset_biUnion_of_subset_left _ (hI i hi))
    (IsLocalExpectation.mem _ _ (spectralFlowGenerator_mem _ _ _
      (Φ.hamiltonian_mem inferInstance fun _ ↦ Finset.subset_univ _) ?_))
  exact SMulMemClass.smul_mem _ (sub_mem (mul_mem (hu (Φ.mem i)) hQ) (mul_mem hQ (hu (Φ.mem i))))

end LocalFluctuation

/-- The norms of the terms of a uniformly local interaction sum to at most `b₀ |V|`. -/
theorem IsUniformlyLocal.sum_norm_term_le {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 T} {R vR : ℕ}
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

/-- The `r`-neighbourhood of a set of at most `v_R` sites, in a graph whose spheres grow
polynomially, has at most `v_R ⌈|K_g| (r + 1)^{k_g + 1}⌉` sites. -/
theorem IsUniformlyLocal.card_graphNeighborhood_le {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 T}
    {R vR : ℕ} {b₀ Kg : ℝ} {kg : ℕ} (hΦ : IsUniformlyLocal G Φ R vR b₀ Kg kg) {S : Finset V}
    (hS : S.card ≤ vR) (r : ℕ) :
    (graphNeighborhood G S r).card ≤ vR * ⌈|Kg| * ((r : ℝ) + 1) ^ (kg + 1)⌉₊ :=
  (ManyBody.card_graphNeighborhood_le fun x _ ↦ by
    exact_mod_cast (card_graphBall_le_of_card_sphere_le hΦ.card_sphere_le x r).trans
      (Nat.le_ceil _)).trans (Nat.mul_le_mul_right _ hS)

universe uV uX un uk

/-- **Locality of the generator near a small set.** For an interaction of bounded range, the
generator `D(H, A)` of an operator `A` supported on the `R_q`-neighbourhood of a set `S` of at most
`v_R` sites is approximated by its region expectation onto the `l`-neighbourhood of `S` up to
`‖A‖ C e^{-c √l}`. The constants depend on the listed parameters only. Bachmann, Michalakis,
Nachtergaele and Sims, arXiv:1102.0842, Section `sec:lemma`, applied to the `R_q`-neighbourhood. -/
theorem exists_norm_spectralFlowGenerator_sub_graphNeighborhood_le_of_subset {δ : ℝ} (hδ : 0 < δ)
    (R vR : ℕ) (b₀ Kg : ℝ) (kg Rq : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {n : Type un}
      [Fintype n] [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
      [IsObservableNet 𝓡 𝓕] {E : Finset V → Matrix n n ℂ → Matrix n n ℂ}
      [IsLocalExpectation 𝓡 𝓕 E] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
      (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
      (∀ i, (Φ.term i).IsHermitian) → ∀ S : Finset V, S.card ≤ vR →
      ∀ A ∈ 𝓡 (graphNeighborhood G S Rq), ∀ l : ℕ,
        ‖spectralFlowGenerator 1 δ Φ.hamiltonian A - E (graphNeighborhood G S l)
            (spectralFlowGenerator 1 δ Φ.hamiltonian A)‖ ≤
          ‖A‖ * (C * Real.exp (-(c * √l))) := by
  set vS := vR * ⌈|Kg| * ((Rq : ℝ) + 1) ^ (kg + 1)⌉₊
  obtain ⟨C₀, c, hC₀, hc, hloc⟩ := exists_norm_spectralFlowGenerator_sub_graphNeighborhood_le.{uV,
    un, uk} le_rfl hδ R (max vR vS) b₀ Kg kg
  set W : ℝ := ∫ t, |spectralFlowKernel 1 δ t|
  have hW0 : 0 ≤ W := MeasureTheory.integral_nonneg fun t ↦ abs_nonneg _
  refine ⟨2 * (W + C₀) * Real.exp (c * √Rq), c, by positivity, hc, ?_⟩
  intro V _ _ n _ _ 𝓡 𝓕 _ E _ ι _ T G Φ hΦ hHerm S hS A hA l
  have hΦ' : IsUniformlyLocal G Φ R (max vR vS) b₀ Kg kg :=
    { hΦ with card_le := fun i ↦ (hΦ.card_le i).trans (le_max_left _ _) }
  set B := spectralFlowGenerator 1 δ Φ.hamiltonian A
  have hBu : B ∈ 𝓡 Finset.univ := spectralFlowGenerator_mem _ _ _
    (Φ.hamiltonian_mem inferInstance fun _ ↦ Finset.subset_univ _)
    (IsLocalNet.mono (region := 𝓡) (Finset.subset_univ _) hA)
  have hB : ‖B‖ ≤ W * ‖A‖ :=
    norm_spectralFlowGenerator_le le_rfl hδ (Φ.isHermitian_hamiltonian hHerm) A
  have hA0 := norm_nonneg A
  have hexp {a b : ℝ} (h : a ≤ b) : 1 ≤ Real.exp (c * b) * Real.exp (-(c * a)) := by
    rw [← Real.exp_add]
    have := mul_le_mul_of_nonneg_left h hc.le
    exact Real.one_le_exp (by linarith)
  rcases lt_or_ge l Rq with hl | hl
  · have hE := IsLocalExpectation.norm_le (region := 𝓡) (graphNeighborhood G S l) B
    have h1 : ‖B - E (graphNeighborhood G S l) B‖ ≤ 2 * (W * ‖A‖) :=
      (norm_sub_le _ _).trans (by linarith)
    have h2 := hexp (Real.sqrt_le_sqrt (Nat.cast_le.mpr hl.le))
    calc _ ≤ 2 * (W * ‖A‖) := h1
      _ ≤ ‖A‖ * (2 * (W + C₀)) := by have := mul_nonneg hA0 hC₀.le; linarith
      _ ≤ ‖A‖ * (2 * (W + C₀) * (Real.exp (c * √Rq) * Real.exp (-(c * √l)))) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h2) hA0
      _ = _ := by ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  set D₀ := graphNeighborhood G (graphNeighborhood G S Rq) k
  have hsub : D₀ ⊆ graphNeighborhood G S (Rq + k) := graphNeighborhood_graphNeighborhood_subset
  have hcard : (graphNeighborhood G S Rq).card ≤ max vR vS :=
    (hΦ.card_graphNeighborhood_le hS Rq).trans (le_max_right _ _)
  have h := hloc G Φ hΦ' hHerm _ hcard A hA k
  rw [show ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  have hfix : E (graphNeighborhood G S (Rq + k)) (E D₀ B) =
      E D₀ B := IsLocalExpectation.eq_self _ _
    (IsLocalNet.mono (region := 𝓡) hsub (IsLocalExpectation.mem _ _ hBu))
  have heq : B - E (graphNeighborhood G S (Rq + k)) B =
      (B - E D₀ B) -
        E (graphNeighborhood G S (Rq + k)) (B - E D₀ B) := by
    rw [(IsLocalExpectation.isLinearMap (region := 𝓡) (E := E) _).map_sub, hfix]
    abel
  have hsq : √((Rq + k : ℕ) : ℝ) ≤ √(k : ℝ) + √(Rq : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have := mul_nonneg (Real.sqrt_nonneg (k : ℝ)) (Real.sqrt_nonneg (Rq : ℝ))
    push_cast
    linarith
  have h3 : Real.exp (-(c * √(k : ℝ))) ≤
      Real.exp (c * √Rq) * Real.exp (-(c * √((Rq + k : ℕ) : ℝ))) := by
    rw [← Real.exp_add]
    have := mul_le_mul_of_nonneg_left hsq hc.le
    exact Real.exp_le_exp.mpr (by linarith)
  have hE := IsLocalExpectation.norm_le (region := 𝓡) (graphNeighborhood G S (Rq + k))
    (B - E D₀ B)
  rw [heq]
  calc _ ≤ ‖B - E D₀ B‖ + ‖B - E D₀ B‖ :=
        (norm_sub_le (B - E D₀ B) _).trans (by linarith)
    _ ≤ 2 * (‖A‖ * (C₀ * Real.exp (-(c * √(k : ℝ))))) := by linarith
    _ ≤ 2 * (‖A‖ * (C₀ * (Real.exp (c * √Rq) * Real.exp (-(c * √((Rq + k : ℕ) : ℝ)))))) := by
        gcongr
    _ ≤ _ := by
        have : 0 ≤ ‖A‖ * (2 * W * Real.exp (c * √Rq) *
            Real.exp (-(c * √((Rq + k : ℕ) : ℝ)))) := by positivity
        linarith

/-- **Local charge fluctuations, for charges of finite range.** For a gap parameter `δ`, the
constants of a uniformly local interaction, a range `R_q` and a bound `m` on the norms of the
charges `q_Z` there are `C, c > 0` with the following property. Let `H` be the Hamiltonian of such
an interaction with Hermitian terms, each conserving the total charge, and let the charges have
range `R_q`. Let `Γ` be a region and `I₁`, `I₂` disjoint sets of terms such that every other term
is outside `Γ` or has its `R_q`-neighbourhood inside `Γ`. For every cutoff `l` the local
fluctuation operators `K₁`, `K₂` of `I₁` and `I₂` have norm at most `C |V|`, and `K₁ + K₂` is
within `C |V| e^{-c √l}` of the spectral flow generator `D(H, -i [H, Q_Γ])`. Bachmann, Bols,
De Roeck and Fraas, arXiv:1810.07351, Section `sec: case of gapped`, for the charges of
arXiv:2001.06458, Section `sec:charge`; the factor `2^{|N_{R_q}(Z)|}` bounds the number of charges
meeting a term. -/
theorem exists_norm_spectralFlowGenerator_sub_localFluctuation_le_of_hasChargeRange {δ : ℝ}
    (hδ : 0 < δ) (R vR : ℕ) (b₀ Kg m : ℝ) (kg Rq : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {n : Type un}
      [Fintype n] [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
      [IsObservableNet 𝓡 𝓕] {E : Finset V → Matrix n n ℂ → Matrix n n ℂ}
      [IsLocalExpectation 𝓡 𝓕 E] {ι : Type uk} [Fintype ι] [DecidableEq ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 T}
      {q : Finset V → Matrix n n ℂ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge 𝓡 q → HasChargeRange G q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) → ∀ (Γ : Finset V) (l : ℕ),
      (∀ I : Finset ι, ‖localFluctuation G Φ (totalCharge q) Γ δ l I‖ ≤ C * Fintype.card V) ∧
      ∀ {I₁ I₂ : Finset ι}, Disjoint I₁ I₂ →
        (∀ i, i ∉ I₁ → i ∉ I₂ → graphNeighborhood G (T i) Rq ⊆ Γ ∨ Disjoint (T i) Γ) →
        ‖spectralFlowGenerator 1 δ Φ.hamiltonian (-Complex.I •
          (Φ.hamiltonian * totalCharge q Γ - totalCharge q Γ * Φ.hamiltonian)) -
          (localFluctuation G Φ (totalCharge q) Γ δ l I₁ +
            localFluctuation G Φ (totalCharge q) Γ δ l I₂)‖ ≤
          C * Fintype.card V * Real.exp (-(c * √l)) := by
  obtain ⟨C₀, c, hC₀, hc, hloc⟩ :=
    exists_norm_spectralFlowGenerator_sub_graphNeighborhood_le_of_subset.{uV, un, uk} hδ R vR b₀
      Kg kg Rq
  set W : ℝ := ∫ t, |spectralFlowKernel 1 δ t| with hW
  have hW0 : 0 ≤ W := MeasureTheory.integral_nonneg fun t ↦ abs_nonneg _
  set vS := vR * ⌈|Kg| * ((Rq : ℝ) + 1) ^ (kg + 1)⌉₊
  set B : ℝ := 2 * 2 ^ vS * |m| * |b₀| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B * W + B * C₀ + 1, c, by positivity, hc, ?_⟩
  intro V _ _ n _ _ 𝓡 𝓕 _ E _ ι _ _ T G Φ q hΦ hHerm hq hqR hm hcons Γ l
  have hH := Φ.isHermitian_hamiltonian hHerm
  have hcur (i : ι) : ‖chargeCurrent Φ (totalCharge q) Γ i‖ ≤ 2 * 2 ^ vS * |m| * ‖Φ.term i‖ := by
    refine (norm_chargeCurrent_totalCharge_le hq hqR (fun Z ↦ (hm Z).trans (le_abs_self m)) Γ
      i).trans ?_
    gcongr
    · norm_num
    · exact hΦ.card_graphNeighborhood_le (hΦ.card_le i) Rq
  have hsum (I : Finset ι) :
      ∑ i ∈ I, ‖chargeCurrent Φ (totalCharge q) Γ i‖ ≤ B * Fintype.card V := by
    calc ∑ i ∈ I, ‖chargeCurrent Φ (totalCharge q) Γ i‖ ≤ ∑ i, 2 * 2 ^ vS * |m| * ‖Φ.term i‖ :=
          (Finset.sum_le_univ_sum_of_nonneg fun i ↦ norm_nonneg _).trans
            (Finset.sum_le_sum fun i _ ↦ hcur i)
      _ = 2 * 2 ^ vS * |m| * ∑ i, ‖Φ.term i‖ := by rw [Finset.mul_sum]
      _ ≤ 2 * 2 ^ vS * |m| * (|b₀| * Fintype.card V) := by
          gcongr
          exact hΦ.sum_norm_term_le.trans (by gcongr; exact le_abs_self b₀)
      _ = _ := by rw [hB]; ring
  refine ⟨fun I ↦ ?_, ?_⟩
  · calc ‖localFluctuation G Φ (totalCharge q) Γ δ l I‖ ≤
          ∑ i ∈ I, W * ‖chargeCurrent Φ (totalCharge q) Γ i‖ :=
          norm_sum_le_of_le _ fun i _ ↦ (IsLocalExpectation.norm_le (region := 𝓡) _ _).trans
            (norm_spectralFlowGenerator_le le_rfl hδ hH _)
      _ = W * ∑ i ∈ I, ‖chargeCurrent Φ (totalCharge q) Γ i‖ := by rw [Finset.mul_sum]
      _ ≤ W * (B * Fintype.card V) := by gcongr; exact hsum I
      _ ≤ (B * W + B * C₀ + 1) * Fintype.card V := by
          have : 0 ≤ (B * C₀ + 1) * (Fintype.card V : ℝ) := by positivity
          linarith
  · intro I₁ I₂ hI hcross
    -- the generator is a sum over the crossing terms
    have hgen : spectralFlowGenerator 1 δ Φ.hamiltonian (-Complex.I •
        (Φ.hamiltonian * totalCharge q Γ - totalCharge q Γ * Φ.hamiltonian)) =
        ∑ i ∈ I₁ ∪ I₂,
          spectralFlowGenerator 1 δ Φ.hamiltonian (chargeCurrent Φ (totalCharge q) Γ i) := by
      rw [← sum_chargeCurrent, ← spectralFlowGenerator_sum le_rfl hδ hH]
      congr 1
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      rw [Finset.mem_union, not_or] at hi
      rcases hcross i hi.1 hi.2 with h | h
      · exact chargeCurrent_totalCharge_eq_zero_of_subset hq hqR (hcons i) h
      · exact chargeCurrent_totalCharge_eq_zero_of_disjoint hq h
    rw [hgen, localFluctuation, localFluctuation, ← Finset.sum_union hI, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ I₁ ∪ I₂, ‖chargeCurrent Φ (totalCharge q) Γ i‖ *
          (C₀ * Real.exp (-(c * √l))) :=
          norm_sum_le_of_le _ fun i _ ↦ hloc G Φ hΦ hHerm (T i) (hΦ.card_le i) _
            (chargeCurrent_totalCharge_mem hq hqR Γ i) l
      _ = (∑ i ∈ I₁ ∪ I₂, ‖chargeCurrent Φ (totalCharge q) Γ i‖) *
          (C₀ * Real.exp (-(c * √l))) := by
          rw [Finset.sum_mul]
      _ ≤ B * Fintype.card V * (C₀ * Real.exp (-(c * √l))) := by gcongr; exact hsum _
      _ ≤ _ := by
          have : 0 ≤ (B * W + 1) * (Fintype.card V : ℝ) * Real.exp (-(c * √l)) := by positivity
          linarith

/-- **Local charge fluctuations.** For a gap parameter `δ`, the constants of a uniformly local
interaction and a bound `m` on the on-site charges there are `C, c > 0` with the following property.
Let `H` be the Hamiltonian of such an interaction with Hermitian terms, each conserving the total
charge. Let `Γ` be a region and `I₁`, `I₂` disjoint sets of terms such that every other term is
supported inside `Γ` or outside `Γ`. For every cutoff `l` the local fluctuation operators `K₁`, `K₂`
of `I₁` and `I₂` have norm at most `C |V|`, and `K₁ + K₂` is within `C |V| e^{-c √l}` of the
spectral flow generator `D(H, -i [H, Q_Γ])`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351,
Section `sec: case of gapped`. The case `R_q = 0` of
`ManyBody.exists_norm_spectralFlowGenerator_sub_localFluctuation_le_of_hasChargeRange`. -/
theorem exists_norm_spectralFlowGenerator_sub_localFluctuation_le {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ Kg m : ℝ) (kg : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] [DecidableEq ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : Interaction X T}
      {q : V → Matrix (Config X) (Config X) ℂ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) → ∀ (Γ : Finset V) (l : ℕ),
      (∀ I : Finset ι, ‖localFluctuation G Φ (regionCharge q) Γ δ l I‖ ≤ C * Fintype.card V) ∧
      ∀ {I₁ I₂ : Finset ι}, Disjoint I₁ I₂ →
        (∀ i, i ∉ I₁ → i ∉ I₂ → T i ⊆ Γ ∨ Disjoint (T i) Γ) →
        ‖spectralFlowGenerator 1 δ Φ.hamiltonian (-Complex.I •
          (Φ.hamiltonian * regionCharge q Γ - regionCharge q Γ * Φ.hamiltonian)) -
          (localFluctuation G Φ (regionCharge q) Γ δ l I₁ +
            localFluctuation G Φ (regionCharge q) Γ δ l I₂)‖ ≤
          C * Fintype.card V * Real.exp (-(c * √l)) := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    exists_norm_spectralFlowGenerator_sub_localFluctuation_le_of_hasChargeRange.{uV, max uV uX, uk}
      hδ R vR b₀ Kg |m| kg 0
  refine ⟨C, c, hC, hc, ?_⟩
  intro V _ _ X _ _ ι _ _ T G Φ q hΦ hHerm hq hm hcons Γ l
  have hQ : totalCharge (onSiteCharge q) = regionCharge q := funext (totalCharge_onSiteCharge q)
  obtain ⟨hn, hd⟩ := h hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge G q)
    (norm_onSiteCharge_le hm) (by rwa [hQ]) Γ l
  rw [hQ] at hn hd
  exact ⟨hn, fun hI hcross ↦ hd hI fun i h₁ h₂ ↦ by simpa using hcross i h₁ h₂⟩

/-- **Local charge fluctuations in a unique gapped ground state, for charges of finite range.** For
a gap `δ`, the constants of a uniformly local interaction, a range `R_q` and a bound `m` on the
norms of the charges `q_Z` there are `C, c > 0` with the following property. Let `H` be the
Hamiltonian of such an interaction with Hermitian terms, each conserving the total charge, and let
`H` have a unique ground state `Ω` with a gap at least `δ`; let the charges have range `R_q`. Let
`Γ` be a region and `I₁`, `I₂` disjoint sets of terms such that every other term is outside `Γ` or
has its `R_q`-neighbourhood inside `Γ`. For every cutoff `l` the local fluctuation operators `K₁`,
`K₂` of `I₁` and `I₂` have norm at most `C |V|`, and the variance of `Q_Γ - K₁ - K₂` in `Ω` is at
most `(C |V| e^{-c √l})²`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Proposition
`prop:Ks`, for the charges of arXiv:2001.06458, Section `sec:charge`. -/
theorem exists_vectorVariance_sub_localFluctuation_le_of_hasChargeRange {δ : ℝ} (hδ : 0 < δ)
    (R vR : ℕ) (b₀ Kg m : ℝ) (kg Rq : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {n : Type un}
      [Fintype n] [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
      [IsObservableNet 𝓡 𝓕] {E : Finset V → Matrix n n ℂ → Matrix n n ℂ}
      [IsLocalExpectation 𝓡 𝓕 E] {ι : Type uk} [Fintype ι] [DecidableEq ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 T}
      {q : Finset V → Matrix n n ℂ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge 𝓡 q → HasChargeRange G q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) → ∀ (Γ : Finset V) (l : ℕ),
      (∀ I : Finset ι, ‖localFluctuation G Φ (totalCharge q) Γ δ l I‖ ≤ C * Fintype.card V) ∧
      ∀ {E : ℝ} {Ω : EuclideanSpace ℂ n}, ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
        groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
        ∀ {I₁ I₂ : Finset ι}, Disjoint I₁ I₂ →
          (∀ i, i ∉ I₁ → i ∉ I₂ → graphNeighborhood G (T i) Rq ⊆ Γ ∨ Disjoint (T i) Γ) →
          vectorVariance Ω (totalCharge q Γ - localFluctuation G Φ (totalCharge q) Γ δ l I₁ -
              localFluctuation G Φ (totalCharge q) Γ δ l I₂) ≤
            (C * Fintype.card V * Real.exp (-(c * √l))) ^ 2 := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    exists_norm_spectralFlowGenerator_sub_localFluctuation_le_of_hasChargeRange.{uV, un, uk} hδ R vR
      b₀ Kg m kg Rq
  refine ⟨C, c, hC, hc, ?_⟩
  intro V _ _ n _ _ 𝓡 𝓕 _ E _ ι _ _ T G Φ q hΦ hHerm hq hqR hm hcons Γ l
  obtain ⟨hn, hd⟩ := h hΦ hHerm hq hqR hm hcons Γ l
  refine ⟨hn, ?_⟩
  intro E Ω hΩ hgap hline I₁ I₂ hI hcross
  have hdiff := hd hI hcross
  obtain ⟨a, ha⟩ := exists_apply_sub_spectralFlowGenerator_eq_smul le_rfl hδ
    (Φ.isHermitian_hamiltonian hHerm) hgap hline (totalCharge q Γ)
  refine (vectorVariance_le hΩ _ a).trans ?_
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [← ha, ← _root_.sub_apply, ← map_sub]
  refine ((toEuclideanCLM (𝕜 := ℂ) _).le_opNorm Ω).trans ?_
  rw [hΩ, mul_one]
  refine le_of_eq_of_le (congrArg norm ?_) hdiff
  refine congrArg (toEuclideanCLM (𝕜 := ℂ)) ?_
  abel

/-- **Local charge fluctuations in a unique gapped ground state.** For a gap `δ`, the constants of a
uniformly local interaction and a bound `m` on the on-site charges there are `C, c > 0` with the
following property. Let `H` be the Hamiltonian of such an interaction with Hermitian terms, each
conserving the total charge, and let `H` have a unique ground state `Ω` with a gap at least `δ`. Let
`Γ` be a region and `I₁`, `I₂` disjoint sets of terms such that every other term is supported
inside `Γ` or outside `Γ`. For every cutoff `l` the local fluctuation operators `K₁`, `K₂` of `I₁`
and `I₂` have norm at most `C |V|`, and the variance of `Q_Γ - K₁ - K₂` in `Ω` is at most
`(C |V| e^{-c √l})²`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Proposition
`prop:Ks`. The case `R_q = 0` of
`ManyBody.exists_vectorVariance_sub_localFluctuation_le_of_hasChargeRange`. -/
theorem exists_vectorVariance_sub_localFluctuation_le {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ Kg m : ℝ) (kg : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] [DecidableEq ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : Interaction X T}
      {q : V → Matrix (Config X) (Config X) ℂ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) → ∀ (Γ : Finset V) (l : ℕ),
      (∀ I : Finset ι, ‖localFluctuation G Φ (regionCharge q) Γ δ l I‖ ≤ C * Fintype.card V) ∧
      ∀ {E : ℝ} {Ω : EuclideanSpace ℂ (Config X)}, ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
        groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
        ∀ {I₁ I₂ : Finset ι}, Disjoint I₁ I₂ →
          (∀ i, i ∉ I₁ → i ∉ I₂ → T i ⊆ Γ ∨ Disjoint (T i) Γ) →
          vectorVariance Ω (regionCharge q Γ - localFluctuation G Φ (regionCharge q) Γ δ l I₁ -
              localFluctuation G Φ (regionCharge q) Γ δ l I₂) ≤
            (C * Fintype.card V * Real.exp (-(c * √l))) ^ 2 := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    exists_vectorVariance_sub_localFluctuation_le_of_hasChargeRange.{uV, max uV uX, uk} hδ R vR
      b₀ Kg |m| kg 0
  refine ⟨C, c, hC, hc, ?_⟩
  intro V _ _ X _ _ ι _ _ T G Φ q hΦ hHerm hq hm hcons Γ l
  have hQ : totalCharge (onSiteCharge q) = regionCharge q := funext (totalCharge_onSiteCharge q)
  obtain ⟨hn, hd⟩ := h hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge G q)
    (norm_onSiteCharge_le hm) (by rwa [hQ]) Γ l
  rw [hQ] at hn hd
  exact ⟨hn, fun hΩ hgap hline I₁ I₂ hI hcross ↦
    hd hΩ hgap hline hI fun i h₁ h₂ ↦ by simpa using hcross i h₁ h₂⟩

end ManyBody
