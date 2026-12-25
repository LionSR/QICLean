/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Fluctuations
public import QICLean.ManyBody.ChargeTransport.Torus
public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Hamiltonian.PatchClustering
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.ProjectionCompression
import QICLean.ManyBody.ChargeTransport.FluxGenerator
import QICLean.ManyBody.ChargeTransport.PatchIndex
import QICLean.ManyBody.ChargeTransport.TorusConnected
import QICLean.ManyBody.ChargeTransport.TorusGapped
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Hamiltonian.ExponentialClustering
import QICLean.ManyBody.Hamiltonian.GroundPatch

/-!
# Quantization of the Hall conductance

Let `P` be the projection onto `p` low-energy states below a gap of a charge-conserving Hamiltonian
on the torus `ℤ_L^d`. For a direction `j` let `K^{(j)}` be the local fluctuation operator of the
charge of the half torus `{0 ≤ x_j < L / 2}` at its boundary `{x_j = 0}`. The Hall conductance for
the directions `j₁` and `j₂` is `σ = i tr(P [K^{(j₁)}, K^{(j₂)}]) / p`. The unitary operator
`e^{-2πi (Q^{(j₂)} - K^{(j₂)})}`, with `Q^{(j₂)}` the charge in a strip around the same boundary,
threads one unit of flux through the torus. It transports the average charge `2πσ` in the direction
`j₁`, so that `2πpσ` is close to an integer by the index theorem. For a unique gapped ground state
`p = 1`.

## Main definitions

* `ManyBody.torusFluctuation` — the operator `K^{(j)}`.
* `ManyBody.hallConductance` — the Hall conductance.

## Main results

* `ManyBody.exists_hasRapidDecay_mul_hallConductance` — fractional quantization of the Hall
  conductance in a low-energy patch.
* `ManyBody.exists_hasRapidDecay_hallConductance` — quantization for a unique gapped ground state.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: example three`,
  Theorem `thm: hall`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V} {Ψ : Interaction X T}

/-- The terms without the property `p` hardly contribute to the commutator with an operator on `D`,
if outside an exceptional set of small norm they are supported outside `D`. -/
theorem norm_commutator_hamiltonian_sub_restrict_le (p : κ → Prop) [DecidablePred p]
    {N : Finset κ} {D : Finset V} {η : ℝ} (hN : ∑ k ∈ N, ‖Ψ.term k‖ ≤ η)
    (hp : ∀ k ∉ N, p k ∨ Disjoint (T k) D) {B : Matrix (Config X) (Config X) ℂ}
    (hB : B ∈ supportedOperators X D) :
    ‖(Ψ.hamiltonian - (Ψ.restrict p).hamiltonian) * B -
      B * (Ψ.hamiltonian - (Ψ.restrict p).hamiltonian)‖ ≤ 2 * η * ‖B‖ := by
  classical
  have hdiff : Ψ.hamiltonian - (Ψ.restrict p).hamiltonian =
      ∑ k, (Ψ.term k - (Ψ.restrict p).term k) := (Finset.sum_sub_distrib _ _).symm
  have hterm (k : κ) : ‖(Ψ.term k - (Ψ.restrict p).term k) * B -
      B * (Ψ.term k - (Ψ.restrict p).term k)‖ ≤ if k ∈ N then 2 * ‖Ψ.term k‖ * ‖B‖ else 0 := by
    by_cases hk : p k
    · rw [Interaction.restrict_term_of_pos hk, sub_self, zero_mul, mul_zero, sub_zero, norm_zero]
      split_ifs <;> positivity
    rw [Interaction.restrict_term_of_neg hk, sub_zero]
    split_ifs with hkN
    · refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
      ring
    · rw [(commute_of_mem_supportedOperators_of_disjoint (Ψ.mem k) hB
        ((hp k hkN).resolve_left hk)).eq, sub_self, norm_zero]
  rw [hdiff, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun k _ ↦ hterm k).trans ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, ← Finset.mul_sum]
  gcongr

/-- A part of the generator that commutes with the rest and with the observable does not contribute
to the evolution. -/
theorem heisenbergEvolution_add_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {G M A : Matrix n n ℂ} (hGM : Commute G M) (hMA : Commute M A) (t : ℝ) :
    heisenbergEvolution (G + M) t A = heisenbergEvolution G t A := by
  have hexp : hermitianUnitaryPath M t * A = A * hermitianUnitaryPath M t := by
    rw [hermitianUnitaryPath]
    exact (((hMA.smul_left Complex.I).smul_left t).exp_left).eq
  have hinv := SpectralFilter.hermitianUnitaryPath_mul_neg M t
  calc hermitianUnitaryPath (G + M) t * A * hermitianUnitaryPath (G + M) (-t)
      = hermitianUnitaryPath G t * (hermitianUnitaryPath M t * A) *
          (hermitianUnitaryPath M (-t) * hermitianUnitaryPath G (-t)) := by
        rw [hermitianUnitaryPath_add_of_commute G M hGM t, add_comm G M,
          hermitianUnitaryPath_add_of_commute M G hGM.symm (-t), mul_assoc _ _ A]
    _ = hermitianUnitaryPath G t * A * (hermitianUnitaryPath M t * hermitianUnitaryPath M (-t)) *
          hermitianUnitaryPath G (-t) := by
        rw [hexp]
        simp only [mul_assoc]
    _ = _ := by rw [hinv, mul_one]; rfl

end General

variable {d L : ℕ} [NeZero L] {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)}

/-- **The charge fluctuations at the hyperplane `{x_j = 0}`.** The local fluctuation operator of the
charge of the half torus in the direction `j`, for the terms within the strip of half width `2R`
around `0`, with the cutoff `L / 16`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351,
Section `sec: example three`, where it is denoted `K_-^{(j)}`. -/
noncomputable def torusFluctuation (Φ : Interaction X T)
    (q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ) (δ : ℝ) (R : ℕ) (j : Fin d) :
    Matrix (Config X) (Config X) ℂ :=
  localFluctuation (torusGraph d L) Φ (regionCharge q) (halfTorus j) δ (L / 16)
    {i | T i ⊆ torusStrip j 0 (2 * R)}

/-- **The Hall conductance** `σ = i ⟨[K^{(j₁)}, K^{(j₂)}]⟩_P` for the directions `j₁` and `j₂`,
where `⟨A⟩_P = tr(P A) / tr P` is the average expectation in the range of the projection `P`. For
the projection onto a unit vector `Ω` it is `i ⟨Ω, [K^{(j₁)}, K^{(j₂)}] Ω⟩`, see
`hallConductance_vecMulVec`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, eq. `curvature`.
-/
noncomputable def hallConductance (Φ : Interaction X T)
    (q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ) (δ : ℝ) (R : ℕ) (j₁ j₂ : Fin d)
    (P : Matrix (Config X) (Config X) ℂ) : ℂ :=
  Complex.I * (P * (torusFluctuation Φ q δ R j₁ * torusFluctuation Φ q δ R j₂ -
    torusFluctuation Φ q δ R j₂ * torusFluctuation Φ q δ R j₁)).trace / P.trace

/-- The Hall conductance in a unit vector. -/
theorem hallConductance_vecMulVec (Φ : Interaction X T)
    (q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ) (δ : ℝ) (R : ℕ) (j₁ j₂ : Fin d)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) :
    hallConductance Φ q δ R j₁ j₂ (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) =
      Complex.I * ⟪Ω, toEuclideanCLM (𝕜 := ℂ)
        (torusFluctuation Φ q δ R j₁ * torusFluctuation Φ q δ R j₂ -
          torusFluctuation Φ q δ R j₂ * torusFluctuation Φ q δ R j₁) Ω⟫_ℂ := by
  rw [hallConductance, trace_vecMulVec_star_mul, trace_vecMulVec_star_self hΩ, div_one]

theorem torusFluctuation_mem (Φ : Interaction X T)
    (q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ) (δ : ℝ) (R : ℕ) (j : Fin d) :
    torusFluctuation Φ q δ R j ∈ supportedOperators X (torusStrip j 0 (2 * R + L / 16)) :=
  supportedOperators_mono (graphNeighborhood_torusStrip_subset j 0 _ _)
    (localFluctuation_mem fun _ hi ↦ (Finset.mem_filter.mp hi).2)

/-- The Hall conductance is a real number. -/
theorem exists_real_hallConductance {Φ : Interaction X T}
    {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ} (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hq : IsOnSiteCharge q) (δ : ℝ) (R : ℕ) (j₁ j₂ : Fin d) {P : Matrix (Config X) (Config X) ℂ}
    (hP : IsStarProjection P) : ∃ x : ℝ, hallConductance Φ q δ R j₁ j₂ P = x := by
  have h₁ : (torusFluctuation Φ q δ R j₁).IsHermitian :=
    isHermitian_localFluctuation hΦ (hq.isHermitian_regionCharge _)
  have h₂ : (torusFluctuation Φ q δ R j₂).IsHermitian :=
    isHermitian_localFluctuation hΦ (hq.isHermitian_regionCharge _)
  rw [hallConductance]
  set K₁ := torusFluctuation Φ q δ R j₁
  set K₂ := torusFluctuation Φ q δ R j₂
  have h : (Complex.I • (K₁ * K₂ - K₂ * K₁)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      h₁.eq, h₂.eq, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  obtain ⟨x, hx⟩ := exists_real_trace_mul hP h
  obtain ⟨y, hy⟩ := exists_real_trace_mul hP isHermitian_one
  rw [mul_one] at hy
  rw [mul_smul_comm, trace_smul, smul_eq_mul] at hx
  exact ⟨x / y, by rw [hx, hy, Complex.ofReal_div]⟩

omit [NeZero L] in
/-- The commutator with a charge does not enlarge the support. -/
theorem commutator_regionCharge_mem {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {q : V → Matrix (Config X) (Config X) ℂ}
    (hq : IsOnSiteCharge q) {D : Finset V} {A : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X D) (Γ : Finset V) :
    A * regionCharge q Γ - regionCharge q Γ * A ∈ supportedOperators X D := by
  have h1 : regionCharge q Γ = regionCharge q (Γ ∩ D) + regionCharge q (Γ \ D) := by
    rw [← regionCharge_union _ (Finset.disjoint_sdiff_inter Γ D).symm, Finset.union_comm,
      Finset.sdiff_union_inter]
  have h2 := (commute_of_mem_supportedOperators_of_disjoint hA
    (hq.regionCharge_mem (Γ \ D)) Finset.disjoint_sdiff).eq
  have hQ := supportedOperators_mono Finset.inter_subset_right (hq.regionCharge_mem (Γ ∩ D))
  rw [h1, mul_add, add_mul, h2, add_sub_add_right_eq_sub]
  exact sub_mem (mul_mem hA hQ) (mul_mem hQ hA)

/-- The Hall conductance is real, so `2π p σ` is within one of an integer in every system. -/
private theorem exists_int_norm_hallConductance_sub_le_one {Φ : Interaction X T}
    {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ} (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hq : IsOnSiteCharge q) (δ : ℝ) (R : ℕ) (j₁ j₂ : Fin d) {P : Matrix (Config X) (Config X) ℂ}
    (hP : IsStarProjection P) (p : ℕ) :
    ∃ k : ℤ, ‖2 * Real.pi * (p * hallConductance Φ q δ R j₁ j₂ P) - k‖ ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_real_hallConductance hΦ hq δ R j₁ j₂ hP
  refine ⟨round (2 * Real.pi * (p * x)), ?_⟩
  rw [hx]
  have h1 : (2 * Real.pi * (p * (x : ℂ)) - (round (2 * Real.pi * (p * x)) : ℤ) : ℂ) =
      ((2 * Real.pi * (p * x) - (round (2 * Real.pi * (p * x)) : ℤ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_sub_round (2 * Real.pi * (p * x))]

/-- The error in the quantization of the Hall conductance decays rapidly. -/
private theorem hasRapidDecay_hall_error (d p : ℕ) {f e₁ e₃ : ℕ → ℝ} (hf : HasRapidDecay f)
    (h₁ : HasRapidDecay e₁) (h₃ : HasRapidDecay e₃) (CK CG m : ℝ) :
    HasRapidDecay fun L ↦
      2 * Real.pi * (p * (2 * (CK * ((L : ℝ) + 1) ^ d * e₁ L) *
          (((L : ℝ) + 1) ^ d * CG + ((L : ℝ) + 1) ^ d * m) +
        2 * ((((L : ℝ) + 1) ^ d) ^ 2 * CG * e₃ L) * (CK * ((L : ℝ) + 1) ^ d))) +
      (p * f L + 2 * p * (2 * Real.pi * (CK * ((L : ℝ) + 1) ^ d * e₁ L)) *
        (2 * (((L : ℝ) + 1) ^ d * CG) * (((L : ℝ) + 1) ^ d * m))) * (2 * Real.pi) := by
  have h1 := (h₁.pow_mul d).pow_mul d
  refine (((h1.const_mul (2 * Real.pi * p * (2 * CK * (CG + m)))).add
    (((h₃.pow_mul d).pow_mul d).pow_mul d |>.const_mul (2 * Real.pi * p * (2 * CG * CK)))).add
    ((hf.const_mul (2 * Real.pi * p)).add ((h1.pow_mul d).const_mul
      (2 * p * (2 * Real.pi) * CK * 2 * CG * m * (2 * Real.pi))))).mono fun L ↦ le_of_eq ?_
  congr 1
  ring

/-- The clustering bound for the exponentials of two Hermitian operators. -/
private theorem correlation_bound_le {n : Type*} [Fintype n] [DecidableEq n] {G G' : Matrix n n ℂ}
    {p : ℕ} {c e N s t : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hs : s ≤ N) (hN : 1 ≤ N)
    (hG' : G'.IsHermitian) (hG : G.IsHermitian) :
    (p : ℝ) ^ 2 * (c * (s + 1) * e * (‖hermitianUnitaryPath G' t‖ * ‖hermitianUnitaryPath G t‖)) ≤
      2 * p ^ 2 * c * (N * e) := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  calc _ ≤ (p : ℝ) ^ 2 * (c * (N + N) * e * (1 * 1)) := by
        gcongr
        exacts [CStarRing.norm_le_one_of_mem_unitary
            (SpectralFilter.hermitianUnitaryPath_mem_unitary hG' _),
          CStarRing.norm_le_one_of_mem_unitary
            (SpectralFilter.hermitianUnitaryPath_mem_unitary hG _)]
    _ = _ := by ring

/-- The square of the error in the fluctuations decays rapidly. -/
private theorem hasRapidDecay_sq_error (d : ℕ) {e : ℕ → ℝ} (h : HasRapidDecay e)
    (h0 : ∀ L, 0 < e L) (h1 : ∀ L, e L ≤ 1) (C t : ℝ) :
    HasRapidDecay fun L ↦ (t * (C * ((L : ℝ) + 1) ^ d * e L)) ^ 2 := by
  refine (((h.pow_mul d).pow_mul d).const_mul (t ^ 2 * C ^ 2)).mono fun L ↦ ?_
  have := h0 L
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc (t * (C * ((L : ℝ) + 1) ^ d * e L)) ^ 2 =
      t ^ 2 * C ^ 2 * (((L : ℝ) + 1) ^ d * (((L : ℝ) + 1) ^ d * (e L * e L))) := by ring
    _ ≤ _ := by gcongr; exact mul_le_of_le_one_right (h0 L).le (h1 L)

/-- The charge of a region is at most proportional to the number of all sites. -/
private theorem norm_regionCharge_le_card_univ {q : (Fin d → ZMod L) →
    Matrix (Config X) (Config X) ℂ} {m : ℝ} (hm : ∀ v, ‖q v‖ ≤ m) (D : Finset (Fin d → ZMod L)) :
    ‖regionCharge q D‖ ≤ Fintype.card (Fin d → ZMod L) * |m| :=
  (norm_regionCharge_le (fun v ↦ (hm v).trans (le_abs_self m)) D).trans
    (by gcongr; exact Finset.card_le_univ _)

/-- The two strips of half width `L / 8` are at distance at least `L / 16`. -/
private theorem le_edist_of_mem_torusStrip_eighth (j : Fin d) {x y : Fin d → ZMod L}
    (hx : x ∈ torusStrip j 0 (L / 8)) (hy : y ∈ torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) :
    ((L / 16 : ℕ) : ℕ∞) ≤ (torusGraph d L).edist x y :=
  le_trans (by
    have := le_natAbs_valMinAbs_sub_of_mem_torusStrip hx hy
    exact_mod_cast (show L / 16 ≤ _ by omega)) (natAbs_valMinAbs_sub_le_torusGraph_edist j x y)

/-- The two strips of half width `L / 8` are disjoint. -/
private theorem disjoint_torusStrip_eighth (hL : 2 ≤ L) (j : Fin d) :
    Disjoint (torusStrip j 0 (L / 8)) (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) :=
  Finset.disjoint_left.mpr fun x hx hy ↦ by
    have h := le_natAbs_valMinAbs_sub_of_mem_torusStrip hx hy
    rw [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero] at h
    omega

/-- **The fluctuations on the torus.** The norm of `K^{(j)}`, and a complementary operator `K'` at
the other boundary such that `Q - K - K'` almost commutes with a low-energy patch. -/
private theorem exists_torusFluctuation_bounds (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (w : ℝ) (R vR : ℕ)
    (b₀ m : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {L : ℕ} [NeZero L], 64 * R + 1 ≤ L →
      ∀ {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction X T}
      {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}
      {P : Matrix (Config X) (Config X) ℂ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      IsLowEnergyPatch Φ.hamiltonian P w δ → ∀ j : Fin d,
      ‖torusFluctuation Φ q δ R j‖ ≤ C * ((L : ℝ) + 1) ^ d ∧
      ∃ K' : Matrix (Config X) (Config X) ℂ, K'.IsHermitian ∧
        K' ∈ supportedOperators X (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) ∧
        ‖(regionCharge q (halfTorus j) - torusFluctuation Φ q δ R j - K') * P -
          P * (regionCharge q (halfTorus j) - torusFluctuation Φ q δ R j - K')‖ ≤
          C * ((L : ℝ) + 1) ^ d * Real.exp (-(c * √(L / 16 : ℕ))) := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    exists_norm_spectralFlowGenerator_sub_localFluctuation_le hδ R vR b₀ (2 ^ d) m d
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  intro L _ hL X _ _ ι _ T Φ q P hΦ hHerm hq hm hcons hP j
  classical
  have hV : (Fintype.card (Fin d → ZMod L) : ℝ) ≤ ((L : ℝ) + 1) ^ d :=
    card_finset_torus_le Finset.univ
  obtain ⟨hn, hv⟩ := h hΦ hHerm hq hm hcons (halfTorus j) (L / 16)
  set I : Finset ι := {i | T i ⊆ torusStrip j 0 (2 * R)} with hI
  set I' : Finset ι := {i | ¬ T i ⊆ torusStrip j 0 (2 * R) ∧
    T i ⊆ torusStrip j ((L / 2 : ℕ) : ZMod L) (2 * R)} with hI'
  have hmem (i : ι) : i ∈ I ↔ T i ⊆ torusStrip j 0 (2 * R) := by simp [hI]
  have hmem' (i : ι) : i ∈ I' ↔ ¬ T i ⊆ torusStrip j 0 (2 * R) ∧
      T i ⊆ torusStrip j ((L / 2 : ℕ) : ZMod L) (2 * R) := by simp [hI']
  refine ⟨(hn I).trans (by gcongr; linarith),
    localFluctuation (torusGraph d L) Φ (regionCharge q) (halfTorus j) δ (L / 16) I',
    isHermitian_localFluctuation hHerm (hq.isHermitian_regionCharge _), ?_, ?_⟩
  · refine supportedOperators_mono ((graphNeighborhood_torusStrip_subset j _ (2 * R) _).trans
      (torusStrip_subset ?_)) (localFluctuation_mem fun i hi ↦ ((hmem' i).mp hi).2)
    simp only [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero]
    omega
  · refine (norm_commutator_sub_le_of_isSpectralPatch hδ (Φ.isHermitian_hamiltonian hHerm)
      hP.isSpectralPatch (hv (I₁ := I) (I₂ := I') (Finset.disjoint_left.mpr fun i hi hi' ↦
        ((hmem' i).mp hi').1 ((hmem i).mp hi)) fun i hi hi' ↦ ?_)).trans (by
      rw [← mul_assoc, ← mul_assoc]
      gcongr)
    rcases subset_halfTorus_or_subset_torusStrip j (hΦ.edist_le i) with h | h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd ((hmem i).mpr h) hi
    · exact absurd ((hmem' i).mpr ⟨fun h' ↦ hi ((hmem i).mpr h'), h⟩) hi'

/-- **The generator of flux threading.** Let `G = Q₋ - K` be the part at the first boundary of
`Q - K - K'`. The remaining part commutes with all operators at the first boundary, and
`e^{-2πi G}` almost commutes with `P` as soon as its correlations through the complement of `P` with
the exponentials of `G'` are small, where `G'` is the part at the other boundary. -/
private theorem exists_flux_decomposition (hL : 2 ≤ L) {X : (Fin d → ZMod L) → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ} (hq : IsOnSiteCharge q) (j : Fin d)
    {K K' G : Matrix (Config X) (Config X) ℂ} (hK'h : K'.IsHermitian)
    (hK'mem : K' ∈ supportedOperators X (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)))
    (hGh : G.IsHermitian) (hGmem : G ∈ supportedOperators X (torusStrip j 0 (L / 8)))
    (hG : G = regionCharge q (halfTorus j ∩ torusStrip j 0 (L / 8)) - K)
    {P : Matrix (Config X) (Config X) ℂ} (hP : IsStarProjection P) {ε : ℝ}
    (hvar : ‖(regionCharge q (halfTorus j) - K - K') * P -
      P * (regionCharge q (halfTorus j) - K - K')‖ ≤ ε) :
    ∃ M G' : Matrix (Config X) (Config X) ℂ, regionCharge q (halfTorus j) - K - K' = G + M ∧
      (∀ A ∈ supportedOperators X (torusStrip j 0 (L / 8)), Commute A M) ∧ G'.IsHermitian ∧
      G' ∈ supportedOperators X (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) ∧
      ∀ ζ : ℝ, (∀ t : ℝ, ‖P * hermitianUnitaryPath G' t * (1 - P) * hermitianUnitaryPath G t * P‖ ≤
          ζ) →
        ‖hermitianUnitaryPath G (-(2 * Real.pi)) * P -
          P * hermitianUnitaryPath G (-(2 * Real.pi))‖ ≤ 2 * √((2 * Real.pi * ε) ^ 2 + 2 * ζ) := by
  have hdisj := disjoint_torusStrip_eighth hL j
  set Qm := regionCharge q (halfTorus j \ (torusStrip j 0 (L / 8) ∪
    torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8))) with hQm
  set G' := regionCharge q (halfTorus j ∩ torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) - K'
    with hG'
  have hG'mem : G' ∈ supportedOperators X (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) :=
    sub_mem (supportedOperators_mono Finset.inter_subset_right (hq.regionCharge_mem _)) (hK'mem)
  have hG'h : G'.IsHermitian := (hq.isHermitian_regionCharge _).sub (hK'h)
  have hA₂ : regionCharge q (halfTorus j) - K - K' = G + (Qm + G') := by
    rw [regionCharge_eq_add q (halfTorus j) hdisj, hG, hG']
    abel
  have hdQm : Disjoint (torusStrip j 0 (L / 8)) (halfTorus j \ (torusStrip j 0 (L / 8) ∪
      torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8))) :=
    Finset.disjoint_right.mpr fun x hx hx' ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hx')
  have hdQm' : Disjoint (halfTorus j \ (torusStrip j 0 (L / 8) ∪
      torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)))
      (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) :=
    Finset.disjoint_left.mpr fun x hx hx' ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ hx')
  have hcomm {A : Matrix (Config X) (Config X) ℂ}
      (hA : A ∈ supportedOperators X (torusStrip j 0 (L / 8))) : Commute A (Qm + G') :=
    (commute_of_mem_supportedOperators_of_disjoint hA (hq.regionCharge_mem _) hdQm).add_right
      (commute_of_mem_supportedOperators_of_disjoint hA hG'mem hdisj)
  exact ⟨Qm + G', G', hA₂, fun A hA ↦ hcomm hA, hG'h, hG'mem, fun ζ hζ ↦
    norm_commutator_hermitianUnitaryPath_two_pi_le hP hGh (hq.isHermitian_regionCharge _) hG'h
      (commute_of_mem_supportedOperators_of_disjoint hGmem (hq.regionCharge_mem _) hdQm)
      (commute_of_mem_supportedOperators_of_disjoint hGmem hG'mem hdisj)
      (commute_of_mem_supportedOperators_of_disjoint (hq.regionCharge_mem _) hG'mem hdQm')
      (hq.hermitianUnitaryPath_two_pi _) (hA₂ ▸ hvar) hζ⟩

/-- **The current and the Hall conductance.** Let `Ψ` be an interaction whose Hamiltonian generates
the threading of flux in the direction `j₂`. The trace against `P` of its charge current through a
boundary in the direction `j₁` is close to `-p σ`: only the corner of the two boundaries
contributes. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, the proof of Theorem `thm: hall`.
-/
private theorem norm_hallConductance_add_current_le (hL : 128 * (R + 1) ≤ L)
    {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ι → Finset (Fin d → ZMod L)}
    {S : κ → Finset (Fin d → ZMod L)} {Φ : Interaction X T} {Ψ : Interaction X S}
    {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ} (hq : IsOnSiteCharge q) {δ : ℝ}
    {j₁ j₂ : Fin d} {K' : Matrix (Config X) (Config X) ℂ}
    (hK'mem : K' ∈ supportedOperators X (torusStrip j₁ ((L / 2 : ℕ) : ZMod L) (L / 8)))
    {P : Matrix (Config X) (Config X) ℂ} (hP : IsStarProjection P) {p : ℕ} (hp : P.trace = p)
    (hp1 : 1 ≤ p) {ε η : ℝ}
    (hvar : ‖(regionCharge q (halfTorus j₁) - torusFluctuation Φ q δ R j₁ - K') * P -
      P * (regionCharge q (halfTorus j₁) - torusFluctuation Φ q δ R j₁ - K')‖ ≤ ε)
    (hΨham : Ψ.hamiltonian = regionCharge q (halfTorus j₂ ∩ torusStrip j₂ 0 (L / 8)) -
      torusFluctuation Φ q δ R j₂) {N : Finset κ}
    (hNmem : ∀ k ∉ N, ∀ x ∈ S k, ∀ y ∈ S k, (torusGraph d L).edist x y ≤ (L / 64 : ℕ))
    (hN : ∑ k ∈ N, ‖Ψ.term k‖ ≤ η) :
    ‖p * hallConductance Φ q δ R j₁ j₂ P +
        (P * ∑ k with S k ⊆ torusStrip j₁ 0 (L / 8),
          chargeCurrent Ψ (regionCharge q) (halfTorus j₁) k).trace‖ ≤
      p * (2 * ε * (‖(Ψ.restrict fun k ↦ S k ⊆ torusStrip j₁ 0 (L / 8)).hamiltonian‖ +
        ‖regionCharge q (halfTorus j₂ ∩ torusStrip j₂ 0 (L / 8) ∩ torusStrip j₁ 0 (L / 8))‖) +
        2 * η * ‖torusFluctuation Φ q δ R j₁‖) := by
  have hsub (j : Fin d) (a : ZMod L) (w w' : ℕ) (hw : w ≤ w') :
      torusStrip j a w ⊆ torusStrip j a w' := torusStrip_subset (by simpa using hw)
  have hdisj := disjoint_torusStrip_eighth (by omega : 2 ≤ L) j₁
  have hKmem := torusFluctuation_mem Φ q δ R j₁
  set GW := (Ψ.restrict fun k ↦ S k ⊆ torusStrip j₁ 0 (L / 8)).hamiltonian with hGW
  set J := ∑ k with S k ⊆ torusStrip j₁ 0 (L / 8),
    chargeCurrent Ψ (regionCharge q) (halfTorus j₁) k with hJ
  have hJeq : J = -Complex.I • (GW * regionCharge q (halfTorus j₁) -
      regionCharge q (halfTorus j₁) * GW) := sum_chargeCurrent_restrict Ψ q _ _
  have hGW₁ : GW ∈ supportedOperators X (torusStrip j₁ 0 (L / 8)) :=
    hamiltonian_restrict_mem_supportedOperators Ψ _
  have hζ := norm_commutator_hamiltonian_sub_restrict_le (Ψ := Ψ)
    (fun k ↦ S k ⊆ torusStrip j₁ 0 (L / 8)) hN (fun k hk ↦ by
      by_cases h : Disjoint (S k) (torusStrip j₁ 0 (2 * R + L / 16))
      · exact .inr h
      · obtain ⟨x, hx, hxD⟩ := Finset.not_disjoint_iff.mp h
        refine .inl fun y hy ↦ hsub j₁ 0 (2 * R + L / 16 + L / 64) _ (by omega) ?_
        refine graphNeighborhood_torusStrip_subset j₁ 0 _ _
          (mem_graphNeighborhood.mpr ⟨x, hxD, hNmem k hk x hx y hy⟩))
    hKmem
  have hcorner := norm_trace_commutator_sub_commutator_le hP hp
    (K₂ := torusFluctuation Φ q δ R j₂) (G₁ := GW)
    (G₂ := Ψ.hamiltonian - GW)
    (Q₂ := regionCharge q (halfTorus j₂ ∩ torusStrip j₂ 0 (L / 8) ∩ torusStrip j₁ 0 (L / 8)))
    (Q₂' := regionCharge q ((halfTorus j₂ ∩ torusStrip j₂ 0 (L / 8)) \ torusStrip j₁ 0 (L / 8)))
    hvar
    (by
      rw [add_sub_cancel, hΨham, ← regionCharge_union _ (Finset.disjoint_sdiff_inter _ _).symm,
        Finset.union_comm, Finset.sdiff_union_inter])
    (commute_of_mem_supportedOperators_of_disjoint hGW₁ hK'mem hdisj)
    (commute_of_mem_supportedOperators_of_disjoint (supportedOperators_mono
      Finset.inter_subset_right (hq.regionCharge_mem _)) hK'mem hdisj)
    (hq.commute_regionCharge _ _)
    (commute_of_mem_supportedOperators_of_disjoint (hq.regionCharge_mem _) (supportedOperators_mono
        (hsub _ _ _ _ (by omega)) hKmem)
      Finset.sdiff_disjoint) hζ
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have h1 : p * hallConductance Φ q δ R j₁ j₂ P + (P * J).trace =
      -Complex.I * ((P * (GW * regionCharge q (halfTorus j₁) -
        regionCharge q (halfTorus j₁) * GW)).trace -
        (P * (torusFluctuation Φ q δ R j₁ * torusFluctuation Φ q δ R j₂ -
          torusFluctuation Φ q δ R j₂ * torusFluctuation Φ q δ R j₁)).trace) := by
    rw [hJeq, mul_smul_comm, trace_smul, smul_eq_mul, hallConductance, hp, mul_div_cancel₀ _ hp0]
    ring
  rw [h1, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact hcorner

/-- **Fractional quantization of the Hall conductance.** Fix the dimension of the torus, a gap `δ`,
a width `w` with `δ > 2 w`, a rank `p ≥ 1`, the constants of a uniformly local interaction and a
bound `m` on the on-site charges. There is a function `g` of rapid decay such that the following
holds for every side length `L`, all directions `j₁` and `j₂` and every spin system on the torus
`ℤ_L^d`. Let `P` be a low-energy patch of rank `p` and width `w` below the gap `δ` of the
Hamiltonian of such an interaction with Hermitian terms, each conserving the total charge. Then `2π
p σ` is within `g(L)` of an integer, where `σ` is the average Hall conductance in the range of `P`
for the directions `j₁` and `j₂`. This is the rational index of Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, Theorem `thm:Index`, for the unitary operator that threads one quantum of flux
through the torus; see Section `sec: flux threading` there, and arXiv:1810.07351, Theorem `thm:
hall`, for `p = 1`. -/
theorem exists_hasRapidDecay_mul_hallConductance (d : ℕ) {w δ : ℝ} (hδ : 0 < δ) (hw : 2 * w < δ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ m : ℝ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] (j₁ j₂ : Fin d)
      {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction X T}
      {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}
      {P : Matrix (Config X) (Config X) ℂ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      IsLowEnergyPatch Φ.hamiltonian P w δ → P.trace = p →
      ∃ k : ℤ, ‖2 * Real.pi * (p * hallConductance Φ q δ R j₁ j₂ P) - k‖ ≤ g L := by
  obtain ⟨CK, cK, hCK, hcK, hfl⟩ :=
    exists_torusFluctuation_bounds d hδ w R vR b₀ m
  obtain ⟨CG, cG, hCG, hcG, hgen⟩ :=
    exists_interaction_regionCharge_sub_localFluctuation hδ R vR b₀ (2 ^ d) m d
  obtain ⟨f, hf, hf0, hconn⟩ := exists_hasRapidDecay_regionTransport d hcG
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) CG m (2 * Real.pi)
  obtain ⟨Cc, cc, hCc, hcc, hcl⟩ := exists_norm_patch_correlation_le hw R vR b₀
  set N : ℕ → ℝ := fun L ↦ ((L : ℝ) + 1) ^ d with hN
  have hN1 (L : ℕ) : 1 ≤ N L := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
  -- the three small quantities
  set e₁ : ℕ → ℝ := fun L ↦ Real.exp (-(cK * √(L / 16 : ℕ))) with he₁
  set e₂ : ℕ → ℝ := fun L ↦ Real.exp (-(cc * (L / 16 : ℕ))) with he₂
  set e₃ : ℕ → ℝ := fun L ↦ Real.exp (-(cG * ((L / 64 : ℕ) : ℝ) ^ (1 / 2 : ℝ))) with he₃
  have he₁r : HasRapidDecay e₁ := HasRapidDecay.div_two_pow
    (f := fun r ↦ Real.exp (-(cK * √r)))
    (by simpa only [Real.sqrt_eq_rpow] using hasRapidDecay_exp_rpow hcK one_half_pos) 4
  have he₂r : HasRapidDecay e₂ := (hasRapidDecay_exp hcc).div_two_pow 4
  have he₃r : HasRapidDecay e₃ := (hasRapidDecay_exp_rpow hcG one_half_pos).div_two_pow 6
  have he₁0 (L : ℕ) : 0 < e₁ L := Real.exp_pos _
  have he₂0 (L : ℕ) : 0 < e₂ L := Real.exp_pos _
  have he₃0 (L : ℕ) : 0 < e₃ L := Real.exp_pos _
  have he₁1 (L : ℕ) : e₁ L ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  set ε : ℕ → ℝ := fun L ↦ CK * N L * e₁ L with hε
  have hε0 (L : ℕ) : 0 ≤ ε L := by have := hN1 L; have := he₁0 L; positivity
  -- the bound on the commutator of the unitary operator with the projection
  set S₀ : ℕ → ℝ := fun L ↦ (2 * Real.pi * ε L) ^ 2 + 4 * p ^ 2 * Cc * (N L * e₂ L) with hS₀
  have hS₀r : HasRapidDecay S₀ :=
    (hasRapidDecay_sq_error d he₁r he₁0 he₁1 CK (2 * Real.pi)).add ((he₂r.pow_mul d).const_mul _)
  have hS₀0 (L : ℕ) : 0 ≤ S₀ L := by
    have := hN1 L; have := he₁0 L; have := he₂0 L; positivity
  set F : ℕ → ℝ := fun L ↦ f L + 2 * √(S₀ L) with hF
  have hFr : HasRapidDecay F := hf.add (hS₀r.sqrt.const_mul 2)
  have hfF (L : ℕ) : f L ≤ F L := le_add_of_nonneg_right (by positivity)
  obtain ⟨g₀, hg₀, hidx⟩ := exists_hasRapidDecay_trace_transportedCharge_torus d hδ hw hp1 R vR b₀ m
    hFr (2 * |m|)
  set B : ℕ → ℝ := fun L ↦
    2 * Real.pi * (p * (2 * ε L * (N L * CG + N L * |m|) +
      2 * (N L ^ 2 * CG * e₃ L) * (CK * N L))) +
    (p * f L + 2 * p * (2 * Real.pi * ε L) * (2 * (N L * CG) * (N L * |m|))) * (2 * Real.pi) with hB
  have hB0 (L : ℕ) : 0 ≤ B L := by
    have := hN1 L; have := hε0 L; have := he₃0 L; have := hf0 L; positivity
  have hBr : HasRapidDecay B := hasRapidDecay_hall_error d p hf he₁r he₃r CK CG |m|
  refine ⟨fun L ↦ (if L < 128 * (R + 1) then 1 else 0) + (B L + |g₀ L|),
    (hasRapidDecay_ite _).add (hBr.add hg₀.abs), ?_⟩
  intro L _ j₁ j₂ X _ _ ι _ T Φ q P hΦ hHerm hq hm hcons hP hp
  classical
  beta_reduce
  rcases Nat.lt_or_ge L (128 * (R + 1)) with hL | hL
  · obtain ⟨k, hk⟩ := exists_int_norm_hallConductance_sub_le_one hHerm hq δ R j₁ j₂
      hP.isStarProjection p
    refine ⟨k, hk.trans ?_⟩
    rw [ite_eq_left hL]
    linarith [hB0 L, abs_nonneg (g₀ L)]
  rw [ite_eq_right (by omega), zero_add]
  have hpi := Real.pi_pos
  have hN0 : 0 ≤ N L := zero_le_one.trans (hN1 L)
  have hcard (S : Finset (Fin d → ZMod L)) : (S.card : ℝ) ≤ N L := card_finset_torus_le S
  have hV : (Fintype.card (Fin d → ZMod L) : ℝ) ≤ N L := hcard Finset.univ
  have hlV : L / 16 ≤ Fintype.card (Fin d → ZMod L) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact (Nat.div_le_self _ _).trans (Nat.le_self_pow (Fin.pos j₁).ne' L)
  have hQn (D : Finset (Fin d → ZMod L)) : ‖regionCharge q D‖ ≤ N L * |m| :=
    (norm_regionCharge_le_card_univ hm D).trans (by gcongr)
  -- the strips
  have hsub (j : Fin d) (a : ZMod L) (w w' : ℕ) (hw : w ≤ w') :
      torusStrip j a w ⊆ torusStrip j a w' := torusStrip_subset (by simpa using hw)
  -- the fluctuations at both boundaries
  set K : Fin d → Matrix (Config X) (Config X) ℂ := torusFluctuation Φ q δ R with hK
  have hKh (j : Fin d) : (K j).IsHermitian :=
    isHermitian_localFluctuation hHerm (hq.isHermitian_regionCharge _)
  choose hKn K' hK'h hK'mem hvar using
    hfl (by omega) hΦ hHerm hq hm hcons hP
  have hAh (j : Fin d) : (regionCharge q (halfTorus j) - K j - K' j).IsHermitian :=
    ((hq.isHermitian_regionCharge _).sub (hKh j)).sub (hK'h j)
  -- the generator of flux threading in the direction `j₂`
  obtain ⟨κ, _, S, Ψ, hSne, hΨh, hΨc, hΨdec, hΨham, hΨmem⟩ :=
    hgen hΦ hHerm hq hm hcons (halfTorus j₂) (halfTorus j₂ ∩ torusStrip j₂ 0 (L / 8))
      {i | T i ⊆ torusStrip j₂ 0 (2 * R)} hlV
  have hΨS := hΨmem (torusStrip j₂ 0 (L / 8)) Finset.inter_subset_right fun i hi ↦
    (graphNeighborhood_mono_left (Finset.mem_filter.mp hi).2).trans
      ((graphNeighborhood_torusStrip_subset j₂ _ _ _).trans (hsub _ _ _ _ (by omega)))
  replace hΨham : Ψ.hamiltonian =
      regionCharge q (halfTorus j₂ ∩ torusStrip j₂ 0 (L / 8)) - K j₂ := hΨham
  have hGmem : Ψ.hamiltonian ∈ supportedOperators X (torusStrip j₂ 0 (L / 8)) :=
    sum_mem fun k _ ↦ hΨS k
  have hGh := Ψ.isHermitian_hamiltonian hΨh
  obtain ⟨M, G', hA₂, hcomm, hG'h, hG'mem, hflux⟩ := exists_flux_decomposition (by omega) hq j₂
    (hK'h j₂) (hK'mem j₂) hGh hGmem hΨham hP.isStarProjection
    (hvar j₂)
  -- the unitary operator that threads a unit of flux
  set U := hermitianUnitaryPath Ψ.hamiltonian (-(2 * Real.pi)) with hU
  have hUU : U ∈ unitaryGroup (Config X) ℂ := SpectralFilter.hermitianUnitaryPath_mem_unitary hGh _
  have hUH : Uᴴ = hermitianUnitaryPath Ψ.hamiltonian (2 * Real.pi) := by
    rw [hU, SpectralFilter.hermitianUnitaryPath_conjTranspose hGh, neg_neg]
  have hvarU : ‖U * P - P * U‖ ≤ F L := by
    have h1 (t : ℝ) : ‖P * hermitianUnitaryPath G' t * (1 - P) *
        hermitianUnitaryPath Ψ.hamiltonian t * P‖ ≤ 2 * p ^ 2 * Cc * (N L * e₂ L) := by
      have h2 := hcl hΦ hHerm hP (r := L / 16) (by omega) (fun x hx y hy ↦ by
        rw [SimpleGraph.edist_comm]
        exact le_edist_of_mem_torusStrip_eighth j₂ hy hx)
        (hermitianUnitaryPath_mem_supportedOperators hG'mem t)
        (hermitianUnitaryPath_mem_supportedOperators hGmem t)
      rw [hp, Complex.natCast_re] at h2
      exact h2.trans (correlation_bound_le hCc.le (he₂0 L).le (hcard _) (hN1 L) hG'h hGh)
    refine (hflux _ h1).trans ?_
    have h3 : (2 * Real.pi * (CK * N L * e₁ L)) ^ 2 + 2 * (2 * p ^ 2 * Cc * (N L * e₂ L)) =
        S₀ L := by
      simp only [hS₀, hε]
      ring
    rw [h3]
    exact le_add_of_nonneg_left (hf0 L)
  -- the transported charge is close to an integer
  have hconn' := hconn L j₁ (q := q) hCG.le le_rfl hSne hΨh hΨdec hq hm hΨc
  have h2pi : |2 * Real.pi| ≤ 2 * Real.pi := (abs_of_pos (by positivity)).le
  obtain ⟨hloc, hT, -⟩ := hconn' (2 * Real.pi) h2pi
  obtain ⟨k, hk⟩ := hidx L j₁
    (Tm := regionTransport Ψ q (halfTorus j₁) (torusStrip j₁ 0 (L / 8)) (2 * Real.pi))
    (Tp := regionTransport Ψ q (halfTorus j₁) (torusStrip j₁ ((L / 2 : ℕ) : ZMod L) (L / 8))
      (2 * Real.pi))
    hΦ hHerm hq hm hcons hP hp
    { mem_unitaryGroup := hUU
      exists_norm_conj_sub_le := fun S A hA n ↦ ⟨_, regionExpectation_mem_supportedOperators _ _, by
        rw [hUH]
        exact (hloc S A hA n).trans (by gcongr; exact hfF n)⟩
      isHermitian_minus := isHermitian_regionTransport hΨh hq _ _ _
      isHermitian_plus := isHermitian_regionTransport hΨh hq _ _ _
      minus_mem := regionTransport_mem hΨh hq _ _ _
      plus_mem := regionTransport_mem hΨh hq _ _ _
      norm_conj_sub_le := by rw [hUH]; exact hT.trans (hfF L)
      norm_exp_sub_one_le := by
        rw [hermitianUnitaryPath_add_regionTransport hΨh hq, sub_self, norm_zero]
        exact (hf0 L).trans (hfF L)
      norm_minus_le := (norm_regionTransport_le hΨh _ _ _).trans (by
        linarith [norm_regionCharge_le_card_univ hm (halfTorus (L := L) j₁)])
      norm_commutator_le := hvarU }
  -- the current through the boundary
  set GW := (Ψ.restrict fun k ↦ S k ⊆ torusStrip j₁ 0 (L / 8)).hamiltonian with hGW
  set J := ∑ k with S k ⊆ torusStrip j₁ 0 (L / 8),
    chargeCurrent Ψ (regionCharge q) (halfTorus j₁) k with hJ
  have hJeq : J = -Complex.I • (GW * regionCharge q (halfTorus j₁) -
      regionCharge q (halfTorus j₁) * GW) := sum_chargeCurrent_restrict Ψ q _ _
  have hGW₂ : GW ∈ supportedOperators X (torusStrip j₂ 0 (L / 8)) := sum_mem fun k _ ↦
    Interaction.forall_restrict_term (P := fun A ↦ A ∈ supportedOperators X _) (zero_mem _) (hΨS k)
  have hJmem : J ∈ supportedOperators X (torusStrip j₂ 0 (L / 8)) := by
    rw [hJeq]
    exact SMulMemClass.smul_mem _ (commutator_regionCharge_mem hq hGW₂ _)
  have hΨdec' : HasDecayBound (torusGraph d L) S (fun k ↦ ‖Ψ.term k‖)
      (stretchedDecayFunction cG (1 / 2) ((d + 2 : ℕ) : ℝ)) CG := by exact_mod_cast hΨdec
  have hGWn : ‖GW‖ ≤ N L * CG := by
    refine (norm_sum_le_of_le _ fun k _ ↦ Ψ.norm_restrict_term_le _ k).trans
      ((hΨdec'.sum_norm_term_le hcG.le hCG.le hSne).trans ?_)
    gcongr
  have hJn : ‖J‖ ≤ 2 * (N L * CG) * (N L * |m|) := by
    rw [hJeq, norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine ((_root_.norm_commutator_le GW _).trans_eq (mul_right_comm _ _ _)).trans ?_
    gcongr
    exact hQn _
  -- the trace of the current hardly changes in time
  have hstat (s : ℝ) (hs : |s| ≤ 2 * Real.pi) :
      ‖(P * heisenbergEvolution Ψ.hamiltonian s J).trace - (P * J).trace‖ ≤
        2 * p * (2 * Real.pi * ε L) * (2 * (N L * CG) * (N L * |m|)) := by
    rw [← heisenbergEvolution_add_of_commute (hcomm _ hGmem) (hcomm _ hJmem).symm s, ← hA₂]
    refine (norm_trace_conj_hermitianUnitaryPath_sub_le hP.isStarProjection hp (hAh j₂) (hvar j₂)
      J s).trans ?_
    have := hε0 L
    gcongr
  have hcur := norm_trace_regionTransport_add_le (Ψ := Ψ) (q := q) (Γ := halfTorus j₁)
    (W := torusStrip j₁ 0 (L / 8)) (τ := 2 * Real.pi) (e := f L) hP.isStarProjection hp
    (a := (P * J).trace) (fun s hs ↦ (hconn' s hs).2.2 0 (.inl rfl)) hstat h2pi
  -- the trace of the current is the Hall conductance
  have hhall : ‖p * hallConductance Φ q δ R j₁ j₂ P + (P * J).trace‖ ≤
      p * (2 * ε L * (N L * CG + N L * |m|) + 2 * (N L ^ 2 * CG * e₃ L) * (CK * N L)) := by
    have := he₃0 L
    refine (norm_hallConductance_add_current_le hL hq (hK'mem j₁) hP.isStarProjection hp hp1
      (hvar j₁) hΨham (N := {k | ∃ x ∈ S k, ∃ y ∈ S k,
        ((L / 64 : ℕ) : ℕ∞) ≤ (torusGraph d L).edist x y}) (fun k hk x hx y hy ↦ by
          by_contra h
          exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, y, hy, (not_le.mp h).le⟩))
      ((hΨdec'.sum_norm_term_of_lt_edist_le hcG.le (by norm_num) hCG.le fun k hk ↦
        (Finset.mem_filter.mp hk).2).trans (?_ : _ ≤ N L ^ 2 * CG * e₃ L))).trans ?_
    · gcongr
    · have := hε0 L
      gcongr
      exacts [hQn _, hKn _]
  refine ⟨k, ?_⟩
  set tr := (P * regionTransport Ψ q (halfTorus j₁) (torusStrip j₁ 0 (L / 8))
    (2 * Real.pi)).trace
  set y := (P * J).trace
  have h1 : 2 * Real.pi * (p * hallConductance Φ q δ R j₁ j₂ P) - k =
      ((2 * Real.pi : ℝ) : ℂ) * (p * hallConductance Φ q δ R j₁ j₂ P + y) -
        (tr + ((2 * Real.pi : ℝ) : ℂ) * y) + (tr - k) := by
    push_cast
    ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
    (hk.trans (le_abs_self _)))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hcur
  exact add_le_add (mul_le_mul_of_nonneg_left hhall (by positivity)) hcur

/-- **Quantization of the Hall conductance** for a unique gapped ground state. Fix the dimension of
the torus, a gap `δ`, the constants of a uniformly local interaction and a bound `m` on the on-site
charges. There is a function `g` of rapid decay such that the following holds for every side length
`L`, all directions `j₁` and `j₂` and every spin system on the torus `ℤ_L^d`. Let `Ω` be the unique
ground state, with a gap at least `δ`, of the Hamiltonian of such an interaction with Hermitian
terms, each conserving the total charge. Then `2π σ` is within `g(L)` of an integer, where `σ` is
the Hall conductance for the directions `j₁` and `j₂`. Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, Theorem `thm: hall`: the integrality of `2π σ`, there for `d = 2`, `j₁ = 1` and
`j₂ = 2`. -/
theorem exists_hasRapidDecay_hallConductance (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ m : ℝ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] (j₁ j₂ : Fin d)
      {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction X T}
      {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}
      {E : ℝ} {Ω : EuclideanSpace ℂ (Config X)},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∃ k : ℤ, ‖2 * Real.pi * hallConductance Φ q δ R j₁ j₂
        (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) - k‖ ≤ g L := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_mul_hallConductance d hδ (w := 0) (by rwa [mul_zero])
    le_rfl R vR b₀ m
  refine ⟨g, hg, ?_⟩
  intro L _ j₁ j₂ X _ _ ι _ T Φ q E Ω hΦ hHerm hq hm hcons hΩ hgap hline
  obtain ⟨k, hk⟩ := h L j₁ j₂ hΦ hHerm hq hm hcons
    (hgap.isLowEnergyPatch_vecMulVec (Φ.isHermitian_hamiltonian hHerm) hΩ hline)
    ((trace_vecMulVec_star_self hΩ).trans Nat.cast_one.symm)
  exact ⟨k, by rwa [Nat.cast_one, one_mul] at hk⟩

end ManyBody
