/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Fluctuations
public import QICLean.ManyBody.ChargeTransport.Torus
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.ManyBody.Dynamics.InteractionOperations
import QICLean.Analysis.Exponential.ApproximateEigenvector
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.ManyBody.ChargeTransport.FluxGenerator
import QICLean.ManyBody.ChargeTransport.TorusConnected
import QICLean.ManyBody.ChargeTransport.TorusGapped
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Hamiltonian.ExponentialClustering

/-!
# Quantization of the Hall conductance

Let `Ω` be the unique gapped ground state of a charge-conserving Hamiltonian on the torus `ℤ_L^d`.
For a direction `j` let `K^{(j)}` be the local fluctuation operator of the charge of the half torus
`{0 ≤ x_j < L / 2}` at its boundary `{x_j = 0}`. The Hall conductance for the directions `j₁` and
`j₂` is `κ = i ⟨Ω, [K^{(j₁)}, K^{(j₂)}] Ω⟩`. The unitary operator `e^{-2πi (Q^{(j₂)} - K^{(j₂)})}`,
with `Q^{(j₂)}` the charge in a strip around the same boundary, threads one unit of flux through
the torus. It transports the charge `2πκ` in the direction `j₁`, so that `2πκ` is close to an
integer by the index theorem.

## Main definitions

* `ManyBody.torusFluctuation` — the operator `K^{(j)}`.
* `ManyBody.hallConductance` — the Hall conductance.

## Main results

* `ManyBody.exists_hasRapidDecay_hallConductance` — quantization of the Hall conductance.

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
  localFluctuation (torusGraph d L) Φ q (halfTorus j) δ (L / 16)
    {i | T i ⊆ torusStrip j 0 (2 * R)}

/-- **The Hall conductance** `κ = i ⟨Ω, [K^{(j₁)}, K^{(j₂)}] Ω⟩` for the directions `j₁` and `j₂`.
Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, eq. `curvature`. -/
noncomputable def hallConductance (Φ : Interaction X T)
    (q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ) (δ : ℝ) (R : ℕ) (j₁ j₂ : Fin d)
    (Ω : EuclideanSpace ℂ (Config X)) : ℂ :=
  Complex.I * ⟪Ω, toEuclideanCLM (𝕜 := ℂ)
    (torusFluctuation Φ q δ R j₁ * torusFluctuation Φ q δ R j₂ -
      torusFluctuation Φ q δ R j₂ * torusFluctuation Φ q δ R j₁) Ω⟫_ℂ

theorem torusFluctuation_mem (Φ : Interaction X T)
    (q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ) (δ : ℝ) (R : ℕ) (j : Fin d) :
    torusFluctuation Φ q δ R j ∈ supportedOperators X (torusStrip j 0 (2 * R + L / 16)) :=
  supportedOperators_mono (graphNeighborhood_torusStrip_subset j 0 _ _)
    (localFluctuation_mem fun _ hi ↦ (Finset.mem_filter.mp hi).2)

/-- The Hall conductance is a real number. -/
theorem exists_real_hallConductance {Φ : Interaction X T}
    {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ} (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hq : IsOnSiteCharge q) (δ : ℝ) (R : ℕ) (j₁ j₂ : Fin d) (Ω : EuclideanSpace ℂ (Config X)) :
    ∃ x : ℝ, hallConductance Φ q δ R j₁ j₂ Ω = x := by
  have h₁ : (torusFluctuation Φ q δ R j₁).IsHermitian := isHermitian_localFluctuation hΦ hq
  have h₂ : (torusFluctuation Φ q δ R j₂).IsHermitian := isHermitian_localFluctuation hΦ hq
  set K₁ := torusFluctuation Φ q δ R j₁
  set K₂ := torusFluctuation Φ q δ R j₂
  have h : (Complex.I • (K₁ * K₂ - K₂ * K₁)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      h₁.eq, h₂.eq, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  refine ⟨_, Eq.symm (Eq.trans
    ((isSymmetric_toEuclideanLin_iff.mpr h).coe_re_inner_self_apply Ω) ?_)⟩
  change ⟪Ω, toEuclideanCLM (𝕜 := ℂ) (Complex.I • (K₁ * K₂ - K₂ * K₁)) Ω⟫_ℂ = _
  rw [map_smul, _root_.smul_apply, inner_smul_right]
  rfl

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

/-- The two strips of half width `L / 8` are disjoint. -/
private theorem disjoint_torusStrip_eighth (hL : 2 ≤ L) (j : Fin d) :
    Disjoint (torusStrip j 0 (L / 8)) (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) :=
  Finset.disjoint_left.mpr fun x hx hy ↦ by
    have h := le_natAbs_valMinAbs_sub_of_mem_torusStrip hx hy
    rw [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero] at h
    omega

/-- **The fluctuations on the torus.** The norm of `K^{(j)}`, and a complementary operator `K'` at
the other boundary such that `Q - K - K'` has small variance in the ground state. -/
private theorem exists_torusFluctuation_bounds (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ m : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {L : ℕ} [NeZero L], 64 * R + 1 ≤ L →
      ∀ {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction X T}
      {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}
      {E : ℝ} {Ω : EuclideanSpace ℂ (Config X)},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} → ∀ j : Fin d,
      ‖torusFluctuation Φ q δ R j‖ ≤ C * ((L : ℝ) + 1) ^ d ∧
      ∃ K' : Matrix (Config X) (Config X) ℂ, K'.IsHermitian ∧
        K' ∈ supportedOperators X (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) ∧
        vectorVariance Ω (regionCharge q (halfTorus j) - torusFluctuation Φ q δ R j - K') ≤
          (C * ((L : ℝ) + 1) ^ d * Real.exp (-(c * √(L / 16 : ℕ)))) ^ 2 := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    exists_vectorVariance_sub_localFluctuation_le hδ R vR b₀ (2 ^ d) m d
  refine ⟨C, c, hC, hc, ?_⟩
  intro L _ hL X _ _ ι _ T Φ q E Ω hΦ hHerm hq hm hcons hΩ hgap hline j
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
  refine ⟨(hn I).trans (by gcongr),
    localFluctuation (torusGraph d L) Φ q (halfTorus j) δ (L / 16) I',
    isHermitian_localFluctuation hHerm hq, ?_, ?_⟩
  · refine supportedOperators_mono ((graphNeighborhood_torusStrip_subset j _ (2 * R) _).trans
      (torusStrip_subset ?_)) (localFluctuation_mem fun i hi ↦ ((hmem' i).mp hi).2)
    simp only [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero]
    omega
  · refine (hv hΩ hgap hline (I₁ := I) (I₂ := I') (Finset.disjoint_left.mpr fun i hi hi' ↦
      ((hmem' i).mp hi').1 ((hmem i).mp hi)) fun i hi hi' ↦ ?_).trans (by gcongr)
    rcases subset_halfTorus_or_subset_torusStrip j (hΦ.edist_le i) with h | h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd ((hmem i).mpr h) hi
    · exact absurd ((hmem' i).mpr ⟨fun h' ↦ hi ((hmem i).mpr h'), h⟩) hi'

/-- **Quantization of the Hall conductance.** Fix the dimension of the torus, a gap `δ`, the
constants of a uniformly local interaction and a bound `m` on the on-site charges. There is a
function `g` of rapid decay such that the following holds for every side length `L`, all directions
`j₁` and `j₂` and every spin system on the torus `ℤ_L^d`. Let `Ω` be the unique ground state, with a
gap at least `δ`, of the Hamiltonian of such an interaction with Hermitian terms, each conserving
the total charge. Then `2π κ` is within `g(L)` of an integer, where `κ` is the Hall conductance for
the directions `j₁` and `j₂`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Theorem
`thm: hall`, for `d = 2`, `j₁ = 1` and `j₂ = 2`. -/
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
      ∃ k : ℤ, ‖2 * Real.pi * hallConductance Φ q δ R j₁ j₂ Ω - k‖ ≤ g L := by
  obtain ⟨CK, cK, hCK, hcK, hfl⟩ :=
    exists_torusFluctuation_bounds d hδ R vR b₀ m
  obtain ⟨CG, cG, hCG, hcG, hgen⟩ :=
    exists_interaction_regionCharge_sub_localFluctuation hδ R vR b₀ (2 ^ d) m d
  obtain ⟨f, hf, hf0, hconn⟩ := exists_hasRapidDecay_regionTransport d hcG
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) CG m (2 * Real.pi)
  obtain ⟨Cc, cc, hCc, hcc, hcl⟩ := exists_norm_ground_correlation_le hδ R vR b₀
  set P : ℕ → ℝ := fun L ↦ ((L : ℝ) + 1) ^ d with hP
  have hP1 (L : ℕ) : 1 ≤ P L := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
  -- the three small quantities
  set e₁ : ℕ → ℝ := fun L ↦ Real.exp (-(cK * √(L / 16 : ℕ))) with he₁
  set e₂ : ℕ → ℝ := fun L ↦ Real.exp (-(cc * (L / 16 : ℕ))) with he₂
  set e₃ : ℕ → ℝ := fun L ↦ Real.exp (-(cG * ((L / 64 : ℕ) : ℝ) ^ (1 / 2 : ℝ))) with he₃
  have hsixteen {h : ℕ → ℝ} (hh : HasRapidDecay h) : HasRapidDecay fun L ↦ h (L / 16) := by
    simpa only [Nat.div_div_eq_div_mul] using hh.half.half.half.half
  have he₁r : HasRapidDecay e₁ := hsixteen (h := fun r ↦ Real.exp (-(cK * √r)))
    (HasStretchedDecay.hasRapidDecay (C := 1) (c := cK) (α := 1 / 2)
      (fun r ↦ by rw [one_mul, Real.sqrt_eq_rpow]) hcK (by norm_num) fun _ ↦ (Real.exp_pos _).le)
  have he₂r : HasRapidDecay e₂ := hsixteen (h := fun r ↦ Real.exp (-(cc * r)))
    (hasRapidDecay_exp hcc)
  have he₃r : HasRapidDecay e₃ := by
    have h : HasRapidDecay fun r : ℕ ↦ Real.exp (-(cG * (r : ℝ) ^ (1 / 2 : ℝ))) :=
      HasStretchedDecay.hasRapidDecay (C := 1) (c := cG) (α := 1 / 2)
        (fun r ↦ by rw [one_mul]) hcG (by norm_num) fun _ ↦ (Real.exp_pos _).le
    simpa only [Nat.div_div_eq_div_mul] using hsixteen h.half.half
  have he₁0 (L : ℕ) : 0 < e₁ L := Real.exp_pos _
  have he₂0 (L : ℕ) : 0 < e₂ L := Real.exp_pos _
  have he₃0 (L : ℕ) : 0 < e₃ L := Real.exp_pos _
  have he₁1 (L : ℕ) : e₁ L ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  set ε : ℕ → ℝ := fun L ↦ CK * P L * e₁ L with hε
  have hε0 (L : ℕ) : 0 ≤ ε L := by have := hP1 L; have := he₁0 L; positivity
  -- the bound on the variance of the unitary operator
  set F : ℕ → ℝ := fun L ↦ f L + ((2 * Real.pi) ^ 2 * CK ^ 2 * (P L * (P L * e₁ L)) +
    4 * Cc * (P L * e₂ L)) with hF
  have hFr : HasRapidDecay F := hf.add ((((he₁r.pow_mul d).pow_mul d).const_mul _).add
    ((he₂r.pow_mul d).const_mul _))
  have hF0 (L : ℕ) : 0 ≤ (2 * Real.pi) ^ 2 * CK ^ 2 * (P L * (P L * e₁ L)) +
      4 * Cc * (P L * e₂ L) := by
    have := hP1 L; have := he₁0 L; have := he₂0 L; positivity
  have hfF (L : ℕ) : f L ≤ F L := le_add_of_nonneg_right (hF0 L)
  obtain ⟨g₀, hg₀, hidx⟩ := exists_hasRapidDecay_transportedCharge_of_isGapped d hδ R vR b₀ m hFr
    (2 * |m|)
  set B : ℕ → ℝ := fun L ↦
    2 * Real.pi * (2 * ε L * (P L * CG + P L * |m|) + 2 * (P L ^ 2 * CG * e₃ L) * (CK * P L)) +
    (f L + 2 * (2 * Real.pi) * ε L * (2 * (P L * CG) * (P L * |m|))) * (2 * Real.pi) with hB
  have hB0 (L : ℕ) : 0 ≤ B L := by
    have := hP1 L; have := hε0 L; have := he₃0 L; have := hf0 L; positivity
  have hBr : HasRapidDecay B := by
    have h1 := (he₁r.pow_mul d).pow_mul d
    refine (((h1.const_mul (2 * Real.pi * (2 * CK * (CG + |m|)))).add
      (((he₃r.pow_mul d).pow_mul d).pow_mul d |>.const_mul (2 * Real.pi * (2 * CG * CK)))).add
      ((hf.const_mul (2 * Real.pi)).add ((h1.pow_mul d).const_mul
        (2 * (2 * Real.pi) * CK * 2 * CG * |m| * (2 * Real.pi))))).mono fun L ↦ le_of_eq ?_
    congr 1
    simp only [hB, hε, hP]
    ring
  refine ⟨fun L ↦ (if L < 128 * (R + 1) then 1 else 0) + (B L + |g₀ L|),
    (hasRapidDecay_ite _).add (hBr.add hg₀.abs), ?_⟩
  intro L _ j₁ j₂ X _ _ ι _ T Φ q E Ω hΦ hHerm hq hm hcons hΩ hgap hline
  classical
  beta_reduce
  rcases Nat.lt_or_ge L (128 * (R + 1)) with hL | hL
  · obtain ⟨x, hx⟩ := exists_real_hallConductance hHerm hq δ R j₁ j₂ Ω
    refine ⟨round (2 * Real.pi * x), ?_⟩
    rw [hx, ite_eq_left hL]
    have h1 : (2 * Real.pi * (x : ℂ) - (round (2 * Real.pi * x) : ℤ) : ℂ) =
        ((2 * Real.pi * x - (round (2 * Real.pi * x) : ℤ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_sub_round (2 * Real.pi * x), hB0 L, abs_nonneg (g₀ L)]
  rw [ite_eq_right (by omega), zero_add]
  have hpi := Real.pi_pos
  have hP0 : 0 ≤ P L := zero_le_one.trans (hP1 L)
  have hcard (S : Finset (Fin d → ZMod L)) : (S.card : ℝ) ≤ P L := card_finset_torus_le S
  have hV : (Fintype.card (Fin d → ZMod L) : ℝ) ≤ P L := hcard Finset.univ
  have hlV : L / 16 ≤ Fintype.card (Fin d → ZMod L) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact (Nat.div_le_self _ _).trans (Nat.le_self_pow (Fin.pos j₁).ne' L)
  have hQn (D : Finset (Fin d → ZMod L)) : ‖regionCharge q D‖ ≤ P L * |m| :=
    (norm_regionCharge_le (fun v ↦ (hm v).trans (le_abs_self m)) _).trans
      (by gcongr; exact hcard _)
  have hH := Φ.isHermitian_hamiltonian hHerm
  -- the strips
  have hsub (j : Fin d) (a : ZMod L) (w w' : ℕ) (hw : w ≤ w') :
      torusStrip j a w ⊆ torusStrip j a w' := torusStrip_subset (by simpa using hw)
  have hdist (j : Fin d) : ∀ x ∈ torusStrip j 0 (L / 8),
      ∀ y ∈ torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8),
        ((L / 16 : ℕ) : ℕ∞) ≤ (torusGraph d L).edist x y := fun x hx y hy ↦ le_trans (by
      have := le_natAbs_valMinAbs_sub_of_mem_torusStrip hx hy
      exact_mod_cast (show L / 16 ≤ _ by omega)) (natAbs_valMinAbs_sub_le_torusGraph_edist j x y)
  have hdisj := disjoint_torusStrip_eighth (d := d) (L := L) (by omega)
  -- the fluctuations at both boundaries
  set K : Fin d → Matrix (Config X) (Config X) ℂ := torusFluctuation Φ q δ R with hK
  have hKh (j : Fin d) : (K j).IsHermitian := isHermitian_localFluctuation hHerm hq
  have hKmem (j : Fin d) : K j ∈ supportedOperators X (torusStrip j 0 (2 * R + L / 16)) :=
    torusFluctuation_mem Φ q δ R j
  have hKmem' (j : Fin d) : K j ∈ supportedOperators X (torusStrip j 0 (L / 8)) :=
    supportedOperators_mono (hsub _ _ _ _ (by omega)) (hKmem j)
  choose hKn K' hK'h hK'mem hvar using
    hfl (by omega) hΦ hHerm hq hm hcons hΩ hgap hline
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
  set Qm := regionCharge q (halfTorus j₂ \ (torusStrip j₂ 0 (L / 8) ∪
    torusStrip j₂ ((L / 2 : ℕ) : ZMod L) (L / 8))) with hQm
  set G' := regionCharge q (halfTorus j₂ ∩ torusStrip j₂ ((L / 2 : ℕ) : ZMod L) (L / 8)) - K' j₂
    with hG'
  have hG'mem : G' ∈ supportedOperators X (torusStrip j₂ ((L / 2 : ℕ) : ZMod L) (L / 8)) :=
    sub_mem (supportedOperators_mono Finset.inter_subset_right (hq.regionCharge_mem _)) (hK'mem j₂)
  have hG'h : G'.IsHermitian := (hq.isHermitian_regionCharge _).sub (hK'h j₂)
  have hA₂ : regionCharge q (halfTorus j₂) - K j₂ - K' j₂ = Ψ.hamiltonian + (Qm + G') := by
    rw [regionCharge_eq_add q (halfTorus j₂) (hdisj j₂), hΨham, hG']
    abel
  have hdQm : Disjoint (torusStrip j₂ 0 (L / 8)) (halfTorus j₂ \ (torusStrip j₂ 0 (L / 8) ∪
      torusStrip j₂ ((L / 2 : ℕ) : ZMod L) (L / 8))) :=
    Finset.disjoint_right.mpr fun x hx hx' ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hx')
  have hdQm' : Disjoint (halfTorus j₂ \ (torusStrip j₂ 0 (L / 8) ∪
      torusStrip j₂ ((L / 2 : ℕ) : ZMod L) (L / 8)))
      (torusStrip j₂ ((L / 2 : ℕ) : ZMod L) (L / 8)) :=
    Finset.disjoint_left.mpr fun x hx hx' ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ hx')
  have hcomm {A : Matrix (Config X) (Config X) ℂ}
      (hA : A ∈ supportedOperators X (torusStrip j₂ 0 (L / 8))) : Commute A (Qm + G') :=
    (commute_of_mem_supportedOperators_of_disjoint hA (hq.regionCharge_mem _) hdQm).add_right
      (commute_of_mem_supportedOperators_of_disjoint hA hG'mem (hdisj j₂))
  -- the unitary operator that threads a unit of flux
  set U := hermitianUnitaryPath Ψ.hamiltonian (-(2 * Real.pi)) with hU
  set U' := hermitianUnitaryPath G' (-(2 * Real.pi)) with hU'
  have hUU : U ∈ unitaryGroup (Config X) ℂ := SpectralFilter.hermitianUnitaryPath_mem_unitary hGh _
  have hUU' : U' ∈ unitaryGroup (Config X) ℂ :=
    SpectralFilter.hermitianUnitaryPath_mem_unitary hG'h _
  have hUH : Uᴴ = hermitianUnitaryPath Ψ.hamiltonian (2 * Real.pi) := by
    rw [hU, SpectralFilter.hermitianUnitaryPath_conjTranspose hGh, neg_neg]
  have hnorm1 {W : Matrix (Config X) (Config X) ℂ} (hW : W ∈ unitaryGroup (Config X) ℂ) :
      ‖W‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hW
  have hvarU : vectorVariance Ω U ≤ F L := by
    have h1 := hcl hΦ hHerm hΩ hgap hline (hdist j₂)
      (hermitianUnitaryPath_mem_supportedOperators hGmem (-(2 * Real.pi)))
      (hermitianUnitaryPath_mem_supportedOperators hG'mem (-(2 * Real.pi)))
    have h2 : Cc * ((torusStrip j₂ (0 : ZMod L) (L / 8)).card + 1) *
        Real.exp (-(cc * (L / 16 : ℕ))) * (‖U‖ * ‖U'‖) ≤ 2 * Cc * (P L * e₂ L) := by
      have := he₂0 L
      calc _ ≤ Cc * (P L + P L) * e₂ L * (1 * 1) := by
            gcongr
            exacts [hcard _, hP1 L, hnorm1 hUU, hnorm1 hUU']
        _ = _ := by ring
    have h3 := vectorVariance_hermitianUnitaryPath_two_pi_le hΩ hGh
      (hq.isHermitian_regionCharge _) hG'h
      (commute_of_mem_supportedOperators_of_disjoint hGmem (hq.regionCharge_mem _) hdQm)
      (commute_of_mem_supportedOperators_of_disjoint hGmem hG'mem (hdisj j₂))
      (commute_of_mem_supportedOperators_of_disjoint (hq.regionCharge_mem _) hG'mem hdQm')
      (hq.hermitianUnitaryPath_two_pi _) (hε0 L) (hA₂ ▸ hvar j₂) (h1.trans h2)
    refine h3.trans ?_
    have h7 : e₁ L * e₁ L ≤ e₁ L := mul_le_of_le_one_right (he₁0 L).le (he₁1 L)
    have h8 : (2 * Real.pi * ε L) ^ 2 ≤ (2 * Real.pi) ^ 2 * CK ^ 2 * (P L * (P L * e₁ L)) := by
      calc (2 * Real.pi * ε L) ^ 2 =
          (2 * Real.pi) ^ 2 * CK ^ 2 * (P L * (P L * (e₁ L * e₁ L))) := by
            simp only [hε]; ring
        _ ≤ _ := by gcongr
    have := hf0 L
    simp only [hF]
    linarith
  -- the transported charge is close to an integer
  have hconn' := hconn L j₁ (q := q) hCG.le le_rfl hSne hΨh hΨdec hq hm hΨc
  have h2pi : |2 * Real.pi| ≤ 2 * Real.pi := (abs_of_pos (by positivity)).le
  obtain ⟨hloc, hT, -⟩ := hconn' (2 * Real.pi) h2pi
  obtain ⟨k, hk⟩ := hidx L j₁
    (Tm := regionTransport Ψ q (halfTorus j₁) (torusStrip j₁ 0 (L / 8)) (2 * Real.pi))
    (Tp := regionTransport Ψ q (halfTorus j₁) (torusStrip j₁ ((L / 2 : ℕ) : ZMod L) (L / 8))
      (2 * Real.pi))
    hΦ hHerm hq hm hcons hΩ hgap hline hUU
    (fun S A hA n ↦ ⟨_, regionExpectation_mem_supportedOperators _ _, by
      rw [hUH]
      exact (hloc S A hA n).trans (by gcongr; exact hfF n)⟩)
    (isHermitian_regionTransport hΨh hq _ _ _) (isHermitian_regionTransport hΨh hq _ _ _)
    (regionTransport_mem hΨh hq _ _ _) (regionTransport_mem hΨh hq _ _ _)
    (by rw [hUH]; exact hT.trans (hfF L))
    (by rw [hermitianUnitaryPath_add_regionTransport hΨh hq, sub_self, norm_zero]
        exact (hf0 L).trans (hfF L))
    ((norm_regionTransport_le hΨh _ _ _).trans (by
      have h := norm_regionCharge_le (fun v ↦ (hm v).trans (le_abs_self m)) (halfTorus (L := L) j₁)
      have h' : ((halfTorus (L := L) j₁).card : ℝ) * |m| ≤
          Fintype.card (Fin d → ZMod L) * |m| := by
        gcongr
        exact Finset.card_le_univ _
      linarith))
    hvarU
  -- the current through the boundary
  set GW := (Ψ.restrict fun k ↦ S k ⊆ torusStrip j₁ 0 (L / 8)).hamiltonian with hGW
  set J := ∑ k with S k ⊆ torusStrip j₁ 0 (L / 8), chargeCurrent Ψ q (halfTorus j₁) k with hJ
  have hJeq : J = -Complex.I • (GW * regionCharge q (halfTorus j₁) -
      regionCharge q (halfTorus j₁) * GW) := sum_chargeCurrent_restrict Ψ q _ _
  have hGW₁ : GW ∈ supportedOperators X (torusStrip j₁ 0 (L / 8)) :=
    hamiltonian_restrict_mem_supportedOperators Ψ _
  have hGW₂ : GW ∈ supportedOperators X (torusStrip j₂ 0 (L / 8)) := sum_mem fun k _ ↦
    Interaction.forall_restrict_term (P := fun A ↦ A ∈ supportedOperators X _) (zero_mem _) (hΨS k)
  have hJmem : J ∈ supportedOperators X (torusStrip j₂ 0 (L / 8)) := by
    rw [hJeq]
    exact SMulMemClass.smul_mem _ (commutator_regionCharge_mem hq hGW₂ _)
  have hGWn : ‖GW‖ ≤ P L * CG := by
    refine (norm_sum_le_of_le _ fun k _ ↦ Ψ.norm_restrict_term_le _ k).trans
      ((hΨdec.sum_norm_term_le hcG.le hCG.le hSne).trans ?_)
    gcongr
  have hJn : ‖J‖ ≤ 2 * (P L * CG) * (P L * |m|) := by
    rw [hJeq, norm_smul, norm_neg, Complex.norm_I, one_mul]
    calc _ ≤ ‖GW‖ * ‖regionCharge q (halfTorus j₁)‖ + ‖regionCharge q (halfTorus j₁)‖ * ‖GW‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * ‖GW‖ * ‖regionCharge q (halfTorus j₁)‖ := by ring
      _ ≤ _ := by gcongr; exact hQn _
  -- the expectation of the current hardly changes in time
  have hstat (s : ℝ) (hs : |s| ≤ 2 * Real.pi) :
      ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (heisenbergEvolution Ψ.hamiltonian s J) Ω⟫_ℂ -
        ⟪Ω, toEuclideanCLM (𝕜 := ℂ) J Ω⟫_ℂ‖ ≤
        2 * (2 * Real.pi) * ε L * (2 * (P L * CG) * (P L * |m|)) := by
    rw [← heisenbergEvolution_add_of_commute (hcomm hGmem) (hcomm hJmem).symm s, ← hA₂]
    refine (norm_inner_conj_hermitianUnitaryPath_sub_le hΩ (hAh j₂) (hε0 L) (hvar j₂) J s).trans ?_
    have := hε0 L
    gcongr
  have hcur := norm_inner_regionTransport_add_le (Ψ := Ψ) (q := q) (Γ := halfTorus j₁)
    (W := torusStrip j₁ 0 (L / 8)) (τ := 2 * Real.pi) (e := f L) hΩ
    (a := ⟪Ω, toEuclideanCLM (𝕜 := ℂ) J Ω⟫_ℂ)
    (fun s hs ↦ (hconn' s hs).2.2 0 (.inl rfl)) hstat h2pi
  -- the expectation of the current is the Hall conductance
  set N : Finset κ := {k | ∃ x ∈ S k, ∃ y ∈ S k, ((L / 64 : ℕ) : ℕ∞) ≤ (torusGraph d L).edist x y}
    with hN
  have hNsum : ∑ k ∈ N, ‖Ψ.term k‖ ≤ P L ^ 2 * CG * e₃ L :=
    (hΨdec.sum_norm_term_of_lt_edist_le hcG.le (by norm_num) hCG.le fun k hk ↦
      (Finset.mem_filter.mp hk).2).trans (by have := he₃0 L; gcongr)
  have hζ := norm_commutator_hamiltonian_sub_restrict_le (Ψ := Ψ)
    (fun k ↦ S k ⊆ torusStrip j₁ 0 (L / 8)) hNsum (fun k hk ↦ by
      by_cases h : Disjoint (S k) (torusStrip j₁ 0 (2 * R + L / 16))
      · exact .inr h
      · obtain ⟨x, hx, hxD⟩ := Finset.not_disjoint_iff.mp h
        refine .inl fun y hy ↦ hsub j₁ 0 (2 * R + L / 16 + L / 64) _ (by omega) ?_
        refine graphNeighborhood_torusStrip_subset j₁ 0 _ _
          (mem_graphNeighborhood.mpr ⟨x, hxD, ?_⟩)
        by_contra h
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, y, hy, (not_le.mp h).le⟩))
    (hKmem j₁)
  have hcorner := norm_inner_commutator_sub_commutator_le hΩ (K₂ := K j₂) (G₁ := GW)
    (G₂ := Ψ.hamiltonian - GW)
    (Q₂ := regionCharge q (halfTorus j₂ ∩ torusStrip j₂ 0 (L / 8) ∩ torusStrip j₁ 0 (L / 8)))
    (Q₂' := regionCharge q ((halfTorus j₂ ∩ torusStrip j₂ 0 (L / 8)) \ torusStrip j₁ 0 (L / 8)))
    (hAh j₁) (hε0 L) (hvar j₁)
    (by
      rw [add_sub_cancel, hΨham, ← regionCharge_union _ (Finset.disjoint_sdiff_inter _ _).symm,
        Finset.union_comm, Finset.sdiff_union_inter])
    (commute_of_mem_supportedOperators_of_disjoint hGW₁ (hK'mem j₁) (hdisj j₁))
    (commute_of_mem_supportedOperators_of_disjoint (supportedOperators_mono
      Finset.inter_subset_right (hq.regionCharge_mem _)) (hK'mem j₁) (hdisj j₁))
    (hq.commute_regionCharge _ _)
    (commute_of_mem_supportedOperators_of_disjoint (hq.regionCharge_mem _) (hKmem' j₁)
      Finset.sdiff_disjoint) hζ
  have hhall : ‖hallConductance Φ q δ R j₁ j₂ Ω + ⟪Ω, toEuclideanCLM (𝕜 := ℂ) J Ω⟫_ℂ‖ ≤
      2 * ε L * (P L * CG + P L * |m|) + 2 * (P L ^ 2 * CG * e₃ L) * (CK * P L) := by
    have h1 : hallConductance Φ q δ R j₁ j₂ Ω + ⟪Ω, toEuclideanCLM (𝕜 := ℂ) J Ω⟫_ℂ =
        -Complex.I * (⟪Ω, toEuclideanCLM (𝕜 := ℂ) (GW * regionCharge q (halfTorus j₁) -
          regionCharge q (halfTorus j₁) * GW) Ω⟫_ℂ -
          ⟪Ω, toEuclideanCLM (𝕜 := ℂ) (K j₁ * K j₂ - K j₂ * K j₁) Ω⟫_ℂ) := by
      rw [hJeq, map_smul, _root_.smul_apply, inner_smul_right, hallConductance]
      ring
    rw [h1, norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine hcorner.trans ?_
    have := hε0 L
    have := he₃0 L
    gcongr
    exacts [hQn _, hKn _]
  refine ⟨k, ?_⟩
  set tr := ⟪Ω, toEuclideanCLM (𝕜 := ℂ) (regionTransport Ψ q (halfTorus j₁)
    (torusStrip j₁ 0 (L / 8)) (2 * Real.pi)) Ω⟫_ℂ
  set y := ⟪Ω, toEuclideanCLM (𝕜 := ℂ) J Ω⟫_ℂ
  have h1 : 2 * Real.pi * hallConductance Φ q δ R j₁ j₂ Ω - k =
      ((2 * Real.pi : ℝ) : ℂ) * (hallConductance Φ q δ R j₁ j₂ Ω + y) -
        (tr + ((2 * Real.pi : ℝ) : ℂ) * y) + (tr - k) := by
    push_cast
    ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
    (hk.trans (le_abs_self _)))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hcur
  exact add_le_add (mul_le_mul_of_nonneg_left hhall (by positivity)) hcur

end ManyBody
