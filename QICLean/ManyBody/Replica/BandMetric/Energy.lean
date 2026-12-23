/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.OperatorMean.EnergyBlock
public import QICLean.ManyBody.Replica.BandMetric.Prerequisites
public import QICLean.ManyBody.Replica.BandMetric.States
public import QICLean.ManyBody.Replica.BandMetric.EntropyGain
public import QICLean.ManyBody.Replica.Symbol.CoherentMeasure
public import QICLean.Algebra.Matrix.MatrixCyclicPathSum
public import QICLean.Analysis.Isometry.IsometricCompression
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Analysis.OperatorMean.FiniteTree
public import QICLean.Channel.OperatorMean.FilteringIntertwine

/-!
# The energy estimate of the transport proposition

Area-law paper, Proposition 7.4, display `transport:energy` (`06-transport.tex`
lines 417--426, proof lines 588--766): if `Hbar pre = E₀ pre`, then
$$\langle v,\bar Hv\rangle\le 2E_0+Ca^2\ell^C\sum_iW_i(p)\sum_{j\in\mathcal J_i}\pi_j
  \int m_{1/4}(u)\int\eta_{i,j}^{1/8}\,d\mu_{\sigma_{j,u}}\,du+o_k(1).$$

Proof outline:

* `commute_input_copyMean_of_not_mem_splitLeaves` — an unsplit leaf metric commutes with
  `hbar_i` (lines 359--364);
* `skewSquare_input_eq_symBandMetric` — at a split leaf only the exceptional band fails to
  commute, and the other factors cancel in `O_{i,j}` (lines 732--735);
* `splitEta_eq_splitBandEta` — `η_{i,j}` is the split entropy of the exceptional band;
* `trace_state_skewSquare_le` — Lemma 6.4 at every split term--leaf pair, with one common
  remainder (display `transport:symbol-cost`, lines 736--748);
* `exists_trace_skewSquare_le_of_splitSkewBoundAt`, `exists_energy_le_of_splitSkewBoundAt` —
  the symbol cost and the energy estimate with constants given by those of Lemma 6.4;
* `transport_of_relativePinBoundAt_of_splitSkewBoundAt`,
  `transport_of_relativePin_of_splitSkewBound` — Proposition 7.4 (`prop:transport`) assembling
  the derivative, entropy-gain, and energy estimates.
* `Matrix.Transport.re_star_dotProduct_mulVec_le_energy` (generic block argument) per
  term, then summation over `i` using `M^s v = pre / N` and `Hbar pre = E₀ pre`
  (lines 750--766).

The proofs are written from the paper; no Lean source was adapted.

It also contains the following results.

* `TensorPower.ReplicaTransport.TransportData.rootPath_compressed_bandProduct`: the transport root
  in supplied symmetric coordinates.
-/

@[expose] public section

section Energy

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator unitInterval
open Matrix Set Filter Topology PermutationRepresentation Entropy

noncomputable section

universe u

namespace TensorPower.ReplicaTransport

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ} [∀ v, NeZero (n v)]

section Helpers

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The nonsingular inverse of a matrix commutes with everything the matrix commutes with. -/
theorem _root_.Matrix.commute_inv_left {A X : Matrix m m ℂ} (h : Commute A X) :
    Commute A⁻¹ X := by
  by_cases hA : IsUnit A.det
  · have e : A⁻¹ * X * (A * A⁻¹) = A⁻¹ * (A * X) * A⁻¹ := by
      rw [h.eq]; simp only [Matrix.mul_assoc]
    change A⁻¹ * X = X * A⁻¹
    rw [Matrix.mul_nonsing_inv _ hA, Matrix.mul_one, ← Matrix.mul_assoc A⁻¹ A,
      Matrix.nonsing_inv_mul _ hA, Matrix.one_mul] at e
    exact e
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hA]
    exact Commute.zero_left X

/-- Conjugating by the square root of `A * R` with `R` commuting with `A` and `X` only sees
`A` (`06-transport.tex` lines 732--735). -/
theorem _root_.Matrix.PosDef.rpow_conj_mul_of_commute {A R X : Matrix m m ℂ} (hA : A.PosDef)
    (hR : R.PosDef) (hAR : Commute A R) (hRX : Commute R X) :
    (A * R) ^ (-(1 / 2) : ℝ) * X * (A * R) ^ (1 / 2 : ℝ) =
      A ^ (-(1 / 2) : ℝ) * X * A ^ (1 / 2 : ℝ) := by
  rw [hA.mul_rpow_of_commute hR hAR, hA.mul_rpow_of_commute hR hAR]
  have h1 : Commute (R ^ (-(1 / 2) : ℝ)) X := hR.commute_rpow_left hRX _
  have h2 : Commute (R ^ (-(1 / 2) : ℝ)) (A ^ (1 / 2 : ℝ)) :=
    (hA.commute_rpow hR hAR _ _).symm
  calc A ^ (-(1 / 2) : ℝ) * R ^ (-(1 / 2) : ℝ) * X * (A ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ))
      = A ^ (-(1 / 2) : ℝ) * (R ^ (-(1 / 2) : ℝ) * X) * A ^ (1 / 2 : ℝ) *
          R ^ (1 / 2 : ℝ) := by simp only [Matrix.mul_assoc]
    _ = A ^ (-(1 / 2) : ℝ) * X * (R ^ (-(1 / 2) : ℝ) * A ^ (1 / 2 : ℝ)) *
          R ^ (1 / 2 : ℝ) := by rw [h1.eq]; simp only [Matrix.mul_assoc]
    _ = A ^ (-(1 / 2) : ℝ) * X * A ^ (1 / 2 : ℝ) *
          (R ^ (-(1 / 2) : ℝ) * R ^ (1 / 2 : ℝ)) := by rw [h2.eq]; simp only [Matrix.mul_assoc]
    _ = A ^ (-(1 / 2) : ℝ) * X * A ^ (1 / 2 : ℝ) := by
          rw [hR.rpow_neg_mul_rpow, Matrix.mul_one]

/-- A product of pairwise commuting positive definite matrices is positive definite. -/
theorem _root_.Matrix.posDef_list_ofFn_prod {K : ℕ} (f : Fin K → Matrix m m ℂ)
    (hf : ∀ g, (f g).PosDef) (hcomm : ∀ g g', g ≠ g' → Commute (f g) (f g')) :
    (List.ofFn f).prod.PosDef := by
  induction K with
  | zero => simpa using Matrix.PosDef.one
  | succ K ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine (hf 0).mul_of_commute (ih _ (fun g => hf _) fun g g' hg => hcomm _ _ ?_) ?_
    · exact fun e => hg (Fin.succ_injective _ e)
    · refine Commute.list_prod_right _ _ fun M hM => ?_
      obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hM
      exact hcomm _ _ (Fin.succ_ne_zero g).symm

/-- **Single-factor reduction.** For pairwise commuting positive definite factors `f g'`, the
similarity transform by the square root of `∏_{g'} f g'` of a matrix commuting with every
factor except `f g` is the similarity transform by the square root of `f g`. -/
theorem _root_.Matrix.list_ofFn_prod_rpow_conj {K : ℕ} (f : Fin K → Matrix m m ℂ)
    (hf : ∀ g, (f g).PosDef) (hcomm : ∀ g g', g ≠ g' → Commute (f g) (f g')) (g : Fin K)
    {X : Matrix m m ℂ} (hX : ∀ g', g' ≠ g → Commute (f g') X) :
    (List.ofFn f).prod ^ (-(1 / 2) : ℝ) * X * (List.ofFn f).prod ^ (1 / 2 : ℝ) =
      f g ^ (-(1 / 2) : ℝ) * X * f g ^ (1 / 2 : ℝ) := by
  induction K with
  | zero => exact g.elim0
  | succ K ih =>
    have htailPD : (List.ofFn fun g' => f g'.succ).prod.PosDef :=
      Matrix.posDef_list_ofFn_prod _ (fun _ => hf _) fun a b hab =>
        hcomm _ _ fun e => hab (Fin.succ_injective _ e)
    have hcomm0 : Commute (f 0) (List.ofFn fun g' => f g'.succ).prod :=
      Commute.list_prod_right _ _ fun M hM => by
        obtain ⟨g', rfl⟩ := List.mem_ofFn.mp hM
        exact hcomm _ _ (Fin.succ_ne_zero g').symm
    rw [List.ofFn_succ, List.prod_cons]
    cases g using Fin.cases with
    | zero =>
      refine (hf 0).rpow_conj_mul_of_commute htailPD hcomm0 ?_
      refine Commute.list_prod_left _ _ fun M hM => ?_
      obtain ⟨g', rfl⟩ := List.mem_ofFn.mp hM
      exact hX _ (Fin.succ_ne_zero g')
    | succ g' =>
      rw [hcomm0.eq, htailPD.rpow_conj_mul_of_commute (hf 0) hcomm0.symm
        (hX 0 (Fin.succ_ne_zero g').symm)]
      exact ih _ (fun _ => hf _) (fun a b hab => hcomm _ _ fun e => hab (Fin.succ_injective _ e))
        g' fun a ha => hX _ fun e => ha (Fin.succ_injective _ e)

end Helpers

omit [∀ v, NeZero (n v)] in
/-- The copy permutations of a subsystem `Q` commute with the copy mean of an operator
supported in `Q`: they differ from permutations of entire copies by permutations of `Qᶜ`,
which act off the support. -/
theorem commute_permOp_subsystemPerm_copyMean_of_subset {k : ℕ} {Q D : Finset V}
    {h : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} (hh : ManyBody.IsSupportedOn h D) (hDQ : D ⊆ Q)
    (s : Equiv.Perm (Fin k)) :
    Commute (permOp (subsystemPerm k (fun v => Fin (n v)) Q) s) (copyMean n k h) := by
  set P := permOp (subsystemPerm k (fun v => Fin (n v)) Q) s
  set R := permOp (subsystemPerm k (fun v => Fin (n v)) Qᶜ) s
  set R' := permOp (subsystemPerm k (fun v => Fin (n v)) Qᶜ) s⁻¹
  have hRR : R * R' = 1 := by simp only [R, R', ← map_mul, mul_inv_cancel, map_one]
  have hcopy : permOp (copyPerm (∀ v, Fin (n v)) k) s = P * R :=
    permOp_of_eq_mul _ _ _ (fun g => copyPerm_eq_mul_compl Q g) s
  have hdisj : Disjoint Qᶜ D := disjoint_compl_left.mono_right hDQ
  have hR'c : Commute R' (copyMean n k h) := by
    unfold copyMean
    exact Commute.smul_right (Commute.sum_right _ _ _ fun j _ =>
      commute_permOp_subsystemPerm_siteOp_of_disjoint hh hdisj j s⁻¹) _
  have hX := commute_copyPerm_copyMean k h s
  rw [hcopy] at hX
  change P * copyMean n k h = copyMean n k h * P
  calc P * copyMean n k h = P * R * R' * copyMean n k h := by
        rw [Matrix.mul_assoc P, hRR, Matrix.mul_one]
    _ = P * R * copyMean n k h * R' := by
        rw [Matrix.mul_assoc (P * R), hR'c.eq, ← Matrix.mul_assoc]
    _ = copyMean n k h * (P * R) * R' := by rw [hX.eq]
    _ = copyMean n k h * P := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hRR, Matrix.mul_one]

omit [∀ v, NeZero (n v)] in
/-- A replica metric of a subsystem containing, or disjoint from, the support of `h`
commutes with the copy mean of `h` (`05-replicas.tex` lines 470--473). -/
theorem commute_replicaMetric_copyMean {t : ℝ} {k : ℕ} {Q D : Finset V}
    {h : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} (hh : ManyBody.IsSupportedOn h D)
    (hQD : D ⊆ Q ∨ Disjoint Q D) :
    Commute (replicaMetric (fun v => Fin (n v)) t k Q) (copyMean n k h) := by
  rcases hQD with hDQ | hQD
  · exact commute_labelObservable_of_forall_commute _
      (fun s => commute_permOp_subsystemPerm_copyMean_of_subset hh hDQ s) _
  · unfold copyMean
    exact Commute.smul_right (Commute.sum_right _ _ _ fun j _ =>
      commute_labelObservable_siteOp_of_disjoint hh hQD j _) _

omit [∀ v, NeZero (n v)] in
/-- A band metric commutes with the copy mean of an operator supported in one of its
parts (`05-replicas.tex` lines 470--473; `06-transport.tex` lines 359--364). -/
theorem commute_bandMetric_copyMean_of_contains {π : PYF V} (hπ : π.IsPartition) {t : ℝ}
    (k : ℕ) {D : Finset V} {h : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ}
    (hh : ManyBody.IsSupportedOn h D) (hD : π.Contains D) :
    Commute (bandMetric n t k π) (copyMean n k h) := by
  obtain ⟨hPY, hPF, hYF, -⟩ := hπ
  have key : (D ⊆ π.P ∨ Disjoint π.P D) ∧ (D ⊆ π.Y ∨ Disjoint π.Y D) ∧
      (D ⊆ π.F ∨ Disjoint π.F D) := by
    rcases hD with hD | hD | hD
    · exact ⟨Or.inl hD, Or.inr (hPY.symm.mono_right hD), Or.inr (hPF.symm.mono_right hD)⟩
    · exact ⟨Or.inr (hPY.mono_right hD), Or.inl hD, Or.inr (hYF.symm.mono_right hD)⟩
    · exact ⟨Or.inr (hPF.mono_right hD), Or.inr (hYF.mono_right hD), Or.inl hD⟩
  obtain ⟨kP, kY, kF⟩ := key
  unfold bandMetric leafMetric leafRoot
  refine Commute.pow_left ?_ 2
  exact ((Matrix.commute_inv_left (commute_replicaMetric_copyMean hh kP)).mul_left
    (Matrix.commute_inv_left (commute_replicaMetric_copyMean hh kF))).mul_left
      (commute_replicaMetric_copyMean hh kY)

/-- `x ^ (1/8) ≥ 0` for every real `x` (for `x < 0` the real power is
`exp(log x / 8) cos(π/8)`). -/
theorem rpow_one_div_eight_nonneg (x : ℝ) : 0 ≤ x ^ (1 / 8 : ℝ) := by
  rcases le_or_gt 0 x with hx | hx
  · exact Real.rpow_nonneg hx _
  · rw [Real.rpow_def_of_neg hx]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
      nlinarith [Real.pi_pos]

omit [DecidableEq V] [∀ v, NeZero (n v)] in
/-- The copy mean of a positive semidefinite operator is positive semidefinite. -/
theorem posSemidef_copyMean {k : ℕ} {h : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ}
    (hh : h.PosSemidef) : (copyMean n k h).PosSemidef := by
  unfold copyMean
  have hs : ∀ j : Fin k, (siteOp j h).PosSemidef := fun j => by
    rw [siteOp_eq_reindex]
    exact (hh.kronecker Matrix.PosSemidef.one).submatrix _
  have hsum := Matrix.posSemidef_sum Finset.univ fun j _ => hs j
  have hc : ((k : ℂ))⁻¹ = (((k : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc]
  exact hsum.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _)))

/-- A filtered vector of a nonzero vector is a unit vector. -/
theorem re_star_filteredVector_dotProduct {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} {pre : m → ℂ} (hN : 0 < Transport.filteredNormSq M pre) :
    (star (Transport.filteredVector M pre) ⬝ᵥ Transport.filteredVector M pre).re = 1 := by
  unfold Transport.filteredVector
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hs : star ((Real.sqrt (Transport.filteredNormSq M pre) : ℂ)⁻¹) *
      (Real.sqrt (Transport.filteredNormSq M pre) : ℂ)⁻¹ =
      (((Transport.filteredNormSq M pre)⁻¹ : ℝ) : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hN.le, Complex.ofReal_inv]
  rw [hs, Complex.re_ofReal_mul]
  exact inv_mul_cancel₀ hN.ne'

/-- The integrand `m_{1/4}(u) Tr(σ_{j,u} Q)` is integrable for every fixed matrix `Q`: the
transport state depends continuously on `u` through the unitary `M^{-iu}`, so the trace is
bounded by compactness of the unitary group. -/
theorem integrable_fourierWeight_mul_trace_transportState {m : Type*} [Fintype m]
    [DecidableEq m] {J : Type*} [DecidableEq J] (T' : MeanTree J) (A : J → Matrix m m ℂ)
    (v : m → ℂ) (j : J) (Q : Matrix m m ℂ) :
    MeasureTheory.Integrable fun u =>
      Transport.fourierWeight u * (Transport.transportState T' A v j u * Q).trace.re := by
  set G : Matrix m m ℂ → ℝ := fun U => (traceAdjointMap (T'.leafMap A j).toLinearMap
    (vecMulVec (U *ᵥ v) (star (U *ᵥ v))) * Q).trace.re with hGdef
  have hL : Continuous (traceAdjointMap (T'.leafMap A j).toLinearMap) :=
    LinearMap.continuous_of_finiteDimensional _
  have hG : Continuous G := by
    refine Complex.continuous_re.comp (Continuous.matrix_trace ?_)
    refine Continuous.matrix_mul (hL.comp ?_) continuous_const
    exact Continuous.matrix_vecMulVec (continuous_id.matrix_mulVec continuous_const)
      ((continuous_id.matrix_mulVec continuous_const).star)
  obtain ⟨c, hc⟩ := (isCompact_unitaryGroup m).exists_bound_of_continuousOn hG.continuousOn
  have hpath : Continuous fun u => Transport.imagPow (T'.eval A) u :=
    (continuous_hermitianUnitaryPath _).comp continuous_neg
  have hmem : ∀ u, Transport.imagPow (T'.eval A) u ∈ unitaryGroup m ℂ := fun u =>
    Matrix.mem_unitaryGroup_iff.mpr (hermitianUnitaryPath_mul_conjTranspose _
      (IsSelfAdjoint.log (a := T'.eval A)) _)
  have heq : (fun u => (Transport.transportState T' A v j u * Q).trace.re) =
      fun u => G (Transport.imagPow (T'.eval A) u) := rfl
  refine (Real.integrable_sinhRatioDensity (s := 1 / 4) ⟨by norm_num, by norm_num⟩).mul_bdd
    (c := c) ?_ (Filter.Eventually.of_forall fun u => ?_)
  · rw [heq]; exact (hG.comp hpath).aestronglyMeasurable
  · exact hc _ (hmem u)

omit [∀ v, NeZero (n v)] in
/-- The split entropy of one band is continuous in the one-copy vector. -/
theorem continuous_splitBandEta (π : PYF V) (D : Finset V) :
    Continuous fun θ : (∀ v, Fin (n v)) → ℂ =>
      splitBandEta n π D ((EuclideanSpace.equiv _ ℂ).symm θ) := by
  classical
  by_cases hP : π.SplitsToP D
  · have :
      (fun θ : (∀ v, Fin (n v)) → ℂ => splitBandEta n π D ((EuclideanSpace.equiv _ ℂ).symm θ)) =
        fun θ => moveEta n π (.toP (D ∩ π.Y)) ((EuclideanSpace.equiv _ ℂ).symm θ) := by
      funext θ; simp only [splitBandEta, moveEta, hP, ↓reduceIte]
    rw [this]; exact continuous_moveEta π _
  · have :
      (fun θ : (∀ v, Fin (n v)) → ℂ => splitBandEta n π D ((EuclideanSpace.equiv _ ℂ).symm θ)) =
        fun θ => moveEta n π (.toF (D ∩ π.Y)) ((EuclideanSpace.equiv _ ℂ).symm θ) := by
      funext θ; simp only [splitBandEta, moveEta, hP, ↓reduceIte]
    rw [this]; exact continuous_moveEta π _

namespace TransportData

variable {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H] {C : H → Type*}
  [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)] (D : TransportData V K H C)
  {ι : Type*} [Fintype ι] (E : EnergyTerms V n ι)

omit [Fintype H] [DecidableEq H] [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)]
  [∀ v, NeZero (n v)] in
/-- A terminal input is the product of the band metrics of its leaf. -/
theorem input_eq_prod (t : ℝ) (k : ℕ) (j : Σ h, Option (C h)) :
    D.input n t k j = (List.ofFn fun g => symBandMetric n t k (D.leafPart j g)).prod := by
  rcases j with ⟨h, _ | c⟩ <;> rfl

omit [∀ h, DecidableEq (C h)] [DecidableEq H] [Fintype ι] [∀ v, NeZero (n v)] in
theorem forall_contains_of_not_mem_splitLeaves {i : ι} {j : Σ h, Option (C h)}
    (hj : j ∉ D.splitLeaves E i) (g : Fin K) : (D.leafPart j g).Contains (E.support i) := by
  classical
  by_contra hg
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg⟩)

omit [Fintype ι] [∀ v, NeZero (n v)] in
/-- **Unsplit leaves commute with the term** (`06-transport.tex` lines 359--364). -/
theorem commute_input_copyMean_of_not_mem_splitLeaves (hD : D.IsAdmissible) {t : ℝ}
    (k : ℕ) (hEsupp : ∀ i, ManyBody.IsSupportedOn (E.term i) (E.support i)) {i : ι}
    {j : Σ h, Option (C h)} (hj : j ∉ D.splitLeaves E i) :
    Commute (D.input n t k j) (copyMean n k (E.term i)) := by
  rw [input_eq_prod]
  refine Commute.list_prod_left _ _ fun M hM => ?_
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hM
  exact commute_symBandMetric_of_commute (fun s => commute_copyPerm_copyMean k _ s)
    (commute_bandMetric_copyMean_of_contains (D.isPartition_leafPart hD j g) k (hEsupp i)
      (D.forall_contains_of_not_mem_splitLeaves E hj g))

omit [Fintype H] [DecidableEq H] [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)] [Fintype ι]
  [∀ v, NeZero (n v)] in
/-- At a split leaf with exceptional band `g`, every other band contains the support. -/
theorem contains_of_ne (hcompat : D.SupportCompatible E) {i : ι} {j : Σ h, Option (C h)}
    {g : Fin K} (hg : ¬ (D.leafPart j g).Contains (E.support i)) {g' : Fin K} (hg' : g' ≠ g) :
    (D.leafPart j g').Contains (E.support i) :=
  ((hcompat j i g).resolve_left hg).2 g' hg'

omit [Fintype H] [∀ h, Fintype (C h)] [Fintype ι] in
/-- Every terminal partition is a partition (no finiteness of the history data needed). -/
theorem isPartition_leafPart' (hD : D.IsAdmissible) (j : Σ h, Option (C h)) (g : Fin K) :
    (D.leafPart j g).IsPartition := by
  rcases j with ⟨h, _ | c⟩
  · exact hD.old_isPartition h g
  · exact Move.isPartition_apply (hD.old_isPartition h g) (hD.move_isValid h c g)

omit [Fintype H] [∀ h, Fintype (C h)] [Fintype ι] in
/-- **Single-band reduction at a split leaf** (`06-transport.tex` lines 732--735): if `g`
is the exceptional band of `D_i` at `j`, the other band factors cancel in
`O_{i,j} = A_j^{-1/2} hbar_i A_j^{1/2}`, so the skew square is that of the band metric. The
statement is for the band metrics on `𝒮_k` extended by the identity; against a symmetric
density matrix this is the skew square of `bandMetric` (`mul_skewSquare_symBandMetric`). -/
theorem skewSquare_input_eq_symBandMetric (hD : D.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hcomm : D.CrossBandCommute n t k)
        (hEsupp : ∀ i, ManyBody.IsSupportedOn (E.term i) (E.support i))
    (hcompat : D.SupportCompatible E) {i : ι} {j : Σ h, Option (C h)} {g : Fin K}
    (hg : ¬ (D.leafPart j g).Contains (E.support i)) :
    Transport.skewSquare (D.input n t k j) (copyMean n k (E.term i)) =
      Transport.skewSquare (symBandMetric n t k (D.leafPart j g)) (copyMean n k (E.term i)) := by
  have key := Matrix.list_ofFn_prod_rpow_conj (fun g => symBandMetric n t k (D.leafPart j g))
    (fun g => posDef_symBandMetric (D.isPartition_leafPart' hD j g) ht k)
    (fun g g' hgg => (D.crossBandCommute_iff t k).mp hcomm j j g g' hgg) g
    (X := copyMean n k (E.term i)) fun g' hg' =>
      commute_symBandMetric_of_commute (fun s => commute_copyPerm_copyMean k _ s)
        (commute_bandMetric_copyMean_of_contains (D.isPartition_leafPart' hD j g') k (hEsupp i)
          (D.contains_of_ne E hcompat hg hg'))
  rw [← input_eq_prod] at key
  simp only [Transport.skewSquare, key]

omit [Fintype H] [DecidableEq H] [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)] [Fintype ι]
  [∀ v, NeZero (n v)] in
/-- `η_{i,j}` is the split entropy of the unique exceptional band. -/
theorem splitEta_eq_splitBandEta (hcompat : D.SupportCompatible E) {i : ι}
    {j : Σ h, Option (C h)} {g : Fin K} (hg : ¬ (D.leafPart j g).Contains (E.support i))
    (θ : EuclideanSpace ℂ (∀ v, Fin (n v))) :
    D.splitEta E i j θ = splitBandEta n (D.leafPart j g) (E.support i) θ := by
  classical
  unfold splitEta
  refine Finset.sum_eq_single_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
    fun g' hg' hne => absurd (D.contains_of_ne E hcompat hg hne) ?_
  exact (Finset.mem_filter.mp hg').2

-- The remainder is a sum over the finite index type of the terms.
set_option linter.unusedFintypeInType false in
/-- **Symbol cost at the split leaves, at explicit constants** (`06-transport.tex`, display
`transport:symbol-cost`, lines 736--748). From the split case of Lemma 6.4 at threshold `c`,
constant `Csym` and exponent `esym`, the bound holds for `a ℓ ≤ min c (1/4)` with constant
`max Csym 0` and exponent `max esym 0`. -/
theorem exists_trace_skewSquare_le_of_splitSkewBoundAt {c Csym esym : ℝ}
    (hskew : SplitSkewBoundAt.{u} c Csym esym) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (n : V → ℕ) [∀ v, NeZero (n v)]
      {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H] {C : H → Type*}
      [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)] (D : TransportData V K H C)
      {ι : Type*} [Fintype ι] (E : EnergyTerms V n ι),
      D.IsAdmissible → (∀ i, 0 ≤ E.term i) → (∀ i, E.term i ≤ 1) →
      (∀ i, ManyBody.IsSupportedOn (E.term i) (E.support i)) → D.SupportCompatible E →
      ∀ {a ℓ : ℝ}, 0 < a → 1 ≤ ℓ → a * ℓ ≤ min c (1 / 4) →
      (∀ k, D.CrossBandCommute n (a / 2) k) →
      (∀ i, (D.splitLeaves E i).Nonempty → logDim n (E.support i) ≤ ℓ) →
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ k, 0 ≤ r k) ∧
        ∀ (k : ℕ) (i : ι), ∀ j ∈ D.splitLeaves E i,
          ∀ ρ : Matrix (Config k fun v => Fin (n v)) (Config k fun v => Fin (n v)) ℂ,
          ρ.PosSemidef → ρ.trace = 1 → symProj (copyPerm (∀ v, Fin (n v)) k) * ρ = ρ →
          (ρ * Transport.skewSquare (D.input n (a / 2) k j)
              (copyMean n k (E.term i))).trace.re ≤
            max Csym 0 * a ^ 2 * ℓ ^ max esym 0 * realCoherentIntegral k (base n) ρ (fun θ =>
              D.splitEta E i j ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ)) + r k := by
  intro V _ _ n _ K H _ _ C _ _ D ι _ E hD h0 h1 hEsupp hcompat a ℓ ha hℓ haℓ hcomm hℓD
  have haℓ' : a ≤ a * ℓ := le_mul_of_one_le_right ha.le hℓ
  have hac : a * ℓ ≤ c := haℓ.trans (min_le_left _ _)
  have ha4 : a * ℓ ≤ 1 / 4 := haℓ.trans (min_le_right _ _)
  have hex : ∀ x : ι × (Σ h, Option (C h)), ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ k, x.2 ∈ D.splitLeaves E x.1 →
        ∀ ρ : Matrix (Config k fun v => Fin (n v)) (Config k fun v => Fin (n v)) ℂ,
          ρ.PosSemidef → ρ.trace = 1 → symProj (copyPerm (∀ v, Fin (n v)) k) * ρ = ρ →
          (ρ * Transport.skewSquare (D.input n (a / 2) k x.2)
              (copyMean n k (E.term x.1))).trace.re ≤
            max Csym 0 * a ^ 2 * ℓ ^ max esym 0 * realCoherentIntegral k (base n) ρ (fun θ =>
              D.splitEta E x.1 x.2 ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ)) +
              r k := by
    rintro ⟨i, j⟩
    by_cases hj : j ∈ D.splitLeaves E i
    · obtain ⟨g, hg⟩ : ∃ g, ¬ (D.leafPart j g).Contains (E.support i) := by
        simpa [splitLeaves] using hj
      have hsplit := ((hcompat j i g).resolve_left hg).1
      have hlog : logDim n (E.support i) ≤ ℓ := hℓD i ⟨j, hj⟩
      have hL1 := one_le_logDim (n := n) (E.support i)
      have hlogc : 2 * (a / 2) * logDim n (E.support i) ≤ c := by
        rw [show 2 * (a / 2) = a by ring]
        exact (mul_le_mul_of_nonneg_left hlog ha.le).trans hac
      obtain ⟨r, hr, hbound⟩ := hskew n (D.leafPart j g) (D.isPartition_leafPart hD j g)
        (E.support i) (E.term i) (h0 i) (h1 i) (hEsupp i) hsplit (by linarith)
        (by linarith) hlogc
      refine ⟨r, hr, fun k _ ρ hρ htr hsymρ => ?_⟩
      have hb := hbound k ρ hρ htr hsymρ
      have hfun : (fun θ => D.splitEta E i j ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ)) =
          fun θ => splitBandEta n (D.leafPart j g) (E.support i)
            ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ) :=
        funext fun θ => by rw [D.splitEta_eq_splitBandEta E hcompat hg]
      dsimp only
      rw [D.skewSquare_input_eq_symBandMetric E hD (by linarith) (hcomm k) hEsupp hcompat hg,
        mul_skewSquare_symBandMetric (D.isPartition_leafPart hD j g) (by linarith)
          (fun s => commute_copyPerm_copyMean k _ s) hρ.isHermitian hsymρ, hfun]
      refine hb.trans (add_le_add ?_ le_rfl)
      have hI := TensorPower.realCoherentIntegral_nonneg (base n) hρ
        (f := fun θ => splitBandEta n
          (D.leafPart j g) (E.support i) ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ))
        fun θ => rpow_one_div_eight_nonneg _
      rw [show 2 * (a / 2) = a by ring]
      have hp1 : logDim n (E.support i) ^ esym ≤ ℓ ^ max esym 0 :=
        (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)).trans
          (Real.rpow_le_rpow (by linarith) hlog (le_max_right _ _))
      have hp0 : 0 ≤ logDim n (E.support i) ^ esym := Real.rpow_nonneg (by linarith) _
      gcongr
      exact le_max_left _ _
    · exact ⟨0, tendsto_const_nhds, fun k hk => absurd hk hj⟩
  choose r hr hbound using hex
  refine ⟨fun k => ∑ x, |r x k|, ?_, fun k => Finset.sum_nonneg fun x _ => abs_nonneg _, ?_⟩
  · simpa using tendsto_finsetSum Finset.univ fun x _ => (hr x).abs
  · intro k i j hj ρ hρ htr hs
    refine (hbound (i, j) k hj ρ hρ htr hs).trans (add_le_add le_rfl ?_)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |r x k|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ (i, j)))

/-- **Symbol cost at the split leaves** (`06-transport.tex`, display
`transport:symbol-cost`, lines 736--748): one remainder `r_k → 0` serves all split
term--leaf pairs, uniformly over density matrices on `𝒮_k`. The split case of Lemma 6.4 of
the source enters as the hypothesis `SplitSkewBound`. -/
theorem exists_trace_skewSquare_le_of_splitSkewBound (hskew : SplitSkewBound.{u}) :
    ∃ c₀ Csym esym : ℝ, 0 < c₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (n : V → ℕ) [∀ v, NeZero (n v)]
        {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H] {C : H → Type*}
        [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)] (D : TransportData V K H C)
        {ι : Type*} [Fintype ι] (E : EnergyTerms V n ι),
        D.IsAdmissible → (∀ i, 0 ≤ E.term i) → (∀ i, E.term i ≤ 1) →
        (∀ i, ManyBody.IsSupportedOn (E.term i) (E.support i)) → D.SupportCompatible E →
        ∀ {a ℓ : ℝ}, 0 < a → 1 ≤ ℓ → a * ℓ ≤ c₀ → (∀ k, D.CrossBandCommute n (a / 2) k) →
        (∀ i, (D.splitLeaves E i).Nonempty → logDim n (E.support i) ≤ ℓ) →
        ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ k, 0 ≤ r k) ∧
          ∀ (k : ℕ) (i : ι), ∀ j ∈ D.splitLeaves E i,
            ∀ ρ : Matrix (Config k fun v => Fin (n v)) (Config k fun v => Fin (n v)) ℂ,
            ρ.PosSemidef → ρ.trace = 1 → symProj (copyPerm (∀ v, Fin (n v)) k) * ρ = ρ →
            (ρ * Transport.skewSquare (D.input n (a / 2) k j)
                (copyMean n k (E.term i))).trace.re ≤
              Csym * a ^ 2 * ℓ ^ esym * realCoherentIntegral k (base n) ρ (fun θ =>
                D.splitEta E i j ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ)) + r k := by
  obtain ⟨_, _, _, hc, h⟩ := hskew
  exact ⟨_, _, _, lt_min hc (by norm_num), exists_trace_skewSquare_le_of_splitSkewBoundAt h⟩

section ContinuousSplitEta

omit [∀ v, NeZero (n v)] [Fintype H] [DecidableEq H] [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)]
  [Fintype ι] in
/-- The split entropy `η_{i,j}` of a term at a terminal leaf is continuous in the one-copy
vector (`06-transport.tex`, lines 342–347). -/
theorem continuous_splitEta (D : TransportData V K H C) (n : V → ℕ)
    (E : EnergyTerms V n ι) (i : ι) (j : Σ h, Option (C h)) :
    Continuous fun θ : (∀ v, Fin (n v)) → ℂ =>
      D.splitEta E i j ((EuclideanSpace.equiv _ ℂ).symm θ) := by
  unfold splitEta
  exact continuous_finsetSum _ fun g _ => continuous_splitBandEta _ _

omit [∀ v, NeZero (n v)] [Fintype H] [DecidableEq H] [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)]
  [Fintype ι] in
/-- `η_{i,j}^{1/8}` is continuous in the one-copy vector. -/
theorem continuous_splitEta_rpow (i : ι) (j : Σ h, Option (C h)) :
    Continuous fun θ : (∀ v, Fin (n v)) → ℂ =>
      D.splitEta E i j ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ) :=
  (D.continuous_splitEta n E i j).rpow_const fun _ => Or.inr (by norm_num)

end ContinuousSplitEta

/-- **Energy estimate at explicit constants** (area-law paper, Proposition 7.4, display
`transport:energy`, `06-transport.tex` lines 417--426 and 588--766). From the split case of
Lemma 6.4 at threshold `c`, constant `Csym` and exponent `esym`, the bound holds for
`a ℓ ≤ min c (1/4)` with constant `3/2 · max Csym 0` and exponent `max esym 0`. -/
theorem exists_energy_le_of_splitSkewBoundAt {c Csym esym : ℝ}
    (hskew : SplitSkewBoundAt.{u} c Csym esym) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (n : V → ℕ) [∀ v, NeZero (n v)]
      {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H] {C : H → Type*}
      [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)] (D : TransportData V K H C)
      {ι : Type*} [Fintype ι] (E : EnergyTerms V n ι),
      D.IsAdmissible → (∀ i, 0 ≤ E.term i) → (∀ i, E.term i ≤ 1) →
      (∀ i, ManyBody.IsSupportedOn (E.term i) (E.support i)) → D.SupportCompatible E →
      ∀ {a ℓ : ℝ}, 0 < a → 1 ≤ ℓ → a * ℓ ≤ min c (1 / 4) →
      (∀ k, D.CrossBandCommute n (a / 2) k) →
      (∀ i, (D.splitLeaves E i).Nonempty → logDim n (E.support i) ≤ ℓ) →
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
        ∀ (k : ℕ) (pre : Config k (fun v => Fin (n v)) → ℂ),
          pre ∈ symmetricSubspace k (fun v => Fin (n v)) → pre ≠ 0 → ∀ p ∈ Ioo (0 : ℝ) 1,
          ∀ E₀ : ℝ, E.replicaEnergy k *ᵥ pre = (E₀ : ℂ) • pre →
            let v := Transport.filteredVector (D.rootPath n (a / 2) k p) pre
            (star v ⬝ᵥ (E.replicaEnergy k *ᵥ v)).re ≤
              2 * E₀ + 3 / 2 * max Csym 0 * a ^ 2 * ℓ ^ max esym 0 *
                D.energyError E (a / 2) k pre p + r k := by
  intro V _ _ n _ K H _ _ C _ _ D ι _ E hD h0 h1 hEsupp hcompat a ℓ ha hℓ haℓ hcomm hℓD
  obtain ⟨r, hr, hr0, hbound⟩ := exists_trace_skewSquare_le_of_splitSkewBoundAt hskew n D E hD
    h0 h1 hEsupp hcompat ha hℓ haℓ hcomm hℓD
  generalize max Csym 0 = Csym at hbound ⊢
  generalize max esym 0 = esym at hbound ⊢
  refine ⟨fun k => 3 / 4 * (Fintype.card ι : ℝ) * r k, by
    simpa using hr.const_mul (3 / 4 * (Fintype.card ι : ℝ)), ?_⟩
  intro k pre hsym hpre p hp E₀ hE₀ v
  have ht : (0 : ℝ) ≤ a / 2 := by positivity
  set T' := D.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p) with hT'
  set A := D.input n (a / 2) k with hAdef
  set M := T'.eval A with hMdef
  set κ := Csym * a ^ 2 * ℓ ^ esym with hκ
  set W : ι → ℝ := fun i => ∑ j ∈ D.splitLeaves E i, T'.weight j with hW
  set h : ι → Matrix (Config k fun v => Fin (n v)) (Config k fun v => Fin (n v)) ℂ :=
    fun i => copyMean n k (E.term i) with hhdef
  have hA : ∀ j, (A j).PosDef := fun j => D.posDef_input hD ht (hcomm k) j
  have hw : ∀ j, 0 < T'.weight j := fun j => D.weight_tree_pos hD hp j
  have hM : M.PosDef := MeanTree.posDef_eval hA T'
  have hv1 : (star v ⬝ᵥ v).re = 1 :=
    re_star_filteredVector_dotProduct (Transport.filteredNormSq_pos hM hpre)
  -- the similarity part: `M^s v` is proportional to `pre`
  have hMv : M ^ (1 / 4 : ℝ) *ᵥ v =
      ((Real.sqrt (Transport.filteredNormSq M pre) : ℂ)⁻¹) • pre := by
    change M ^ (1 / 4 : ℝ) *ᵥ (((Real.sqrt (Transport.filteredNormSq M pre) : ℂ)⁻¹) •
      (M ^ (-(1 / 4) : ℝ) *ᵥ pre)) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hM.rpow_mul_rpow_neg, Matrix.one_mulVec]
  have hHv : E.replicaEnergy k *ᵥ (M ^ (1 / 4 : ℝ) *ᵥ v) =
      (E₀ : ℂ) • (M ^ (1 / 4 : ℝ) *ᵥ v) := by
    rw [hMv, Matrix.mulVec_smul, hE₀, smul_comm]
  have hsumA : ∑ i, 2 * (star (M ^ (-(1 / 4) : ℝ) *ᵥ v) ⬝ᵥ
      (h i *ᵥ (M ^ (1 / 4 : ℝ) *ᵥ v))).re = 2 * E₀ := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec]
    change 2 * (star (M ^ (-(1 / 4) : ℝ) *ᵥ v) ⬝ᵥ
      (E.replicaEnergy k *ᵥ (M ^ (1 / 4 : ℝ) *ᵥ v))).re = 2 * E₀
    rw [hHv, dotProduct_smul, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      (hM.rpow_isHermitian _).eq, Matrix.mulVec_mulVec, hM.rpow_neg_mul_rpow,
      Matrix.one_mulVec, smul_eq_mul, Complex.re_ofReal_mul, hv1, mul_one]
  -- the integrated symbol cost at one split term--leaf pair
  have hm : MeasureTheory.Integrable Transport.fourierWeight :=
    Real.integrable_sinhRatioDensity ⟨by norm_num, by norm_num⟩
  have hint : ∀ i, ∀ j ∈ D.splitLeaves E i,
      ∫ u, Transport.fourierWeight u *
          (Transport.transportState T' A v j u * Transport.skewSquare (A j) (h i)).trace.re ≤
        κ * (∫ u, Transport.fourierWeight u *
          realCoherentIntegral k (base n) (D.state n (a / 2) k pre p j u) (fun θ =>
            D.splitEta E i j ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ))) + r k / 2 := by
    intro i j hj
    set Q := coherentAverage k (base n) (fun θ =>
      D.splitEta E i j ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ))
    have hX : ∀ u, realCoherentIntegral k (base n) (D.state n (a / 2) k pre p j u) (fun θ =>
        D.splitEta E i j ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ)) =
        (Transport.transportState T' A v j u * Q).trace.re := fun u =>
      (trace_mul_coherentAverage k (base n) (D.continuous_splitEta_rpow E i j) _).symm
    simp_rw [hX]
    have i1 := integrable_fourierWeight_mul_trace_transportState T' A v j
      (Transport.skewSquare (A j) (h i))
    have i2 := integrable_fourierWeight_mul_trace_transportState T' A v j Q
    calc ∫ u, Transport.fourierWeight u *
          (Transport.transportState T' A v j u * Transport.skewSquare (A j) (h i)).trace.re
        ≤ ∫ u, (κ * (Transport.fourierWeight u *
            (Transport.transportState T' A v j u * Q).trace.re) +
            r k * Transport.fourierWeight u) := by
          refine MeasureTheory.integral_mono i1 ((i2.const_mul κ).add (hm.const_mul (r k)))
            fun u => ?_
          have hb : (Transport.transportState T' A v j u *
              Transport.skewSquare (A j) (h i)).trace.re ≤
              κ * (Transport.transportState T' A v j u * Q).trace.re + r k := by
            rw [← hX u]
            exact hbound k i j hj _ (D.posSemidef_state hD ht (hcomm k) pre p j u)
              (D.trace_state hD ht (hcomm k) hpre hp j u)
              (D.symProj_mul_state hD ht (hcomm k) hsym p j u)
          have hm0 : 0 ≤ Transport.fourierWeight u :=
            (Real.sinhRatioDensity_pos ⟨by norm_num, by norm_num⟩ u).le
          calc Transport.fourierWeight u *
                (Transport.transportState T' A v j u * Transport.skewSquare (A j) (h i)).trace.re
              ≤ Transport.fourierWeight u *
                (κ * (Transport.transportState T' A v j u * Q).trace.re + r k) :=
                mul_le_mul_of_nonneg_left hb hm0
            _ = _ := by ring
      _ = κ * (∫ u, Transport.fourierWeight u *
            (Transport.transportState T' A v j u * Q).trace.re) + r k / 2 := by
          rw [MeasureTheory.integral_add (i2.const_mul κ) (hm.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            Real.integral_sinhRatioDensity ⟨by norm_num, by norm_num⟩]
          ring
  -- one term
  have hW0 : ∀ i, 0 ≤ W i := fun i => Finset.sum_nonneg fun j _ => (hw j).le
  have hW1 : ∀ i, W i ≤ 1 := fun i => by
    rw [← T'.sum_weight]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ => (hw j).le
  have step : ∀ i, (star v ⬝ᵥ (h i *ᵥ v)).re ≤
      2 * (star (M ^ (-(1 / 4) : ℝ) *ᵥ v) ⬝ᵥ (h i *ᵥ (M ^ (1 / 4 : ℝ) *ᵥ v))).re +
        3 / 2 * κ * (W i * ∑ j ∈ D.splitLeaves E i, T'.weight j *
          ∫ u, Transport.fourierWeight u *
            realCoherentIntegral k (base n) (D.state n (a / 2) k pre p j u) (fun θ =>
              D.splitEta E i j ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ))) +
        3 / 4 * r k * (W i * W i) := by
    intro i
    refine (Transport.re_star_dotProduct_mulVec_le_energy T' hA hw
      (posSemidef_copyMean (Matrix.nonneg_iff_posSemidef.mp (h0 i))) (D.splitLeaves E i)
      (fun j hj => D.commute_input_copyMean_of_not_mem_splitLeaves E hD k hEsupp hj) v).trans ?_
    have hle := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hint i j hj) (hw j).le
    have e : ∑ j ∈ D.splitLeaves E i, T'.weight j * (κ * (∫ u, Transport.fourierWeight u *
          realCoherentIntegral k (base n) (D.state n (a / 2) k pre p j u) (fun θ =>
            D.splitEta E i j ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ))) + r k / 2) =
        κ * ∑ j ∈ D.splitLeaves E i, T'.weight j * (∫ u, Transport.fourierWeight u *
          realCoherentIntegral k (base n) (D.state n (a / 2) k pre p j u) (fun θ =>
            D.splitEta E i j ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ))) +
        r k / 2 * W i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e] at hle
    have h2 := mul_le_mul_of_nonneg_left hle (by linarith [hW0 i] : (0 : ℝ) ≤ 3 / 2 * W i)
    change _ + 3 / 2 * W i * _ ≤ _
    linear_combination h2
  -- summation over the terms
  have hsplit : ∀ i, D.splitWeight E i p = W i := fun i => rfl
  calc (star v ⬝ᵥ (E.replicaEnergy k *ᵥ v)).re = ∑ i, (star v ⬝ᵥ (h i *ᵥ v)).re := by
        rw [EnergyTerms.replicaEnergy, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    _ ≤ ∑ i, (2 * (star (M ^ (-(1 / 4) : ℝ) *ᵥ v) ⬝ᵥ (h i *ᵥ (M ^ (1 / 4 : ℝ) *ᵥ v))).re +
        3 / 2 * κ * (W i * ∑ j ∈ D.splitLeaves E i, T'.weight j *
          ∫ u, Transport.fourierWeight u *
            realCoherentIntegral k (base n) (D.state n (a / 2) k pre p j u) (fun θ =>
              D.splitEta E i j ((EuclideanSpace.equiv _ ℂ).symm θ) ^ (1 / 8 : ℝ))) +
        3 / 4 * r k * (W i * W i)) := Finset.sum_le_sum fun i _ => step i
    _ = 2 * E₀ + 3 / 2 * κ * D.energyError E (a / 2) k pre p +
        3 / 4 * r k * ∑ i, W i * W i := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumA, ← Finset.mul_sum,
        ← Finset.mul_sum]
      rfl
    _ ≤ 2 * E₀ + 3 / 2 * Csym * a ^ 2 * ℓ ^ esym * D.energyError E (a / 2) k pre p +
        3 / 4 * (Fintype.card ι : ℝ) * r k := by
      have hWW : ∑ i, W i * W i ≤ Fintype.card ι := by
        calc ∑ i, W i * W i ≤ ∑ _i : ι, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => by nlinarith [hW0 i, hW1 i]
          _ = Fintype.card ι := by simp
      have := mul_le_mul_of_nonneg_left hWW (by linarith [hr0 k] : (0 : ℝ) ≤ 3 / 4 * r k)
      rw [hκ]
      linarith

/-- **Energy estimate** (area-law paper, Proposition 7.4, display `transport:energy`,
`06-transport.tex` lines 417--426 and 588--766). The split weight `W_i(p)` enters twice;
the remainder is uniform in `p`, in `pre` and in the replica state; support dimensions
enter the coefficient only through `ℓ`. The split case of Lemma 6.4 of the source enters as
the hypothesis `SplitSkewBound`. -/
theorem exists_energy_le_of_splitSkewBound (hskew : SplitSkewBound.{u}) :
    ∃ c₀ Cen een : ℝ, 0 < c₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (n : V → ℕ) [∀ v, NeZero (n v)]
        {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H] {C : H → Type*}
        [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)] (D : TransportData V K H C)
        {ι : Type*} [Fintype ι] (E : EnergyTerms V n ι),
        D.IsAdmissible → (∀ i, 0 ≤ E.term i) → (∀ i, E.term i ≤ 1) →
        (∀ i, ManyBody.IsSupportedOn (E.term i) (E.support i)) → D.SupportCompatible E →
        ∀ {a ℓ : ℝ}, 0 < a → 1 ≤ ℓ → a * ℓ ≤ c₀ → (∀ k, D.CrossBandCommute n (a / 2) k) →
        (∀ i, (D.splitLeaves E i).Nonempty → logDim n (E.support i) ≤ ℓ) →
        ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
          ∀ (k : ℕ) (pre : Config k (fun v => Fin (n v)) → ℂ),
            pre ∈ symmetricSubspace k (fun v => Fin (n v)) → pre ≠ 0 → ∀ p ∈ Ioo (0 : ℝ) 1,
            ∀ E₀ : ℝ, E.replicaEnergy k *ᵥ pre = (E₀ : ℂ) • pre →
              let v := Transport.filteredVector (D.rootPath n (a / 2) k p) pre
              (star v ⬝ᵥ (E.replicaEnergy k *ᵥ v)).re ≤
                2 * E₀ + Cen * a ^ 2 * ℓ ^ een * D.energyError E (a / 2) k pre p + r k := by
  obtain ⟨_, _, _, hc, h⟩ := hskew
  exact ⟨_, _, _, lt_min hc (by norm_num), exists_energy_le_of_splitSkewBoundAt h⟩

end TransportData

end TensorPower.ReplicaTransport

end

end Energy

section RootCompression

/-!
## The transport root in supplied symmetric coordinates

The actual transport root intertwines with the ordered product of the
means of its compressed raw band metrics. The terminal labels, weighted
tree, interpolation parameter and symmetric coordinates are retained.

The statement concerns arbitrary admissible transport data. Identifying
physical regions and changing the description of the sites are separate
applications. Real powers and the filtering normalization can subsequently
be transported by the existing rectangular-intertwining theorems.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, `06-transport.tex`, `transport:means`, lines 57--61,
120--128 and 268--286; `07-comparators.tex`, `comparator:metrics`,
lines 80--110, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

open Matrix PermutationRepresentation Entropy
open scoped Matrix ComplexOrder MatrixOrder unitInterval

noncomputable section

namespace TensorPower.ReplicaTransport.TransportData

/-- The root of the actual transport tree intertwines with the ordered
product of the means of its compressed raw band metrics. Both sides use
the same supplied isometry, terminal labels and interpolation parameter.

Source: area-law manuscript, `06-transport.tex`, `transport:means`, lines
57--61, 120--128 and 268--286; `07-comparators.tex`, `comparator:metrics`,
lines 80--110, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem rootPath_compressed_bandProduct
    {V : Type*} [Fintype V] [DecidableEq V]
    (n : V → ℕ) [∀ v, NeZero (n v)]
    {K : ℕ} {H : Type*} [DecidableEq H] {C : H → Type*}
    [∀ h, DecidableEq (C h)]
    (D : TransportData V K H C) (hD : D.IsAdmissible)
    {t : ℝ} (ht : 0 ≤ t) (k d : ℕ)
    (hcomm : D.CrossBandCommute n t k)
    (Z : Matrix (Config k (fun v ↦ Fin (n v))) (Fin d) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = symProj (copyPerm (∀ v, Fin (n v)) k)) (p : ℝ) :
    let T := D.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)
    let A := fun j g ↦ bandMetric n t k (D.leafPart j g)
    let B := fun j g ↦ Zᴴ * A j g * Z
    let M := (List.ofFn fun g : Fin K ↦ T.eval (B · g)).prod
    M.PosDef ∧ D.rootPath n t k p * Z = Z * M := by
  classical
  intro T A B M
  have hleaf (j : Σ h, Option (C h)) (g : Fin K) :
      (B j g).PosDef ∧ A j g * Z = Z * B j g :=
    let h := (posDef_bandMetric
      (D.isPartition_leafPart hD j g) ht k).compression_of_projection_intertwine hZ hZZ
      (commute_symProj_bandMetric t k (D.leafPart j g)).symm.eq
      (commute_symProj_bandMetric t k (D.leafPart j g)).symm
    ⟨h.2.1, h.2.2.1⟩
  have hPZ : symProj (copyPerm (∀ v, Fin (n v)) k) * Z = Z := by
    rw [← hZZ, Matrix.mul_assoc, hZ, Matrix.mul_one]
  have hext (j : Σ h, Option (C h)) (g : Fin K) :
      symBandMetric n t k (D.leafPart j g) * Z = Z * B j g := by
    simpa only [symBandMetric, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
      (commute_symProj_bandMetric t k (D.leafPart j g)).eq, Matrix.mul_assoc,
      hPZ, sub_self, add_zero] using (hleaf j g).2
  have hBcomm (j j' : Σ h, Option (C h)) (g g' : Fin K) (hgg' : g ≠ g') :
      Commute (B j g) (B j' g') :=
    Matrix.commute_of_isometric_intertwine hZ (hext j g) (hext j' g')
      ((D.crossBandCommute_iff (n := n) t k).mp hcomm j j' g g' hgg')
  have hM : M.PosDef :=
    MeanTree.posDef_listProd_ofFn
      (fun g ↦ MeanTree.posDef_eval (fun j ↦ (hleaf j g).1) T)
      (fun g g' hgg' ↦ MeanTree.commute_eval_band
        (fun j g ↦ (hleaf j g).1) hBcomm T hgg')
  have hband (g : Fin K) :
      T.eval (fun j ↦ symBandMetric n t k (D.leafPart j g)) * Z =
        Z * T.eval (B · g) :=
    MeanTree.eval_intertwine
      (fun j ↦ posDef_symBandMetric (D.isPartition_leafPart hD j g) ht k)
      (fun j ↦ (hleaf j g).1) Z (fun j ↦ hext j g) T
  have hprod :
      (List.ofFn fun g ↦ T.eval (fun j ↦ symBandMetric n t k (D.leafPart j g))).prod * Z =
        Z * M := Matrix.listProd_ofFn_intertwine Z hband
  have hroot : D.rootPath n t k p =
      (List.ofFn fun g ↦ T.eval (fun j ↦ symBandMetric n t k (D.leafPart j g))).prod :=
    (congrArg (fun inputs ↦ T.eval inputs)
      (funext (D.input_eq_prod (n := n) t k))).trans
      (MeanTree.eval_listProd_ofFn
        (fun j g ↦ posDef_symBandMetric (D.isPartition_leafPart hD j g) ht k)
        ((D.crossBandCommute_iff (n := n) t k).mp hcomm) T)
  exact ⟨hM, (congrArg (fun L ↦ L * Z) hroot).trans hprod⟩

end TensorPower.ReplicaTransport.TransportData

end

end RootCompression

section Proposition

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator unitInterval
open Matrix Set Filter Topology PermutationRepresentation Entropy

noncomputable section

universe u

namespace TensorPower.ReplicaTransport

/-- **Proposition 7.4 at explicit constants** (area-law paper, `prop:transport`,
`06-transport.tex` lines 377--434). From Lemma 6.3 in the form `RelativePinBoundAt c₁ Cpin
epin` and the split-leaf skew bound in the form `SplitSkewBoundAt c₂ Csym esym`, the
proposition holds for `a ℓ ≤ min (min c₁ (1/4)) (min c₂ (1/4))`, with entropy constant
`|Cpin| / 2` and exponent `max epin 0`, and energy constant `3/2 · max Csym 0` and exponent
`max esym 0`. -/
theorem transport_of_relativePinBoundAt_of_splitSkewBoundAt {c₁ Cpin epin c₂ Csym esym : ℝ}
    (hpin : RelativePinBoundAt.{u} c₁ Cpin epin) (hskew : SplitSkewBoundAt.{u} c₂ Csym esym) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (n : V → ℕ) [∀ v, NeZero (n v)]
      {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H] {C : H → Type*}
      [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)] (D : TransportData V K H C)
      {ι : Type*} [Fintype ι] (E : EnergyTerms V n ι),
      D.IsAdmissible → (∀ i, 0 ≤ E.term i) → (∀ i, E.term i ≤ 1) →
      (∀ i, ManyBody.IsSupportedOn (E.term i) (E.support i)) → D.SupportCompatible E →
      ∀ {a ℓ : ℝ}, 0 < a → 1 ≤ ℓ → a * ℓ ≤ min (min c₁ (1 / 4)) (min c₂ (1 / 4)) →
      (∀ k, D.CrossBandCommute n (a / 2) k) →
      (∀ h c g, logDim n (D.move h c g).subsystem ≤ ℓ) →
      (∀ i, (D.splitLeaves E i).Nonempty → logDim n (E.support i) ≤ ℓ) →
      ∃ β r : ℕ → ℝ, (β =O[atTop] fun k : ℕ => Real.log (k + 1)) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ (k : ℕ) (pre : Config k (fun v => Fin (n v)) → ℂ),
          pre ∈ symmetricSubspace k (fun v => Fin (n v)) → pre ≠ 0 → ∀ p ∈ Ioo (0 : ℝ) 1,
            HasDerivAt
              (fun q => -Real.log (Transport.filteredNormSq (D.rootPath n (a / 2) k q) pre))
              (D.exactDerivative n (a / 2) k pre p) p ∧
            (k : ℝ) * a * D.entropyGain n (a / 2) k pre p -
                |Cpin| / 2 * k * a * K * a ^ (1 / 4 : ℝ) * ℓ ^ max epin 0 - β k ≤
              D.exactDerivative n (a / 2) k pre p ∧
            ∀ E₀ : ℝ, E.replicaEnergy k *ᵥ pre = (E₀ : ℂ) • pre →
              let v := Transport.filteredVector (D.rootPath n (a / 2) k p) pre
              (star v ⬝ᵥ (E.replicaEnergy k *ᵥ v)).re ≤
                2 * E₀ + 3 / 2 * max Csym 0 * a ^ 2 * ℓ ^ max esym 0 *
                  D.energyError E (a / 2) k pre p + r k := by
  intro V _ _ n _ K H _ _ C _ _ D ι _ E hD hE0 hE1 hEs hcompat a ℓ ha hℓ haℓ hcomm hℓm hℓs
  obtain ⟨β, hβ, hent⟩ := TransportData.exists_entropyGain_le_exactDerivative_of_relativePinBoundAt
    hpin n D hD ha hℓ (haℓ.trans (min_le_left _ _)) hcomm hℓm
  obtain ⟨r, hr, hen⟩ := TransportData.exists_energy_le_of_splitSkewBoundAt hskew n D E hD hE0
    hE1 hEs hcompat ha hℓ (haℓ.trans (min_le_right _ _)) hcomm hℓs
  refine ⟨β, r, hβ, hr, fun k pre hpre hne p hp => ⟨?_, hent k pre hpre hne p hp,
    fun E₀ hE => hen k pre hpre hne p hp E₀ hE⟩⟩
  exact D.hasDerivAt_exactDerivative hD (by positivity) (hcomm k) hne hp

/-- **Proposition 7.4, entropy and energy transport** (area-law paper, `prop:transport`,
`06-transport.tex` lines 377--434), assuming the relative coherent pin of Lemma 6.3 and the
split-leaf skew bound of Lemma 6.4 in the forms `RelativePinBound` and `SplitSkewBound`.
Both are proved (`relativePinBound`, `splitSkewBound`), and `transport` states the
proposition without them. The hypothesis `D.CrossBandCommute` is the
source's cross-band commutation on `𝒮_k` (`06-transport.tex` lines 273--276). -/
theorem transport_of_relativePin_of_splitSkewBound (hpin : RelativePinBound.{u})
    (hskew : SplitSkewBound.{u}) :
    ∃ c₀ Cent eent Cen een : ℝ, 0 < c₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (n : V → ℕ) [∀ v, NeZero (n v)]
        {K : ℕ} {H : Type*} [Fintype H] [DecidableEq H] {C : H → Type*}
        [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)] (D : TransportData V K H C)
        {ι : Type*} [Fintype ι] (E : EnergyTerms V n ι),
        D.IsAdmissible → (∀ i, 0 ≤ E.term i) → (∀ i, E.term i ≤ 1) →
        (∀ i, ManyBody.IsSupportedOn (E.term i) (E.support i)) → D.SupportCompatible E →
        ∀ {a ℓ : ℝ}, 0 < a → 1 ≤ ℓ → a * ℓ ≤ c₀ → (∀ k, D.CrossBandCommute n (a / 2) k) →
        (∀ h c g, logDim n (D.move h c g).subsystem ≤ ℓ) →
        (∀ i, (D.splitLeaves E i).Nonempty → logDim n (E.support i) ≤ ℓ) →
        ∃ β r : ℕ → ℝ, (β =O[atTop] fun k : ℕ => Real.log (k + 1)) ∧ Tendsto r atTop (𝓝 0) ∧
          ∀ (k : ℕ) (pre : Config k (fun v => Fin (n v)) → ℂ),
            pre ∈ symmetricSubspace k (fun v => Fin (n v)) → pre ≠ 0 → ∀ p ∈ Ioo (0 : ℝ) 1,
              HasDerivAt
                (fun q => -Real.log (Transport.filteredNormSq (D.rootPath n (a / 2) k q) pre))
                (D.exactDerivative n (a / 2) k pre p) p ∧
              (k : ℝ) * a * D.entropyGain n (a / 2) k pre p -
                  Cent * k * a * K * a ^ (1 / 4 : ℝ) * ℓ ^ eent - β k ≤
                D.exactDerivative n (a / 2) k pre p ∧
              ∀ E₀ : ℝ, E.replicaEnergy k *ᵥ pre = (E₀ : ℂ) • pre →
                let v := Transport.filteredVector (D.rootPath n (a / 2) k p) pre
                (star v ⬝ᵥ (E.replicaEnergy k *ᵥ v)).re ≤
                  2 * E₀ + Cen * a ^ 2 * ℓ ^ een * D.energyError E (a / 2) k pre p + r k := by
  obtain ⟨_, _, _, hc₁, hpin⟩ := hpin
  obtain ⟨_, _, _, hc₂, hskew⟩ := hskew
  exact ⟨_, _, _, _, _, lt_min (lt_min hc₁ (by norm_num)) (lt_min hc₂ (by norm_num)),
    transport_of_relativePinBoundAt_of_splitSkewBoundAt hpin hskew⟩

end TensorPower.ReplicaTransport

end

end Proposition
