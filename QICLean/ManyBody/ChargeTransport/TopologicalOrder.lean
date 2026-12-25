/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.PatchClustering
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.Algebra.Hermitian.OrthogonalProjection
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.ManyBody.ChargeTransport.ConservedShells
import QICLean.ManyBody.ChargeTransport.Index
import QICLean.ManyBody.ChargeTransport.PatchIndex
import QICLean.ManyBody.Dynamics.RapidDecay

/-!
# The rational index with topological order

If local observables do not distinguish the states in the range of a low-energy projection `P` of
rank `p`, then every one of these states transports the same charge, which is close to a multiple of
`1 / p`: the operator of the transported charge is a sum of almost local operators, one for each
site.

## Main results

* `ManyBody.exists_hasRapidDecay_transportedCharge_of_topologicalOrder` — the charge transported in
  a state of a topologically ordered ground space, multiplied by `p`, is close to an integer.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Assumption `ass: toporder` and Corollary
  `cor: top order`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

section Deviation

variable {n : Type*} [Fintype n]

/-- The deviation `P A P - (tr(P A) / p) P` of the compression of `A` from a multiple of `P`. -/
private noncomputable def deviation (P : Matrix n n ℂ) (p : ℕ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  P * A * P - ((P * A).trace / p) • P

private theorem deviation_sub (P : Matrix n n ℂ) (p : ℕ) (A B : Matrix n n ℂ) :
    deviation P p (A - B) = deviation P p A - deviation P p B := by
  simp only [deviation, Matrix.mul_sub, Matrix.sub_mul, trace_sub, sub_div, sub_smul]
  abel

private theorem deviation_smul (P : Matrix n n ℂ) (p : ℕ) (c : ℂ) (A : Matrix n n ℂ) :
    deviation P p (c • A) = c • deviation P p A := by
  simp only [deviation, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_sub, smul_smul,
    smul_eq_mul, mul_div_assoc]

private theorem deviation_sum {κ : Type*} (P : Matrix n n ℂ) (p : ℕ) (s : Finset κ)
    (A : κ → Matrix n n ℂ) :
    deviation P p (∑ k ∈ s, A k) = ∑ k ∈ s, deviation P p (A k) := by
  simp only [deviation, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Finset.sum_div, Finset.sum_smul,
    Finset.sum_sub_distrib]

variable [DecidableEq n] {P : Matrix n n ℂ} {p : ℕ}

private theorem deviation_one (hP : IsStarProjection P) (hp : P.trace = p) (hp1 : 1 ≤ p) :
    deviation P p 1 = 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [deviation, Matrix.mul_one, hP.isIdempotentElem.eq, hp, div_self hp0, one_smul, sub_self]

private theorem norm_deviation_le (hP : IsStarProjection P) (hp : P.trace = p) (hp1 : 1 ≤ p)
    (A : Matrix n n ℂ) : ‖deviation P p A‖ ≤ 2 * ‖A‖ := by
  obtain ⟨k, W, hW, hWP⟩ := hP.exists_matrix_range_isometry
  have hk : k = p := by
    have h := congrArg trace hWP
    rw [trace_mul_comm, hW, trace_one, Fintype.card_fin, hp] at h
    exact_mod_cast h
  subst hk
  have htr : ‖(P * A).trace‖ ≤ k * ‖A‖ := by
    rw [show (P * A).trace = (Wᴴ * A * W).trace by
      rw [trace_mul_comm (Wᴴ * A), ← Matrix.mul_assoc, hWP]]
    refine (norm_trace_le_card_mul_norm _).trans ?_
    rw [Fintype.card_fin]
    gcongr
    exact l2_opNorm_isometricCompression_le _ hW A
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hp1
  have hP1 := hP.norm_le
  have h1 : ‖P * A * P‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hP1).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP1)))
  have h2 : ‖((P * A).trace / k) • P‖ ≤ ‖A‖ := by
    rw [norm_smul, norm_div, Complex.norm_natCast]
    refine (mul_le_of_le_one_right (by positivity) hP1).trans ?_
    rwa [div_le_iff₀ hk0, mul_comm]
  exact (norm_sub_le _ _).trans (by linarith)

private theorem norm_mul_inner_sub_trace_le (hP : IsStarProjection P) (hp1 : 1 ≤ p)
    (A : Matrix n n ℂ) {Ψ : EuclideanSpace ℂ n} (hΨ : ‖Ψ‖ = 1)
    (hPΨ : toEuclideanCLM (𝕜 := ℂ) P Ψ = Ψ) :
    ‖p * ⟪Ψ, toEuclideanCLM (𝕜 := ℂ) A Ψ⟫_ℂ - (P * A).trace‖ ≤ p * ‖deviation P p A‖ := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hPs : star P = P := hP.isSelfAdjoint
  have h1 : ⟪Ψ, toEuclideanCLM (𝕜 := ℂ) (P * A * P) Ψ⟫_ℂ =
      ⟪Ψ, toEuclideanCLM (𝕜 := ℂ) A Ψ⟫_ℂ := by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hPΨ]
    nth_rw 1 [← hPs]
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hPΨ]
  have h2 : ⟪Ψ, toEuclideanCLM (𝕜 := ℂ) (deviation P p A) Ψ⟫_ℂ =
      ⟪Ψ, toEuclideanCLM (𝕜 := ℂ) A Ψ⟫_ℂ - (P * A).trace / p := by
    rw [deviation, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
      hPΨ, inner_sub_right, h1, inner_smul_right, inner_self_eq_norm_sq_to_K, hΨ]
    simp
  have h3 : p * ⟪Ψ, toEuclideanCLM (𝕜 := ℂ) A Ψ⟫_ℂ - (P * A).trace =
      p * ⟪Ψ, toEuclideanCLM (𝕜 := ℂ) (deviation P p A) Ψ⟫_ℂ := by
    rw [h2]
    field_simp
  rw [h3, norm_mul, Complex.norm_natCast]
  gcongr
  refine (norm_inner_le_norm _ _).trans ?_
  have h4 := (toEuclideanCLM (n := n) (𝕜 := ℂ) (deviation P p A)).le_opNorm Ψ
  rw [hΨ, mul_one] at h4
  rw [hΨ, one_mul]
  exact h4

end Deviation

section OneSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The transported charge `T₁` acts on the range of `P` almost as a multiple of the identity, if
the compression of every almost local operator does. -/
private theorem norm_deviation_transportedCharge_le {P : Matrix (Config X) (Config X) ℂ}
    (hP : IsStarProjection P) {p : ℕ} (hp : P.trace = p) (hp1 : 1 ≤ p) {G : SimpleGraph V}
    {q : V → Matrix (Config X) (Config X) ℂ} (hq : IsOnSiteCharge q) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ v, ‖q v‖ ≤ m) {f : ℕ → ℝ} {ε : ℝ} {Γ S₁ S₂ : Finset V} (hS : Disjoint S₁ S₂)
    {U T₁ T₂ : Matrix (Config X) (Config X) ℂ} (hU : U ∈ unitaryGroup (Config X) ℂ)
    (hloc : ∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
      ∃ A' ∈ supportedOperators X (graphNeighborhood G S n), ‖Uᴴ * A * U - A'‖ ≤ f n * ‖A‖ * S.card)
    (hT₁ : T₁ ∈ supportedOperators X S₁) (hT₂ : T₂ ∈ supportedOperators X S₂)
    (hT : ‖Uᴴ * regionCharge q Γ * U - regionCharge q Γ - T₁ - T₂‖ ≤ ε)
    (htop : ∀ (v : V) (A : Matrix (Config X) (Config X) ℂ), ‖A‖ ≤ 1 →
      (∀ n : ℕ, ∃ A' ∈ supportedOperators X (graphNeighborhood G {v} n), ‖A - A'‖ ≤ f n) →
      ‖P * A * P - ((P * A).trace / p) • P‖ ≤ ε) :
    ‖deviation P p T₁‖ ≤ Fintype.card V * ((2 * m + 1) * ε) + 2 * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hT
  rcases isEmpty_or_nonempty (Config X) with hX | hX
  · rw [Subsingleton.elim (deviation P p T₁) 0, norm_zero]
    positivity
  set M : ℝ := 2 * m + 1 with hM
  have hM0 : 0 < M := by positivity
  have hUn : ‖U‖ ≤ 1 := (CStarRing.norm_of_mem_unitary hU).le
  set B : V → Matrix (Config X) (Config X) ℂ := fun v ↦ regionExpectation S₁ (Uᴴ * q v * U - q v)
    with hB
  -- the contribution of one site
  have hsite (v : V) : ‖deviation P p (B v)‖ ≤ M * ε := by
    rcases eq_or_ne (q v) 0 with h0 | h0
    · have : B v = 0 := by
        change regionExpectation S₁ (Uᴴ * q v * U - q v) = 0
        rw [h0, Matrix.mul_zero, Matrix.zero_mul, sub_zero, regionExpectation_zero]
      rw [this, deviation]
      simpa using mul_nonneg hM0.le hε
    have hq0 : 0 < ‖q v‖ := norm_pos_iff.mpr h0
    have hqM : ‖q v‖ ≤ M := (hm v).trans (by linarith)
    have hconj : ‖Uᴴ * q v * U‖ ≤ ‖q v‖ := by
      have hUn' : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hUn).trans
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hUn')))
    have hBn : ‖B v‖ ≤ M := by
      refine (norm_regionExpectation_le _).trans ((norm_sub_le _ _).trans ?_)
      linarith [hm v]
    have hMc : ((M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
    have hMn : ‖((M : ℝ) : ℂ)⁻¹‖ = M⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hM0.le]
    have h := htop v (((M : ℝ) : ℂ)⁻¹ • B v)
      (by rw [norm_smul, hMn, inv_mul_le_iff₀ hM0, mul_one]; exact hBn) fun n ↦ by
        obtain ⟨A', hA', hn⟩ := hloc {v} (q v) (hq.mem v) n
        rw [Finset.card_singleton, Nat.cast_one, mul_one] at hn
        have hf : 0 ≤ f n := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hn) hq0
        refine ⟨((M : ℝ) : ℂ)⁻¹ • regionExpectation S₁ (A' - q v), SMulMemClass.smul_mem _
          (regionExpectation_mem_of_mem (sub_mem hA' (supportedOperators_mono
            subset_graphNeighborhood (hq.mem v)))), ?_⟩
        rw [← smul_sub, ← regionExpectation_sub, sub_sub_sub_cancel_right, norm_smul, hMn,
          inv_mul_le_iff₀ hM0]
        calc _ ≤ f n * ‖q v‖ := (norm_regionExpectation_le _).trans hn
          _ ≤ M * f n := by rw [mul_comm]; gcongr
    have h1 : deviation P p (B v) = ((M : ℝ) : ℂ) • deviation P p (((M : ℝ) : ℂ)⁻¹ • B v) := by
      rw [deviation_smul, smul_smul, mul_inv_cancel₀ hMc, one_smul]
    rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg hM0.le]
    exact mul_le_mul_of_nonneg_left h hM0.le
  obtain ⟨c, hc⟩ := exists_regionExpectation_eq_smul_one hT₂ hS.symm
  set Z := Uᴴ * regionCharge q Γ * U - regionCharge q Γ - T₁ - T₂ with hZ
  have hsum : T₁ = ∑ v ∈ Γ, B v - c • 1 - regionExpectation S₁ Z := by
    have h1 : ∑ v ∈ Γ, B v =
        regionExpectation S₁ (Uᴴ * regionCharge q Γ * U - regionCharge q Γ) := by
      rw [regionCharge, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
        ← regionExpectationLM_apply, map_sum]
      rfl
    rw [h1, hZ, regionExpectation_sub _ T₂, regionExpectation_sub _ T₁, hc,
      regionExpectation_of_mem_supportedOperators hT₁]
    abel
  have hdev : deviation P p T₁ =
      ∑ v ∈ Γ, deviation P p (B v) - deviation P p (regionExpectation S₁ Z) := by
    conv_lhs => rw [hsum]
    rw [deviation_sub, deviation_sub, deviation_smul, deviation_one hP hp hp1, smul_zero, sub_zero,
      deviation_sum]
  rw [hdev]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun v _ ↦ hsite v).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact Finset.card_le_univ Γ
  · refine (norm_deviation_le hP hp hp1 _).trans ?_
    gcongr
    exact (norm_regionExpectation_le _).trans hT

end OneSystem

universe uV uX uk

/-- **The rational index with topological order.** In the situation of
`exists_hasRapidDecay_trace_transportedCharge` assume in addition that local observables do not
distinguish the states in the range of `P`: every operator `A` of norm at most `1` which is almost
supported on a site, with tails `f(n)`, satisfies `‖P A P - (tr(P A) / p) P‖ ≤ f(ℓ)`. Then
`p ⟨Ψ, T₋ Ψ⟩` is within `g(ℓ)` of an integer for every unit vector `Ψ` in the range of `P`, where
`g` is a function of rapid decay that depends on `γ`, `w`, `p`, the constants of the interaction,
`m`, `f`, `C` and `D` only. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Corollary
`cor: top order`.

**Scope restriction (spin systems, on-site charges):** the source treats spin systems and lattice
fermions on the same footing, and its charges are sums of commuting terms of bounded range with
integer spectrum. This is the statement for spin systems and on-site charges. See
`docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_transportedCharge_of_topologicalOrder {w γ : ℝ} (hγ0 : 0 < γ)
    (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ) (kg : ℕ) {f : ℕ → ℝ}
    (hf : HasRapidDecay f) (C : ℝ) (D : ℕ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : Interaction X T}
      {q : V → Matrix (Config X) (Config X) ℂ} {P U Tm Tp : Matrix (Config X) (Config X) ℂ}
      {Γ Bm Bp : Finset V} {ℓ : ℕ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      -- the low-energy patch
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      -- the geometry
      (Fintype.card V : ℝ) ≤ C * (1 + ℓ) ^ D →
      (∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ Bm ∨ T i ⊆ Bp) →
      (∀ x ∈ Bm, ∀ y ∈ Bp, (ℓ : ℕ∞) ≤ G.edist x y) →
      -- the unitary operator
      U ∈ unitaryGroup (Config X) ℂ →
      (∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
        ∃ A' ∈ supportedOperators X (graphNeighborhood G S n),
          ‖Uᴴ * A * U - A'‖ ≤ f n * ‖A‖ * S.card) →
      ‖U * P - P * U‖ ≤ f ℓ →
      -- the transported charge
      Tm.IsHermitian → Tp.IsHermitian →
      Tm ∈ supportedOperators X (graphNeighborhood G Bm (ℓ / 4)) →
      Tp ∈ supportedOperators X (graphNeighborhood G Bp (ℓ / 4)) →
      ‖Uᴴ * regionCharge q Γ * U - regionCharge q Γ - Tm - Tp‖ ≤ f ℓ →
      ‖hermitianUnitaryPath (regionCharge q Γ + Tm) (2 * Real.pi) - 1‖ ≤ f ℓ →
      ‖Tm‖ ≤ C * Fintype.card V →
      -- topological order
      (∀ (v : V) (A : Matrix (Config X) (Config X) ℂ), ‖A‖ ≤ 1 →
        (∀ n : ℕ, ∃ A' ∈ supportedOperators X (graphNeighborhood G {v} n), ‖A - A'‖ ≤ f n) →
        ‖P * A * P - ((P * A).trace / p) • P‖ ≤ f ℓ) →
      ∀ Ψ : EuclideanSpace ℂ (Config X), ‖Ψ‖ = 1 → toEuclideanCLM (𝕜 := ℂ) P Ψ = Ψ →
        ∃ k : ℤ, ‖p * ⟪Ψ, toEuclideanCLM (𝕜 := ℂ) Tm Ψ⟫_ℂ - k‖ ≤ g ℓ := by
  obtain ⟨g₀, hg₀, hidx⟩ :=
    exists_hasRapidDecay_trace_transportedCharge.{uV, uX, uk} hγ0 hγ hp1 R vR b₀ Kg m kg hf C D
  refine ⟨fun ℓ ↦ (if ℓ < 8 then 1 else 0) + (g₀ ℓ + p * ((1 + |C|) * (2 * |m| + 1) *
    (((ℓ : ℝ) + 1) ^ D * |f ℓ|) + 2 * |f ℓ|)), (hasRapidDecay_ite 8).add (hg₀.add
      (((hf.abs.pow_mul D).const_mul _).add (hf.abs.const_mul 2) |>.const_mul _)), ?_⟩
  intro V _ _ X _ _ ι _ T G Φ q P U Tm Tp Γ Bm Bp ℓ hΦ hHerm hq hm hcons hP hp hcard hgeo hdist hU
    hloc hUP hTm hTp hTmS hTpS hT hexp hTmn htop Ψ hΨ hPΨ
  obtain ⟨k, hk⟩ := hidx hΦ hHerm hq hm hcons hP hp hcard hgeo hdist hU hloc hUP hTm hTp hTmS hTpS
    hT hexp hTmn
  have hg0 : 0 ≤ g₀ ℓ := (norm_nonneg _).trans hk
  have hrest : 0 ≤ g₀ ℓ + p * ((1 + |C|) * (2 * |m| + 1) *
    (((ℓ : ℝ) + 1) ^ D * |f ℓ|) + 2 * |f ℓ|) := by positivity
  beta_reduce
  rcases Nat.lt_or_ge ℓ 8 with hℓ | hℓ
  · set x : ℝ := (⟪Ψ, toEuclideanCLM (𝕜 := ℂ) Tm Ψ⟫_ℂ).re
    have hx : ((x : ℝ) : ℂ) = ⟪Ψ, toEuclideanCLM (𝕜 := ℂ) Tm Ψ⟫_ℂ :=
      (isSymmetric_toEuclideanLin_iff.mpr hTm).coe_re_inner_self_apply Ψ
    refine ⟨round (p * x), ?_⟩
    rw [← hx, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_intCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ite_eq_left hℓ]
    linarith [abs_sub_round (p * x)]
  rw [ite_eq_right (by omega), zero_add]
  have hS : Disjoint (graphNeighborhood G Bm (ℓ / 4)) (graphNeighborhood G Bp (ℓ / 4)) := by
    refine Finset.disjoint_left.mpr fun z hz hz' ↦ ?_
    obtain ⟨x, hx, hxz⟩ := mem_graphNeighborhood.mp hz
    obtain ⟨y, hy, hyz⟩ := mem_graphNeighborhood.mp hz'
    have h1 := (hdist x hx y hy).trans ((G.edist_triangle (v := z)).trans
      (add_le_add hxz (SimpleGraph.edist_comm.trans_le hyz)))
    norm_cast at h1
    omega
  have hdev := norm_deviation_transportedCharge_le hP.isStarProjection hp hp1 hq (abs_nonneg m)
    (fun v ↦ (hm v).trans (le_abs_self m)) hS hU hloc hTmS hTpS hT htop
  have hfl : 0 ≤ f ℓ := (norm_nonneg _).trans hT
  have hVN : (Fintype.card V : ℝ) ≤ (1 + |C|) * ((ℓ : ℝ) + 1) ^ D := by
    refine hcard.trans ?_
    rw [add_comm (1 : ℝ) ℓ]
    gcongr
    linarith [le_abs_self C]
  refine ⟨k, ?_⟩
  have h1 := norm_mul_inner_sub_trace_le hP.isStarProjection hp1 Tm hΨ hPΨ
  rw [abs_of_nonneg hfl]
  calc _ = ‖(p * ⟪Ψ, toEuclideanCLM (𝕜 := ℂ) Tm Ψ⟫_ℂ - (P * Tm).trace) + ((P * Tm).trace - k)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ p * ((1 + |C|) * ((ℓ : ℝ) + 1) ^ D * ((2 * |m| + 1) * f ℓ) + 2 * f ℓ) + g₀ ℓ := by
        refine (norm_add_le _ _).trans (add_le_add (h1.trans ?_) hk)
        gcongr
        exact hdev.trans (by gcongr)
    _ = _ := by ring

end ManyBody
