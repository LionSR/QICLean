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
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.ManyBody.ChargeTransport.ConservedShells
import QICLean.ManyBody.ChargeTransport.Index
import QICLean.ManyBody.ChargeTransport.PatchIndex
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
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
  have htr := norm_trace_projection_mul_le hP hp A
  have hk0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have hP1 := hP.norm_le
  have h1 : ‖P * A * P‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hP1).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP1)))
  have h2 : ‖((P * A).trace / p) • P‖ ≤ ‖A‖ := by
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

/-- A local charge on the empty region is a multiple of the identity. -/
private theorem eq_smul_one_of_mem_empty [Nonempty (Config X)] {A : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X ∅) : ∃ c : ℂ, A = c • 1 := by
  obtain ⟨c, hc⟩ := exists_regionExpectation_eq_smul_one hA (Finset.disjoint_empty_left ∅)
  exact ⟨c, (regionExpectation_of_mem_supportedOperators hA).symm.trans hc⟩

/-- The transported charge `T₁` acts on the range of `P` almost as a multiple of the identity, if
the compression of every operator almost supported on the support of a charge does: for local
charges `q_Z` with `‖q_Z‖ ≤ m` and at most `K` sites in the support of every nonzero `q_Z`. -/
private theorem norm_deviation_transportedCharge_le
    {P : Matrix (Config X) (Config X) ℂ} (hP : IsStarProjection P) {p : ℕ} (hp : P.trace = p)
    (hp1 : 1 ≤ p) {G : SimpleGraph V} {q : Finset V → Matrix (Config X) (Config X) ℂ}
    (hq : IsLocalCharge (supportedOperators X) q) {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ Z, ‖q Z‖ ≤ m)
    {K : ℕ} (hK : ∀ Z, q Z ≠ 0 → Z.card ≤ K) {f : ℕ → ℝ} {ε : ℝ} {Γ S₁ S₂ : Finset V}
    (hS : Disjoint S₁ S₂) {U T₁ T₂ : Matrix (Config X) (Config X) ℂ}
    (hU : U ∈ unitaryGroup (Config X) ℂ)
    (hloc : ∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
      ∃ A' ∈ supportedOperators X (graphNeighborhood G S n), ‖Uᴴ * A * U - A'‖ ≤ f n * ‖A‖ * S.card)
    (hT₁ : T₁ ∈ supportedOperators X S₁) (hT₂ : T₂ ∈ supportedOperators X S₂)
    (hT : ‖Uᴴ * totalCharge q Γ * U - totalCharge q Γ - T₁ - T₂‖ ≤ ε)
    (htop : ∀ Z : Finset V, Z.Nonempty → q Z ≠ 0 → ∀ A : Matrix (Config X) (Config X) ℂ,
      ‖A‖ ≤ 1 → (∀ n : ℕ, ∃ A' ∈ supportedOperators X (graphNeighborhood G Z n), ‖A - A'‖ ≤ f n) →
      ‖P * A * P - ((P * A).trace / p) • P‖ ≤ ε) :
    ‖deviation P p T₁‖ ≤
      (Γ.powerset.filter fun Z ↦ q Z ≠ 0).card * ((2 * m * (K + 1) + 1) * ε) + 2 * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hT
  rcases isEmpty_or_nonempty (Config X) with hX | hX
  · rw [Subsingleton.elim (deviation P p T₁) 0, norm_zero]
    positivity
  set M : ℝ := 2 * m * (K + 1) + 1 with hM
  have hM0 : 0 < M := by positivity
  have hUn : ‖U‖ ≤ 1 := (CStarRing.norm_of_mem_unitary hU).le
  have hUU : Uᴴ * U = 1 := hU.1
  set B : Finset V → Matrix (Config X) (Config X) ℂ :=
    fun Z ↦ regionExpectation S₁ (Uᴴ * q Z * U - q Z) with hB
  -- the contribution of one charge
  have hsite (Z : Finset V) : ‖deviation P p (B Z)‖ ≤ M * ε := by
    have hzero (h : B Z = 0) : ‖deviation P p (B Z)‖ ≤ M * ε := by
      rw [h, deviation]
      simpa using mul_nonneg hM0.le hε
    rcases eq_or_ne (q Z) 0 with h0 | h0
    · refine hzero ?_
      change regionExpectation S₁ (Uᴴ * q Z * U - q Z) = 0
      rw [h0, Matrix.mul_zero, Matrix.zero_mul, sub_zero, regionExpectation_zero]
    rcases Finset.eq_empty_or_nonempty Z with rfl | hZ
    · obtain ⟨c, hc⟩ := eq_smul_one_of_mem_empty (hq.mem ∅)
      refine hzero ?_
      change regionExpectation S₁ (Uᴴ * q ∅ * U - q ∅) = 0
      rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU, sub_self,
        regionExpectation_zero]
    have hq0 : 0 < ‖q Z‖ := norm_pos_iff.mpr h0
    have hZK : (Z.card : ℝ) ≤ K := by exact_mod_cast hK Z h0
    have hZ0 : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
    have hconj : ‖Uᴴ * q Z * U‖ ≤ ‖q Z‖ := by
      have hUn' : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hUn).trans
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hUn')))
    have hBn : ‖B Z‖ ≤ M := by
      refine (norm_regionExpectation_le _).trans ((norm_sub_le _ _).trans ?_)
      have := hm Z
      have := mul_nonneg (mul_nonneg hm0 (Nat.cast_nonneg (α := ℝ) K)) zero_le_two
      linarith
    have hMc : ((M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
    have hMn : ‖((M : ℝ) : ℂ)⁻¹‖ = M⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hM0.le]
    have h := htop Z hZ h0 (((M : ℝ) : ℂ)⁻¹ • B Z)
      (by rw [norm_smul, hMn, inv_mul_le_iff₀ hM0, mul_one]; exact hBn) fun n ↦ by
        obtain ⟨A', hA', hn⟩ := hloc Z (q Z) (hq.mem Z) n
        have hf : 0 ≤ f n := nonneg_of_mul_nonneg_left
          (by rw [← mul_assoc]; exact (norm_nonneg _).trans hn) (mul_pos hq0 hZ0)
        refine ⟨((M : ℝ) : ℂ)⁻¹ • regionExpectation S₁ (A' - q Z), SMulMemClass.smul_mem _
          (regionExpectation_mem_of_mem (sub_mem hA' (supportedOperators_mono
            subset_graphNeighborhood (hq.mem Z)))), ?_⟩
        rw [← smul_sub, ← regionExpectation_sub, sub_sub_sub_cancel_right, norm_smul, hMn,
          inv_mul_le_iff₀ hM0]
        calc _ ≤ f n * ‖q Z‖ * Z.card := (norm_regionExpectation_le _).trans hn
          _ ≤ f n * m * K := by gcongr; exact hm Z
          _ ≤ M * f n := by
              have : m * K ≤ M := by nlinarith
              nlinarith
    have h1 : deviation P p (B Z) = ((M : ℝ) : ℂ) • deviation P p (((M : ℝ) : ℂ)⁻¹ • B Z) := by
      rw [deviation_smul, smul_smul, mul_inv_cancel₀ hMc, one_smul]
    rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg hM0.le]
    exact mul_le_mul_of_nonneg_left h hM0.le
  obtain ⟨c, hc⟩ := exists_regionExpectation_eq_smul_one hT₂ hS.symm
  set Z := Uᴴ * totalCharge q Γ * U - totalCharge q Γ - T₁ - T₂ with hZ
  have hsum : T₁ = ∑ Y ∈ Γ.powerset, B Y - c • 1 - regionExpectation S₁ Z := by
    have h1 : ∑ Y ∈ Γ.powerset, B Y =
        regionExpectation S₁ (Uᴴ * totalCharge q Γ * U - totalCharge q Γ) := by
      rw [totalCharge, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
        ← regionExpectationLM_apply, map_sum]
      rfl
    rw [h1, hZ, regionExpectation_sub _ T₂, regionExpectation_sub _ T₁, hc,
      regionExpectation_of_mem_supportedOperators hT₁]
    abel
  have hdev : deviation P p T₁ =
      ∑ Y ∈ Γ.powerset, deviation P p (B Y) - deviation P p (regionExpectation S₁ Z) := by
    conv_lhs => rw [hsum]
    rw [deviation_sub, deviation_sub, deviation_smul, deviation_one hP hp hp1, smul_zero, sub_zero,
      deviation_sum]
  have hB0 (Y : Finset V) (hY : q Y = 0) : deviation P p (B Y) = 0 := by
    have : B Y = 0 := by
      change regionExpectation S₁ (Uᴴ * q Y * U - q Y) = 0
      rw [hY, Matrix.mul_zero, Matrix.zero_mul, sub_zero, regionExpectation_zero]
    rw [this, deviation]
    simp
  rw [hdev, ← Finset.sum_filter_of_ne (p := fun Y ↦ q Y ≠ 0) fun Y _ h hY ↦ h (hB0 Y hY)]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun Y _ ↦ hsite Y).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  · refine (norm_deviation_le hP hp hp1 _).trans ?_
    gcongr
    exact (norm_regionExpectation_le _).trans hT

end OneSystem

universe uV uX uk

/-- **The rational index with topological order.** In the situation of
`exists_hasRapidDecay_trace_transportedCharge_of_hasChargeRange` assume in addition that local
observables do not distinguish the states in the range of `P`: every operator `A` of norm at most
`1` which is almost supported, with tails `f(n)`, on a nonempty region of diameter at most `R_q`
satisfies `‖P A P - (tr(P A) / p) P‖ ≤ f(ℓ)`. Then `p ⟨Ψ, T₋ Ψ⟩` is within `g(ℓ)` of an integer for
every unit vector `Ψ` in the range of `P`, where `g` is a function of rapid decay that depends on
`γ`, `w`, `p`, the constants of the interaction, `R_q`, `m`, `f`, `C` and `D` only. Bachmann, Bols,
De Roeck and Fraas, arXiv:2001.06458, Assumption `ass: toporder` and Corollary `cor: top order`,
where the regions of the assumption have diameter less than a fixed constant, here `R_q + 1`.

**Scope restriction (spin systems):** the source treats spin systems and lattice fermions on the
same footing. This is the statement for spin systems, with the charges of Section `sec:charge`.
See `docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_transportedCharge_of_topologicalOrder_of_hasChargeRange {w γ : ℝ}
    (hγ0 : 0 < γ) (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ) (kg Rq : ℕ)
    {f : ℕ → ℝ} (hf : HasRapidDecay f) (C : ℝ) (D : ℕ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : Interaction X T}
      {q : Finset V → Matrix (Config X) (Config X) ℂ} {P U Tm Tp : Matrix (Config X) (Config X) ℂ}
      {Γ Bm Bp : Finset V} {ℓ : ℕ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators X) q → HasChargeRange G q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      -- the low-energy patch
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      -- the geometry
      (Fintype.card V : ℝ) ≤ C * (1 + ℓ) ^ D →
      (∀ i, graphNeighborhood G (T i) Rq ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ Bm ∨ T i ⊆ Bp) →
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
      ‖Uᴴ * totalCharge q Γ * U - totalCharge q Γ - Tm - Tp‖ ≤ f ℓ →
      ‖hermitianUnitaryPath (totalCharge q Γ + Tm) (2 * Real.pi) - 1‖ ≤ f ℓ →
      ‖Tm‖ ≤ C * Fintype.card V →
      -- topological order
      (∀ Z : Finset V, Z.Nonempty → (∀ x ∈ Z, ∀ y ∈ Z, G.edist x y ≤ Rq) →
        ∀ A : Matrix (Config X) (Config X) ℂ, ‖A‖ ≤ 1 →
        (∀ n : ℕ, ∃ A' ∈ supportedOperators X (graphNeighborhood G Z n), ‖A - A'‖ ≤ f n) →
        ‖P * A * P - ((P * A).trace / p) • P‖ ≤ f ℓ) →
      ∀ Ψ : EuclideanSpace ℂ (Config X), ‖Ψ‖ = 1 → toEuclideanCLM (𝕜 := ℂ) P Ψ = Ψ →
        ∃ k : ℤ, ‖p * ⟪Ψ, toEuclideanCLM (𝕜 := ℂ) Tm Ψ⟫_ℂ - k‖ ≤ g ℓ := by
  obtain ⟨g₀, hg₀, hidx⟩ :=
    exists_hasRapidDecay_trace_transportedCharge_of_hasChargeRange.{uV, uX, uk} hγ0 hγ hp1 R vR b₀
      Kg m kg Rq hf C D
  set K : ℕ := ⌈|Kg| * ((Rq : ℝ) + 1) ^ (kg + 1)⌉₊ with hK
  set M : ℝ := 2 * |m| * (K + 1) + 1 with hM
  refine ⟨fun ℓ ↦ (if ℓ < 8 then 1 else 0) + (g₀ ℓ + p * (M * (|f ℓ| + (1 + |C|) * 2 ^ K *
    (((ℓ : ℝ) + 1) ^ D * |f ℓ|)) + 2 * |f ℓ|)), (hasRapidDecay_ite 8).add (hg₀.add
      (((hf.abs.add ((hf.abs.pow_mul D).const_mul _)).const_mul _).add (hf.abs.const_mul 2)
        |>.const_mul _)), ?_⟩
  intro V _ _ X _ _ ι _ T G Φ q P U Tm Tp Γ Bm Bp ℓ hΦ hHerm hq hqR hm hcons hP hp hcard hgeo hdist
    hU hloc hUP hTm hTp hTmS hTpS hT hexp hTmn htop Ψ hΨ hPΨ
  obtain ⟨k, hk⟩ := hidx hΦ hHerm hq hqR hm hcons hP hp hcard hgeo hdist hU hloc hUP hTm hTp hTmS
    hTpS hT hexp hTmn
  have hg0 : 0 ≤ g₀ ℓ := (norm_nonneg _).trans hk
  have hrest : 0 ≤ g₀ ℓ + p * (M * (|f ℓ| + (1 + |C|) * 2 ^ K *
    (((ℓ : ℝ) + 1) ^ D * |f ℓ|)) + 2 * |f ℓ|) := by positivity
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
  have hball (x : V) : (graphBall G x Rq).card ≤ K := by
    exact Nat.cast_le.mp ((card_graphBall_le_of_card_sphere_le hΦ.card_sphere_le x Rq).trans
      (Nat.le_ceil (|Kg| * ((Rq : ℝ) + 1) ^ (kg + 1))))
  have hdev := norm_deviation_transportedCharge_le hP.isStarProjection hp hp1 hq (abs_nonneg m)
    (fun Z ↦ (hm Z).trans (le_abs_self m)) (fun Z hZ ↦ hqR.card_le hball hZ) hS hU hloc hTmS hTpS
    hT fun Z hZ hZ0 ↦ htop Z hZ (hqR Z hZ0)
  have hfl : 0 ≤ f ℓ := (norm_nonneg _).trans hT
  have hVN : (Fintype.card V : ℝ) ≤ (1 + |C|) * ((ℓ : ℝ) + 1) ^ D := by
    refine hcard.trans ?_
    rw [add_comm (1 : ℝ) ℓ]
    gcongr
    linarith [le_abs_self C]
  have hN : ((Γ.powerset.filter fun Z ↦ q Z ≠ 0).card : ℝ) ≤
      1 + (1 + |C|) * ((ℓ : ℝ) + 1) ^ D * 2 ^ K := by
    have h := hqR.card_filter_ne_zero_le hball Γ
    have h' : ((Γ.powerset.filter fun Z ↦ q Z ≠ 0).card : ℝ) ≤ 1 + Fintype.card V * 2 ^ K := by
      exact_mod_cast h
    exact h'.trans (by gcongr)
  refine ⟨k, ?_⟩
  have h1 := norm_mul_inner_sub_trace_le hP.isStarProjection hp1 Tm hΨ hPΨ
  rw [abs_of_nonneg hfl]
  calc _ = ‖(p * ⟪Ψ, toEuclideanCLM (𝕜 := ℂ) Tm Ψ⟫_ℂ - (P * Tm).trace) + ((P * Tm).trace - k)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ p * ((1 + (1 + |C|) * ((ℓ : ℝ) + 1) ^ D * 2 ^ K) * (M * f ℓ) + 2 * f ℓ) + g₀ ℓ := by
        refine (norm_add_le _ _).trans (add_le_add (h1.trans ?_) hk)
        gcongr
        exact hdev.trans (by gcongr)
    _ = _ := by ring

/-- **The rational index with topological order, on-site charges.** The case `R_q = 0` of
`exists_hasRapidDecay_transportedCharge_of_topologicalOrder_of_hasChargeRange`: local observables
on one site do not distinguish the states in the range of `P`. Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, Corollary `cor: top order`.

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
  obtain ⟨g, hg, h⟩ :=
    exists_hasRapidDecay_transportedCharge_of_topologicalOrder_of_hasChargeRange.{uV, uX, uk}
      hγ0 hγ hp1 R vR b₀ Kg |m| kg 0 hf C D
  refine ⟨g, hg, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ q P U Tm Tp Γ Bm Bp ℓ hΦ hHerm hq hm hcons hP hp hcard hgeo hdist hU
    hloc hUP hTm hTp hTmS hTpS hT hexp hTmn htop
  have hQ : totalCharge (onSiteCharge q) = regionCharge q := funext (totalCharge_onSiteCharge q)
  refine h hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge G q) (norm_onSiteCharge_le hm)
    (by rwa [hQ]) hP hp hcard (fun i ↦ by simpa using hgeo i) hdist hU hloc hUP hTm hTp hTmS hTpS
    (by rwa [hQ]) (by rwa [hQ]) hTmn fun Z ⟨v, hv⟩ hdiam ↦ ?_
  obtain rfl : Z = {v} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hv, fun y hy ↦ (by simpa using hdiam v hv y hy : v = y).symm⟩
  exact htop v

end ManyBody
