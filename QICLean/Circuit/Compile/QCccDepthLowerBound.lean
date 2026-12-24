/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import QICLean.Analysis.Projection.MatrixStarProjection
public import QICLean.Analysis.Real.LogPowerAbsorption
public import QICLean.Circuit.Compile.PortDepthLowerBound
public import QICLean.Circuit.Compile.PortLightCone
public import QICLean.Circuit.Compile.QCccPort
public import QICLean.Circuit.Model.QCcc
public import QICLean.ManyBody.Sites.CutOverlap

/-!
# Multi-block `QCcc` entanglement-capacity depth lower bounds and asymptotic separation

Every `k`-block `QCcc` protocol `IsQCccProtocol Γ D B k ℓ Φ` (with per-block quantum depth `ℓ`,
local environments restricted to `D`, non-`D` dimension bound `B`, and arbitrary adaptive
sequential sitewise LOCC inside each block) is realized by a single branching trace-preserving
circuit of total depth at most `k * ℓ` that preserves the non-`D` dimension bound `B`
(`IsQCccProtocol.exists_circuit_isDimBounded`).

On `Geometry.portRing N W` and `Geometry.portChain N W` with `Disjoint D (portWires N W)` and
physical port dimension `d`, the branchwise cut Schmidt-rank light cones of `PortLightCone` bound
the cut rank of every output branch vector by `d ^ (4 * k * ℓ)` (on `portRing`) and
`d ^ (2 * k * ℓ)` (on `portChain`), completely independently of all onsite ancilla dimensions and
all adaptive classical feedforward. The overlap bound for vectors of small cut rank (Wolf,
Lemma 3.1; `sq_norm_inner_portEncoded_bellState_le_of_cutRank`) then bounds each branch's squared
overlap with the encoded `B`-dimensional Bell pair `bellState N B hN` by `(R / B) * ‖w_p‖²`. Summing
over branches by trace preservation yields:

* **Approximate and exact multi-block `QCcc` depth lower bounds:**
  `(1 - ε) * B ≤ d ^ (4 * k * ℓ)` on `portRing` and `(1 - ε) * B ≤ d ^ (2 * k * ℓ)` on
  `portChain`, sharpening the unitary `(1 - 2ε) * B` estimate while extending it to arbitrary
  multi-block adaptive LOCC protocols (`IsQCccProtocol.bellState_approx_bound_portRing`,
  `IsQCccProtocol.bellState_approx_bound_portChain`,
  `IsQCccProtocol.bellState_depth_lower_bound_portRing`,
  `IsQCccProtocol.bellState_depth_lower_bound_portChain`).
* **Full `QCcc` asymptotic separation for unbounded `B(N) = d ^ N`:**
  for `2 ≤ d`, `bellState N (d ^ N)` is prepared at depth `1` in the unrestricted enlarged-site
  model (`isAsymptoticConversion_bellState_unbounded_ring`), whereas no fixed-block
  `IsQCccAsymptoticConversion` on `portRing` or `portChain` with fixed physical ports of
  dimension `d` and arbitrary onsite ancillas can achieve vanishing trace-norm error
  (`not_isQCccAsymptoticConversion_portRing_bellState_unbounded`,
  `not_isQCccAsymptoticConversion_portChain_bellState_unbounded`).

**Scope restriction (physical-port `QCcc` depth obstruction vs. full source classification):**
The lower bounds and asymptotic separation proved here apply to the full multi-block fixed-port
`IsQCccProtocol` and `IsQCccAsymptoticConversion` model on `Geometry.portRing` and
`Geometry.portChain` with arbitrary onsite ancillas on `D` disjoint from `portWires` and adaptive
sequential sitewise LOCC inside every block. Together with
`IsBoundedPhaseEquivalent.exists_portRing_isQCccPhaseEquivalent`, this places bounded-base
enlarged-site phase equivalence strictly inside physical-port `QCcc` phase equivalence while
separating unrestricted enlarged-site conversion from the fixed-port source relation; the full
classification of translation-invariant matrix product states in the trivial source phase remains
open. Documented in `docs/paper-gaps/psc21_local_channel_phase_scope.tex`.

## Main results

* `QuantumCircuit.IsQCccBlock.exists_circuit_isDimBounded`,
  `QuantumCircuit.IsQCccProtocol.exists_circuit_isDimBounded` — single-circuit realization of
  `QCcc` blocks and `k`-block protocols preserving the non-`D` dimension bound `B` and total
  depth bound `k * ℓ`.
* `QuantumCircuit.sq_norm_inner_portEncoded_bellState_le_of_cutRank` — branchwise squared-overlap
  upper bound `(R / B) * ‖w‖²` against the port-encoded `B`-dimensional Bell pair for any vector
  of cut Schmidt rank at most `R`.
* `QuantumCircuit.IsQCccProtocol.bellState_approx_bound_portRing`,
  `QuantumCircuit.IsQCccProtocol.bellState_approx_bound_portChain`,
  `QuantumCircuit.IsQCccProtocol.bellState_depth_lower_bound_portRing`,
  `QuantumCircuit.IsQCccProtocol.bellState_depth_lower_bound_portChain` — quantitative
  multi-block `QCcc` depth lower bounds on `portRing` and `portChain`.
* `QuantumCircuit.not_isQCccAsymptoticConversion_portRing_bellState_unbounded`,
  `QuantumCircuit.not_isQCccAsymptoticConversion_portChain_bellState_unbounded` — asymptotic
  separation between unrestricted enlarged-site conversion and fixed-block physical-port `QCcc`.
* `QuantumCircuit.IsUnitaryDilation.bellState_approx_bound_portRing` and its companions — the same
  bounds for unitary dilations, which are single `QCcc` blocks without measurements. At `ε = 0`
  they give `log B / (4 log d) ≤ T` on `portRing` and `log B / (2 log d) ≤ T` on `portChain`,
  matching the `2 ⌈log_d B⌉` compiler overhead up to a universal constant.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text, paragraphs "State transformations with
  QC and LOCC" and "Phases of matter", and Supplemental Material, proof of Proposition 2, p. 8.
-/

@[expose] public section

open Matrix ManyBody Filter Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace QuantumCircuit

/-! ### Dimension-bounded circuit realization of multi-block `QCcc` protocols -/

section QCccCircuit

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S} {D : Finset S}

private theorem IsQCccBlock.output_dim_bounds {B ℓ : ℕ}
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccBlock Γ D B ℓ Φ) :
    ∀ s ∈ Dᶜ, 0 < Nat.card (Z s) ∧ Nat.card (Z s) ≤ B := by
  obtain ⟨_, F, _, _, _, _, _, u, _, _, hD, hdim, hu, -, -, -, -, -⟩ := h
  obtain ⟨uIdx⟩ := Circuit.nonempty_unique_index KrausGate.ev (hu.mono fun _ hK ↦ hK.1)
  intro s hs
  have hZF := hdim.output uIdx.default s hs
  have hne : Nonempty (F s) := ⟨(Classical.choice (Nat.card_pos_iff.mp hZF.1).1).2⟩
  have hsub : Subsingleton (F s) := (hD s (Finset.mem_compl.mp hs)).2
  have hcardF : Nat.card (F s) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩
  have hcard : Nat.card (Z s × F s) = Nat.card (Z s) := by
    rw [Nat.card_prod, hcardF, mul_one]
  rwa [hcard] at hZF

/-- **Dimension-bounded circuit realization of a single `QCcc` block.** Every `QCcc` block of
quantum depth at most `ℓ` with environments restricted to `D` and non-`D` bound `B` is realized
by a branching trace-preserving circuit of depth at most `ℓ` satisfying `c.IsDimBounded Dᶜ B`. -/
theorem IsQCccBlock.exists_circuit_isDimBounded {B ℓ : ℕ}
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccBlock Γ D B ℓ Φ) :
    ∃ c : Circuit Γ KrausGate X Z,
      c.Forall KrausGate.ev KrausFamily.IsTP ∧
      c.IsDimBounded Dᶜ B ∧
      c.depth ≤ ℓ ∧
      c.map KrausGate.ev = Φ := by
  have hZ : ∀ s ∈ Dᶜ, 0 < Nat.card (Z s) ∧ Nat.card (Z s) ≤ B := h.output_dim_bounds
  obtain ⟨E, F, _, _, _, _, e₀, u, sites, c, hD, hdim, hu, -, hd, -, hlocc, rfl⟩ := h
  obtain ⟨uIdx⟩ := Circuit.nonempty_unique_index KrausGate.ev (hu.mono fun _ hK ↦ hK.1)
  have hX : ∀ s ∈ Dᶜ, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B := fun s hs ↦ by
    have hXE := hdim.input s hs
    have hsub : Subsingleton (E s) := (hD s (Finset.mem_compl.mp hs)).1
    have hcardE : Nat.card (E s) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨e₀ s⟩⟩
    have hcard : Nat.card (X s × E s) = Nat.card (X s) := by
      rw [Nat.card_prod, hcardE, mul_one]
    rwa [hcard] at hXE
  let pL := qcccPrepareLayer (X := X) Γ e₀
  let tL := qcccTraceLayer Γ Z F
  let cTot := ((Circuit.ofLayer pL).comp u).comp (c.comp (Circuit.ofLayer tL))
  refine ⟨cTot, ?_, ?_, ?_, ?_⟩
  · refine Circuit.Forall.comp KrausGate.ev
      (Circuit.Forall.comp KrausGate.ev ⟨forall_qcccPrepareLayer e₀, fun _ ↦ trivial⟩
        (hu.mono fun _ hK ↦ hK.isTP))
      (Circuit.Forall.comp KrausGate.ev hlocc.forall_isTP
        ⟨forall_qcccTraceLayer Z F, fun _ ↦ trivial⟩)
  · exact ((Circuit.isDimBounded_ofLayer pL hX hdim.input).comp hdim).comp
      ((hlocc.isDimBounded (hdim.output uIdx.default)).comp
        (Circuit.isDimBounded_ofLayer tL (hdim.output uIdx.default) hZ))
  · have h1 : (Circuit.ofLayer pL).depth = 0 := by
      rw [Circuit.depth_ofLayer]; exact Layer.depth_ofOnsite _
    have h2 : (Circuit.ofLayer tL).depth = 0 := by
      rw [Circuit.depth_ofLayer]; exact Layer.depth_ofOnsite _
    have h3 : c.depth = 0 := hlocc.depth_eq_zero
    calc
      cTot.depth
        ≤ ((Circuit.ofLayer pL).comp u).depth + (c.comp (Circuit.ofLayer tL)).depth :=
          Circuit.depth_comp _ _
      _ ≤ ((Circuit.ofLayer pL).depth + u.depth) + (c.depth + (Circuit.ofLayer tL).depth) :=
          Nat.add_le_add (Circuit.depth_comp _ _) (Circuit.depth_comp _ _)
      _ = u.depth := by omega
      _ ≤ ℓ := hd
  · simp only [cTot, pL, tL, Circuit.map_comp, LinearMap.comp_assoc]

/-- **Dimension-bounded circuit realization of a `k`-block `QCcc` protocol.** Every `k`-block
`QCcc` protocol of per-block depth at most `ℓ` with environments restricted to `D` and non-`D`
bound `B` (from input bases bounded by `B` outside `D`) is realized by a single branching
trace-preserving circuit of depth at most `k * ℓ` satisfying `c.IsDimBounded Dᶜ B`. -/
theorem IsQCccProtocol.exists_circuit_isDimBounded {B k ℓ : ℕ}
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccProtocol Γ D B k ℓ Φ)
    (hX : ∀ s ∈ Dᶜ, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B) :
    ∃ c : Circuit Γ KrausGate X Z,
      c.Forall KrausGate.ev KrausFamily.IsTP ∧
      c.IsDimBounded Dᶜ B ∧
      c.depth ≤ k * ℓ ∧
      c.map KrausGate.ev = Φ := by
  induction h with
  | zero ℓ =>
    refine ⟨Circuit.done _, trivial, hX, ?_, Circuit.map_done _⟩
    simp [Circuit.depth, Circuit.total]
  | @succ k ℓ _ _ _ _ _ _ _ _ _ _ _ h₁ _ ih =>
    obtain ⟨c₁, hc₁TP, hc₁dim, hc₁d, hc₁map⟩ := h₁.exists_circuit_isDimBounded
    obtain ⟨c₂, hc₂TP, hc₂dim, hc₂d, hc₂map⟩ := ih h₁.output_dim_bounds
    refine ⟨c₁.comp c₂, hc₁TP.comp KrausGate.ev hc₂TP, hc₁dim.comp hc₂dim, ?_, ?_⟩
    · exact (Circuit.depth_comp c₁ c₂).trans (by rw [Nat.succ_mul]; omega)
    · rw [Circuit.map_comp, hc₁map, hc₂map]

end QCccCircuit

/-! ### Elementary branchwise Bell-state overlap bound from cut Schmidt rank -/

section BranchOverlap

/-- **Branchwise Bell-state overlap bound from cut Schmidt rank.** Let `N ≥ 2`, `W ≥ 1`, `B ≥ 1`,
`d ≥ 1`, let `b` be a sitewise embedding of `Fin B` into the wire registers of each site on
`Fin N × Fin W`, and let `φ'` be the encoded `B`-dimensional Bell pair `J_b |Φ_B⟩`. Then every
vector `w` on `Fin N × Fin W` with `cutRank (siteCut (interval N 0 1) W) w ≤ R` satisfies
`|⟨φ', w⟩|² ≤ (R / B) * ‖w‖²`. -/
theorem sq_norm_inner_portEncoded_bellState_le_of_cutRank {N W B d R : ℕ} [NeZero B] (hN : 2 ≤ N)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (w : Config (Qudits (Fin N × Fin W) d) → ℂ)
    (hR : cutRank (siteCut (interval N 0 1) W) w ≤ R) :
    ‖@inner ℂ _ _
      (WithLp.toLp 2 (basisInclusion ((Function.Embedding.piCongrRight b).trans
        (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding) *ᵥ
          bellState N B hN) : EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)))
      (WithLp.toLp 2 w)‖ ^ 2 ≤
      ((R : ℝ) / (B : ℝ)) *
        ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)))‖ ^ 2 := by
  classical
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
  let A := siteCut (interval N 0 1) W
  let embB := (Function.Embedding.piCongrRight b).trans
    (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding
  let φ' : Config (Qudits (Fin N × Fin W) d) → ℂ := basisInclusion embB *ᵥ bellState N B hN
  let rowB : Fin B ↪ RegionConfig (Qudits (Fin N × Fin W) d) A :=
    { toFun := fun k v ↦ b v.val.1 k ⟨v.val, by simp⟩
      inj' := fun a₁ a₂ h ↦ (b ⟨0, by omega⟩).injective (funext fun ⟨⟨i, j⟩, hw⟩ ↦ by
        have hi : i = ⟨0, by omega⟩ := by simpa using hw
        subst hi
        exact congrFun h ⟨(⟨0, by omega⟩, j), by simp [A]⟩) }
  let colB : Fin B ↪ ComplConfig (Qudits (Fin N × Fin W) d) A :=
    { toFun := fun k v ↦ b v.val.1 (if v.val.1.val = 1 then k else 0) ⟨v.val, by simp⟩
      inj' := fun a₁ a₂ h ↦ (b ⟨1, by omega⟩).injective (funext fun ⟨⟨i, j⟩, hw⟩ ↦ by
        have hi : i = ⟨1, by omega⟩ := by simpa using hw
        subst hi
        simpa using congrFun h ⟨(⟨1, by omega⟩, j), by simp [A]⟩) }
  have hemb_cut (k : Fin B) :
      embB (bellConfig N k) = (cutEquiv (Qudits (Fin N × Fin W) d) A).symm (rowB k, colB k) := by
    funext s
    by_cases hs : s ∈ A
    · have hs0 : s.1.val = 0 := by rw [mem_siteCut, mem_interval_zero_iff] at hs; omega
      rw [cutEquiv_symm_apply_mem (rowB k) (colB k) hs]
      change b s.1 (if s.1.val < 2 then k else 0) ⟨s, _⟩ = b s.1 k ⟨s, _⟩
      rw [ite_eq_left (by omega)]
    · have hs0 : s.1.val ≠ 0 := by rw [mem_siteCut, mem_interval_zero_iff] at hs; omega
      rw [cutEquiv_symm_apply_not_mem (rowB k) (colB k) hs]
      change b s.1 (if s.1.val < 2 then k else 0) ⟨s, _⟩ =
        b s.1 (if s.1.val = 1 then k else 0) ⟨s, _⟩
      by_cases hs1 : s.1.val = 1 <;> simp [hs1, show s.1.val < 2 ↔ s.1.val = 1 by omega]
  have hM : cutMatrix A φ' = ((Real.sqrt (B : ℝ) : ℂ))⁻¹ •
      (basisInclusion rowB * (basisInclusion colB)ᴴ) := by
    ext σ τ
    simp only [cutMatrix_apply, φ', bellState_eq_smul_sum, mulVec_smul, mulVec_sum, Pi.smul_apply,
      Finset.sum_apply, Matrix.smul_apply, Matrix.mul_apply]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    change (basisInclusion embB *ᵥ Pi.single (bellConfig N k) (1 : ℂ)) _ = _
    simp only [mulVec_single_one, col_apply, basisInclusion, submatrix_apply, id_eq,
      Matrix.one_apply, hemb_cut, Equiv.apply_eq_iff_eq, Prod.mk.injEq, conjTranspose_apply]
    by_cases h₁ : σ = rowB k <;> by_cases h₂ : τ = colB k <;> simp [h₁, h₂]
  have hnorm : ‖cutMatrix A φ'‖ ^ 2 ≤ (B : ℝ)⁻¹ := by
    have h₁ : ‖(basisInclusion rowB : Matrix _ _ ℂ)‖ ≤ 1 :=
      l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (basisInclusion_isIsometry rowB)
    have h₂ : ‖(basisInclusion colB : Matrix _ _ ℂ)ᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]
      exact l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (basisInclusion_isIsometry colB)
    rw [hM, norm_smul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hBpos.le]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hBpos.le) (pow_le_one₀ (norm_nonneg _)
      ((l2_opNorm_mul _ _).trans 
        ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₂)))
  refine (sq_norm_inner_le_cutRank_mul A (WithLp.toLp 2 φ') (WithLp.toLp 2 w)).trans ?_
  rw [div_eq_mul_inv]
  gcongr

end BranchOverlap

/-! ### Multi-block `QCcc` depth lower bounds on `portRing` and `portChain` -/

section QCccDepthBounds

private theorem trace_vecMulVec_eq_norm_sq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    (vecMulVec v (star v)).trace =
      ((‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_vecMulVec, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K]
  simp

private theorem trace_vecMulVec_mul_vecMulVec {ι : Type} [Fintype ι] (w φ : ι → ℂ) :
    (vecMulVec w (star w) * vecMulVec φ (star φ)).trace =
      ((‖@inner ℂ _ _ (WithLp.toLp 2 φ : EuclideanSpace ℂ ι) (WithLp.toLp 2 w)‖ ^ 2 : ℝ) : ℂ) := by
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm _ φ,
    ← EuclideanSpace.inner_toLp_toLp, ← EuclideanSpace.inner_toLp_toLp, ← inner_conj_symm,
    Complex.conj_mul', Complex.ofReal_pow]

private theorem bellState_approx_bound_of_circuit {N W B d R : ℕ} [NeZero B] [NeZero d]
    (hN : 2 ≤ N) {Γ : Geometry (Fin N × Fin W)}
    (c : Circuit Γ KrausGate (Qudits (Fin N × Fin W) d) (Qudits (Fin N × Fin W) d))
    (hcTP : c.Forall KrausGate.ev KrausFamily.IsTP)
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i) {ε : ℝ}
    (herr : traceNorm
      (c.map KrausGate.ev (portEncodedPure a (Pi.single 0 1)) -
        portEncodedPure b (bellState N B hN)) ≤ ε)
    (hcut : ∀ p : c.Index,
      cutRank (siteCut (interval N 0 1) W)
        (c.kraus KrausGate.ev p *ᵥ
          (basisInclusion ((Function.Embedding.piCongrRight a).trans
            (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding) *ᵥ
              Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ))) ≤ R) :
    (1 - ε) * (B : ℝ) ≤ (R : ℝ) := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
  let embA := (Function.Embedding.piCongrRight a).trans
    (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding
  let embB := (Function.Embedding.piCongrRight b).trans
    (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding
  let ψ' : Config (Qudits (Fin N × Fin W) d) → ℂ :=
    basisInclusion embA *ᵥ Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ)
  let φ' : Config (Qudits (Fin N × Fin W) d) → ℂ := basisInclusion embB *ᵥ bellState N B hN
  have hψ₀ : ‖(WithLp.toLp 2 (Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ)) :
      EuclideanSpace ℂ (Config (Qudits (Fin N) d)))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 (Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ)) :
        EuclideanSpace ℂ (Config (Qudits (Fin N) d)))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (0 : Config (Qudits (Fin N) d))] <;>
        simp [Pi.single_apply]
    nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ)) :
      EuclideanSpace ℂ (Config (Qudits (Fin N) d)))]
  have hψ'_norm : ‖(WithLp.toLp 2 ψ' : EuclideanSpace ℂ _)‖ = 1 :=
    (Matrix.norm_toLp_mulVec_of_isometry (basisInclusion embA) (basisInclusion_isIsometry embA)
      (WithLp.toLp 2 (Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ)))).trans hψ₀
  have hφ'_norm : ‖(WithLp.toLp 2 φ' : EuclideanSpace ℂ _)‖ = 1 :=
    (Matrix.norm_toLp_mulVec_of_isometry (basisInclusion embB) (basisInclusion_isIsometry embB)
      (WithLp.toLp 2 (bellState N B hN))).trans (norm_bellState hN)
  let ρ_out := c.map KrausGate.ev (vecMulVec ψ' (star ψ'))
  let σ := vecMulVec φ' (star φ')
  have herr' : traceNorm (ρ_out - σ) ≤ ε := by
    rwa [portEncodedPure_eq, portEncodedPure_eq] at herr
  have hρ_sum : ρ_out = ∑ p : c.Index,
      vecMulVec (c.kraus KrausGate.ev p *ᵥ ψ') (star (c.kraus KrausGate.ev p *ᵥ ψ')) :=
    c.map_vecMulVec KrausGate.ev ψ'
  have hsum_norm : ∑ p : c.Index,
      ‖(WithLp.toLp 2 (c.kraus KrausGate.ev p *ᵥ ψ') :
        EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)))‖ ^ 2 = 1 := by
    have htr1 : ρ_out.trace = 1 := by
      have htp := c.trace_map KrausGate.ev hcTP (vecMulVec ψ' (star ψ'))
      rw [trace_vecMulVec_eq_norm_sq, hψ'_norm, one_pow, Complex.ofReal_one] at htp
      exact htp
    have htr2 : ρ_out.trace =
        ((∑ p : c.Index, ‖(WithLp.toLp 2 (c.kraus KrausGate.ev p *ᵥ ψ') :
          EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)))‖ ^ 2 : ℝ) : ℂ) := by
      rw [hρ_sum, Matrix.trace_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun p _ ↦ trace_vecMulVec_eq_norm_sq _
    have hre := congrArg Complex.re (htr2.symm.trans htr1)
    simpa only [Complex.ofReal_re, Complex.one_re] using hre
  let F : ℝ := ∑ p : c.Index,
    ‖@inner ℂ _ _ (WithLp.toLp 2 φ' : EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)))
      (WithLp.toLp 2 (c.kraus KrausGate.ev p *ᵥ ψ'))‖ ^ 2
  have htr_out : (ρ_out * σ).trace = (F : ℂ) := by
    rw [hρ_sum, Finset.sum_mul, Matrix.trace_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun p _ ↦ trace_vecMulVec_mul_vecMulVec _ _
  have hσ_proj : IsStarProjection σ := Matrix.isStarProjection_vecMulVec_of_norm_eq_one hφ'_norm
  have htr_σ : (σ * σ).trace = 1 := by
    rw [hσ_proj.isIdempotentElem.eq, trace_vecMulVec_eq_norm_sq, hφ'_norm, one_pow,
      Complex.ofReal_one]
  have hdiff : ((ρ_out - σ) * σ).trace = ((F - 1 : ℝ) : ℂ) := by
    rw [Matrix.sub_mul, Matrix.trace_sub, htr_out, htr_σ, Complex.ofReal_sub, Complex.ofReal_one]
  have habs : |F - 1| ≤ ε := by
    calc
      |F - 1| = ‖((F - 1 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖((ρ_out - σ) * σ).trace‖ := by rw [hdiff]
      _ ≤ ‖σ‖ * traceNorm (ρ_out - σ) :=
          norm_trace_mul_le_l2_opNorm_mul_traceNorm (ρ_out - σ) σ
      _ ≤ 1 * ε := mul_le_mul hσ_proj.norm_le herr' (traceNorm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  have hF_le : F ≤ (R : ℝ) / (B : ℝ) := by
    calc
      F ≤ ∑ p : c.Index, ((R : ℝ) / (B : ℝ)) *
            ‖(WithLp.toLp 2 (c.kraus KrausGate.ev p *ᵥ ψ') :
              EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)))‖ ^ 2 :=
          Finset.sum_le_sum fun p _ ↦
            sq_norm_inner_portEncoded_bellState_le_of_cutRank hN b _ (hcut p)
      _ = ((R : ℝ) / (B : ℝ)) * ∑ p : c.Index,
            ‖(WithLp.toLp 2 (c.kraus KrausGate.ev p *ᵥ ψ') :
              EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)))‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (R : ℝ) / (B : ℝ) := by rw [hsum_norm, mul_one]
  have h1 : 1 - ε ≤ (R : ℝ) / (B : ℝ) := by linarith [(abs_le.mp habs).1]
  exact (le_div_iff₀ hBpos).mp h1

private theorem cutRank_basisInclusion_single_le_one {N W d : ℕ} [NeZero W] [NeZero d]
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i) :
    cutRank (siteCut (interval N 0 1) W)
      (basisInclusion ((Function.Embedding.piCongrRight a).trans
        (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding) *ᵥ
          Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ)) ≤ 1 := by
  let embA := (Function.Embedding.piCongrRight a).trans
    (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding
  have heq : (basisInclusion embA *ᵥ Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ)) =
      fun w ↦ if w = embA 0 then (1 : ℂ) else 0 := by
    funext w
    simp only [mulVec_single, MulOpposite.op_one, one_smul, col_apply, basisInclusion,
      submatrix_apply, id_eq, Matrix.one_apply]
  rw [heq]
  exact cutRank_single_le_one _ (embA 0)

/-- The step shared by `portRing` and `portChain`: a geometry on which a circuit of depth `t` raises
the cut rank by at most the factor `d ^ (m * t)` satisfies `(1 - ε) * B ≤ d ^ (m * k * ℓ)`. -/
private theorem IsQCccProtocol.bellState_approx_bound_of_cutRank {N W B d k ℓ m : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N) {Γ : Geometry (Fin N × Fin W)}
    (hcut : ∀ c : Circuit Γ KrausGate (Qudits (Fin N × Fin W) d) (Qudits (Fin N × Fin W) d),
      c.IsDimBounded (portWires N W) d → ∀ p v,
        cutRank (siteCut (interval N 0 1) W) (c.kraus KrausGate.ev p *ᵥ v) ≤
          d ^ (m * c.depth) * cutRank (siteCut (interval N 0 1) W) v)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsQCccProtocol Γ D d k ℓ Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i) {ε : ℝ}
    (herr : traceNorm
      (Φ' (portEncodedPure a (Pi.single 0 1)) - portEncodedPure b (bellState N B hN)) ≤ ε) :
    (1 - ε) * (B : ℝ) ≤ (d : ℝ) ^ (m * k * ℓ) := by
  obtain ⟨c, hcTP, hdim, hdepth, rfl⟩ :=
    hΦ'.exists_circuit_isDimBounded (fun _ _ ↦ by simp [Qudits, NeZero.pos])
  have hdim_port : c.IsDimBounded (portWires N W) d :=
    hdim.mono (Finset.subset_compl_iff_disjoint_left.mpr hD) le_rfl
  exact_mod_cast bellState_approx_bound_of_circuit hN c hcTP a b herr (R := d ^ (m * k * ℓ))
    fun p ↦ (hcut c hdim_port p _).trans <| (Nat.mul_le_mul (Nat.pow_le_pow_right NeZero.one_le
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left m hdepth))
      (cutRank_basisInclusion_single_le_one a)).trans_eq (Nat.mul_one _)

/-- **Approximate multi-block `QCcc` depth lower bound on `portRing`:**
`(1 - ε) * B ≤ d ^ (4 * k * ℓ)`, holding for arbitrary `k`-block adaptive LOCC protocols of
per-block depth at most `ℓ` with arbitrary onsite ancillas on `D` disjoint from `portWires`.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter", and Supplement, proof of
Proposition 2, p. 8. -/
theorem IsQCccProtocol.bellState_approx_bound_portRing {N W B d k ℓ : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsQCccProtocol (Geometry.portRing N W) D d k ℓ Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i) {ε : ℝ}
    (herr : traceNorm
      (Φ' (portEncodedPure a (Pi.single 0 1)) - portEncodedPure b (bellState N B hN)) ≤ ε) :
    (1 - ε) * (B : ℝ) ≤ (d : ℝ) ^ (4 * k * ℓ) :=
  hΦ'.bellState_approx_bound_of_cutRank hN
    (fun c hc p v ↦ c.cutRank_kraus_mulVec_le_portRing KrausGate.ev hc 0 1 p v) hD a b herr

/-- **Approximate multi-block `QCcc` depth lower bound on `portChain`:**
`(1 - ε) * B ≤ d ^ (2 * k * ℓ)`, holding for arbitrary `k`-block adaptive LOCC protocols of
per-block depth at most `ℓ` with arbitrary onsite ancillas on `D` disjoint from `portWires`.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter", and Supplement, proof of
Proposition 2, p. 8. -/
theorem IsQCccProtocol.bellState_approx_bound_portChain {N W B d k ℓ : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsQCccProtocol (Geometry.portChain N W) D d k ℓ Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i) {ε : ℝ}
    (herr : traceNorm
      (Φ' (portEncodedPure a (Pi.single 0 1)) - portEncodedPure b (bellState N B hN)) ≤ ε) :
    (1 - ε) * (B : ℝ) ≤ (d : ℝ) ^ (2 * k * ℓ) :=
  hΦ'.bellState_approx_bound_of_cutRank hN
    (fun c hc p v ↦ c.cutRank_kraus_mulVec_le_portChain KrausGate.ev hc 1 p v) hD a b herr

private theorem qccc_depth_lower_bound_of_pow {B d c k ℓ : ℕ} [NeZero B] (hc : 0 < c)
    (h : (B : ℝ) ≤ (d : ℝ) ^ (c * k * ℓ)) :
    B ≤ d ^ (c * k * ℓ) ∧
      (2 ≤ d → 1 ≤ k → Real.log (B : ℝ) / ((c : ℝ) * (k : ℝ) * Real.log (d : ℝ)) ≤ (ℓ : ℝ)) := by
  refine ⟨by exact_mod_cast h, fun hd2 hk1 ↦ ?_⟩
  have hdlog : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos B)) h
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_mul] at hlog
  rw [div_le_iff₀ (mul_pos (mul_pos (Nat.cast_pos.mpr hc) hkpos) hdlog)]
  linarith

/-- **Exact multi-block `QCcc` depth lower bound on `portRing`:**
`B ≤ d ^ (4 * k * ℓ)` and `log B / (4 * k * log d) ≤ ℓ` for `2 ≤ d` and `1 ≤ k`. -/
theorem IsQCccProtocol.bellState_depth_lower_bound_portRing {N W B d k ℓ : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsQCccProtocol (Geometry.portRing N W) D d k ℓ Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (hexact : Φ' (portEncodedPure a (Pi.single 0 1)) = portEncodedPure b (bellState N B hN)) :
    B ≤ d ^ (4 * k * ℓ) ∧
      (2 ≤ d → 1 ≤ k → Real.log (B : ℝ) / (4 * (k : ℝ) * Real.log (d : ℝ)) ≤ (ℓ : ℝ)) := by
  have hreal := hΦ'.bellState_approx_bound_portRing hN hD a b
    (by rw [hexact, sub_self, traceNorm_zero])
  simpa using qccc_depth_lower_bound_of_pow (c := 4) (by omega) (by simpa using hreal)

/-- **Exact multi-block `QCcc` depth lower bound on `portChain`:**
`B ≤ d ^ (2 * k * ℓ)` and `log B / (2 * k * log d) ≤ ℓ` for `2 ≤ d` and `1 ≤ k`. -/
theorem IsQCccProtocol.bellState_depth_lower_bound_portChain {N W B d k ℓ : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsQCccProtocol (Geometry.portChain N W) D d k ℓ Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (hexact : Φ' (portEncodedPure a (Pi.single 0 1)) = portEncodedPure b (bellState N B hN)) :
    B ≤ d ^ (2 * k * ℓ) ∧
      (2 ≤ d → 1 ≤ k → Real.log (B : ℝ) / (2 * (k : ℝ) * Real.log (d : ℝ)) ≤ (ℓ : ℝ)) := by
  have hreal := hΦ'.bellState_approx_bound_portChain hN hD a b
    (by rw [hexact, sub_self, traceNorm_zero])
  simpa using qccc_depth_lower_bound_of_pow (c := 2) (by omega) (by simpa using hreal)

end QCccDepthBounds

/-! ### Full `QCcc` asymptotic separation for unbounded `B(N) = d ^ N` -/

section QCccAsymptoticSeparation

private theorem not_isQCccAsymptoticConversion_of_approx_bound {d c : ℕ} [NeZero d] (hd : 2 ≤ d)
    (hc : 0 < c) (W : ℕ → ℕ) [∀ N, NeZero (W N)]
    (G : ∀ N, Geometry (Fin N × Fin (W N))) (D : ∀ N, Finset (Fin N × Fin (W N)))
    (a : ∀ N i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i)
    (b : ∀ N i, Fin (d ^ N) ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i)
    (hbound : ∀ N (hN : 2 ≤ N) k ℓ ε Φ',
      IsQCccProtocol (G N) (D N) d k ℓ Φ' →
      traceNorm
        (Φ' (portEncodedPure (a N) (Pi.single 0 1)) -
          portEncodedPure (b N) (bellState N (d ^ N) hN)) ≤ ε →
      (1 - ε) * ((d ^ N : ℕ) : ℝ) ≤ (d : ℝ) ^ (c * k * ℓ)) :
    ¬ IsQCccAsymptoticConversion G D d
        (fun N ↦ portEncodedPure (a N) (Pi.single 0 1))
        (fun N ↦ if hN : 2 ≤ N then portEncodedPure (b N) (bellState N (d ^ N) hN) else 0) := by
  rintro ⟨k, p, C, ε, hC, hε, hev⟩
  have hεsmall : ∀ᶠ N in atTop, ε N ≤ 1 / 2 :=
    (hε.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hck : 0 < c * (k + 1) := Nat.mul_pos hc (Nat.succ_pos k)
  refine Real.not_eventually_linear_sub_le_polylog
    (a := 1 / ((c * (k + 1) : ℕ) : ℝ)) (b := 1 / ((c * (k + 1) : ℕ) : ℝ)) (by positivity) hC p ?_
  filter_upwards [hev, hεsmall, eventually_ge_atTop 2] with N ⟨ℓ, hℓ, Φ', hΦ', herr⟩ hεN hN2
  rw [dite_eq_left hN2] at herr
  have happrox := hbound N hN2 k ℓ (ε N) Φ' hΦ' herr
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpow_le : (d : ℝ) ^ (N - 1) ≤ (d : ℝ) ^ (c * (k + 1) * ℓ) := by
    have hstep : (d : ℝ) ^ (N - 1) ≤ (1 / 2 : ℝ) * (d : ℝ) ^ N := by
      conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
      nlinarith only [hd_ge2, pow_nonneg (show (0 : ℝ) ≤ d by positivity) (N - 1)]
    have hmid : (1 / 2 : ℝ) * (d : ℝ) ^ N ≤ (1 - ε N) * ((d ^ N : ℕ) : ℝ) := by
      push_cast; gcongr; linarith
    have hmono : (d : ℝ) ^ (c * k * ℓ) ≤ (d : ℝ) ^ (c * (k + 1) * ℓ) := by
      exact_mod_cast Nat.pow_le_pow_right NeZero.one_le
        (Nat.mul_le_mul_right ℓ (Nat.mul_le_mul_left c (Nat.le_succ k)))
    exact (hstep.trans (hmid.trans happrox)).trans hmono
  have hnat : N - 1 ≤ c * (k + 1) * ℓ :=
    (Nat.pow_le_pow_iff_right (show 1 < d by omega)).mp (by exact_mod_cast hpow_le)
  have hreal : ((N : ℝ) - 1) / ((c * (k + 1) : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hck)]
    have h1 : ((N - 1 : ℕ) : ℝ) ≤ ((c * (k + 1) * ℓ : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul] at h1
    linarith
  simpa only [sub_div, one_div_mul_eq_div] using hreal.trans hℓ

/-- **Full `QCcc` asymptotic separation on `portRing` for unbounded `B(N) = d ^ N`.**
For `2 ≤ d`, although `bellState N (d ^ N)` admits a depth-`1` exact asymptotic conversion in the
unrestricted enlarged-site model (`isAsymptoticConversion_bellState_unbounded_ring`), it is not
reachable by `IsQCccAsymptoticConversion` on `Geometry.portRing N (W N)` with fixed physical port
dimension `d`, arbitrary onsite ancillas on `D N` disjoint from `portWires N (W N)`, and any
fixed block count `k` of adaptive sequential sitewise LOCC blocks.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter", and Supplement, proof of
Proposition 2, p. 8. -/
theorem not_isQCccAsymptoticConversion_portRing_bellState_unbounded {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (W : ℕ → ℕ) [∀ N, NeZero (W N)]
    (D : ∀ N, Finset (Fin N × Fin (W N))) (hD : ∀ N, Disjoint (D N) (portWires N (W N)))
    (a : ∀ N i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i)
    (b : ∀ N i, Fin (d ^ N) ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i) :
    ¬ IsQCccAsymptoticConversion (fun N ↦ Geometry.portRing N (W N)) D d
        (fun N ↦ portEncodedPure (a N) (Pi.single 0 1))
        (fun N ↦ if hN : 2 ≤ N then portEncodedPure (b N) (bellState N (d ^ N) hN) else 0) :=
  not_isQCccAsymptoticConversion_of_approx_bound hd (c := 4) (by omega) W
    (fun N ↦ Geometry.portRing N (W N)) D a b
    fun N hN _ _ _ _ hΦ' herr ↦ hΦ'.bellState_approx_bound_portRing hN (hD N) (a N) (b N) herr

/-- **Full `QCcc` asymptotic separation on `portChain` for unbounded `B(N) = d ^ N`.**
For `2 ≤ d`, `bellState N (d ^ N)` is not reachable by `IsQCccAsymptoticConversion` on
`Geometry.portChain N (W N)` with fixed physical port dimension `d`, arbitrary onsite ancillas on
`D N` disjoint from `portWires N (W N)`, and any fixed block count `k` of adaptive sequential
sitewise LOCC blocks.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter", and Supplement, proof of
Proposition 2, p. 8. -/
theorem not_isQCccAsymptoticConversion_portChain_bellState_unbounded {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (W : ℕ → ℕ) [∀ N, NeZero (W N)]
    (D : ∀ N, Finset (Fin N × Fin (W N))) (hD : ∀ N, Disjoint (D N) (portWires N (W N)))
    (a : ∀ N i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i)
    (b : ∀ N i, Fin (d ^ N) ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i) :
    ¬ IsQCccAsymptoticConversion (fun N ↦ Geometry.portChain N (W N)) D d
        (fun N ↦ portEncodedPure (a N) (Pi.single 0 1))
        (fun N ↦ if hN : 2 ≤ N then portEncodedPure (b N) (bellState N (d ^ N) hN) else 0) :=
  not_isQCccAsymptoticConversion_of_approx_bound hd (c := 2) (by omega) W
    (fun N ↦ Geometry.portChain N (W N)) D a b
    fun N hN _ _ _ _ hΦ' herr ↦ hΦ'.bellState_approx_bound_portChain hN (hD N) (a N) (b N) herr

end QCccAsymptoticSeparation

/-! ### Unitary dilations: one block without measurements -/

section UnitaryDilation

/-- **Approximate depth lower bound on `portRing`:** `(1 - 2ε) B ≤ d ^ (4 * T)`. -/
theorem IsUnitaryDilation.bellState_approx_bound_portRing {N W B d T : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsUnitaryDilation (Geometry.portRing N W) D d T Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i) {ε : ℝ}
    (herr : traceNorm
      (Φ' (portEncodedPure a (Pi.single 0 1)) - portEncodedPure b (bellState N B hN)) ≤ ε) :
    (1 - 2 * ε) * (B : ℝ) ≤ (d : ℝ) ^ (4 * T) := by
  have h := hΦ'.isQCccBlock.isQCccProtocol.bellState_approx_bound_portRing hN hD a b herr
  rw [mul_one] at h
  refine (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg B)).trans h
  linarith [(traceNorm_nonneg _).trans herr]

/-- **Approximate depth lower bound on `portChain`:** `(1 - 2ε) B ≤ d ^ (2 * T)`. -/
theorem IsUnitaryDilation.bellState_approx_bound_portChain {N W B d T : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsUnitaryDilation (Geometry.portChain N W) D d T Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i) {ε : ℝ}
    (herr : traceNorm
      (Φ' (portEncodedPure a (Pi.single 0 1)) - portEncodedPure b (bellState N B hN)) ≤ ε) :
    (1 - 2 * ε) * (B : ℝ) ≤ (d : ℝ) ^ (2 * T) := by
  have h := hΦ'.isQCccBlock.isQCccProtocol.bellState_approx_bound_portChain hN hD a b herr
  rw [mul_one] at h
  refine (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg B)).trans h
  linarith [(traceNorm_nonneg _).trans herr]

/-- **Exact depth lower bound on `portRing` (tightness of `2 ⌈log_d B⌉`).** -/
theorem IsUnitaryDilation.bellState_depth_lower_bound_portRing {N W B d T : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsUnitaryDilation (Geometry.portRing N W) D d T Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (hexact : Φ' (portEncodedPure a (Pi.single 0 1)) = portEncodedPure b (bellState N B hN)) :
    B ≤ d ^ (4 * T) ∧ (2 ≤ d → Real.log (B : ℝ) / (4 * Real.log (d : ℝ)) ≤ (T : ℝ)) := by
  simpa using hΦ'.isQCccBlock.isQCccProtocol.bellState_depth_lower_bound_portRing hN hD a b hexact

/-- **Exact depth lower bound on `portChain` (tightness of `2 ⌈log_d B⌉`).** -/
theorem IsUnitaryDilation.bellState_depth_lower_bound_portChain {N W B d T : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsUnitaryDilation (Geometry.portChain N W) D d T Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (hexact : Φ' (portEncodedPure a (Pi.single 0 1)) = portEncodedPure b (bellState N B hN)) :
    B ≤ d ^ (2 * T) ∧ (2 ≤ d → Real.log (B : ℝ) / (2 * Real.log (d : ℝ)) ≤ (T : ℝ)) := by
  simpa using hΦ'.isQCccBlock.isQCccProtocol.bellState_depth_lower_bound_portChain hN hD a b hexact

/-- **Asymptotic separation on `portRing` for unbounded `B(N) = d ^ N`.** No `O(polylog N)`-depth
family of fixed-physical-qudit unitary dilations on `portRing` with arbitrary local ancillas can
approximate `bellState N (d ^ N)` with vanishing trace-norm error. -/
theorem not_polylog_portRing_bellState_unbounded {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : ℕ → ℕ) [∀ N, NeZero (W N)]
    (D : ∀ N, Finset (Fin N × Fin (W N))) (hD : ∀ N, Disjoint (D N) (portWires N (W N)))
    (a : ∀ N i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i)
    (b : ∀ N i, Fin (d ^ N) ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i) :
    ¬ ∃ (p : ℕ) (C : ℝ) (ε : ℕ → ℝ), 0 ≤ C ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ (hN : 2 ≤ N), ∃ (T : ℕ) (Φ' : _),
        (T : ℝ) ≤ C * (1 + Real.log ((N : ℝ) + 1)) ^ p ∧
        IsUnitaryDilation (Geometry.portRing N (W N)) (D N) d T Φ' ∧
        traceNorm
          (Φ' (portEncodedPure (a N) (Pi.single 0 1)) -
            portEncodedPure (b N) (bellState N (d ^ N) hN)) ≤ ε N := by
  rintro ⟨p, C, ε, hC, hε, hev⟩
  refine not_isQCccAsymptoticConversion_portRing_bellState_unbounded hd W D hD a b
    ⟨1, p, C, ε, hC, hε, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 2] with N hN hN2
  obtain ⟨T, Φ', hT, hΦ', herr⟩ := hN hN2
  exact ⟨T, hT, Φ', hΦ'.isQCccBlock.isQCccProtocol, by rwa [dite_eq_left hN2]⟩

/-- **Asymptotic separation on `portChain` for unbounded `B(N) = d ^ N`.** -/
theorem not_polylog_portChain_bellState_unbounded {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : ℕ → ℕ) [∀ N, NeZero (W N)]
    (D : ∀ N, Finset (Fin N × Fin (W N))) (hD : ∀ N, Disjoint (D N) (portWires N (W N)))
    (a : ∀ N i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i)
    (b : ∀ N i, Fin (d ^ N) ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i) :
    ¬ ∃ (p : ℕ) (C : ℝ) (ε : ℕ → ℝ), 0 ≤ C ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ (hN : 2 ≤ N), ∃ (T : ℕ) (Φ' : _),
        (T : ℝ) ≤ C * (1 + Real.log ((N : ℝ) + 1)) ^ p ∧
        IsUnitaryDilation (Geometry.portChain N (W N)) (D N) d T Φ' ∧
        traceNorm
          (Φ' (portEncodedPure (a N) (Pi.single 0 1)) -
            portEncodedPure (b N) (bellState N (d ^ N) hN)) ≤ ε N := by
  rintro ⟨p, C, ε, hC, hε, hev⟩
  refine not_isQCccAsymptoticConversion_portChain_bellState_unbounded hd W D hD a b
    ⟨1, p, C, ε, hC, hε, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 2] with N hN hN2
  obtain ⟨T, Φ', hT, hΦ', herr⟩ := hN hN2
  exact ⟨T, hT, Φ', hΦ'.isQCccBlock.isQCccProtocol, by rwa [dite_eq_left hN2]⟩

end UnitaryDilation

end QuantumCircuit
