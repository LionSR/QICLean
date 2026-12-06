/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import QICLean.Analysis.Real.LogPowerAbsorption
import QICLean.Circuit.Compile.PortDepthLowerBound
import QICLean.Circuit.Model.QCcc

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
all adaptive classical feedforward. An elementary orthonormal-basis Cauchy–Schwarz estimate
(`sq_norm_inner_portEncoded_bellState_le_of_cutRank`) then bounds each branch's squared overlap
with the encoded `B`-dimensional Bell pair `bellState N B hN` by `(R / B) * ‖w_p‖²`. Summing over
branches by trace preservation yields:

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

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text, paragraphs "State transformations with
  QC and LOCC" and "Phases of matter", and Supplemental Material, proof of Proposition 2, p. 8.
-/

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

private theorem sum_comp_le_of_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (f : κ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ x : ι, f (e x) ≤ ∑ y : κ, f y := by
  classical
  rw [← Finset.sum_image (g := e) fun _ _ _ _ h ↦ e.injective h]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- **Branchwise Bell-state overlap bound from cut Schmidt rank.** Let `N ≥ 2`, `W ≥ 1`, `B ≥ 1`,
`d ≥ 1`, let `b` be a sitewise embedding of `Fin B` into the wire registers of each site on
`Fin N × Fin W`, and let `φ'` be the encoded `B`-dimensional Bell pair `J_b |Φ_B⟩`. Then every
vector `w` on `Fin N × Fin W` with `cutRank (siteCut (prefixSites N 1) W) w ≤ R` satisfies
`|⟨φ', w⟩|² ≤ (R / B) * ‖w‖²`. -/
theorem sq_norm_inner_portEncoded_bellState_le_of_cutRank {N W B d R : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (w : Config (Qudits (Fin N × Fin W) d) → ℂ)
    (hR : cutRank (siteCut (prefixSites N 1) W) w ≤ R) :
    ‖@inner ℂ _ _
      (WithLp.toLp 2 (basisInclusion ((Function.Embedding.piCongrRight b).trans
        (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding) *ᵥ
          bellState N B hN) : EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)))
      (WithLp.toLp 2 w)‖ ^ 2 ≤
      ((R : ℝ) / (B : ℝ)) *
        ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)))‖ ^ 2 := by
  classical
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
  let A := siteCut (prefixSites N 1) W
  let embB := (Function.Embedding.piCongrRight b).trans
    (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding
  let φ' : Config (Qudits (Fin N × Fin W) d) → ℂ := basisInclusion embB *ᵥ bellState N B hN
  let M_φ := cutMatrix A φ'
  let M_w := cutMatrix A w
  let rowB : Fin B ↪ RegionConfig (Qudits (Fin N × Fin W) d) A :=
    { toFun := fun k v ↦ b v.1.1 k ⟨v.1, by simp⟩
      inj' := fun a₁ a₂ h ↦ (b ⟨0, by omega⟩).injective (funext fun ⟨⟨i, j⟩, hw⟩ ↦ by
        have hi : i = ⟨0, by omega⟩ := by simpa using hw
        subst hi
        exact congrFun h ⟨(⟨0, by omega⟩, j), by simp [A]⟩) }
  let colB : Fin B ↪ ComplConfig (Qudits (Fin N × Fin W) d) A :=
    { toFun := fun k v ↦ b v.1.1 (if v.1.1.val = 1 then k else 0) ⟨v.1, by simp⟩
      inj' := fun a₁ a₂ h ↦ (b ⟨1, by omega⟩).injective (funext fun ⟨⟨i, j⟩, hw⟩ ↦ by
        have hi : i = ⟨1, by omega⟩ := by simpa using hw
        subst hi
        simpa using congrFun h ⟨(⟨1, by omega⟩, j), by simp [A]⟩) }
  let cfg (k : Fin B) : Config (Qudits (Fin N) B) := fun i ↦ if i.val < 2 then k else 0
  have hcfg_inj : Function.Injective cfg := fun k₁ k₂ h ↦ by
    simpa [cfg] using congrFun h ⟨0, by omega⟩
  have hcfg_iff (σ : Config (Qudits (Fin N) B)) :
      (σ ⟨0, by omega⟩ = σ ⟨1, by omega⟩ ∧ ∀ i : Fin N, 2 ≤ i.val → σ i = 0) ↔
        σ = cfg (σ ⟨0, by omega⟩) := by
    refine ⟨fun ⟨h01, hr⟩ ↦ funext fun i ↦ ?_, fun h ↦
      ⟨by simpa [cfg] using (congrFun h ⟨1, by omega⟩).symm, fun i hi ↦ ?_⟩⟩
    · by_cases hi : i.val < 2
      · rcases (show i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ by
            simp only [Fin.ext_iff]; omega) with h | h <;> (rw [h]; simp [cfg, h01])
      · dsimp only [cfg]; rw [ite_eq_right hi, hr i (by omega)]
    · have hhi := congrFun h i; dsimp only [cfg] at hhi
      rwa [ite_eq_right (show ¬ i.val < 2 by omega)] at hhi
  have hemb_cut (k : Fin B) :
      embB (cfg k) = (cutEquiv (Qudits (Fin N × Fin W) d) A).symm (rowB k, colB k) := by
    funext s
    by_cases hs : s ∈ A
    · have hs0 : s.1.val = 0 := by rw [mem_siteCut, mem_prefixSites] at hs; omega
      rw [cutEquiv_symm_apply_mem (rowB k) (colB k) hs]
      change b s.1 (if s.1.val < 2 then k else 0) ⟨s, _⟩ = b s.1 k ⟨s, _⟩
      rw [ite_eq_left (by omega)]
    · have hs0 : s.1.val ≠ 0 := by rw [mem_siteCut, mem_prefixSites] at hs; omega
      rw [cutEquiv_symm_apply_not_mem (rowB k) (colB k) hs]
      change b s.1 (if s.1.val < 2 then k else 0) ⟨s, _⟩ =
        b s.1 (if s.1.val = 1 then k else 0) ⟨s, _⟩
      by_cases hs1 : s.1.val = 1 <;> simp [hs1, show s.1.val < 2 ↔ s.1.val = 1 by omega]
  have hM_sum (a : RegionConfig (Qudits (Fin N × Fin W) d) A)
      (c : ComplConfig (Qudits (Fin N × Fin W) d) A) :
      M_φ a c = ∑ k : Fin B,
        if a = rowB k ∧ c = colB k then ((Real.sqrt (B : ℝ) : ℂ))⁻¹ else 0 := by
    change (basisInclusion embB *ᵥ bellState N B hN)
      ((cutEquiv (Qudits (Fin N × Fin W) d) A).symm (a, c)) = _
    rw [mulVec, dotProduct, ← Fintype.sum_of_injective cfg hcfg_inj _ _
      (fun σ hσ ↦ by
        have hz : bellState N B hN σ = 0 := by
          unfold bellState
          exact ite_eq_right fun hc ↦ hσ ⟨σ ⟨0, by omega⟩, ((hcfg_iff σ).mp hc).symm⟩
        rw [hz, mul_zero])
      fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbell : bellState N B hN (cfg k) = ((Real.sqrt (B : ℝ) : ℂ))⁻¹ := by
      unfold bellState
      exact ite_eq_left ((hcfg_iff _).mpr (by rw [show cfg k ⟨0, by omega⟩ = k by simp [cfg]]))
    have heq : (cutEquiv (Qudits (Fin N × Fin W) d) A).symm (a, c) = embB (cfg k) ↔
        a = rowB k ∧ c = colB k := by
      rw [hemb_cut k, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    simp only [basisInclusion, submatrix_apply, id_eq, one_apply, hbell]
    by_cases h : a = rowB k ∧ c = colB k
    · rw [ite_eq_left (heq.mpr h), ite_eq_left h, one_mul]
    · rw [ite_eq_right (fun hc ↦ h (heq.mp hc)), ite_eq_right h, zero_mul]
  have hM_col (k : Fin B) (a : RegionConfig (Qudits (Fin N × Fin W) d) A) :
      M_φ a (colB k) = if a = rowB k then ((Real.sqrt (B : ℝ) : ℂ))⁻¹ else 0 := by
    rw [hM_sum, Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; exact ite_eq_right fun ⟨_, hc⟩ ↦ hk' (colB.injective hc).symm
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hM_not_col (c : ComplConfig (Qudits (Fin N × Fin W) d) A) (hc : ∀ k : Fin B, c ≠ colB k)
      (a : RegionConfig (Qudits (Fin N × Fin W) d) A) : M_φ a c = 0 := by
    rw [hM_sum]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun ⟨_, hck⟩ ↦ hc k hck
  let φCol (c : ComplConfig (Qudits (Fin N × Fin W) d) A) :
      EuclideanSpace ℂ (RegionConfig (Qudits (Fin N × Fin W) d) A) :=
    WithLp.toLp 2 (fun a ↦ M_φ a c)
  let wCol (c : ComplConfig (Qudits (Fin N × Fin W) d) A) :
      EuclideanSpace ℂ (RegionConfig (Qudits (Fin N × Fin W) d) A) :=
    WithLp.toLp 2 (fun a ↦ M_w a c)
  have hunit (u : EuclideanSpace ℂ (RegionConfig (Qudits (Fin N × Fin W) d) A)) (hu : ‖u‖ = 1) :
      ∑ c : ComplConfig (Qudits (Fin N × Fin W) d) A, ‖⟪u, φCol c⟫_ℂ‖ ^ 2 ≤ (B : ℝ)⁻¹ := by
    rw [← Fintype.sum_of_injective colB colB.injective _ _
      (fun c hc ↦ by
        have hzero : φCol c = 0 := by
          ext a; exact hM_not_col c (fun k hk ↦ hc ⟨k, hk.symm⟩) a
        simp [hzero])
      fun _ ↦ rfl]
    have hterm (k : Fin B) : ‖⟪u, φCol (colB k)⟫_ℂ‖ ^ 2 = (B : ℝ)⁻¹ * ‖u (rowB k)‖ ^ 2 := by
      have hinner : ⟪u, φCol (colB k)⟫_ℂ =
          star (u (rowB k)) * ((Real.sqrt (B : ℝ) : ℂ))⁻¹ := by
        rw [PiLp.inner_apply, Finset.sum_eq_single (rowB k)]
        · simp [φCol, hM_col, RCLike.inner_apply, mul_comm]
        · intro a _ ha; simp [φCol, hM_col, ha]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hinner, norm_mul, norm_star, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hBpos.le,
        mul_comm]
    simp_rw [hterm, ← Finset.mul_sum]
    have hrow_le : ∑ k : Fin B, ‖u (rowB k)‖ ^ 2 ≤ 1 := by
      have h1 := sum_comp_le_of_embedding rowB (fun a ↦ ‖u a‖ ^ 2) (fun _ ↦ sq_nonneg _)
      have hu2 : ∑ a : RegionConfig (Qudits (Fin N × Fin W) d) A, ‖u a‖ ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hu
        rw [EuclideanSpace.norm_sq_eq] at h; simpa using h
      exact h1.trans hu2.le
    simpa using mul_le_mul_of_nonneg_left hrow_le (inv_nonneg.mpr hBpos.le)
  let K : Submodule ℂ (EuclideanSpace ℂ (RegionConfig (Qudits (Fin N × Fin W) d) A)) :=
    LinearMap.range (Matrix.toEuclideanLin M_w)
  have hfin : Module.finrank ℂ K ≤ R := by
    have hrk : M_w.rank = Module.finrank ℂ K := by
      rw [Matrix.rank_eq_finrank_range_toLin M_w
        (EuclideanSpace.basisFun (RegionConfig (Qudits (Fin N × Fin W) d) A) ℂ).toBasis
        (EuclideanSpace.basisFun (ComplConfig (Qudits (Fin N × Fin W) d) A) ℂ).toBasis]
      rfl
    exact hrk ▸ hR
  let bK := stdOrthonormalBasis ℂ K
  let u (t : Fin (Module.finrank ℂ K)) :
      EuclideanSpace ℂ (RegionConfig (Qudits (Fin N × Fin W) d) A) := bK t
  have hwMem (c : ComplConfig (Qudits (Fin N × Fin W) d) A) : wCol c ∈ K :=
    ⟨WithLp.toLp 2 (Pi.single c 1), by
      ext a
      simp [wCol, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, mulVec,
        dotProduct, Pi.single_apply]⟩
  let v (t : Fin (Module.finrank ℂ K)) (c : ComplConfig (Qudits (Fin N × Fin W) d) A) : ℂ :=
    ⟪u t, wCol c⟫_ℂ
  have hv_sum : ∑ t : Fin (Module.finrank ℂ K),
      ∑ c : ComplConfig (Qudits (Fin N × Fin W) d) A, ‖v t c‖ ^ 2 =
        ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)))‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hcol (c : ComplConfig (Qudits (Fin N × Fin W) d) A) :
        ∑ t : Fin (Module.finrank ℂ K), ‖v t c‖ ^ 2 = ‖wCol c‖ ^ 2 := by
      simpa [v, u] using bK.sum_sq_norm_inner_right ⟨wCol c, hwMem c⟩
    simp_rw [hcol, EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun p : RegionConfig _ A × ComplConfig _ A ↦
        ‖M_w p.1 p.2‖ ^ 2),
      ← (cutEquiv (Qudits (Fin N × Fin W) d) A).symm.sum_comp]
    rfl
  have hw_repr (c : ComplConfig (Qudits (Fin N × Fin W) d) A) :
      wCol c = ∑ t : Fin (Module.finrank ℂ K), v t c • u t := by
    have h := congrArg Subtype.val (bK.sum_repr' ⟨wCol c, hwMem c⟩)
    simpa [v, u] using h.symm
  let α (t : Fin (Module.finrank ℂ K)) : ℂ :=
    ∑ c : ComplConfig (Qudits (Fin N × Fin W) d) A, ⟪φCol c, u t⟫_ℂ * v t c
  have hinner_eq :
      ⟪(WithLp.toLp 2 φ' : EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d))),
        WithLp.toLp 2 w⟫_ℂ = ∑ t : Fin (Module.finrank ℂ K), α t := by
    calc
      ⟪(WithLp.toLp 2 φ' : EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d))),
          WithLp.toLp 2 w⟫_ℂ
        = ∑ c : ComplConfig (Qudits (Fin N × Fin W) d) A, ⟪φCol c, wCol c⟫_ℂ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply]
          rw [← (cutEquiv (Qudits (Fin N × Fin W) d) A).symm.sum_comp, Fintype.sum_prod_type,
            Finset.sum_comm]
          rfl
      _ = ∑ c : ComplConfig (Qudits (Fin N × Fin W) d) A,
            ∑ t : Fin (Module.finrank ℂ K), ⟪φCol c, u t⟫_ℂ * v t c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          conv_lhs => rw [hw_repr c]
          rw [inner_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by rw [inner_smul_right, mul_comm]
      _ = ∑ t : Fin (Module.finrank ℂ K), α t := Finset.sum_comm
  have hα (t : Fin (Module.finrank ℂ K)) :
      ‖α t‖ ^ 2 ≤
        (B : ℝ)⁻¹ * ∑ c : ComplConfig (Qudits (Fin N × Fin W) d) A, ‖v t c‖ ^ 2 := by
    have htri : ‖α t‖ ≤
        ∑ c : ComplConfig (Qudits (Fin N × Fin W) d) A, ‖⟪u t, φCol c⟫_ℂ‖ * ‖v t c‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ by rw [norm_mul, norm_inner_symm])
    calc
      ‖α t‖ ^ 2
        ≤ (∑ c : ComplConfig (Qudits (Fin N × Fin W) d) A,
            ‖⟪u t, φCol c⟫_ℂ‖ * ‖v t c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ c : ComplConfig (Qudits (Fin N × Fin W) d) A, ‖⟪u t, φCol c⟫_ℂ‖ ^ 2) *
            (∑ c : ComplConfig (Qudits (Fin N × Fin W) d) A, ‖v t c‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (B : ℝ)⁻¹ * ∑ c : ComplConfig (Qudits (Fin N × Fin W) d) A, ‖v t c‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hunit (u t) (bK.orthonormal.1 t))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  change ‖⟪(WithLp.toLp 2 φ' : EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d))),
    WithLp.toLp 2 w⟫_ℂ‖ ^ 2 ≤ _
  rw [hinner_eq]
  calc
    ‖∑ t : Fin (Module.finrank ℂ K), α t‖ ^ 2
      ≤ (∑ t : Fin (Module.finrank ℂ K), (1 : ℝ) * ‖α t‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa only [one_mul] using norm_sum_le Finset.univ α
    _ ≤ (∑ _t : Fin (Module.finrank ℂ K), (1 : ℝ) ^ 2) *
          (∑ t : Fin (Module.finrank ℂ K), ‖α t‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (Module.finrank ℂ K : ℝ) * ∑ t : Fin (Module.finrank ℂ K), ‖α t‖ ^ 2 := by simp
    _ ≤ (R : ℝ) * ((B : ℝ)⁻¹ *
          ∑ t : Fin (Module.finrank ℂ K),
            ∑ c : ComplConfig (Qudits (Fin N × Fin W) d) A, ‖v t c‖ ^ 2) := by
        refine mul_le_mul (Nat.cast_le.mpr hfin) ?_
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg R)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t _ ↦ hα t
    _ = ((R : ℝ) / (B : ℝ)) *
          ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)))‖ ^ 2 := by
        rw [hv_sum, div_eq_mul_inv, mul_assoc]

end BranchOverlap

/-! ### Multi-block `QCcc` depth lower bounds on `portRing` and `portChain` -/

section QCccDepthBounds

private theorem cutRank_single_le_one {S : Type*} [Fintype S] [DecidableEq S]
    {X : S → Type*} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (A : Finset S) (w₀ : Config X) :
    cutRank A (fun w ↦ if w = w₀ then (1 : ℂ) else 0) ≤ 1 := by
  let p₀ := cutEquiv X A w₀
  let u : RegionConfig X A → ℂ := fun σ ↦ if σ = p₀.1 then 1 else 0
  have hsub : LinearMap.range
      (cutMatrix A (fun w ↦ if w = w₀ then (1 : ℂ) else 0)).mulVecLin ≤ Submodule.span ℂ {u} := by
    rintro _ ⟨v, rfl⟩; rw [Submodule.mem_span_singleton]
    refine ⟨v p₀.2, funext fun σ ↦ ?_⟩
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, cutMatrix_apply, Pi.smul_apply,
      smul_eq_mul, u]
    rw [Finset.sum_eq_single p₀.2]
    · by_cases hσ : σ = p₀.1
      · rw [ite_eq_left hσ, ite_eq_left (by rw [hσ]; exact (cutEquiv X A).symm_apply_apply w₀)]
        ring
      · rw [ite_eq_right hσ, ite_eq_right fun hc ↦
          hσ (congrArg Prod.fst ((Equiv.symm_apply_eq _).mp hc))]; ring
    · intro τ _ hτ
      rw [ite_eq_right fun hc ↦ hτ (congrArg Prod.snd ((Equiv.symm_apply_eq _).mp hc)), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [cutRank, Matrix.rank]
  exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card ({u} : Set _)).trans (by simp))

private theorem portEncodedPure_eq {N W d : ℕ} {α : Fin N → Type} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)]
    (e : ∀ i, α i ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (v : Config α → ℂ) :
    portEncodedPure e v =
      vecMulVec
        (basisInclusion ((Function.Embedding.piCongrRight e).trans
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding) *ᵥ v)
        (star (basisInclusion ((Function.Embedding.piCongrRight e).trans
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding) *ᵥ v)) := by
  unfold portEncodedPure
  rw [map_encodeCircuit, reindexAlgEquiv_eq_basisInclusion_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, basisInclusion_mul_basisInclusion,
    Matrix.mul_assoc (basisInclusion _ * _), ← conjTranspose_mul,
    basisInclusion_mul_basisInclusion, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]

private theorem norm_toLp_mulVec_of_isometry {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {K : Matrix κ ι ℂ} (hK : Kᴴ * K = 1) (v : ι → ℂ) :
    ‖(WithLp.toLp 2 (K *ᵥ v) : EuclideanSpace ℂ κ)‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  have key : ∀ {n : Type} [Fintype n] (w : n → ℂ),
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ n)‖ ^ 2 = (star w ⬝ᵥ w).re := by
    intro n _ w
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rfl
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [key, key, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hK, one_mulVec]

private theorem trace_vecMulVec_eq_norm_sq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    (vecMulVec v (star v)).trace =
      ((‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

private theorem trace_vecMulVec_mul_vecMulVec {ι : Type} [Fintype ι] (w φ : ι → ℂ) :
    (vecMulVec w (star w) * vecMulVec φ (star φ)).trace =
      ((‖@inner ℂ _ _ (WithLp.toLp 2 φ : EuclideanSpace ℂ ι) (WithLp.toLp 2 w)‖ ^ 2 : ℝ) : ℂ) := by
  have htr : (vecMulVec w (star w) * vecMulVec φ (star φ)).trace =
      (∑ i : ι, star (φ i) * w i) * (∑ j : ι, star (w j) * φ j) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hinner : @inner ℂ _ _ (WithLp.toLp 2 φ : EuclideanSpace ℂ ι) (WithLp.toLp 2 w) =
      ∑ i : ι, star (φ i) * w i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm, Complex.star_def]
  have hconj : star (∑ i : ι, star (φ i) * w i) = ∑ j : ι, star (w j) * φ j := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [star_mul', star_star, mul_comm]
  rw [htr, ← hconj, ← hinner, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem isStarProjection_vecMulVec {ι : Type} [Fintype ι]
    {φ : ι → ℂ} (hφ : ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ ι)‖ = 1) :
    IsStarProjection (vecMulVec φ (star φ)) := by
  have hdot : ∑ k : ι, star (φ k) * φ k = 1 := by
    have htr := trace_vecMulVec_eq_norm_sq φ
    rw [hφ, one_pow, Complex.ofReal_one] at htr
    simpa only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply, mul_comm] using htr
  refine ⟨?_, ?_⟩
  · change vecMulVec φ (star φ) * vecMulVec φ (star φ) = vecMulVec φ (star φ)
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    calc
      ∑ k : ι, φ i * star (φ k) * (φ k * star (φ j))
        = (∑ k : ι, star (φ k) * φ k) * (φ i * star (φ j)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = φ i * star (φ j) := by rw [hdot, one_mul]
  · change (vecMulVec φ (star φ))ᴴ = vecMulVec φ (star φ)
    ext i j
    simp [vecMulVec_apply, mul_comm]

private theorem bellState_approx_bound_of_circuit {N W B d R : ℕ} [NeZero W] [NeZero B] [NeZero d]
    (hN : 2 ≤ N) {Γ : Geometry (Fin N × Fin W)}
    (c : Circuit Γ KrausGate (Qudits (Fin N × Fin W) d) (Qudits (Fin N × Fin W) d))
    (hcTP : c.Forall KrausGate.ev KrausFamily.IsTP)
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i) {ε : ℝ}
    (herr : rectangularTraceNorm
      (c.map KrausGate.ev (portEncodedPure a (Pi.single 0 1)) -
        portEncodedPure b (bellState N B hN)) ≤ ε)
    (hcut : ∀ p : c.Index,
      cutRank (siteCut (prefixSites N 1) W)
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
    (norm_toLp_mulVec_of_isometry (basisInclusion_isIsometry embA) _).trans hψ₀
  have hφ'_norm : ‖(WithLp.toLp 2 φ' : EuclideanSpace ℂ _)‖ = 1 :=
    (norm_toLp_mulVec_of_isometry (basisInclusion_isIsometry embB) _).trans (norm_bellState hN)
  let ρ_out := c.map KrausGate.ev (vecMulVec ψ' (star ψ'))
  let σ := vecMulVec φ' (star φ')
  have herr' : rectangularTraceNorm (ρ_out - σ) ≤ ε := by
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
  have hσ_proj : IsStarProjection σ := isStarProjection_vecMulVec hφ'_norm
  have htr_σ : (σ * σ).trace = 1 := by
    rw [hσ_proj.isIdempotentElem.eq, trace_vecMulVec_eq_norm_sq, hφ'_norm, one_pow,
      Complex.ofReal_one]
  have hdiff : ((ρ_out - σ) * σ).trace = ((F - 1 : ℝ) : ℂ) := by
    rw [Matrix.sub_mul, Matrix.trace_sub, htr_out, htr_σ, Complex.ofReal_sub, Complex.ofReal_one]
  have habs : |F - 1| ≤ ε := by
    calc
      |F - 1| = ‖((F - 1 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖((ρ_out - σ) * σ).trace‖ := by rw [hdiff]
      _ ≤ ‖σ‖ * rectangularTraceNorm (ρ_out - σ) :=
          norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm (ρ_out - σ) σ
      _ ≤ 1 * ε := mul_le_mul hσ_proj.norm_le herr' (rectangularTraceNorm_nonneg _) zero_le_one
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
    cutRank (siteCut (prefixSites N 1) W)
      (basisInclusion ((Function.Embedding.piCongrRight a).trans
        (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding) *ᵥ
          Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ)) ≤ 1 := by
  let embA := (Function.Embedding.piCongrRight a).trans
    (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding
  have heq : (basisInclusion embA *ᵥ Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ)) =
      fun w ↦ if w = embA 0 then (1 : ℂ) else 0 := by
    funext w
    simp only [mulVec_single, MulOpposite.op_one, one_smul, col_apply, basisInclusion,
      submatrix_apply, id_eq, one_apply]
  rw [heq]
  exact cutRank_single_le_one _ (embA 0)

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
    (herr : rectangularTraceNorm
      (Φ' (portEncodedPure a (Pi.single 0 1)) - portEncodedPure b (bellState N B hN)) ≤ ε) :
    (1 - ε) * (B : ℝ) ≤ (d : ℝ) ^ (4 * k * ℓ) := by
  obtain ⟨c, hcTP, hdim, hdepth, rfl⟩ :=
    hΦ'.exists_circuit_isDimBounded (fun _ _ ↦ by simp [Qudits, NeZero.pos])
  have hdim_port : c.IsDimBounded (portWires N W) d :=
    hdim.mono (Finset.subset_compl_iff_disjoint_left.mpr hD) le_rfl
  exact_mod_cast bellState_approx_bound_of_circuit hN c hcTP a b herr (R := d ^ (4 * k * ℓ))
    fun p ↦ by
      rw [← intervalSites_zero N 1]
      calc
        cutRank (siteCut (intervalSites N 0 1) W) (c.kraus KrausGate.ev p *ᵥ _)
          ≤ d ^ (4 * c.depth) * cutRank (siteCut (intervalSites N 0 1) W) _ :=
            c.cutRank_kraus_mulVec_le_portRing KrausGate.ev hdim_port 0 1 p _
        _ ≤ d ^ (4 * k * ℓ) * 1 := by
            refine Nat.mul_le_mul (Nat.pow_le_pow_right NeZero.one_le ?_) ?_
            · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hdepth
            · rw [intervalSites_zero]; exact cutRank_basisInclusion_single_le_one a
        _ = d ^ (4 * k * ℓ) := Nat.mul_one _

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
    (herr : rectangularTraceNorm
      (Φ' (portEncodedPure a (Pi.single 0 1)) - portEncodedPure b (bellState N B hN)) ≤ ε) :
    (1 - ε) * (B : ℝ) ≤ (d : ℝ) ^ (2 * k * ℓ) := by
  obtain ⟨c, hcTP, hdim, hdepth, rfl⟩ :=
    hΦ'.exists_circuit_isDimBounded (fun _ _ ↦ by simp [Qudits, NeZero.pos])
  have hdim_port : c.IsDimBounded (portWires N W) d :=
    hdim.mono (Finset.subset_compl_iff_disjoint_left.mpr hD) le_rfl
  exact_mod_cast bellState_approx_bound_of_circuit hN c hcTP a b herr (R := d ^ (2 * k * ℓ))
    fun p ↦ by
      calc
        cutRank (siteCut (prefixSites N 1) W) (c.kraus KrausGate.ev p *ᵥ _)
          ≤ d ^ (2 * c.depth) * cutRank (siteCut (prefixSites N 1) W) _ :=
            c.cutRank_kraus_mulVec_le_portChain KrausGate.ev hdim_port 1 p _
        _ ≤ d ^ (2 * k * ℓ) * 1 := by
            refine Nat.mul_le_mul (Nat.pow_le_pow_right NeZero.one_le ?_)
              (cutRank_basisInclusion_single_le_one a)
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hdepth
        _ = d ^ (2 * k * ℓ) := Nat.mul_one _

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
    (by rw [hexact, sub_self, rectangularTraceNorm_zero])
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
    (by rw [hexact, sub_self, rectangularTraceNorm_zero])
  simpa using qccc_depth_lower_bound_of_pow (c := 2) (by omega) (by simpa using hreal)

end QCccDepthBounds

/-! ### Full `QCcc` asymptotic separation for unbounded `B(N) = d ^ N` -/

section QCccAsymptoticSeparation

private theorem not_eventually_linear_le_polylog {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (p : ℕ) :
    ¬ ∀ᶠ N : ℕ in atTop, ((N : ℝ) - 1) / c ≤ C * (1 + Real.log ((N : ℝ) + 1)) ^ p := by
  intro hev; obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let K : ℝ := c * (C + 1); have hK : 0 < K := by positivity
  let r : ℝ := 1 / ((p + 1 : ℕ) : ℝ)
  obtain ⟨A, hA1, hAM, hbound⟩ := Real.exists_log_rpow_absorption 2 1 ((1 / (2 * K)) ^ r)
    (max (N₀ : ℝ) 4) r zero_le_one (by positivity) (by positivity)
  let N : ℕ := Nat.ceil A
  have hNA : A ≤ (N : ℝ) := Nat.le_ceil A
  have hNN₀ : N₀ ≤ N := by exact_mod_cast (le_max_left (N₀ : ℝ) 4).trans (hAM.trans hNA)
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := (le_max_right (N₀ : ℝ) 4).trans (hAM.trans hNA)
  have hNA1 : (N : ℝ) ≤ A + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hstep : 1 + Real.log ((N : ℝ) + 1) ≤ 2 + 1 * Real.log (A + 1) := by
    have hlog := Real.log_le_log (by linarith) (show (N : ℝ) + 1 ≤ 2 * (A + 1) by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog; linarith
  have hlogN : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpow := pow_le_pow_left₀ (by linarith) (hstep.trans hbound) (p + 1)
  rw [mul_pow, show ((1 / (2 * K)) ^ r) ^ (p + 1) = 1 / (2 * K) by
      simpa [r, one_div] using Real.rpow_inv_natCast_pow (by positivity : 0 ≤ 1 / (2 * K))
        (Nat.succ_ne_zero p),
    show (A ^ r) ^ (p + 1) = A by
      simpa [r, one_div] using Real.rpow_inv_natCast_pow (by linarith : 0 ≤ A)
        (Nat.succ_ne_zero p)] at hpow
  have h1 : (N : ℝ) - 1 ≤ c * C * (1 + Real.log ((N : ℝ) + 1)) ^ p := by
    have h := hN₀ N hNN₀; rw [div_le_iff₀ hc] at h; linarith
  have h2 : c * C * (1 + Real.log ((N : ℝ) + 1)) ^ p ≤ K * (1 / (2 * K) * A) :=
    (mul_le_mul_of_nonneg_right (by dsimp only [K]; nlinarith) (pow_nonneg (by linarith) p)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.le_succ p)) hK.le).trans
        (mul_le_mul_of_nonneg_left hpow hK.le))
  have h3 : K * (1 / (2 * K) * A) = A / 2 := by field_simp [hK.ne']
  linarith

private theorem not_isQCccAsymptoticConversion_of_approx_bound {d c : ℕ} [NeZero d] (hd : 2 ≤ d)
    (hc : 0 < c) (W : ℕ → ℕ) [∀ N, NeZero (W N)]
    (G : ∀ N, Geometry (Fin N × Fin (W N))) (D : ∀ N, Finset (Fin N × Fin (W N)))
    (a : ∀ N i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i)
    (b : ∀ N i, Fin (d ^ N) ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i)
    (hbound : ∀ N (hN : 2 ≤ N) k ℓ ε Φ',
      IsQCccProtocol (G N) (D N) d k ℓ Φ' →
      rectangularTraceNorm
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
  refine not_eventually_linear_le_polylog (Nat.cast_pos.mpr hck) hC p ?_
  filter_upwards [hev, hεsmall, eventually_ge_atTop 2] with N ⟨ℓ, hℓ, Φ', hΦ', herr⟩ hεN hN2
  rw [dite_eq_left hN2] at herr
  have happrox := hbound N hN2 k ℓ (ε N) Φ' hΦ' herr
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpow_le : (d : ℝ) ^ (N - 1) ≤ (d : ℝ) ^ (c * (k + 1) * ℓ) := by
    have hstep : (d : ℝ) ^ (N - 1) ≤ (1 / 2 : ℝ) * (d : ℝ) ^ N := by
      conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ d by positivity) (N - 1)]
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
  exact hreal.trans hℓ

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

end QuantumCircuit
