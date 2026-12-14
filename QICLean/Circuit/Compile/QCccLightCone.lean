/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Compile.PortLightCone
import QICLean.Circuit.Compile.QCccPort
import QICLean.Circuit.Model.Conversion
import QICLean.Circuit.Model.QCccOneRound

/-!
# Site-cut light cones on `portRing` and single-block `QCcc` specializations

On `Geometry.portRing N W`, whole-site cells `Sum.inl i` have cost `0` and remain inside site
`i`, while neighbouring port pairs `Sum.inr i` have cost `1`. Because every cost-`0` cell stays
within one site `{i} ×ˢ univ`, the backward light cone of any site-aligned region `siteCut R W`
through a layer `L` (respectively a circuit `c`) lies inside
`siteCut (graphNeighborhood (SimpleGraph.cycleGraph N) R L.depth) W` (respectively with
`c.depth`), completely independently of local ancilla dimensions on any wire set `D`.

Consequently, for any unbranched protocol `IsProtocol (Geometry.portRing N W) T Φ` — including
every unitary dilation `IsUnitaryDilation` and every measurement-free `k`-block `QCcc` protocol
`IsMeasurementFreeQCccProtocol` (with total depth `T = k * ℓ`) — the trace-pairing adjoint maps
`supportedOperators Z (siteCut R W)` into
`supportedOperators X (siteCut (graphNeighborhood (cycleGraph N) R T) W)` and is multiplicative
on site cuts separated by `2 * T` in `SimpleGraph.cycleGraph N`. Connected correlations vanish
exactly (and up to `ε ‖A‖ ‖B‖ (1 + 2‖ρ‖₁ + ε)` under trace-norm error `ε`) for wire-product
(`piKronecker`) and site-product (`reindexAlgEquiv ... (piKronecker ...)`) unit-trace inputs.

The second half of the module provides the two single-block `QCcc` structural tools used in
`QICLean.Circuit.Compile.QCccLightConeSeparation` to refute correlation factorization in the
presence of classical feedforward and to establish strict `QCcc` vs. non-adaptive phase
separation:

* `IsOneRoundConversion.exists_isQCccBlock_of_depth_zero` — when every cell has positive cost and
  the trailing unitary has depth `0`, a one-round conversion compresses into a single `QCcc` block
  of depth `T₁`.
* `exists_isQCccBlock_depth_zero_reset` — depth-`0` sequential measure-and-reset in a single
  `QCcc` block sending every matrix `ρ` to `tr(ρ) · |0…0⟩⟨0…0|` with `D = ∅`.

## Main definitions

* `QuantumCircuit.IsMeasurementFreeQCccProtocol` — `k`-block `QCcc` protocol whose constituent
  blocks perform no intermediate measurements (equivalently, compose `k` unitary dilations).

## Main results

* `QuantumCircuit.Layer.lightCone_siteCut_portRing`,
  `QuantumCircuit.Circuit.lightCone_siteCut_portRing` — site-cut backward light cones on
  `Geometry.portRing`.
* `QuantumCircuit.IsProtocol.traceAdjointMap_mem_supportedOperators_siteCut_portRing`,
  `QuantumCircuit.IsProtocol.traceAdjointMap_mul_of_isGraphSeparated_portRing`,
  `QuantumCircuit.IsProtocol.trace_mul_mul_eq_of_isGraphSeparated_siteProduct_portRing`,
  `QuantumCircuit.IsProtocol.trace_mul_mul_eq_of_isGraphSeparated_portRing`,
  exact and approximate `portRing` correlation factorization (`siteProduct` and wire-product),
  specialized to `IsUnitaryDilation` and `IsMeasurementFreeQCccProtocol`.
* `QuantumCircuit.IsOneRoundConversion.exists_isQCccBlock_of_depth_zero`,
  `QuantumCircuit.exists_isQCccBlock_depth_zero_reset` — single-block `QCcc` constructors.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, Proposition 2, Example 1, paragraphs "State
  transformations with QC and LOCC" and "Phases of matter", and Supplement, p. 8.
-/

open Matrix ManyBody
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace QuantumCircuit

/-! ### Positive `portRing` site-cut light cone and correlation factorization -/

section PortRingLightCone

private theorem siteCut_mono {N W : ℕ} {R R' : Finset (Fin N)} (h : R ⊆ R') :
    siteCut R W ⊆ siteCut R' W := fun _ hw ↦ mem_siteCut.mpr (h (mem_siteCut.mp hw))

private theorem disjoint_siteCut {N W : ℕ} {R R' : Finset (Fin N)} (h : Disjoint R R') :
    Disjoint (siteCut R W) (siteCut R' W) :=
  Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
    Finset.disjoint_left.mp h (mem_siteCut.mp hw₁) (mem_siteCut.mp hw₂)

private theorem siteCut_eq_blockPreimage {N W : ℕ} (R : Finset (Fin N)) :
    siteCut R W = blockPreimage (Prod.fst : Fin N × Fin W → Fin N) R := by
  ext w; simp [siteCut, blockPreimage]

/-- **Site-cut backward light cone of a layer on `portRing`.** Whole-site cells `inl i` have cost
`0` and remain in `{i} ×ˢ univ`, while neighbouring port-pair cells `inr i` have cost `1` and
expand the site cut by one step in `SimpleGraph.cycleGraph N`.

Source: Piroli–Styliaris–Cirac, arXiv:2103.13367, Proposition 2 & Supplement, p. 8. -/
theorem Layer.lightCone_siteCut_portRing {N W : ℕ} [NeZero W]
    {G : Finset (Fin N × Fin W) →
      (Fin N × Fin W → Type) → (Fin N × Fin W → Type) → Type 1}
    {X Y : Fin N × Fin W → Type} (L : Layer (Geometry.portRing N W) G X Y) (R : Finset (Fin N)) :
    L.lightCone (siteCut R W) ⊆
      siteCut (graphNeighborhood (SimpleGraph.cycleGraph N) R L.depth) W := by
  intro w hw
  have : NeZero N := ⟨(Fin.pos w.1).ne'⟩
  rw [mem_siteCut]
  rcases Finset.mem_union.mp hw with hwR | hwC
  · exact subset_graphNeighborhood (mem_siteCut.mp hwR)
  · obtain ⟨b, hb, hwb⟩ := Finset.mem_biUnion.mp hwC
    obtain ⟨hbL, u, hu⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_inter, mem_siteCut] at hu
    match b with
    | .inl i =>
      have hwi : w.1 = i := Finset.mem_singleton.mp (Finset.mem_product.mp hwb).1
      have hui : u.1 = i := Finset.mem_singleton.mp (Finset.mem_product.mp hu.1).1
      exact subset_graphNeighborhood (hwi ▸ hui ▸ hu.2)
    | .inr i =>
      have hdepth : L.depth = 1 := by
        have hne : (L.cells.filter fun c ↦ 0 < (Geometry.portRing N W).cost c).Nonempty :=
          ⟨.inr i, Finset.mem_filter.mpr ⟨hbL, Nat.one_pos⟩⟩
        simp [Layer.depth, hne]
      rw [hdepth, ← Geometry.neighbourhood_ring]
      have hmemCell (z : Fin N × Fin W) (hz : z ∈ (Geometry.portRing N W).cell (.inr i)) :
          z.1 ∈ (Geometry.ring N).cell i := by
        simp only [Geometry.portRing_cell_inr, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1,
          Finset.mem_inter.mpr ⟨hmemCell u hu.1, hu.2⟩⟩, hmemCell w hwb⟩)

/-- **Site-cut backward light cone of a circuit on `portRing`.** Every circuit `c` on
`Geometry.portRing N W` spreads the backward light cone of `siteCut R W` by at most `c.depth`
steps in `SimpleGraph.cycleGraph N`, independently of local ancilla dimensions.

Source: Piroli–Styliaris–Cirac, arXiv:2103.13367, Proposition 2 & Supplement, p. 8. -/
theorem Circuit.lightCone_siteCut_portRing {N W : ℕ} [NeZero W]
    {G : Finset (Fin N × Fin W) →
      (Fin N × Fin W → Type) → (Fin N × Fin W → Type) → Type 1}
    [GateFamily G] {X Y : Fin N × Fin W → Type}
    (c : Circuit (Geometry.portRing N W) G X Y) (R : Finset (Fin N)) :
    c.lightCone (siteCut R W) ⊆
      siteCut (graphNeighborhood (SimpleGraph.cycleGraph N) R c.depth) W := by
  induction c with
  | done _ =>
    change siteCut R W ⊆ siteCut (graphNeighborhood (SimpleGraph.cycleGraph N) R 0) W
    rw [graphNeighborhood_zero]
  | step L next ih =>
    set D := Finset.univ.sup fun i ↦ (next i).depth
    have hU : (Finset.univ.sup fun i ↦ (next i).lightCone (siteCut R W)) ⊆
        siteCut (graphNeighborhood (SimpleGraph.cycleGraph N) R D) W :=
      Finset.sup_le fun i _ ↦ (ih i).trans
        (siteCut_mono (graphNeighborhood_mono (SimpleGraph.cycleGraph N) R
          (Finset.le_sup (f := fun j ↦ (next j).depth) (Finset.mem_univ i))))
    calc
      (Circuit.step L next).lightCone (siteCut R W)
        ⊆ L.lightCone (siteCut (graphNeighborhood (SimpleGraph.cycleGraph N) R D) W) :=
          L.lightCone_mono hU
      _ ⊆ siteCut (graphNeighborhood (SimpleGraph.cycleGraph N)
            (graphNeighborhood (SimpleGraph.cycleGraph N) R D) L.depth) W :=
          L.lightCone_siteCut_portRing _
      _ ⊆ siteCut (graphNeighborhood (SimpleGraph.cycleGraph N) R (L.depth + D)) W := by
          rw [add_comm]; exact siteCut_mono graphNeighborhood_graphNeighborhood_subset

section PortRingProtocol

variable {N W T : ℕ} [NeZero W] {X Z : Fin N × Fin W → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
  {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}

omit [∀ s, DecidableEq (Z s)] in
private theorem IsProtocol.exists_circuit_siteCut_portRing
    (h : IsProtocol (Geometry.portRing N W) T Φ) :
    ∃ c : Circuit (Geometry.portRing N W) KrausGate X Z,
      c.Forall KrausGate.ev KrausFamily.IsTP ∧ c.map KrausGate.ev = Φ ∧ c.IsUnbranched ∧
      ∀ R : Finset (Fin N), c.lightCone (siteCut R W) ⊆
        siteCut (graphNeighborhood (SimpleGraph.cycleGraph N) R T) W := by
  obtain ⟨c, hTP, hd, hm, hc⟩ := h
  exact ⟨c, hTP, hm, hc, fun R ↦
    (c.lightCone_siteCut_portRing R).trans
      (siteCut_mono (graphNeighborhood_mono (SimpleGraph.cycleGraph N) R hd))⟩

/-- **Heisenberg-picture site-cut light cone on `portRing`.**
Source: Piroli–Styliaris–Cirac, arXiv:2103.13367, Proposition 2 & Supplement, p. 8. -/
theorem IsProtocol.traceAdjointMap_mem_supportedOperators_siteCut_portRing
    (h : IsProtocol (Geometry.portRing N W) T Φ) {R : Finset (Fin N)}
    {A : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W)) :
    traceAdjointMap Φ A ∈
      supportedOperators X (siteCut (graphNeighborhood (SimpleGraph.cycleGraph N) R T) W) := by
  obtain ⟨c, hTP, rfl, hc, hR⟩ := h.exists_circuit_siteCut_portRing
  rw [c.traceAdjointMap_map]
  exact supportedOperators_mono (hR R) (c.dual_mem_supportedOperators_lightCone _ hc hTP hA)

/-- **Multiplicativity of the Heisenberg picture on separated site cuts of `portRing`.** -/
theorem IsProtocol.traceAdjointMap_mul_of_isGraphSeparated_portRing
    (h : IsProtocol (Geometry.portRing N W) T Φ) {R R' : Finset (Fin N)}
    (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * T))
    {A B : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B ∈ supportedOperators Z (siteCut R' W)) :
    traceAdjointMap Φ (A * B) = traceAdjointMap Φ A * traceAdjointMap Φ B := by
  obtain ⟨c, hTP, rfl, hc, hR⟩ := h.exists_circuit_siteCut_portRing
  simp only [c.traceAdjointMap_map]
  exact c.dual_mul_of_disjoint_lightCone _ hc hTP
    ((disjoint_siteCut hRR'.disjoint_graphNeighborhood).mono (hR R) (hR R')) hA hB

omit [NeZero W] in
private theorem reindex_symm_mem_supportedOperators_of_siteCut {U : Finset (Fin N)}
    {M : Matrix (Config X) (Config X) ℂ} (hM : M ∈ supportedOperators X (siteCut U W)) :
    (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X)).symm M ∈
      supportedOperators (blockSystem Prod.fst X) U := by
  rw [siteCut_eq_blockPreimage] at hM
  obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hM
  let eReg := blockRegionConfigEquiv Prod.fst X U
  have hrew : reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X)
      (place U (reindex eReg.symm eReg.symm K)) = place (blockPreimage Prod.fst U) K := by
    rw [coe_reindexAlgEquiv, reindex_blockConfigEquiv_place]
    congr 1
  rw [← hrew, AlgEquiv.symm_apply_apply]
  exact place_mem_supportedOperators _

set_option linter.unusedDecidableInType false in
private theorem trace_reindexAlgEquiv_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℂ) (N : Matrix β β ℂ) :
    (reindexAlgEquiv ℂ ℂ e M * N).trace = (M * (reindexAlgEquiv ℂ ℂ e).symm N).trace := by
  have hN : N = reindexAlgEquiv ℂ ℂ e ((reindexAlgEquiv ℂ ℂ e).symm N) :=
    ((reindexAlgEquiv ℂ ℂ e).apply_symm_apply N).symm
  conv_lhs => rw [hN, ← map_mul, coe_reindexAlgEquiv, Matrix.reindex_apply]
  exact Matrix.trace_submatrix_equiv e.symm (M * (reindexAlgEquiv ℂ ℂ e).symm N)

/-- **Exact correlation factorization on `portRing` from a site-product input.**
Source: Piroli–Styliaris–Cirac, arXiv:2103.13367, Proposition 2 & Supplement, p. 8. -/
theorem IsProtocol.trace_mul_mul_eq_of_isGraphSeparated_siteProduct_portRing
    (h : IsProtocol (Geometry.portRing N W) T Φ)
    {τ₀ : (i : Fin N) → Matrix (blockSystem Prod.fst X i) (blockSystem Prod.fst X i) ℂ}
    (hτ₀ : ∀ i, (τ₀ i).trace = 1)
    {R R' : Finset (Fin N)} (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * T))
    {A B : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B ∈ supportedOperators Z (siteCut R' W)) :
    let ρ := reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X) (piKronecker τ₀)
    (Φ ρ * (A * B)).trace = (Φ ρ * A).trace * (Φ ρ * B).trace := by
  intro ρ
  have htr (M : Matrix (Config Z) (Config Z) ℂ) :
      (Φ ρ * M).trace = (ρ * traceAdjointMap Φ M).trace := by
    rw [Matrix.trace_mul_comm, ← trace_traceAdjointMap_mul, Matrix.trace_mul_comm]
  rw [htr (A * B), htr A, htr B, h.traceAdjointMap_mul_of_isGraphSeparated_portRing hRR' hA hB]
  simp only [ρ, trace_reindexAlgEquiv_mul, map_mul]
  exact trace_piKronecker_mul_mul τ₀ hτ₀ hRR'.disjoint_graphNeighborhood
    (reindex_symm_mem_supportedOperators_of_siteCut
      (h.traceAdjointMap_mem_supportedOperators_siteCut_portRing hA))
    (reindex_symm_mem_supportedOperators_of_siteCut
      (h.traceAdjointMap_mem_supportedOperators_siteCut_portRing hB))

/-- **Exact correlation factorization on `portRing` from a wire-product input.** -/
theorem IsProtocol.trace_mul_mul_eq_of_isGraphSeparated_portRing
    (h : IsProtocol (Geometry.portRing N W) T Φ)
    {σ₀ : (s : Fin N × Fin W) → Matrix (X s) (X s) ℂ} (hσ₀ : ∀ s, (σ₀ s).trace = 1)
    {R R' : Finset (Fin N)} (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * T))
    {A B : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B ∈ supportedOperators Z (siteCut R' W)) :
    (Φ (piKronecker σ₀) * (A * B)).trace =
      (Φ (piKronecker σ₀) * A).trace * (Φ (piKronecker σ₀) * B).trace := by
  obtain ⟨c, hTP, rfl, hc, hR⟩ := h.exists_circuit_siteCut_portRing
  exact c.trace_map_piKronecker_mul_mul _ hc hTP σ₀ hσ₀
    ((disjoint_siteCut hRR'.disjoint_graphNeighborhood).mono (hR R) (hR R')) hA hB

private theorem norm_trace_mul_mul_sub_le_of_exact_factorization {n : Type*}
    [Fintype n] [DecidableEq n] {σ σ' A B : Matrix n n ℂ} {c ε : ℝ}
    (hexact : (σ' * (A * B)).trace = (σ' * A).trace * (σ' * B).trace)
    (hσ' : rectangularTraceNorm σ' ≤ c) (herr : rectangularTraceNorm (σ' - σ) ≤ ε) :
    ‖(σ * (A * B)).trace - (σ * A).trace * (σ * B).trace‖ ≤
      ε * ‖A‖ * ‖B‖ * (1 + 2 * c + ε) := by
  set D := σ - σ'
  have hD : rectangularTraceNorm D ≤ ε := by
    have hneg : D = (-1 : ℂ) • (σ' - σ) := by simp [D]
    rw [hneg, rectangularTraceNorm_smul, norm_neg, norm_one, one_mul]; exact herr
  have hε : 0 ≤ ε := (rectangularTraceNorm_nonneg _).trans hD
  have hc : 0 ≤ c := (rectangularTraceNorm_nonneg _).trans hσ'
  have hsplit (M : Matrix n n ℂ) : (σ * M).trace = (σ' * M).trace + (D * M).trace := by
    rw [← trace_add, ← Matrix.add_mul, add_sub_cancel]
  have hbound (Y M : Matrix n n ℂ) {r : ℝ} (hY : rectangularTraceNorm Y ≤ r) :
      ‖(Y * M).trace‖ ≤ ‖M‖ * r :=
    (norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm Y M).trans
      (mul_le_mul_of_nonneg_left hY (norm_nonneg M))
  have hid : (σ * (A * B)).trace - (σ * A).trace * (σ * B).trace =
      (D * (A * B)).trace - (σ' * A).trace * (D * B).trace -
        (D * A).trace * (σ' * B).trace - (D * A).trace * (D * B).trace := by
    rw [hsplit, hsplit A, hsplit B, hexact]; ring
  have h₁ := (hbound D (A * B) hD).trans (mul_le_mul_of_nonneg_right (norm_mul_le A B) hε)
  have h₂ := hbound σ' A hσ'
  have h₃ := hbound D B hD
  have h₄ := hbound D A hD
  have h₅ := hbound σ' B hσ'
  rw [hid]
  calc
    _ ≤ ‖(D * (A * B)).trace‖ + ‖(σ' * A).trace‖ * ‖(D * B).trace‖ +
          ‖(D * A).trace‖ * ‖(σ' * B).trace‖ + ‖(D * A).trace‖ * ‖(D * B).trace‖ :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul _ _).le))
          (norm_mul _ _).le)) (norm_mul _ _).le)
    _ ≤ ‖A‖ * ‖B‖ * ε + (‖A‖ * c) * (‖B‖ * ε) + (‖A‖ * ε) * (‖B‖ * c) +
          (‖A‖ * ε) * (‖B‖ * ε) := by gcongr
    _ = _ := by ring

/-- **Approximate correlation factorization on `portRing` from a site-product input.** -/
theorem IsApproxConversion.norm_trace_mul_mul_sub_le_of_isGraphSeparated_siteProduct_portRing
    {ε : ℝ}
    {τ₀ : (i : Fin N) → Matrix (blockSystem Prod.fst X i) (blockSystem Prod.fst X i) ℂ}
    (hτ₀ : ∀ i, (τ₀ i).trace = 1) {σ : Matrix (Config Z) (Config Z) ℂ}
    (h : IsApproxConversion (Geometry.portRing N W) T ε
      (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X) (piKronecker τ₀)) σ)
    {R R' : Finset (Fin N)} (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * T))
    {A B : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B ∈ supportedOperators Z (siteCut R' W)) :
    ‖(σ * (A * B)).trace - (σ * A).trace * (σ * B).trace‖ ≤
      ε * ‖A‖ * ‖B‖ * (1 + 2 * rectangularTraceNorm
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X) (piKronecker τ₀)) + ε) :=
  let ⟨_, hΦ, herr⟩ := h
  norm_trace_mul_mul_sub_le_of_exact_factorization
    (hΦ.trace_mul_mul_eq_of_isGraphSeparated_siteProduct_portRing hτ₀ hRR' hA hB)
    (hΦ.rectangularTraceNorm_map_le _) herr

/-- **Approximate correlation factorization on `portRing` from a wire-product input.** -/
theorem IsApproxConversion.norm_trace_mul_mul_sub_le_of_isGraphSeparated_portRing {ε : ℝ}
    {σ₀ : (s : Fin N × Fin W) → Matrix (X s) (X s) ℂ} (hσ₀ : ∀ s, (σ₀ s).trace = 1)
    {σ : Matrix (Config Z) (Config Z) ℂ}
    (h : IsApproxConversion (Geometry.portRing N W) T ε (piKronecker σ₀) σ)
    {R R' : Finset (Fin N)} (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * T))
    {A B : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B ∈ supportedOperators Z (siteCut R' W)) :
    ‖(σ * (A * B)).trace - (σ * A).trace * (σ * B).trace‖ ≤
      ε * ‖A‖ * ‖B‖ * (1 + 2 * rectangularTraceNorm (piKronecker σ₀) + ε) :=
  let ⟨_, hΦ, herr⟩ := h
  norm_trace_mul_mul_sub_le_of_exact_factorization
    (hΦ.trace_mul_mul_eq_of_isGraphSeparated_portRing hσ₀ hRR' hA hB)
    (hΦ.rectangularTraceNorm_map_le _) herr

end PortRingProtocol

/-! #### Specialization to unitary dilations and measurement-free `k`-block `QCcc` protocols -/

section MeasurementFreeQCcc

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **Every unitary dilation is an unbranched protocol of the same depth.** -/
theorem IsUnitaryDilation.isProtocol {Γ : Geometry S} {D : Finset S} {B T : ℕ}
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsUnitaryDilation Γ D B T Φ) : IsProtocol Γ T Φ := by
  obtain ⟨E, F, _, _, _, _, e₀, c, -, -, hu, hub, hd, rfl⟩ := h
  have hprep : IsProtocol Γ 0 ((prepareCircuit Γ (X := X) e₀).map KrausGate.ev) :=
    ⟨Circuit.ofLayer (qcccPrepareLayer Γ e₀),
      ⟨forall_qcccPrepareLayer e₀, fun _ ↦ trivial⟩,
      by rw [Circuit.depth_ofLayer, qcccPrepareLayer, Layer.depth_ofOnsite], rfl,
      Circuit.isUnbranched_ofLayer _⟩
  have htr : IsProtocol Γ 0 ((traceCircuit Γ Z F).map KrausGate.ev) :=
    ⟨Circuit.ofLayer (qcccTraceLayer Γ Z F), ⟨forall_qcccTraceLayer Z F, fun _ ↦ trivial⟩,
      by rw [Circuit.depth_ofLayer, qcccTraceLayer, Layer.depth_ofOnsite], rfl,
      Circuit.isUnbranched_ofLayer _⟩
  have hc : IsProtocol Γ T (c.map KrausGate.ev) :=
    ⟨c, hu.mono fun _ hK ↦ hK.isTP, hd, rfl, hub⟩
  simpa only [zero_add, add_zero, LinearMap.comp_assoc] using (hprep.comp hc).comp htr

/-- **A measurement-free `QCcc` block (`sites = []`) is a unitary dilation.** -/
theorem isUnitaryDilation_of_isQCccBlock_nil {Γ : Geometry S} {D : Finset S} {B ℓ : ℕ}
    {X Z E F : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]
    [∀ s, Fintype (F s)] [∀ s, DecidableEq (F s)]
    (e₀ : ∀ s, E s)
    (u : Circuit Γ KrausGate (fun s ↦ X s × E s) (fun s ↦ Z s × F s))
    (c : Circuit Γ KrausGate (fun s ↦ Z s × F s) (fun s ↦ Z s × F s))
    (hD : ∀ s ∉ D, Subsingleton (E s) ∧ Subsingleton (F s))
    (hdim : u.IsDimBounded Dᶜ B) (hu : u.Forall KrausGate.ev KrausFamily.IsUnitary)
    (hub : u.IsUnbranched) (hd : u.depth ≤ ℓ) (hlocc : IsSequentialSiteLOCC Γ [] c) :
    IsUnitaryDilation Γ D B ℓ
      ((Circuit.ofLayer (qcccTraceLayer Γ Z F)).map KrausGate.ev ∘ₗ
        c.map KrausGate.ev ∘ₗ u.map KrausGate.ev ∘ₗ
        (Circuit.ofLayer (qcccPrepareLayer Γ e₀)).map KrausGate.ev) := by
  cases hlocc with
  | nil V hV =>
    obtain ⟨uIdx⟩ := Circuit.nonempty_unique_index KrausGate.ev (hu.mono fun _ hK ↦ hK.1)
    refine ⟨E, F, inferInstance, inferInstance, inferInstance, inferInstance, e₀,
      u.comp (Circuit.ofLayer (onsiteUnitaryLayer Γ V)), hD,
      hdim.comp (Circuit.isDimBounded_ofLayer _
        (hdim.output uIdx.default) (hdim.output uIdx.default)),
      hu.comp _ ⟨forall_onsiteUnitaryLayer hV, fun _ ↦ trivial⟩,
      hub.comp (Circuit.isUnbranched_ofLayer _), ?_, ?_⟩
    · refine (Circuit.depth_comp _ _).trans ?_
      rw [Circuit.depth_ofLayer, onsiteUnitaryLayer, Layer.depth_ofOnsite, add_zero]; exact hd
    · simp only [Circuit.map_comp, LinearMap.comp_assoc]; rfl

/-- **`k`-block measurement-free `QCcc` protocol of per-block depth at most `ℓ`.**
Every constituent block performs no measurements (`sites = []`, equivalently
`IsUnitaryDilation Γ D B ℓ` by `isUnitaryDilation_of_isQCccBlock_nil` and
`IsUnitaryDilation.isQCccBlock`). -/
inductive IsMeasurementFreeQCccProtocol (Γ : Geometry S) (D : Finset S) (B : ℕ) :
    ℕ → ℕ → {X Z : S → Type} → [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
    [∀ s, Fintype (Z s)] → [∀ s, DecidableEq (Z s)] →
    (Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) → Prop
  | zero {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] (ℓ : ℕ) :
      IsMeasurementFreeQCccProtocol Γ D B 0 ℓ
        (LinearMap.id : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] _)
  | succ {k ℓ : ℕ} {X Y Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
      [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
      [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
      {Φ₁ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ}
      {Φ₂ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
      (h₁ : IsUnitaryDilation Γ D B ℓ Φ₁)
      (h₂ : IsMeasurementFreeQCccProtocol Γ D B k ℓ Φ₂) :
      IsMeasurementFreeQCccProtocol Γ D B (k + 1) ℓ (Φ₂ ∘ₗ Φ₁)

/-- Every measurement-free `k`-block `QCcc` protocol is a `k`-block `QCcc` protocol of the
same per-block depth bound. -/
theorem IsMeasurementFreeQCccProtocol.isQCccProtocol {Γ : Geometry S} {D : Finset S}
    {B k ℓ : ℕ} {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsMeasurementFreeQCccProtocol Γ D B k ℓ Φ) : IsQCccProtocol Γ D B k ℓ Φ := by
  induction h with
  | zero ℓ => exact .zero ℓ
  | succ h₁ _ ih => exact .succ h₁.isQCccBlock ih

/-- Every measurement-free `k`-block `QCcc` protocol of per-block depth at most `ℓ` is an
unbranched protocol of total depth at most `k * ℓ`. -/
theorem IsMeasurementFreeQCccProtocol.isProtocol {Γ : Geometry S} {D : Finset S} {B k ℓ : ℕ}
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsMeasurementFreeQCccProtocol Γ D B k ℓ Φ) : IsProtocol Γ (k * ℓ) Φ := by
  induction h with
  | zero _ => rw [zero_mul]; exact .id
  | @succ k ℓ _ _ _ _ _ _ _ _ _ _ _ h₁ _ ih =>
    simpa only [Nat.succ_mul, Nat.add_comm] using h₁.isProtocol.comp ih

section PortRingSpecializations

variable {N W B T k ℓ : ℕ} [NeZero W] {D : Finset (Fin N × Fin W)}
  {X Z : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
  {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}

/-- **Exact correlation factorization for unitary dilations on `portRing` (wire-product input).** -/
theorem IsUnitaryDilation.trace_mul_mul_eq_of_isGraphSeparated_portRing
    (h : IsUnitaryDilation (Geometry.portRing N W) D B T Φ)
    {σ₀ : (s : Fin N × Fin W) → Matrix (X s) (X s) ℂ} (hσ₀ : ∀ s, (σ₀ s).trace = 1)
    {R R' : Finset (Fin N)} (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * T))
    {A B' : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B' ∈ supportedOperators Z (siteCut R' W)) :
    (Φ (piKronecker σ₀) * (A * B')).trace =
      (Φ (piKronecker σ₀) * A).trace * (Φ (piKronecker σ₀) * B').trace :=
  h.isProtocol.trace_mul_mul_eq_of_isGraphSeparated_portRing hσ₀ hRR' hA hB

/-- **Exact correlation factorization for unitary dilations on `portRing` (site-product input).** -/
theorem IsUnitaryDilation.trace_mul_mul_eq_of_isGraphSeparated_siteProduct_portRing
    (h : IsUnitaryDilation (Geometry.portRing N W) D B T Φ)
    {τ₀ : (i : Fin N) → Matrix (blockSystem Prod.fst X i) (blockSystem Prod.fst X i) ℂ}
    (hτ₀ : ∀ i, (τ₀ i).trace = 1)
    {R R' : Finset (Fin N)} (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * T))
    {A B' : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B' ∈ supportedOperators Z (siteCut R' W)) :
    let ρ := reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X) (piKronecker τ₀)
    (Φ ρ * (A * B')).trace = (Φ ρ * A).trace * (Φ ρ * B').trace :=
  h.isProtocol.trace_mul_mul_eq_of_isGraphSeparated_siteProduct_portRing hτ₀ hRR' hA hB

/-- **Exact correlation factorization for measurement-free `k`-block `QCcc` protocols on
`portRing` from wire-product inputs (separation `2 * (k * ℓ)`).** -/
theorem IsMeasurementFreeQCccProtocol.trace_mul_mul_eq_of_isGraphSeparated_portRing
    (h : IsMeasurementFreeQCccProtocol (Geometry.portRing N W) D B k ℓ Φ)
    {σ₀ : (s : Fin N × Fin W) → Matrix (X s) (X s) ℂ} (hσ₀ : ∀ s, (σ₀ s).trace = 1)
    {R R' : Finset (Fin N)}
    (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * (k * ℓ)))
    {A B' : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B' ∈ supportedOperators Z (siteCut R' W)) :
    (Φ (piKronecker σ₀) * (A * B')).trace =
      (Φ (piKronecker σ₀) * A).trace * (Φ (piKronecker σ₀) * B').trace :=
  h.isProtocol.trace_mul_mul_eq_of_isGraphSeparated_portRing hσ₀ hRR' hA hB

/-- **Exact correlation factorization for measurement-free `k`-block `QCcc` protocols on
`portRing` from site-product inputs (separation `2 * (k * ℓ)`).** -/
theorem IsMeasurementFreeQCccProtocol.trace_mul_mul_eq_of_isGraphSeparated_siteProduct_portRing
    (h : IsMeasurementFreeQCccProtocol (Geometry.portRing N W) D B k ℓ Φ)
    {τ₀ : (i : Fin N) → Matrix (blockSystem Prod.fst X i) (blockSystem Prod.fst X i) ℂ}
    (hτ₀ : ∀ i, (τ₀ i).trace = 1)
    {R R' : Finset (Fin N)}
    (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * (k * ℓ)))
    {A B' : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B' ∈ supportedOperators Z (siteCut R' W)) :
    let ρ := reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X) (piKronecker τ₀)
    (Φ ρ * (A * B')).trace = (Φ ρ * A).trace * (Φ ρ * B').trace :=
  h.isProtocol.trace_mul_mul_eq_of_isGraphSeparated_siteProduct_portRing hτ₀ hRR' hA hB

/-- **Approximate correlation factorization for measurement-free `k`-block `QCcc` protocols on
`portRing` from wire-product inputs (separation `2 * (k * ℓ)`).** -/
theorem IsMeasurementFreeQCccProtocol.norm_trace_mul_mul_sub_le_of_isGraphSeparated_portRing
    {ε : ℝ} (h : IsMeasurementFreeQCccProtocol (Geometry.portRing N W) D B k ℓ Φ)
    {σ₀ : (s : Fin N × Fin W) → Matrix (X s) (X s) ℂ} (hσ₀ : ∀ s, (σ₀ s).trace = 1)
    {σ : Matrix (Config Z) (Config Z) ℂ}
    (herr : rectangularTraceNorm (Φ (piKronecker σ₀) - σ) ≤ ε)
    {R R' : Finset (Fin N)}
    (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * (k * ℓ)))
    {A B' : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B' ∈ supportedOperators Z (siteCut R' W)) :
    ‖(σ * (A * B')).trace - (σ * A).trace * (σ * B').trace‖ ≤
      ε * ‖A‖ * ‖B'‖ * (1 + 2 * rectangularTraceNorm (piKronecker σ₀) + ε) :=
  IsApproxConversion.norm_trace_mul_mul_sub_le_of_isGraphSeparated_portRing hσ₀
    ⟨Φ, h.isProtocol, herr⟩ hRR' hA hB

namespace IsMeasurementFreeQCccProtocol

/-- **Approximate correlation factorization for measurement-free `k`-block `QCcc` protocols on
`portRing` from site-product inputs (separation `2 * (k * ℓ)`).** -/
theorem norm_trace_mul_mul_sub_le_of_isGraphSeparated_siteProduct_portRing
    {ε : ℝ} (h : IsMeasurementFreeQCccProtocol (Geometry.portRing N W) D B k ℓ Φ)
    {τ₀ : (i : Fin N) → Matrix (blockSystem Prod.fst X i) (blockSystem Prod.fst X i) ℂ}
    (hτ₀ : ∀ i, (τ₀ i).trace = 1) {σ : Matrix (Config Z) (Config Z) ℂ}
    (herr : rectangularTraceNorm
      (Φ (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X) (piKronecker τ₀)) - σ) ≤ ε)
    {R R' : Finset (Fin N)}
    (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * (k * ℓ)))
    {A B' : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B' ∈ supportedOperators Z (siteCut R' W)) :
    ‖(σ * (A * B')).trace - (σ * A).trace * (σ * B').trace‖ ≤
      ε * ‖A‖ * ‖B'‖ * (1 + 2 * rectangularTraceNorm
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X) (piKronecker τ₀)) + ε) :=
  IsApproxConversion.norm_trace_mul_mul_sub_le_of_isGraphSeparated_siteProduct_portRing hτ₀
    ⟨Φ, h.isProtocol, herr⟩ hRR' hA hB

end IsMeasurementFreeQCccProtocol

end PortRingSpecializations

end MeasurementFreeQCcc

end PortRingLightCone

/-! ### Single-block `QCcc` specializations: depth-`0` trailing unitary and measure-and-reset -/

section SingleBlockTools

/-- Tracing out a trivial `Unit` environment on a diagonal matrix unit recovers the
corresponding matrix unit on `Config X`. -/
theorem map_qcccTrace_unit_single {S : Type} [Fintype S] [DecidableEq S]
    (Γ : Geometry S) {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (x : Config X) :
    let e : Config (fun s ↦ X s × Unit) ≃ Config X :=
      Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
    (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))).map KrausGate.ev
      (Matrix.single (e.symm x) (e.symm x) 1) = Matrix.single x x 1 := by
  intro e; ext y y'
  change (traceCircuit Γ X (fun _ ↦ Unit)).map KrausGate.ev
    (Matrix.single (e.symm x) (e.symm x) 1) y y' = _
  rw [map_traceCircuit_apply, Fintype.sum_unique, Matrix.single_apply, Matrix.single_apply]
  have hiff (z : Config X) : e.symm x = (fun s ↦ (z s, ())) ↔ x = z :=
    ⟨fun h ↦ funext fun s ↦ congrArg Prod.fst (congrFun h s),
      fun h ↦ funext fun s ↦ Prod.ext (congrFun h s) rfl⟩
  simp [hiff]

/-- The wirewise Kronecker product of single-site `|0⟩⟨0|` projectors equals the global
all-zero diagonal matrix unit. -/
theorem piKronecker_single_zero {S : Type} [Fintype S] {d : ℕ} [NeZero d] :
    piKronecker (fun _ : S ↦ Matrix.single (0 : Fin d) 0 (1 : ℂ)) =
      Matrix.single (fun _ : S ↦ (0 : Fin d)) (fun _ : S ↦ (0 : Fin d)) 1 := by
  classical
  ext y x
  rw [piKronecker_apply, Matrix.single_apply]
  by_cases h : (fun _ : S ↦ (0 : Fin d)) = y ∧ (fun _ : S ↦ (0 : Fin d)) = x
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]; exact Finset.prod_eq_one fun _ _ ↦ by simp
  · rw [ite_eq_right h]
    by_cases hy : (fun _ : S ↦ (0 : Fin d)) = y
    · obtain ⟨s, hs⟩ := Function.ne_iff.mp
        (show (fun _ : S ↦ (0 : Fin d)) ≠ x from fun hx ↦ h ⟨hy, hx⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
    · obtain ⟨s, hs⟩ := Function.ne_iff.mp hy
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

private theorem exists_smul_piKronecker_of_depth_zero
    {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S} (hpos : ∀ b, 0 < Γ.cost b)
    {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    {U : Matrix (Config X) (Config X) ℂ} (hU : IsUnitaryCircuit Γ 0 U) :
    ∃ (μ : ℂ) (W : ∀ s, Matrix (X s) (X s) ℂ),
      ‖μ‖ = 1 ∧ (∀ s, W s ∈ unitaryGroup (X s) ℂ) ∧
        U = μ • Matrix.piKronecker W := by
  obtain ⟨u, hd, rfl⟩ := hU
  have hsum0 : (u.layers.map Layer.depth).sum = 0 := by
    rw [← u.depth_eq_sum]; exact Nat.eq_zero_of_le_zero hd
  have hseq : ∀ (Ls : List (Layer Γ KrausGate X X)),
      (∀ L ∈ Ls, L.Forall KrausGate.ev KrausFamily.IsUnitary ∧ L.depth = 0) →
      ∀ p : (Circuit.seq Ls).Index, ∃ W : ∀ s, Matrix (X s) (X s) ℂ,
        (∀ s, W s ∈ unitaryGroup (X s) ℂ) ∧
        (Circuit.seq Ls).kraus KrausGate.ev p = Matrix.piKronecker W := by
    intro Ls; induction Ls with
    | nil =>
      intro _ p
      exact ⟨fun _ ↦ 1, fun _ ↦ one_mem _, by rw [piKronecker_one]; rfl⟩
    | cons L rest ih =>
      intro hLs p
      obtain ⟨hLu, hLd⟩ := hLs L List.mem_cons_self
      obtain ⟨W₂, hW₂, hkr₂⟩ := ih (fun M hM ↦ hLs M (List.mem_cons_of_mem L hM)) p.2
      have hcells : L.cells = ∅ := Finset.eq_empty_of_forall_notMem fun b hb ↦ by
        have hne : (L.cells.filter fun c ↦ 0 < Γ.cost c).Nonempty :=
          ⟨b, Finset.mem_filter.mpr ⟨hb, hpos b⟩⟩
        simp [Layer.depth, hne] at hLd
      let hfree (s : S) : s ∉ L.cells.biUnion Γ.cell := by simp [hcells]
      let W₁ : ∀ s, Matrix (X s) (X s) ℂ :=
        fun s ↦ (L.onsite ⟨s, hfree s⟩).op (p.1.2 ⟨s, hfree s⟩)
      have hW₁ : ∀ s, W₁ s ∈ unitaryGroup (X s) ℂ := fun s ↦ by
        obtain ⟨huniq, hmat⟩ := hLu.2 ⟨s, hfree s⟩
        let _ : Unique (L.onsite ⟨s, hfree s⟩).Index := huniq.some
        exact hmat (p.1.2 ⟨s, hfree s⟩)
      have hLkr : L.kraus KrausGate.ev p.1 = Matrix.piKronecker W₁ := by
        ext y x; rw [Layer.kraus_apply, piKronecker_apply]
        have : IsEmpty L.cells := Finset.isEmpty_coe_sort.mpr hcells
        rw [Fintype.prod_empty, one_mul]
        exact Fintype.prod_equiv
          ⟨fun s ↦ s.val, fun s ↦ ⟨s, hfree s⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _
          fun _ ↦ rfl
      refine ⟨fun s ↦ W₂ s * W₁ s, fun s ↦ mul_mem (hW₂ s) (hW₁ s), ?_⟩
      change (Circuit.seq rest).kraus KrausGate.ev p.2 * L.kraus KrausGate.ev p.1 = _
      rw [hkr₂, hLkr, piKronecker_mul]
  obtain ⟨W, hW, hkr⟩ := hseq u.layers (fun L hL ↦ ⟨u.isUnitary L hL,
    List.sum_eq_zero_iff.mp hsum0 L.depth (List.mem_map_of_mem hL)⟩) u.instUniqueIndex.default
  exact ⟨u.phase, W, u.norm_phase, hW,
    by rw [UnitaryCircuit.op]; exact congrArg (u.phase • ·) hkr⟩

/-- **Depth-`0` trailing unitary specialization of `IsOneRoundConversion` to `1` `QCcc` block.**
When every cell of `Γ` has positive cost (e.g. `Geometry.ring N`) and `T₂ = 0`, the trailing
depth-`0` unitary circuit absorbs into the LOCC leaf corrections, giving a single `QCcc` block of
depth `T₁`.

Source: Piroli–Styliaris–Cirac, arXiv:2103.13367, paragraph "State transformations with QC and
LOCC" (class `QCcc_ℓ`). -/
theorem IsOneRoundConversion.exists_isQCccBlock_of_depth_zero
    {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S} (hpos : ∀ b, 0 < Γ.cost b)
    {D : Finset S} {B T₁ : ℕ} {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    {φ ψ : EuclideanSpace ℂ (Config X)} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hX : ∀ s ∈ Dᶜ, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B)
    (h : IsOneRoundConversion Γ T₁ 0 (WithLp.ofLp φ) (WithLp.ofLp ψ)) :
    ∃ Φ, IsQCccBlock Γ D B T₁ Φ ∧
      Φ (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) =
        vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by
  obtain ⟨-, U, U', M, V, ⟨u, hud, rfl⟩, hU', hV, hact⟩ := h
  obtain ⟨μ, W, hμ, hW, rfl⟩ := exists_smul_piKronecker_of_depth_zero hpos hU'
  let V' : RegionConfig X M → (s : S) → Matrix (X s) (X s) ℂ := fun m s ↦ W s * V m s
  have hact' (m : RegionConfig X M) : ∃ z : ℂ,
      (piKronecker (V' m) * place M (Matrix.single m m 1) * u.op) *ᵥ WithLp.ofLp φ =
        z • WithLp.ofLp ψ := by
    obtain ⟨z, hz⟩ := hact m
    refine ⟨star μ * z, ?_⟩
    have hmul : piKronecker (V' m) = star μ • ((μ • piKronecker W) * piKronecker (V m)) := by
      rw [Matrix.smul_mul, smul_smul, Complex.star_mul_self_of_norm_eq_one hμ, one_smul,
        piKronecker_mul]
    rw [hmul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mulVec, hz, smul_smul]
  let Y : S → Type := fun s ↦ X s × Unit
  let e : Config Y ≃ Config X := Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
  let uL : Circuit Γ KrausGate Y Y := u.toCircuit.tensorRight (fun _ ↦ Unit)
  let corr : ((s : S) → s ∈ M.toList → Y s) → (s : S) → Matrix (Y s) (Y s) ℂ :=
    fun f s ↦
      Matrix.reindex (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm
        (V' (fun v ↦ (f v.val (Finset.mem_toList.mpr v.property)).1) s)
  let cLocc : Circuit Γ KrausGate Y Y := seqMeasureCircuit (Γ := Γ) M.toList corr
  let Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ :=
    (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))).map KrausGate.ev ∘ₗ
      cLocc.map KrausGate.ev ∘ₗ uL.map KrausGate.ev ∘ₗ
      (Circuit.ofLayer (qcccPrepareLayer Γ fun _ ↦ ())).map KrausGate.ev
  have hΦ : IsQCccBlock Γ D B T₁ Φ :=
    ⟨fun _ ↦ Unit, fun _ ↦ Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ ↦ (), uL, M.toList, cLocc, fun _ _ ↦ ⟨inferInstance, inferInstance⟩,
      (Circuit.isDimBounded_seq hX u.layers).tensorRight _ (fun _ _ ↦ Nat.card_unique),
      Circuit.forall_isUnitary_tensorRight _ u.forall_isUnitary,
      Circuit.isUnbranched_mapLayers _ u.isUnbranched,
      (Circuit.depth_tensorRight _ _).trans_le hud, M.nodup_toList,
      isSequentialSiteLOCC_seqMeasureCircuit M.toList M.nodup_toList corr
        (fun _ s ↦ submatrix_equiv_mem_unitary.mpr (mul_mem (hW s) (hV _ s))), rfl⟩
  refine ⟨Φ, hΦ, ?_⟩
  let ρ := vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))
  let wU : Config Y → ℂ := fun y ↦ (u.op *ᵥ WithLp.ofLp φ) (e y)
  let wψ : Config Y → ℂ := fun y ↦ WithLp.ofLp ψ (e y)
  have hprep_u : uL.map KrausGate.ev
      ((Circuit.ofLayer (qcccPrepareLayer Γ (X := X) fun _ ↦ ())).map KrausGate.ev ρ) =
      vecMulVec wU (star wU) := by
    have hprep : (Circuit.ofLayer (qcccPrepareLayer Γ (X := X) fun _ ↦ ())).map KrausGate.ev ρ =
        (ρ ⊗ₖ (1 : Matrix (Config fun _ : S ↦ Unit)
          (Config fun _ : S ↦ Unit) ℂ)).submatrix
          (Equiv.arrowProdEquivProdArrow S X fun _ ↦ Unit)
          (Equiv.arrowProdEquivProdArrow S X fun _ ↦ Unit) := by
      ext y y'
      change (prepareCircuit Γ (X := X) fun _ ↦ ()).map KrausGate.ev ρ y y' = _
      rw [map_prepareCircuit_apply, Matrix.submatrix_apply, Matrix.kronecker_apply]
      have h1 : (fun s ↦ (y s).2) = (fun _ ↦ ()) ∧ (fun s ↦ (y' s).2) = (fun _ ↦ ()) :=
        ⟨funext fun _ ↦ rfl, funext fun _ ↦ rfl⟩
      have h2 : (fun s ↦ (y s).2) = (fun s ↦ (y' s).2) := funext fun _ ↦ rfl
      rw [ite_eq_left h1, Equiv.arrowProdEquivProdArrow_apply, Equiv.arrowProdEquivProdArrow_apply,
        Matrix.one_apply, ite_eq_left h2, mul_one]
    rw [hprep, Circuit.map_tensorRight]
    have hu_map : u.toCircuit.map KrausGate.ev ρ =
        vecMulVec (u.op *ᵥ WithLp.ofLp φ) (star (u.op *ᵥ WithLp.ofLp φ)) := by
      rw [Circuit.map_eq_of_subsingleton _ _ default, u.kraus_eq_smul_op default,
        Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        star_star, Complex.mul_star_self_of_norm_eq_one u.norm_phase, one_smul,
        Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    rw [hu_map]; ext y y'
    have h2 : (fun s ↦ (y s).2) = (fun s ↦ (y' s).2) := funext fun _ ↦ rfl
    rw [Matrix.submatrix_apply, Matrix.kronecker_apply, Equiv.arrowProdEquivProdArrow_apply,
      Equiv.arrowProdEquivProdArrow_apply, Matrix.one_apply, ite_eq_left h2, mul_one]; rfl
  have hbranch (p : cLocc.Index) : ∃ z : ℂ, cLocc.kraus KrausGate.ev p *ᵥ wU = z • wψ := by
    obtain ⟨f, hf⟩ := exists_outcome_kraus_seqMeasureCircuit M.toList M.nodup_toList corr p
    let m : RegionConfig X M := fun v ↦ (f v.val (Finset.mem_toList.mpr v.property)).1
    obtain ⟨z, hz⟩ := hact' m
    refine ⟨z, ?_⟩; rw [hf]; funext y
    set v : Config X → ℂ := u.op *ᵥ WithLp.ofLp φ
    have hcomp : ((piKronecker (corr f) * Matrix.of fun y x : Config Y ↦
          if y = x ∧ ∀ s (hs : s ∈ M.toList), x s = f s hs then (1 : ℂ) else 0) *ᵥ
            (fun y ↦ v (e y))) y =
        ((piKronecker (V' m) * place M (Matrix.single m m 1)) *ᵥ v) (e y) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, piKronecker_apply, Matrix.of_apply, place_apply,
        Matrix.single_apply]
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (∏ s : S, V' m s (e y s) (x s)) * _ = (∏ s : S, V' m s (e y s) (x s)) * _
      congr 1
      rw [Finset.sum_eq_single (e.symm x), Finset.sum_eq_single x]
      · have hiff : (∀ s (hs : s ∈ M.toList), (e.symm x) s = f s hs) ↔
            (fun u : {u // u ∈ M} ↦ x u.val) = m :=
          ⟨fun hall ↦ funext fun u ↦ congrArg Prod.fst (hall u.val (Finset.mem_toList.mpr u.prop)),
            fun hm s hs ↦ Prod.ext (congrFun hm ⟨s, Finset.mem_toList.mp hs⟩) rfl⟩
        by_cases hxm : (fun u : {u // u ∈ M} ↦ x u.val) = m
        · rw [ite_eq_left ⟨rfl, hiff.mpr hxm⟩, e.apply_symm_apply,
            ite_eq_left (fun _ _ ↦ rfl), ite_eq_left ⟨hxm.symm, hxm.symm⟩]
        · rw [ite_eq_right (fun h ↦ hxm (hiff.mp h.2)), ite_eq_left (fun _ _ ↦ rfl),
            ite_eq_right (fun h ↦ hxm h.1.symm), zero_mul, zero_mul]
      · intro x' _ hx'
        by_cases h1 : ∀ u ∉ M, x u = x' u
        · by_cases h2 :
            m = (fun u : {u // u ∈ M} ↦ x u.val) ∧ m = (fun u : {u // u ∈ M} ↦ x' u.val)
          · exfalso; exact hx' (funext fun u ↦ if hu : u ∈ M then
              (congrFun h2.2 ⟨u, hu⟩).symm.trans (congrFun h2.1 ⟨u, hu⟩)
              else (h1 u hu).symm)
          · rw [ite_eq_left h1, ite_eq_right h2, zero_mul]
        · rw [ite_eq_right h1, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro w _ hw; simp [Ne.symm hw]
      · intro h; exact (h (Finset.mem_univ _)).elim
    change ((piKronecker (corr f) * _) *ᵥ (fun y ↦ v (e y))) y = _
    rw [hcomp, Matrix.mulVec_mulVec, hz]; rfl
  choose z hz using hbranch
  have hΦ_eq : Φ ρ = (∑ p : cLocc.Index, z p * star (z p)) •
      vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by
    simp only [Φ, LinearMap.comp_apply, hprep_u, cLocc.map_vecMulVec]
    have hsum : (∑ p : cLocc.Index,
        vecMulVec (cLocc.kraus KrausGate.ev p *ᵥ wU)
          (star (cLocc.kraus KrausGate.ev p *ᵥ wU))) =
        (∑ p : cLocc.Index, z p * star (z p)) • vecMulVec wψ (star wψ) := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [hz p, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]
    rw [hsum, map_smul]; congr 1; ext x x'
    change (traceCircuit Γ X (fun _ ↦ Unit)).map KrausGate.ev (vecMulVec wψ (star wψ)) x x' = _
    rw [map_traceCircuit_apply, Fintype.sum_unique]; rfl
  have htr_vec (v : EuclideanSpace ℂ (Config X)) (hv : ‖v‖ = 1) :
      (vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v))).trace = 1 := by
    rw [Matrix.trace_vecMulVec]
    have hinner : @inner ℂ _ _ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm]
      using hinner
  have htp := hΦ.isQCccProtocol.isKrausCPTP.trace_map ρ
  rw [hΦ_eq, Matrix.trace_smul, htr_vec ψ hψ, htr_vec φ hφ, smul_eq_mul, mul_one] at htp
  rw [hΦ_eq, htp, one_smul]

/-- **Depth-`0` measure-and-reset in one `QCcc` block.**
On any geometry `Γ`, any `D` (including `D = ∅`), and any `d ≤ B`, a `1`-block depth-`0` `QCcc`
channel maps every matrix `ρ` to `tr(ρ) · |0…0⟩⟨0…0|`.

Source: Piroli–Styliaris–Cirac, arXiv:2103.13367, paragraph "Phases of matter". -/
theorem exists_isQCccBlock_depth_zero_reset {S : Type} [Fintype S] [DecidableEq S]
    (Γ : Geometry S) (D : Finset S) {B d : ℕ} [NeZero d] (hdB : d ≤ B) :
    ∃ Φ : Matrix (Config (Qudits S d)) (Config (Qudits S d)) ℂ →ₗ[ℂ]
          Matrix (Config (Qudits S d)) (Config (Qudits S d)) ℂ,
      IsQCccBlock Γ D B 0 Φ ∧
      ∀ ρ, Φ ρ =
        ρ.trace • piKronecker (fun _ : S ↦ Matrix.single (0 : Fin d) 0 (1 : ℂ)) := by
  let Y : S → Type := fun _ ↦ Fin d × Unit
  let e : Config Y ≃ Config (Qudits S d) := Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
  let corr : ((s : S) → s ∈ (Finset.univ : Finset S).toList → Y s) →
      (s : S) → Matrix (Y s) (Y s) ℂ := fun f s ↦
    Matrix.reindex (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm
      ((Equiv.swap (0 : Fin d) (f s (Finset.mem_toList.mpr (Finset.mem_univ s))).1).permMatrix ℂ)
  let cLocc : Circuit Γ KrausGate Y Y := seqMeasureCircuit (Γ := Γ) Finset.univ.toList corr
  let Φ : Matrix (Config (Qudits S d)) (Config (Qudits S d)) ℂ →ₗ[ℂ]
      Matrix (Config (Qudits S d)) (Config (Qudits S d)) ℂ :=
    (Circuit.ofLayer (qcccTraceLayer Γ (Qudits S d) (fun _ ↦ Unit))).map KrausGate.ev ∘ₗ
      cLocc.map KrausGate.ev ∘ₗ (Circuit.done (Γ := Γ) Y).map KrausGate.ev ∘ₗ
      (Circuit.ofLayer (qcccPrepareLayer Γ fun _ ↦ ())).map KrausGate.ev
  have hΦ : IsQCccBlock Γ D B 0 Φ :=
    ⟨fun _ ↦ Unit, fun _ ↦ Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ ↦ (), Circuit.done (Γ := Γ) Y, Finset.univ.toList, cLocc,
      fun _ _ ↦ ⟨inferInstance, inferInstance⟩,
      fun _ _ ↦ by simp [NeZero.pos, hdB], trivial, trivial, le_rfl,
      Finset.univ.nodup_toList,
      isSequentialSiteLOCC_seqMeasureCircuit Finset.univ.toList Finset.univ.nodup_toList corr
        (fun _ _ ↦ submatrix_equiv_mem_unitary.mpr
          (Equiv.Perm.permMatrix_mem_unitaryGroup _)), rfl⟩
  refine ⟨Φ, hΦ, fun ρ ↦ ?_⟩
  let cfg0 : Config (Qudits S d) := fun _ ↦ 0
  have hbranch (p : cLocc.Index) :
      ∃ m : Config Y, cLocc.kraus KrausGate.ev p = Matrix.single (e.symm cfg0) m 1 := by
    obtain ⟨f, hf⟩ := exists_outcome_kraus_seqMeasureCircuit Finset.univ.toList
      Finset.univ.nodup_toList corr p
    let m : Config Y := fun s ↦ f s (Finset.mem_toList.mpr (Finset.mem_univ s))
    refine ⟨m, ?_⟩; rw [hf]; ext y x
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.single_apply, piKronecker_apply]
    rw [Finset.sum_eq_single x]
    · have hiff : (∀ s (hs : s ∈ (Finset.univ : Finset S).toList), x s = f s hs) ↔ x = m :=
        ⟨fun h ↦ funext fun s ↦ h s (Finset.mem_toList.mpr (Finset.mem_univ s)),
          fun h s _ ↦ congrFun h s⟩
      by_cases hxm : x = m
      · subst hxm; rw [ite_eq_left ⟨rfl, hiff.mpr rfl⟩, mul_one]
        have hfac (s : S) : corr f s (y s) (m s) = if y s = (0, ()) then 1 else 0 := by
          have hpair : y s = (0, ()) ↔ (y s).1 = 0 :=
            ⟨fun h ↦ congrArg Prod.fst h, fun h ↦ Prod.ext h (Subsingleton.elim _ _)⟩
          have hsw (a b : Fin d) : Equiv.swap (0 : Fin d) a b = a ↔ b = 0 :=
            ⟨fun h ↦ (Equiv.swap (0 : Fin d) a).injective
                (h.trans (Equiv.swap_apply_left 0 a).symm),
              fun h ↦ h ▸ Equiv.swap_apply_left 0 a⟩
          rw [show (if y s = (0, ()) then (1 : ℂ) else 0) = if (y s).1 = 0 then 1 else 0 from
            if_congr hpair rfl rfl]
          simp only [corr, m, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
            Option.some.injEq]
          exact if_congr (hsw _ _) rfl rfl
        simp_rw [hfac, Fintype.prod_boole]
        simp only [and_true]
        exact if_congr ⟨fun h ↦ funext fun s ↦ (h s).symm,
          fun h s ↦ (congrFun h s).symm⟩ rfl rfl
      · rw [ite_eq_right (fun h ↦ hxm (hiff.mp h.2)), mul_zero,
          ite_eq_right (fun h ↦ hxm h.2.symm)]
    · intro z _ hzx; simp [hzx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  choose m hm using hbranch
  let ρ' :=
    (Circuit.ofLayer (qcccPrepareLayer Γ (X := Qudits S d) fun _ ↦ ())).map KrausGate.ev ρ
  have hc_eq : cLocc.map KrausGate.ev ρ' =
      (∑ p : cLocc.Index, ρ' (m p) (m p)) • Matrix.single (e.symm cfg0) (e.symm cfg0) 1 := by
    rw [Circuit.map, KrausFamily.map_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change cLocc.kraus KrausGate.ev p * ρ' * (cLocc.kraus KrausGate.ev p)ᴴ = _
    rw [hm p]; ext y y'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (m p)]
    · rw [Finset.sum_eq_single (m p)]
      · by_cases hy : e.symm cfg0 = y <;> by_cases hy' : e.symm cfg0 = y' <;> simp [hy, hy']
      · intro z _ hz; simp [Ne.symm hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hΦ_smul : Φ ρ = (∑ p : cLocc.Index, ρ' (m p) (m p)) • Matrix.single cfg0 cfg0 1 := by
    simp only [Φ, LinearMap.comp_apply, Circuit.map_done, LinearMap.id_apply, ρ', hc_eq, map_smul]
    rw [map_qcccTrace_unit_single Γ cfg0]
  have hscalar : (∑ p : cLocc.Index, ρ' (m p) (m p)) = ρ.trace := by
    have htp := hΦ.isQCccProtocol.isKrausCPTP.trace_map ρ
    rw [hΦ_smul, Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one] at htp
    exact htp
  rw [hΦ_smul, hscalar, piKronecker_single_zero]

end SingleBlockTools

end QuantumCircuit
