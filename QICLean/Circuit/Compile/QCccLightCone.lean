/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.PortLightCone
public import QICLean.Circuit.Compile.Dilation
public import QICLean.Circuit.Model.QCcc
import QICLean.Circuit.Compile.QCccPort
import QICLean.Circuit.Model.QCccOneRound
import QICLean.Analysis.Isometry.UnitPhaseScalar
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceNormAbs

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
`QICLean.Circuit.Protocol.QCccLightConeSeparation` to refute correlation factorization in the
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

@[expose] public section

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
      ε * ‖A‖ * ‖B‖ * (1 + 2 * traceNorm
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X) (piKronecker τ₀)) + ε) :=
  let ⟨_, hΦ, herr⟩ := h
  norm_trace_mul_mul_sub_le_of_exact_factorization
    (hΦ.trace_mul_mul_eq_of_isGraphSeparated_siteProduct_portRing hτ₀ hRR' hA hB)
    (hΦ.traceNorm_map_le _) herr

/-- **Approximate correlation factorization on `portRing` from a wire-product input.** -/
theorem IsApproxConversion.norm_trace_mul_mul_sub_le_of_isGraphSeparated_portRing {ε : ℝ}
    {σ₀ : (s : Fin N × Fin W) → Matrix (X s) (X s) ℂ} (hσ₀ : ∀ s, (σ₀ s).trace = 1)
    {σ : Matrix (Config Z) (Config Z) ℂ}
    (h : IsApproxConversion (Geometry.portRing N W) T ε (piKronecker σ₀) σ)
    {R R' : Finset (Fin N)} (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * T))
    {A B : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B ∈ supportedOperators Z (siteCut R' W)) :
    ‖(σ * (A * B)).trace - (σ * A).trace * (σ * B).trace‖ ≤
      ε * ‖A‖ * ‖B‖ * (1 + 2 * traceNorm (piKronecker σ₀) + ε) :=
  let ⟨_, hΦ, herr⟩ := h
  norm_trace_mul_mul_sub_le_of_exact_factorization
    (hΦ.trace_mul_mul_eq_of_isGraphSeparated_portRing hσ₀ hRR' hA hB)
    (hΦ.traceNorm_map_le _) herr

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
    (herr : traceNorm (Φ (piKronecker σ₀) - σ) ≤ ε)
    {R R' : Finset (Fin N)}
    (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * (k * ℓ)))
    {A B' : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B' ∈ supportedOperators Z (siteCut R' W)) :
    ‖(σ * (A * B')).trace - (σ * A).trace * (σ * B').trace‖ ≤
      ε * ‖A‖ * ‖B'‖ * (1 + 2 * traceNorm (piKronecker σ₀) + ε) :=
  IsApproxConversion.norm_trace_mul_mul_sub_le_of_isGraphSeparated_portRing hσ₀
    ⟨Φ, h.isProtocol, herr⟩ hRR' hA hB

namespace IsMeasurementFreeQCccProtocol

/-- **Approximate correlation factorization for measurement-free `k`-block `QCcc` protocols on
`portRing` from site-product inputs (separation `2 * (k * ℓ)`).** -/
theorem norm_trace_mul_mul_sub_le_of_isGraphSeparated_siteProduct_portRing
    {ε : ℝ} (h : IsMeasurementFreeQCccProtocol (Geometry.portRing N W) D B k ℓ Φ)
    {τ₀ : (i : Fin N) → Matrix (blockSystem Prod.fst X i) (blockSystem Prod.fst X i) ℂ}
    (hτ₀ : ∀ i, (τ₀ i).trace = 1) {σ : Matrix (Config Z) (Config Z) ℂ}
    (herr : traceNorm
      (Φ (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X) (piKronecker τ₀)) - σ) ≤ ε)
    {R R' : Finset (Fin N)}
    (hRR' : IsGraphSeparated (SimpleGraph.cycleGraph N) R R' (2 * (k * ℓ)))
    {A B' : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z (siteCut R W))
    (hB : B' ∈ supportedOperators Z (siteCut R' W)) :
    ‖(σ * (A * B')).trace - (σ * A).trace * (σ * B').trace‖ ≤
      ε * ‖A‖ * ‖B'‖ * (1 + 2 * traceNorm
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

private theorem piKronecker_single {S : Type} [Fintype S] {X : S → Type}
    [∀ s, DecidableEq (X s)] [DecidableEq (Config X)] (a b : Config X) :
    piKronecker (fun s ↦ Matrix.single (a s) (b s) (1 : ℂ)) = Matrix.single a b 1 := by
  ext y x
  simp only [piKronecker_apply, Matrix.single_apply, Fintype.prod_boole, funext_iff, forall_and]

/-- The wirewise Kronecker product of single-site `|0⟩⟨0|` projectors equals the global
all-zero diagonal matrix unit. -/
theorem piKronecker_single_zero {S : Type} [Fintype S] {d : ℕ} [NeZero d] :
    piKronecker (fun _ : S ↦ Matrix.single (0 : Fin d) 0 (1 : ℂ)) =
      Matrix.single (fun _ : S ↦ (0 : Fin d)) (fun _ : S ↦ (0 : Fin d)) 1 := by
  exact piKronecker_single _ _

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
  obtain ⟨-, U, U', M, V, hU, hU', hV, hact⟩ := h
  obtain ⟨μ, W, hμ, hW, rfl⟩ := exists_smul_piKronecker_of_depth_zero hpos hU'
  obtain ⟨Φ, hΦ, ι, _, K, hK, hKm⟩ := exists_isQCccBlock_measure_correct hX hU M
    (V := fun m s ↦ W s * V m s) fun m s ↦ mul_mem (hW s) (hV m s)
  refine ⟨Φ, hΦ, ?_⟩
  have hbranch (p : ι) : ∃ z : ℂ, K p *ᵥ WithLp.ofLp φ = z • WithLp.ofLp ψ := by
    obtain ⟨m, z, hz⟩ := hKm p
    obtain ⟨w, hw⟩ := hact m
    have hmul : piKronecker (fun s ↦ W s * V m s) =
        star μ • ((μ • piKronecker W) * piKronecker (V m)) := by
      rw [Matrix.smul_mul, smul_smul, Complex.star_mul_self_of_norm_eq_one hμ, one_smul,
        piKronecker_mul]
    refine ⟨z * star μ * w, ?_⟩
    rw [hz, hmul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.smul_mulVec, hw,
      smul_smul, smul_smul]
  rw [hK]
  refine sum_vecMulVec_mulVec_eq_of_proportional _ _ hψ hbranch ?_
  rw [← hK, hΦ.isQCccProtocol.isChannel.tp, Matrix.trace_vecMulVec_self_star, hφ]
  norm_num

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
  have hX : ∀ s ∈ Dᶜ, 0 < Nat.card (Qudits S d s) ∧ Nat.card (Qudits S d s) ≤ B := fun s _ ↦
    ⟨by simpa [Qudits] using NeZero.pos d, by simpa [Qudits] using hdB⟩
  -- Measure every site and swap the outcome with `0`: the Kraus operators are
  -- multiples of `|0⟩⟨x|`.
  let V (m : RegionConfig (Qudits S d) Finset.univ) (s : S) : Matrix (Fin d) (Fin d) ℂ :=
    (Equiv.swap (0 : Fin d) (m ⟨s, Finset.mem_univ s⟩)).permMatrix ℂ
  obtain ⟨Φ, hΦ, ι, _, K, hK, hKm⟩ := exists_isQCccBlock_measure_correct (Γ := Γ) hX
    (IsUnitaryCircuit.one _ _ 0) Finset.univ (V := V)
    fun _ _ ↦ Equiv.Perm.permMatrix_mem_unitaryGroup _
  refine ⟨Φ, hΦ, fun ρ ↦ ?_⟩
  let z₀ : Config (Qudits S d) := fun _ ↦ 0
  have hKv (v : Config (Qudits S d) → ℂ) (p : ι) : ∃ c : ℂ, K p *ᵥ v = c • Pi.single z₀ 1 := by
    obtain ⟨m, c, hc⟩ := hKm p
    let x : Config (Qudits S d) := fun s ↦ m ⟨s, Finset.mem_univ s⟩
    have h0 : piKronecker (V m) * place Finset.univ (Matrix.single m m 1) =
        Matrix.single z₀ x 1 := by
      rw [place_single, piKronecker_mul, ← piKronecker_single]
      congr 1; funext s; ext a b
      have hiff : m ⟨s, Finset.mem_univ s⟩ = Equiv.swap 0 (m ⟨s, Finset.mem_univ s⟩) a ↔ 0 = a := by
        rw [← Equiv.symm_apply_eq, Equiv.symm_swap, Equiv.swap_apply_right]
      simp [V, x, z₀, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.single_apply,
        hiff]
    refine ⟨c * v x, ?_⟩
    rw [hc, Matrix.mul_one, h0, Matrix.smul_mulVec, Matrix.single_mulVec, one_mul, mul_smul]
    rw [← Pi.single_smul, smul_eq_mul, mul_one]; rfl
  rw [piKronecker_single_zero]
  have hspan : ∀ ρ, ∃ c : ℂ, Φ ρ = c • Matrix.single z₀ z₀ 1 := by
    suffices h : LinearMap.range Φ ≤ ℂ ∙ Matrix.single z₀ z₀ (1 : ℂ) from fun ρ ↦
      (Submodule.mem_span_singleton.mp (h ⟨ρ, rfl⟩)).imp fun _ h ↦ h.symm
    rw [LinearMap.range_eq_map, ← Matrix.span_posSemidef, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [hK]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    obtain ⟨c, hc⟩ := hKv (v i) p
    rw [hc, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, Pi.star_single, star_one,
      ← Matrix.single_eq_single_vecMulVec_single]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨c, hc⟩ := hspan ρ
  have htp := hΦ.isQCccProtocol.isChannel.tp ρ
  rw [hc, Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one] at htp
  rw [hc, htp]

end SingleBlockTools

end QuantumCircuit
