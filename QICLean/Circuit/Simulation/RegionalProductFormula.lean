/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Simulation.StrangCircuit
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.Analysis.Real.FactorialCutoff
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import Mathlib.Combinatorics.SimpleGraph.Metric
import QICLean.ManyBody.Dynamics.FactorialPropagation
import QICLean.ManyBody.Dynamics.LocalProductFormula

/-!
# Regional simulation with a factorial truncation error

Simulate the terms `T k ⊆ L` by indexing the circuit by those terms only.
There are no identity gates charged for discarded terms. A colouring of the
original overlap graph restricts to a valid schedule, so both the gate
count and the time discretization error are linear in `|L|`. The spatial
error is a time simplex factor, independent of the boundary and of the
total number of sites.
-/

@[expose] public section

open Matrix ManyBody ProductFormula SimpleGraph
open scoped Matrix.Norms.L2Operator

namespace QuantumCircuit

variable {S κ : Type} [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
  {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  {T : κ → Finset S} {m : ℕ} (c : (overlapGraph T).Coloring (Fin m))
  (h : (k : κ) → Matrix (RegionConfig X (T k)) (RegionConfig X (T k)) ℂ)
  (L : Finset S)

/-- The original colouring on the subfamily contained in `L`. -/
def colouringInside :
    (overlapGraph fun k : {k // T k ⊆ L} ↦ T k.val).Coloring (Fin m) :=
  Coloring.mk (fun k ↦ c k.val) fun {_ _} hkl ↦
    c.valid (overlapGraph_adj.mpr ⟨fun he ↦ hkl.1 (Subtype.ext he), hkl.2⟩)

/-- First-order circuit containing precisely the retained terms in every sweep. -/
noncomputable def trotterCircuitInside (t : ℝ) (n : ℕ) :
    Circuit (Geometry.ofSupports fun k : {k // T k ⊆ L} ↦ T k.val) KrausGate X X :=
  trotterCircuit (colouringInside c L) (fun k ↦ h k.val) t n

/-- Symmetric circuit on the retained terms with consecutive half layers fused. -/
noncomputable def strangCircuitInside (t : ℝ) (n : ℕ) :
    Circuit (Geometry.ofSupports fun k : {k // T k ⊆ L} ↦ T k.val) KrausGate X X :=
  strangCircuit (colouringInside c L) (fun k ↦ h k.val) t n

include c in
omit [Fintype S] [DecidableEq κ] in
/-- Each nonempty retained support can be assigned a distinct colour-site pair. -/
theorem card_inside_le (hT : ∀ k, (T k).Nonempty) :
    (Finset.univ.filter fun k ↦ T k ⊆ L).card ≤ m * L.card := by
  classical
  choose x hx using hT
  rw [← Fintype.card_fin m, ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun k ↦ (c k, x k)) (fun i hi ↦
    Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 (hx i)⟩) ?_
  intro i _ j _ hij
  by_contra hne
  obtain ⟨hc, he⟩ := Prod.mk.inj hij
  exact Finset.disjoint_left.mp (c.disjoint_of_overlapGraph hne hc) (hx i) (he.symm ▸ hx j)

/-- Exact gate count of the regional Lie circuit, including the empty region. -/
theorem gateCount_trotterCircuitInside (t : ℝ) (n : ℕ) :
    (trotterCircuitInside c h L t n).gateCount =
      n * (Finset.univ.filter fun k ↦ T k ⊆ L).card := by
  rw [trotterCircuitInside, trotterCircuit, gateCount_productCircuit _ _ _ (fun _ ↦ ⟨()⟩),
    Fintype.card_subtype]

/-- The regional Strang circuit charges only the retained terms. -/
theorem gateCount_strangCircuitInside_le (t : ℝ) (n : ℕ) :
    (strangCircuitInside c h L t n).gateCount ≤
      2 * n * (Finset.univ.filter fun k ↦ T k ⊆ L).card := by
  have hc := gateCount_strangCircuit (colouringInside c L) (fun k ↦ h k.val) t n
  rw [Fintype.card_subtype] at hc
  unfold strangCircuitInside
  exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (le_of_eq hc))

/-- At fixed time-step count and colouring, the gate cost is linear in `|L|`. -/
theorem gateCount_strangCircuitInside_le_card (hT : ∀ k, (T k).Nonempty) (t : ℝ) (n : ℕ) :
    (strangCircuitInside c h L t n).gateCount ≤ 2 * n * (m * L.card) :=
  (gateCount_strangCircuitInside_le c h L t n).trans
    (Nat.mul_le_mul_left _ (card_inside_le c L hT))

/-- Regional restriction does not increase the bound on the circuit depth. -/
theorem depth_strangCircuitInside_le (t : ℝ) (n : ℕ) :
    (strangCircuitInside c h L t n).depth ≤ 2 * n * (m - 1) + 1 :=
  depth_strangCircuit_le (colouringInside c L) (fun k ↦ h k.val) t n

omit [DecidableEq κ] in
/-- Restricting the interaction to a region cannot increase the per-site norm budget. -/
theorem budget_inside {b : ℝ}
    (hb : ∀ x, ∑ k ∈ Finset.univ.filter (fun k ↦ x ∈ T k), ‖place (T k) (h k)‖ ≤ b)
    (x : S) :
    ∑ k ∈ Finset.univ.filter (fun k : {k // T k ⊆ L} ↦ x ∈ T k.val),
      ‖place (T k.val) (h k.val)‖ ≤ |b| := by
  rw [Finset.sum_filter, ← Finset.sum_subtype (Finset.univ.filter (fun k ↦ T k ⊆ L))
    (by simp) (fun k ↦ if x ∈ T k then ‖place (T k) (h k)‖ else 0)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ ↦ by split <;> simp)).trans ?_
  rw [← Finset.sum_filter]
  exact (hb x).trans (le_abs_self _)

variable {L h} (hh : ∀ i, (h i).IsHermitian)
  (G : SimpleGraph S) (r : ℕ)
  (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ r)
  (v : ℕ) (hv : ∀ i, (T i).card ≤ v)
  (b : ℝ) (hb : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ T i), ‖place (T i) (h i)‖ ≤ b)
  {R : Finset S} {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X R)
  (q : ℕ) (hd : ∀ x ∈ R, ∀ y ∉ L, (↑((q + 1) * r) : ℕ∞) < G.edist x y)

include hh hr hv hb hA hd

omit [DecidableEq κ] in
/-- The exact evolution of the retained terms has a factorial tail. No
assumption on the size of a graph ball or its boundary is needed. -/
theorem norm_heisenbergEvolution_inside_sub_le_factorial (t : ℝ) :
    ‖heisenbergEvolution (∑ k : {k // T k ⊆ L}, place (T k.val) (h k.val)) t A -
      heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤
      2 * ‖A‖ * (|b| * R.card * (|b| * v) ^ q) *
        ((2 * |t|) ^ (q + 1) / (q + 1).factorial) := by
  let Φ : Interaction X T := ⟨fun k ↦ place (T k) (h k),
    fun k ↦ place_mem_supportedOperators (h k)⟩
  rw [← Finset.sum_subtype (Finset.univ.filter fun k ↦ T k ⊆ L) (by simp)
    (fun k ↦ place (T k) (h k)), norm_sub_rev]
  exact norm_heisenbergEvolution_sub_spatial_truncation_le_factorial G Φ
    (fun k ↦ isHermitian_place (hh k)) r hr v hv b hb L R hA q hd t

/-- **Regional Lie simulation.** The discretization cost scales with `|L|`.
The second term bounds the effect of every discarded interaction together. -/
theorem norm_dual_trotterCircuitInside_sub_le (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(trotterCircuitInside c h L t n).dual KrausGate.ev A -
      heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤
      ‖A‖ * L.card * b ^ 2 * t ^ 2 / n +
      2 * ‖A‖ * (|b| * R.card * (|b| * v) ^ q) *
        ((2 * |t|) ^ (q + 1) / (q + 1).factorial) := by
  let Φ : Interaction X (fun k : {k // T k ⊆ L} ↦ T k.val) :=
    ⟨fun k ↦ place (T k.val) (h k.val), fun k ↦ place_mem_supportedOperators (h k.val)⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_
    (norm_heisenbergEvolution_inside_sub_le_factorial hh G r hr v hv b hb hA q hd t))
  refine (norm_dual_trotterCircuit_sub_le (colouringInside c L)
    (h := fun k ↦ h k.val) (fun k ↦ hh k.val) t hn A).trans ?_
  have hc := Φ.commSum_le_card_mul_sq (budget_inside h L hb) (L := L)
    (fun i _ ↦ i.property) (nodup_colourOrder (colouringInside c L))
  rw [sq_abs] at hc
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
    (by positivity)).trans_eq (by ring)

/-- **Regional Strang simulation.** Linear dependence on regional volume,
quadratic gain in the step count, and factorial decay in the buffer width
measured in interaction ranges. The circuit has no gates on discarded terms. -/
theorem norm_dual_strangCircuitInside_sub_le (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(strangCircuitInside c h L t n).dual KrausGate.ev A -
      heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤
      ‖A‖ * ((2 * v - 1 : ℕ) : ℝ) * L.card * |b| ^ 3 * |t| ^ 3 / (3 * n ^ 2) +
      2 * ‖A‖ * (|b| * R.card * (|b| * v) ^ q) *
        ((2 * |t|) ^ (q + 1) / (q + 1).factorial) := by
  let Φ : Interaction X (fun k : {k // T k ⊆ L} ↦ T k.val) :=
    ⟨fun k ↦ place (T k.val) (h k.val), fun k ↦ place_mem_supportedOperators (h k.val)⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_
    (norm_heisenbergEvolution_inside_sub_le_factorial hh G r hr v hv b hb hA q hd t))
  refine (norm_dual_strangCircuit_sub_le (colouringInside c L)
    (h := fun k ↦ h k.val) (fun k ↦ hh k.val) t hn A).trans ?_
  have hc := Φ.nestedCommSum_le_card_mul_cube (budget_inside h L hb) v
    (fun k ↦ hv k.val) (abs_nonneg _) (L := L)
    (fun k _ ↦ k.property) (nodup_colourOrder (colouringInside c L))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
    (by positivity)).trans_eq (by ring)

omit hh hr hv hb hA hd

/-- Number of interaction ranges beyond the first in the spatial buffer.
`a` bounds the observable norm and `s` is its support size. -/
noncomputable def simulationBuffer (v s : ℕ) (b a t ε : ℝ) : ℕ :=
  Real.factorialCutoff (|b| * v * (2 * |t|)) (4 * a * |b| * s * |t|) (ε / 2)

/-- Number of Strang steps for a region with `w` sites and observable norm `a`. -/
noncomputable def strangStepCount (v w : ℕ) (b a t ε : ℝ) : ℕ :=
  max 1 ⌈Real.sqrt (2 * a * ((2 * v - 1 : ℕ) : ℝ) * w * |b| ^ 3 * |t| ^ 3 / (3 * ε))⌉₊

/-- The explicit buffer makes the truncation error at most half the prescribed tolerance. -/
theorem spatial_error_le_half (v s : ℕ) (b a t : ℝ) (ha : 0 ≤ a)
    {ε : ℝ} (hε : 0 < ε) :
    let q := simulationBuffer v s b a t ε
    2 * a * (|b| * s * (|b| * v) ^ q) *
      ((2 * |t|) ^ (q + 1) / (q + 1).factorial) ≤ ε / 2 := by
  let q := simulationBuffer v s b a t ε
  let u := |b| * v * (2 * |t|)
  let C := 4 * a * |b| * s * |t|
  have hu : 0 ≤ u := by unfold u; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine le_trans ?_ (Real.mul_pow_div_factorial_le_of_cutoff hu hC
    (half_pos hε) (le_rfl : Real.factorialCutoff u C (ε / 2) ≤ q))
  calc
    _ = C * (u ^ q / (q + 1).factorial) := by
      dsimp only [C, u, q]
      rw [pow_succ, mul_pow (|b| * v)]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (pow_nonneg hu q)
        (by positivity) (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ q)))) hC

private theorem time_error_le_half (v w : ℕ) (b a t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let n := strangStepCount v w b a t ε
    a * ((2 * v - 1 : ℕ) : ℝ) * w * |b| ^ 3 * |t| ^ 3 / (3 * n ^ 2) ≤ ε / 2 := by
  let n := strangStepCount v w b a t ε
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hs : Real.sqrt (2 * a * ((2 * v - 1 : ℕ) : ℝ) * w * |b| ^ 3 * |t| ^ 3 /
      (3 * ε)) ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h := (div_le_iff₀ (by positivity : 0 < 3 * ε)).mp (Real.sqrt_le_iff.mp hs).2
  exact (div_le_iff₀ (by positivity : 0 < 3 * (n : ℝ) ^ 2)).mpr (by linarith only [h])

include hh hr hv hb hA in
/-- **End-to-end accuracy at prescribed tolerance.** The neighbourhood and number
of time steps are explicit. At fixed interaction parameters and time, the buffer
is of order `log(1/ε) / log log(1/ε)` as `ε` tends to zero, and the number of
steps grows as the square root of the retained volume divided by `ε`. -/
theorem norm_dual_strangCircuitInside_sub_le_eps (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let q := simulationBuffer v R.card b ‖A‖ t ε
    let L := graphNeighborhood G R ((q + 1) * r)
    let n := strangStepCount v L.card b ‖A‖ t ε
    ‖(strangCircuitInside c h L t n).dual KrausGate.ev A -
      heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤ ε := by
  let q := simulationBuffer v R.card b ‖A‖ t ε
  let L := graphNeighborhood G R ((q + 1) * r)
  let n := strangStepCount v L.card b ‖A‖ t ε
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  exact (norm_dual_strangCircuitInside_sub_le c (L := L) hh G r hr v hv b hb hA q
    (fun _ hx _ hy ↦ lt_edist_of_notMem_graphNeighborhood hy hx) t hn).trans
      ((add_le_add (time_error_le_half v L.card b ‖A‖ t hε)
        (spatial_error_le_half v R.card b ‖A‖ t (norm_nonneg _) hε)).trans_eq (add_halves ε))

end QuantumCircuit
