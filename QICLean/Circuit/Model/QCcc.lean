/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausFamilyEncoding
public import QICLean.Circuit.Model.Approximate
public import QICLean.Circuit.Model.Measurement
public import QICLean.Channel.KrausMap.KrausFamilyProd
import QICLean.Channel.Dilation.Stinespring

/-!
# Source `QCcc` blocks, sequential site LOCC, and fixed-block asymptotic phases

This module formalizes the `QCcc` circuit-plus-LOCC model of Piroli, Styliaris, and Cirac
(arXiv:2103.13367, main text, paragraphs "State transformations with QC and LOCC" and "Phases of
matter"), recording both the within-block measurement/control rules and the fixed-in-`N` block
count required by the source's phase relation:

1. **Within-block sequential site LOCC (`IsSequentialSiteLOCC`):** given a list `sites : List S`,
   each `cons` step requires `s ∉ rest` (enforcing `sites.Nodup`, i.e. the one-measurement-per-site
   rule directly inside the predicate), applies an outcome-dependent onsite unitary layer
   (preparing an arbitrary adaptive orthonormal measurement basis at the current site and
   arbitrary local rotations elsewhere), measures that single site in the computational basis, and
   branches adaptively on its outcome to measure the remaining sites in order; after the final
   measurement, each leaf applies an outcome-dependent onsite unitary layer. Every such circuit is
   a depth-`0` measurement circuit (`IsSequentialSiteLOCC.depth_eq_zero`,
   `IsSequentialSiteLOCC.forall_isUnitaryOrMeasurement`, `IsSequentialSiteLOCC.nodup`).
2. **One `QCcc` block (`IsQCccBlock Γ D B ℓ Φ`):** prepares local environments `E s` (trivial
   outside `D`) in a product basis vector `e₀`, runs an unbranched unitary circuit `u` of depth
   at most `ℓ` whose bases outside `D` stay bounded by `B` (`u.IsDimBounded Dᶜ B`), runs a
   within-block sequential site LOCC circuit `c` along a `Nodup` list of sites, and traces out
   the output environments `F s` (trivial outside `D`). Because `singleSiteMeasureLayer` measures
   the entire local space `Z s × F s` at a measured vertex `s`, measuring ancillas while keeping
   logical qudits coherent places the ancillas on separate vertices/wires from the logical qudits,
   as on `Geometry.portRing N (2 * k + 1)` with `D` excluding port wires `(i, 0)` and `B = d`.
3. **Fixed-block compositions (`IsQCccProtocol Γ D B k ℓ Φ`):** composition of `k` sequential
   `QCcc` blocks of per-block depth at most `ℓ`. Composing `k₁` blocks of depth `ℓ₁` with `k₂`
   blocks of depth `ℓ₂` gives `k₁ + k₂` blocks of depth `max ℓ₁ ℓ₂` (`IsQCccProtocol.comp`),
   embeds into `IsAdaptiveProtocol Γ (k * ℓ) Φ` (`IsQCccProtocol.isAdaptiveProtocol`), and
   contracts the trace norm (`IsQCccProtocol.traceNorm_map_le`).
4. **Asymptotic `QCcc` phase equivalence (`IsQCccAsymptoticConversion`,
   `IsQCccPhaseEquivalent`):** quantifies the block count `k` **before** the system size `N`
   and requires per-block depth `ℓ ≤ C * (1 + log (N + 1)) ^ p` with vanishing trace-norm error,
   forming an equivalence relation (`isQCccPhaseEquivalent_equivalence`).

## Main definitions

* `QuantumCircuit.singleSiteMeasureLayer` — onsite layer measuring a single site in the
  computational basis and acting trivially elsewhere.
* `QuantumCircuit.IsSequentialSiteLOCC` — sequential adaptive single-site orthogonal measurements
  and local unitaries along a list of sites.
* `QuantumCircuit.IsQCccBlock` — one source `QCcc_ℓ` block with local environments on `D`,
  non-`D` dimension bound `B`, and quantum depth `ℓ`.
* `QuantumCircuit.IsQCccProtocol` — `k`-fold composition of `QCcc_ℓ` blocks.
* `QuantumCircuit.IsQCccApproxConversion`, `QuantumCircuit.IsQCccAsymptoticConversion`,
  `QuantumCircuit.IsQCccPhaseEquivalent` — approximate and asymptotic `QCcc` conversions and
  phase equivalence with `k` fixed before `N`.

## Main results

* `QuantumCircuit.IsSequentialSiteLOCC.forall_isUnitaryOrMeasurement`,
  `QuantumCircuit.IsSequentialSiteLOCC.depth_eq_zero`,
  `QuantumCircuit.IsSequentialSiteLOCC.isDimBounded` — local properties of sequential site LOCC.
* `QuantumCircuit.IsQCccBlock.isAdaptiveProtocol`,
  `QuantumCircuit.IsQCccProtocol.isAdaptiveProtocol` — embedding into adaptive protocols.
* `QuantumCircuit.IsQCccProtocol.comp`, `QuantumCircuit.IsQCccProtocol.mono`,
  `QuantumCircuit.IsQCccProtocol.traceNorm_map_le` — composition and contractivity.
* `QuantumCircuit.IsQCccAsymptoticConversion.trans`,
  `QuantumCircuit.isQCccPhaseEquivalent_equivalence` — transitivity and equivalence relation.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text, paragraphs "Quantum circuits and
  LOCC", "State transformations with QC and LOCC", and "Phases of matter".
-/

@[expose] public section

open Matrix Filter Topology ManyBody

namespace QuantumCircuit

section LocalOps

variable {S : Type} [DecidableEq S] (Γ : Geometry S)

/-- Onsite layer attaching local environments `E s` initialized in basis vectors `e₀ s`. -/
def qcccPrepareLayer {X E : S → Type} [∀ s, DecidableEq (X s)] [∀ s, DecidableEq (E s)]
    (e₀ : ∀ s, E s) : Layer Γ KrausGate X (fun s ↦ X s × E s) :=
  Layer.ofOnsite fun s ↦ KrausFamily.embed (Function.Embedding.sectL (X s) (e₀ s))

/-- Onsite layer tracing out local environments `F s`. -/
def qcccTraceLayer (Z F : S → Type) [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    [∀ s, Fintype (F s)] [∀ s, DecidableEq (F s)] :
    Layer Γ KrausGate (fun s ↦ Z s × F s) Z :=
  Layer.ofOnsite fun s ↦ KrausFamily.traceRight (Z s) (F s)

/-- Onsite layer applying one unitary `V s` at every site `s`. -/
def onsiteUnitaryLayer {Y : S → Type} (V : ∀ s, Matrix (Y s) (Y s) ℂ) :
    Layer Γ KrausGate Y Y :=
  Layer.ofOnsite fun s ↦ KrausFamily.single (V s)

/-- Onsite layer measuring a single site `s₀` in the computational basis and acting as the
identity at every other site. -/
def singleSiteMeasureLayer {Y : S → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (s₀ : S) : Layer Γ KrausGate Y Y :=
  Layer.ofOnsite fun s ↦ if s = s₀ then KrausFamily.measure (Y s) else KrausFamily.single 1

variable {Γ}

/-- Index equivalence identifying the branches of `singleSiteMeasureLayer Γ s₀` with `Y s₀`. -/
def singleSiteMeasureLayerIndexEquiv {Y : S → Type} [∀ s, Fintype (Y s)]
    [∀ s, DecidableEq (Y s)] (s₀ : S) :
    (singleSiteMeasureLayer (Y := Y) Γ s₀).Index ≃ Y s₀ where
  toFun i := cast (by
    change KrausFamily.Index (if s₀ = s₀ then KrausFamily.measure (Y s₀) else KrausFamily.single 1)
      = Y s₀; simp only [↓reduceIte]; rfl)
    (i.2 ⟨s₀, by simp [singleSiteMeasureLayer, Layer.ofOnsite]⟩)
  invFun y :=
    (fun b ↦ absurd b.property (Finset.notMem_empty _),
     fun ⟨s, _⟩ ↦ if h : s = s₀ then
       cast (by
         subst h
         change Y s = KrausFamily.Index
           (if s = s then KrausFamily.measure (Y s) else KrausFamily.single 1)
         simp only [↓reduceIte]; rfl) y
     else
       cast (by
         change PUnit = KrausFamily.Index
           (if s = s₀ then KrausFamily.measure (Y s) else KrausFamily.single 1)
         simp only [h, ↓reduceIte]; rfl) PUnit.unit)
  left_inv i := by
    refine Prod.ext (funext fun b ↦ absurd b.property (Finset.notMem_empty _))
      (funext fun ⟨s, hs⟩ ↦ ?_)
    by_cases h : s = s₀
    · subst h; simp only [↓reduceDIte]; exact cast_cast _ _ _
    · simp only [h, ↓reduceDIte]
      have : Subsingleton (((singleSiteMeasureLayer (Y := Y) Γ s₀).onsite ⟨s, hs⟩).Index) := by
        change Subsingleton (KrausFamily.Index
          (if s = s₀ then KrausFamily.measure (Y s) else KrausFamily.single 1))
        simp only [h, ↓reduceIte]; exact inferInstanceAs (Subsingleton PUnit)
      exact Subsingleton.elim _ _
  right_inv y := by simp only [↓reduceDIte]; exact cast_cast _ _ _

theorem forall_qcccPrepareLayer {X E : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)] (e₀ : ∀ s, E s) :
    (qcccPrepareLayer (X := X) Γ e₀).Forall KrausGate.ev KrausFamily.IsTP :=
  ⟨fun b ↦ absurd b.property (Finset.notMem_empty _), fun _ ↦ KrausFamily.isTP_embed _⟩

theorem forall_qcccTraceLayer (Z F : S → Type) [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    [∀ s, Fintype (F s)] [∀ s, DecidableEq (F s)] :
    (qcccTraceLayer Γ Z F).Forall KrausGate.ev KrausFamily.IsTP :=
  ⟨fun b ↦ absurd b.property (Finset.notMem_empty _), fun _ ↦ KrausFamily.isTP_traceRight⟩

theorem forall_onsiteUnitaryLayer {Y : S → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    {V : ∀ s, Matrix (Y s) (Y s) ℂ} (hV : ∀ s, V s ∈ unitaryGroup (Y s) ℂ) :
    (onsiteUnitaryLayer Γ V).Forall KrausGate.ev KrausFamily.IsUnitary :=
  ⟨fun b ↦ absurd b.prop (Finset.notMem_empty _), fun s ↦ KrausFamily.isUnitary_single (hV s.val)⟩

theorem forall_singleSiteMeasureLayer {Y : S → Type} [∀ s, Fintype (Y s)]
    [∀ s, DecidableEq (Y s)] (s₀ : S) :
    (singleSiteMeasureLayer (Y := Y) Γ s₀).Forall
      KrausGate.ev KrausFamily.IsUnitaryOrMeasurement := by
  refine ⟨fun b ↦ absurd b.property (Finset.notMem_empty _), fun s ↦ ?_⟩
  change (if s.val = s₀ then KrausFamily.measure (Y s.val)
    else KrausFamily.single 1).IsUnitaryOrMeasurement
  split_ifs
  · exact KrausFamily.isUnitaryOrMeasurement_measure
  · exact Or.inl (KrausFamily.isUnitary_single (one_mem _))

end LocalOps

/-! ### Sequential adaptive single-site LOCC within one `QCcc` block -/

section SequentialLOCC

variable {S : Type} [DecidableEq S]

/-- **Sequential adaptive single-site LOCC along an ordered duplicate-free site list.**
For `sites = []`, the circuit is one onsite unitary layer.
For `sites = s :: rest` with `s ∉ rest`, the circuit applies an onsite unitary layer (preparing an
arbitrary adaptive orthonormal measurement basis at `s` and local rotations elsewhere), measures
site `s` in the computational basis, and on each outcome continues along `rest`.

Thus every site is measured at most once (`IsSequentialSiteLOCC.nodup`) and every measurement basis
and local unitary may depend on all prior outcomes in the specified sequential order.

Source: arXiv:2103.13367, main text, paragraph "State transformations with QC and LOCC". -/
inductive IsSequentialSiteLOCC (Γ : Geometry S) {Y : S → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] :
    List S → Circuit Γ KrausGate Y Y → Prop
  | nil (V : ∀ s, Matrix (Y s) (Y s) ℂ) (hV : ∀ s, V s ∈ unitaryGroup (Y s) ℂ) :
      IsSequentialSiteLOCC Γ [] (Circuit.ofLayer (onsiteUnitaryLayer Γ V))
  | cons (s : S) (rest : List S) (hs : s ∉ rest) (hrest : rest.Nodup)
      (V : ∀ s, Matrix (Y s) (Y s) ℂ) (hV : ∀ t, V t ∈ unitaryGroup (Y t) ℂ)
      (next : (singleSiteMeasureLayer (Y := Y) Γ s).Index → Circuit Γ KrausGate Y Y)
      (hnext : ∀ i, IsSequentialSiteLOCC Γ rest (next i)) :
      IsSequentialSiteLOCC Γ (s :: rest)
        (Circuit.step (onsiteUnitaryLayer Γ V)
          (fun _ ↦ Circuit.step (singleSiteMeasureLayer (Y := Y) Γ s) next))

variable {Γ : Geometry S} {Y : S → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]

/-- Every sequential site LOCC circuit measures a duplicate-free list of sites (one measurement per
site). -/
theorem IsSequentialSiteLOCC.nodup {sites : List S}
    {c : Circuit Γ KrausGate Y Y} (h : IsSequentialSiteLOCC Γ sites c) : sites.Nodup := by
  cases h with
  | nil _ _ => exact List.nodup_nil
  | cons _ _ hs hrest _ _ _ _ => exact List.nodup_cons.mpr ⟨hs, hrest⟩

/-- Every sequential site LOCC circuit uses only onsite unitaries and single-site measurements. -/
theorem IsSequentialSiteLOCC.forall_isUnitaryOrMeasurement {sites : List S}
    {c : Circuit Γ KrausGate Y Y} (h : IsSequentialSiteLOCC Γ sites c) :
    c.Forall KrausGate.ev KrausFamily.IsUnitaryOrMeasurement := by
  induction h with
  | nil V hV =>
    exact ⟨(forall_onsiteUnitaryLayer hV).mono fun _ hK ↦ Or.inl hK, fun _ ↦ trivial⟩
  | cons s rest _ _ V hV next _ ih =>
    exact ⟨(forall_onsiteUnitaryLayer hV).mono fun _ hK ↦ Or.inl hK,
      fun _ ↦ ⟨forall_singleSiteMeasureLayer s, ih⟩⟩

/-- Every sequential site LOCC circuit is trace-preserving. -/
theorem IsSequentialSiteLOCC.forall_isTP {sites : List S} {c : Circuit Γ KrausGate Y Y}
    (h : IsSequentialSiteLOCC Γ sites c) :
    c.Forall KrausGate.ev KrausFamily.IsTP :=
  h.forall_isUnitaryOrMeasurement.mono fun _ hK ↦ hK.isTP

/-- Every sequential site LOCC circuit has quantum depth `0` (all layers are onsite). -/
theorem IsSequentialSiteLOCC.depth_eq_zero [Fintype S] {sites : List S}
    {c : Circuit Γ KrausGate Y Y} (h : IsSequentialSiteLOCC Γ sites c) : c.depth = 0 := by
  induction h with
  | nil V _ =>
    rw [Circuit.depth_ofLayer, onsiteUnitaryLayer, Layer.depth_ofOnsite]
  | cons s rest _ _ V _ next _ ih =>
    rw [Circuit.depth_step, onsiteUnitaryLayer, Layer.depth_ofOnsite, zero_add]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ ?_)
    rw [Circuit.depth_step]
    change (Layer.ofOnsite (Γ := Γ) (G := KrausGate)
      (fun t ↦ if t = s then KrausFamily.measure (Y t) else KrausFamily.single 1)).depth + _ ≤ 0
    rw [Layer.depth_ofOnsite, zero_add]
    exact Finset.sup_le fun i _ ↦ (ih i).le

/-- Every sequential site LOCC circuit preserves any dimension bound on the basis family `Y`. -/
theorem IsSequentialSiteLOCC.isDimBounded {A : Finset S} {B : ℕ} {sites : List S}
    {c : Circuit Γ KrausGate Y Y} (h : IsSequentialSiteLOCC Γ sites c)
    (hY : ∀ s ∈ A, 0 < Nat.card (Y s) ∧ Nat.card (Y s) ≤ B) :
    c.IsDimBounded A B := by
  induction h with
  | nil V _ =>
    exact Circuit.isDimBounded_ofLayer _ hY hY
  | cons s rest _ _ V _ next _ ih =>
    exact ⟨hY, fun _ ↦ ⟨hY, ih⟩⟩

/-- Measuring no sites and applying the identity onsite unitary is a sequential site LOCC
circuit whose map is the identity. -/
theorem isSequentialSiteLOCC_id [Fintype S] :
    ∃ c : Circuit Γ KrausGate Y Y,
      IsSequentialSiteLOCC Γ [] c ∧ c.map KrausGate.ev = LinearMap.id := by
  refine ⟨Circuit.ofLayer (onsiteUnitaryLayer Γ fun _ ↦ 1),
    IsSequentialSiteLOCC.nil (fun _ ↦ 1) (fun _ ↦ one_mem _), LinearMap.ext fun ρ ↦ ?_⟩
  rw [onsiteUnitaryLayer, Circuit.map_ofLayer_ofOnsite_single, piKronecker_one, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, LinearMap.id_apply]

end SequentialLOCC

/-! ### `QCcc` blocks and fixed-block protocols -/

section QCccBlocks

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **One `QCcc` block of quantum depth at most `ℓ`.**
A channel `Φ` from `X` to `Z` on geometry `Γ` (with environment/ancilla set `D` and non-`D`
dimension bound `B`) belongs to `IsQCccBlock Γ D B ℓ Φ` when there exist finite local
environments `E s, F s` (subsingletons outside `D`), basis initializations `e₀ : ∀ s, E s`,
an unbranched unitary circuit `u` of depth at most `ℓ` with `u.IsDimBounded Dᶜ B`, and a
within-block sequential site LOCC circuit `c` along a duplicate-free list `sites` (`sites.Nodup`)
such that
`Φ = trace_F ∘ₗ c.map ∘ₗ u.map ∘ₗ prepare_e₀`.

On `Geometry.portRing N (2 * k + 1)` with `D` excluding port wires `(i, 0)` and `B = d`, every
counted intersite gate acts only on two `d`-dimensional physical ports, while onsite operations
and ancillas live on `D`. Note that each measurement step in `c` projects the full local space
`Z s × F s` at the measured vertex `s`, so measuring ancillas while keeping logical qudits
coherent places the ancillas on separate vertices/wires from the logical qudits (as on
`Geometry.portRing`).

Source: arXiv:2103.13367, main text, paragraph "State transformations with QC and LOCC". -/
def IsQCccBlock (Γ : Geometry S) (D : Finset S) (B ℓ : ℕ)
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) : Prop :=
  ∃ (E F : S → Type) (_ : ∀ s, Fintype (E s)) (_ : ∀ s, DecidableEq (E s))
    (_ : ∀ s, Fintype (F s)) (_ : ∀ s, DecidableEq (F s)) (e₀ : ∀ s, E s)
    (u : Circuit Γ KrausGate (fun s ↦ X s × E s) (fun s ↦ Z s × F s))
    (sites : List S) (c : Circuit Γ KrausGate (fun s ↦ Z s × F s) (fun s ↦ Z s × F s)),
    (∀ s ∉ D, Subsingleton (E s) ∧ Subsingleton (F s)) ∧
    u.IsDimBounded Dᶜ B ∧ u.Forall KrausGate.ev KrausFamily.IsUnitary ∧
    u.IsUnbranched ∧ u.depth ≤ ℓ ∧
    sites.Nodup ∧ IsSequentialSiteLOCC Γ sites c ∧
    Φ = (Circuit.ofLayer (qcccTraceLayer Γ Z F)).map KrausGate.ev ∘ₗ
          c.map KrausGate.ev ∘ₗ u.map KrausGate.ev ∘ₗ
          (Circuit.ofLayer (qcccPrepareLayer Γ e₀)).map KrausGate.ev

/-- **`k`-block `QCcc` protocol of per-block depth at most `ℓ`.**
Defined inductively on the block count `k`: `0` blocks is the identity map (the unconditional
no-op, without imposing a non-`D` dimension bound on `X`), and `k + 1` blocks is one `QCcc` block
of depth at most `ℓ` followed by a `k`-block `QCcc` protocol of depth at most `ℓ` (so every
`k ≥ 1` protocol enforces the non-`D` dimension bound `B` through its constituent blocks). This
explicitly separates the block count `k` from both the per-block quantum depth `ℓ` and the number
of sequential single-site measurements inside each block.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter" (a fixed number `k` of
composed `QCcc` channels, with `k` independent of the system size `N`). -/
inductive IsQCccProtocol (Γ : Geometry S) (D : Finset S) (B : ℕ) :
    ℕ → ℕ → {X Z : S → Type} → [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
    [∀ s, Fintype (Z s)] → [∀ s, DecidableEq (Z s)] →
    (Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) → Prop
  | zero {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] (ℓ : ℕ) :
      IsQCccProtocol Γ D B 0 ℓ (LinearMap.id : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] _)
  | succ {k ℓ : ℕ} {X Y Z : S → Type}
      [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
      [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
      [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
      {Φ₁ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ}
      {Φ₂ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
      (h₁ : IsQCccBlock Γ D B ℓ Φ₁) (h₂ : IsQCccProtocol Γ D B k ℓ Φ₂) :
      IsQCccProtocol Γ D B (k + 1) ℓ (Φ₂ ∘ₗ Φ₁)

variable {Γ : Geometry S} {D : Finset S}

/-- Monotonicity of a `QCcc` block in the dimension bound `B` and quantum depth `ℓ`. -/
theorem IsQCccBlock.mono {B B' ℓ ℓ' : ℕ} {X Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccBlock Γ D B ℓ Φ) (hB : B ≤ B') (hℓ : ℓ ≤ ℓ') :
    IsQCccBlock Γ D B' ℓ' Φ := by
  obtain ⟨E, F, i₁, i₂, i₃, i₄, e₀, u, sites, c, hD, hdim, hu, hub, hd, hnd, hlocc, hmap⟩ := h
  exact ⟨E, F, i₁, i₂, i₃, i₄, e₀, u, sites, c, hD, hdim.mono subset_rfl hB, hu, hub,
    hd.trans hℓ, hnd, hlocc, hmap⟩

/-- The output systems of a `QCcc` block at the sites outside `D` obey its dimension bound. -/
theorem IsQCccBlock.output_dim_bounds {B ℓ : ℕ}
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

/-- Every `QCcc` block of depth `ℓ` is an adaptive protocol of depth at most `ℓ`. -/
theorem IsQCccBlock.isAdaptiveProtocol {B ℓ : ℕ} {X Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccBlock Γ D B ℓ Φ) : IsAdaptiveProtocol Γ ℓ Φ :=
  let ⟨c, hc, _, hd, hmap⟩ := h.exists_circuit_isDimBounded
  ⟨c, hc, hd, hmap⟩

/-- One `QCcc` block is a `1`-block `QCcc` protocol. -/
theorem IsQCccBlock.isQCccProtocol {B ℓ : ℕ} {X Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccBlock Γ D B ℓ Φ) : IsQCccProtocol Γ D B 1 ℓ Φ := by
  simpa only [LinearMap.id_comp] using IsQCccProtocol.succ h (IsQCccProtocol.zero ℓ)

/-- Monotonicity of a `QCcc` protocol in the dimension bound `B` and per-block depth `ℓ`. -/
theorem IsQCccProtocol.mono {B B' k ℓ ℓ' : ℕ} {X Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccProtocol Γ D B k ℓ Φ) (hB : B ≤ B') (hℓ : ℓ ≤ ℓ') :
    IsQCccProtocol Γ D B' k ℓ' Φ := by
  induction h with
  | zero _ => exact IsQCccProtocol.zero ℓ'
  | succ h₁ _ ih => exact IsQCccProtocol.succ (h₁.mono hB hℓ) (ih hℓ)

/-- **Composition of `QCcc` protocols.** Composing a `k₁`-block protocol of per-block depth `ℓ₁`
with a `k₂`-block protocol of per-block depth `ℓ₂` yields a `(k₁ + k₂)`-block protocol of
per-block depth `max ℓ₁ ℓ₂`. -/
theorem IsQCccProtocol.comp {B k₁ k₂ ℓ₁ ℓ₂ : ℕ} {X Y Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ₁ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ}
    {Φ₂ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h₁ : IsQCccProtocol Γ D B k₁ ℓ₁ Φ₁) (h₂ : IsQCccProtocol Γ D B k₂ ℓ₂ Φ₂) :
    IsQCccProtocol Γ D B (k₁ + k₂) (max ℓ₁ ℓ₂) (Φ₂ ∘ₗ Φ₁) := by
  induction h₁ with
  | zero ℓ =>
    rw [zero_add, LinearMap.comp_id]
    exact h₂.mono le_rfl (le_max_right ℓ ℓ₂)
  | @succ _ ℓ _ _ _ _ _ _ _ _ _ _ _ hA _ ih =>
    rw [Nat.succ_add, ← LinearMap.comp_assoc]
    exact IsQCccProtocol.succ (hA.mono le_rfl (le_max_left ℓ ℓ₂)) (ih h₂)

/-- Every `k`-block `QCcc` protocol of per-block depth `ℓ` is an adaptive protocol of total depth
at most `k * ℓ`. -/
theorem IsQCccProtocol.isAdaptiveProtocol {B k ℓ : ℕ} {X Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccProtocol Γ D B k ℓ Φ) : IsAdaptiveProtocol Γ (k * ℓ) Φ := by
  induction h with
  | zero _ =>
    rw [zero_mul]
    exact IsAdaptiveProtocol.id
  | @succ k _ _ _ _ _ _ _ _ _ _ _ _ h₁ _ ih =>
    have hcomp := h₁.isAdaptiveProtocol.comp ih
    rw [Nat.succ_mul, Nat.add_comm]
    exact hcomp

/-- Every `QCcc` protocol is completely positive and trace-preserving. -/
theorem IsQCccProtocol.isChannel {B k ℓ : ℕ} {X Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccProtocol Γ D B k ℓ Φ) : IsChannel Φ :=
  h.isAdaptiveProtocol.isChannel

/-- Every `QCcc` protocol contracts the trace norm of every matrix. -/
theorem IsQCccProtocol.traceNorm_map_le {B k ℓ : ℕ} {X Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccProtocol Γ D B k ℓ Φ) (A : Matrix (Config X) (Config X) ℂ) :
    traceNorm (Φ A) ≤ traceNorm A := by
  obtain ⟨c, hc, -, rfl⟩ := h.isAdaptiveProtocol
  exact (c.isTP_krausFamily KrausGate.ev hc).traceNorm_map_le A

end QCccBlocks

/-! ### Approximate and asymptotic `QCcc` conversions and phase equivalence -/

section AsymptoticQCcc

variable {S : Type} [Fintype S] [DecidableEq S]

/-- Approximate conversion of `ρ` into `σ` by a `k`-block `QCcc` protocol of per-block depth at
most `ℓ` with trace-norm error at most `ε`. -/
def IsQCccApproxConversion (Γ : Geometry S) (D : Finset S) (B k ℓ : ℕ) (ε : ℝ)
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (ρ : Matrix (Config X) (Config X) ℂ) (σ : Matrix (Config Z) (Config Z) ℂ) : Prop :=
  IsApproxConversionBy (IsQCccProtocol Γ D B k ℓ) ε ρ σ

/-- Reflexivity of approximate `QCcc` conversion (`0` blocks, depth `0`, error `0`). -/
theorem IsQCccApproxConversion.refl {Γ : Geometry S} {D : Finset S} {B : ℕ}
    {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (ρ : Matrix (Config X) (Config X) ℂ) :
    IsQCccApproxConversion Γ D B 0 0 0 ρ ρ :=
  ⟨LinearMap.id, IsQCccProtocol.zero 0, by simp [traceNorm_zero]⟩

/-- Composition of approximate `QCcc` conversions adds block counts and errors and takes the
maximum of the per-block depths. -/
theorem IsQCccApproxConversion.trans {Γ : Geometry S} {D : Finset S} {B k₁ k₂ ℓ₁ ℓ₂ : ℕ}
    {ε₁ ε₂ : ℝ} {X Y Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {ρ : Matrix (Config X) (Config X) ℂ} {σ : Matrix (Config Y) (Config Y) ℂ}
    {τ : Matrix (Config Z) (Config Z) ℂ}
    (h₁ : IsQCccApproxConversion Γ D B k₁ ℓ₁ ε₁ ρ σ)
    (h₂ : IsQCccApproxConversion Γ D B k₂ ℓ₂ ε₂ σ τ) :
    IsQCccApproxConversion Γ D B (k₁ + k₂) (max ℓ₁ ℓ₂) (ε₁ + ε₂) ρ τ :=
  IsApproxConversionBy.trans IsQCccProtocol.comp IsQCccProtocol.traceNorm_map_le h₁ h₂

variable {V : ℕ → Type} [∀ N, Fintype (V N)] [∀ N, DecidableEq (V N)]
  (G : ∀ N, Geometry (V N)) (D : ∀ N, Finset (V N)) (B : ℕ)
  {X Y Z : ∀ N, V N → Type}
  [∀ N s, Fintype (X N s)] [∀ N s, DecidableEq (X N s)]
  [∀ N s, Fintype (Y N s)] [∀ N s, DecidableEq (Y N s)]
  [∀ N s, Fintype (Z N s)] [∀ N s, DecidableEq (Z N s)]

/-- **Asymptotic `QCcc` conversion with fixed block count.**
The family `ρ` is asymptotically converted into `σ` on the family of geometries `G` with
environments `D` and uniform non-`D` dimension bound `B` when there exists a **fixed** block
count `k : ℕ` (quantified before `N`), polylogarithmic depth parameters `(p, C)`, and vanishing
trace-norm errors `ε N → 0` such that eventually `ρ N` is converted to `σ N` by a `k`-block
`QCcc` protocol of per-block depth at most `C * (1 + log (N + 1)) ^ p`.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter" ("a fixed number `k` of
compositions of `QCcc` channels, independent of `N`, of polylogarithmic depth"). -/
def IsQCccAsymptoticConversion
    (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ)
    (σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ) : Prop :=
  ∃ k : ℕ, IsPolylogAsymptoticBy fun N ℓ ε ↦ IsQCccApproxConversion (G N) (D N) B k ℓ ε (ρ N) (σ N)

/-- **Asymptotic `QCcc` phase equivalence:** mutual asymptotic `QCcc` conversion. -/
def IsQCccPhaseEquivalent
    (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ)
    (σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ) : Prop :=
  IsQCccAsymptoticConversion G D B ρ σ ∧ IsQCccAsymptoticConversion G D B σ ρ

variable {G D B}

theorem IsQCccAsymptoticConversion.refl
    (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ) :
    IsQCccAsymptoticConversion G D B ρ ρ :=
  ⟨0, IsPolylogAsymptoticBy.refl (Eventually.of_forall fun N ↦ IsQCccApproxConversion.refl (ρ N))⟩

/-- **Transitivity of asymptotic `QCcc` conversion:** the fixed block counts add (`k₁ + k₂`),
the errors add, and the maximum of two polylogarithmic depth bounds is polylogarithmic. -/
theorem IsQCccAsymptoticConversion.trans
    {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
    {σ : ∀ N, Matrix (Config (Y N)) (Config (Y N)) ℂ}
    {τ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ}
    (h₁ : IsQCccAsymptoticConversion G D B ρ σ)
    (h₂ : IsQCccAsymptoticConversion G D B σ τ) :
    IsQCccAsymptoticConversion G D B ρ τ :=
  let ⟨k₁, h₁⟩ := h₁
  let ⟨k₂, h₂⟩ := h₂
  ⟨k₁ + k₂, IsPolylogAsymptoticBy.trans_max h₁ h₂ fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩

/-- Asymptotic `QCcc` phase equivalence is an equivalence relation. -/
theorem isQCccPhaseEquivalent_equivalence :
    Equivalence (fun ρ σ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ ↦
      IsQCccPhaseEquivalent G D B ρ σ) where
  refl ρ := ⟨IsQCccAsymptoticConversion.refl ρ, IsQCccAsymptoticConversion.refl ρ⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

end AsymptoticQCcc

end QuantumCircuit
