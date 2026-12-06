/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Compile.PortAdaptive
import QICLean.Circuit.Compile.QCccPort

/-!
# Fixed-order bounded adaptive protocols and converse `QCcc` embedding

Introduces the fixed-order bounded adaptive hierarchy on `Geometry.ring N` and proves:
1. **Converse embedding (`IsQCccProtocol` → `IsOrderedBoundedAdaptiveProtocol` →
   `IsBoundedAdaptiveProtocol`):** on `Geometry.ring N` with `D = ∅`, every sequential site LOCC
   circuit, `QCcc` block, `k`-block `QCcc` protocol, and asymptotic `QCcc` conversion embeds into
   the fixed-order (and general) bounded adaptive hierarchy with block count `k`, dimension bound
   `B`, and total depth `k * ℓ`.
2. **Prepending unitary dilations to `QCcc` blocks (`IsUnitaryDilation.comp_isQCccBlock`):** for
   any geometry `Γ`, environment set `D`, and non-`D` bound `B`, prepending a depth-`T₁` unitary
   dilation to a depth-`T₂` `QCcc` block yields one depth-`(T₁ + T₂)` `QCcc` block.

Forward compilation into `(K + 1)`-block `QCcc` on `Geometry.portRing N (2 * m + 1)` lives in
`QICLean.Circuit.Compile.QCccAdaptiveCompilation`.

## Main definitions and results

* `QuantumCircuit.IsOrderedBoundedSequentialControl`, `QuantumCircuit.IsOrderedBoundedQCccBlock`,
  `QuantumCircuit.IsOrderedBoundedAdaptiveProtocol`,
  `QuantumCircuit.IsOrderedBoundedAdaptiveApproxConversion`,
  `QuantumCircuit.IsOrderedBoundedAdaptiveAsymptoticConversion`,
  `QuantumCircuit.IsOrderedBoundedAdaptivePhaseEquivalent`.
* `QuantumCircuit.IsSequentialSiteLOCC.isOrderedBoundedSequentialControl`,
  `QuantumCircuit.IsSequentialSiteLOCC.isBoundedSequentialControl`,
  `QuantumCircuit.IsQCccBlock.isOrderedBoundedQCccBlock_empty`,
  `QuantumCircuit.IsQCccBlock.isBoundedQCccBlock_empty`,
  `QuantumCircuit.IsQCccProtocol.isOrderedBoundedAdaptiveProtocol_empty`,
  `QuantumCircuit.IsQCccProtocol.isBoundedAdaptiveProtocol_empty`,
  `QuantumCircuit.IsQCccAsymptoticConversion.isOrderedBoundedAdaptiveAsymptoticConversion_empty`,
  `QuantumCircuit.IsQCccAsymptoticConversion.isBoundedAdaptiveAsymptoticConversion_empty`.
* `QuantumCircuit.IsUnitaryDilation.comp_isQCccBlock`.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text ("Quantum circuits and LOCC",
  "State transformations with QC and LOCC", "Phases of matter").
-/

open Matrix ManyBody Filter Topology
open scoped BigOperators Kronecker

namespace QuantumCircuit

/-! ### Circuit and single-site measurement lemmas -/

section AuxiliaryLemmas

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}

/-- Executing a layer followed by an outcome-independent continuation composes their maps. -/
theorem map_step_const {X Y Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] [∀ s, Fintype (Z s)]
    (L : Layer Γ KrausGate X Y) (c : Circuit Γ KrausGate Y Z) :
    (Circuit.step L fun _ ↦ c).map KrausGate.ev =
      c.map KrausGate.ev ∘ₗ (Circuit.ofLayer L).map KrausGate.ev := by
  ext1 ρ
  simp [Circuit.map_step, Circuit.ofLayer, Circuit.map_done, map_sum]

/-- Index equivalence identifying the branches of `singleSiteMeasureLayer Γ s₀` with `Y s₀`. -/
def singleSiteMeasureLayerIndexEquiv {Y : S → Type} [∀ s, Fintype (Y s)]
    [∀ s, DecidableEq (Y s)] (s₀ : S) :
    (singleSiteMeasureLayer (Y := Y) Γ s₀).Index ≃ Y s₀ where
  toFun i := cast (by
    change KrausFamily.Index (if s₀ = s₀ then KrausFamily.measure (Y s₀) else KrausFamily.single 1)
      = Y s₀; simp only [↓reduceIte]; rfl)
    (i.2 ⟨s₀, by simp [singleSiteMeasureLayer, Layer.ofOnsite]⟩)
  invFun y :=
    (fun b ↦ absurd b.2 (Finset.notMem_empty _),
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
    refine Prod.ext (funext fun b ↦ absurd b.2 (Finset.notMem_empty _)) (funext fun ⟨s, hs⟩ ↦ ?_)
    by_cases h : s = s₀
    · subst h; simp only [↓reduceDIte]; exact cast_cast _ _ _
    · simp only [h, ↓reduceDIte]
      have : Subsingleton (((singleSiteMeasureLayer (Y := Y) Γ s₀).onsite ⟨s, hs⟩).Index) := by
        change Subsingleton (KrausFamily.Index
          (if s = s₀ then KrausFamily.measure (Y s) else KrausFamily.single 1))
        simp only [h, ↓reduceIte]; exact inferInstanceAs (Subsingleton PUnit)
      exact Subsingleton.elim _ _
  right_inv y := by simp only [↓reduceDIte]; exact cast_cast _ _ _

/-- Each Kraus operator of `singleSiteMeasureLayer Γ s₀` is the rank-`1` computational-basis
projector at `s₀` corresponding to `singleSiteMeasureLayerIndexEquiv s₀ i`. -/
theorem singleSiteMeasureLayer_kraus {Y : S → Type} [∀ s, Fintype (Y s)]
    [∀ s, DecidableEq (Y s)] (s₀ : S) (i : (singleSiteMeasureLayer (Y := Y) Γ s₀).Index) :
    (singleSiteMeasureLayer (Y := Y) Γ s₀).kraus KrausGate.ev i =
      placeSingleSite s₀ (Matrix.single (singleSiteMeasureLayerIndexEquiv s₀ i)
        (singleSiteMeasureLayerIndexEquiv s₀ i) (1 : ℂ)) := by
  have hk := Layer.kraus_ofOnsite (Γ := Γ) (G := KrausGate) KrausGate.ev
    (fun s ↦ if s = s₀ then KrausFamily.measure (Y s) else KrausFamily.single 1) i
  refine hk.trans ?_
  rw [placeSingleSite]
  congr 1; funext s
  by_cases h : s = s₀
  · subst h
    simp only [↓reduceDIte]
    have key : ∀ (F : KrausFamily (Y s) (Y s)) (hF : F = KrausFamily.measure (Y s))
        (j : F.Index), F.op j =
        Matrix.single (cast (congrArg KrausFamily.Index hF) j : Y s)
          (cast (congrArg KrausFamily.Index hF) j : Y s) (1 : ℂ) := by
      rintro _ rfl _; rfl
    exact key _ (ite_eq_left rfl) _
  · rw [dite_eq_right h]
    have key : ∀ (F : KrausFamily (Y s) (Y s))
        (hF : F = KrausFamily.single (1 : Matrix (Y s) (Y s) ℂ)) (j : F.Index), F.op j = 1 := by
      rintro _ rfl _; rfl
    exact key _ (ite_eq_right h) _

/-- Prepending an onsite unitary layer to a sequential site LOCC circuit preserves its site list. -/
theorem IsSequentialSiteLOCC.prependOnsiteUnitary {Y : S → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] {sites : List S}
    {c : Circuit Γ KrausGate Y Y} (h : IsSequentialSiteLOCC Γ sites c)
    (W : ∀ s, Matrix (Y s) (Y s) ℂ) (hW : ∀ s, W s ∈ unitaryGroup (Y s) ℂ) :
    ∃ c', IsSequentialSiteLOCC Γ sites c' ∧
      c'.map KrausGate.ev =
        c.map KrausGate.ev ∘ₗ (Circuit.ofLayer (onsiteUnitaryLayer Γ W)).map KrausGate.ev := by
  have hmul (V : ∀ s, Matrix (Y s) (Y s) ℂ) :
      (Circuit.ofLayer (onsiteUnitaryLayer Γ fun s ↦ V s * W s)).map KrausGate.ev =
        (Circuit.ofLayer (onsiteUnitaryLayer Γ V)).map KrausGate.ev ∘ₗ
          (Circuit.ofLayer (onsiteUnitaryLayer Γ W)).map KrausGate.ev := by
    ext1 ρ
    simp only [LinearMap.comp_apply, onsiteUnitaryLayer, Circuit.map_ofLayer_ofOnsite_single]
    rw [← piKronecker_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  cases h with
  | nil V hV =>
    exact ⟨Circuit.ofLayer (onsiteUnitaryLayer Γ fun s ↦ V s * W s),
      .nil _ fun s ↦ Submonoid.mul_mem _ (hV s) (hW s), hmul V⟩
  | cons s rest hs hrest V hV next hnext =>
    refine ⟨Circuit.step (onsiteUnitaryLayer Γ fun t ↦ V t * W t)
        (fun _ ↦ Circuit.step (singleSiteMeasureLayer (Y := Y) Γ s) next),
      .cons s rest hs hrest _ (fun t ↦ Submonoid.mul_mem _ (hV t) (hW t)) next hnext, ?_⟩
    rw [map_step_const, map_step_const, hmul V, LinearMap.comp_assoc]

end AuxiliaryLemmas

/-! ### Fixed-order bounded adaptive protocols on the ring -/

section OrderedBoundedAdaptive

/-- **Fixed-order bounded sequential classical control on the ring.**
Same operational structure as `IsBoundedSequentialControl`, except that the measurement order
`order : List (Fin N)` is fixed across all branches (`s₀ :: rest` with `s₀ ∉ rest` and
`rest.Nodup`). Branches may stop early via `done` on any remaining duplicate-free suffix.
Source: arXiv:2103.13367, main text, paragraph "State transformations with QC and LOCC". -/
inductive IsOrderedBoundedSequentialControl (N B : ℕ) :
    (order : List (Fin N)) → {X Z : Fin N → Type} →
    [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
    [∀ s, Fintype (Z s)] → [∀ s, DecidableEq (Z s)] →
    (Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) → Prop
  | done {order : List (Fin N)} {X : Fin N → Type}
      [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] :
      order.Nodup →
      (∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B) →
      IsOrderedBoundedSequentialControl N B order
        (LinearMap.id : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] _)
  | onsite {order : List (Fin N)} {X Y Z : Fin N → Type}
      [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
      [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
      [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
      (o : (s : Fin N) → KrausFamily (X s) (Y s)) (ho : ∀ s, (o s).IsTP)
      (hX : ∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B)
      (hY : ∀ s, 0 < Nat.card (Y s) ∧ Nat.card (Y s) ≤ B)
      {Ψ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
      (hΨ : IsOrderedBoundedSequentialControl N B order Ψ) :
      IsOrderedBoundedSequentialControl N B order
        (Ψ ∘ₗ (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
          KrausGate.ev)
  | measure {X Z : Fin N → Type}
      [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
      [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
      (s₀ : Fin N) (rest : List (Fin N)) (hs₀ : s₀ ∉ rest) (hrest : rest.Nodup)
      (M : KrausFamily (X s₀) (X s₀)) (hM : M.IsTP)
      (hX : ∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B)
      (Ψ : M.Index → Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ)
      (hΨ : ∀ m, IsOrderedBoundedSequentialControl N B rest (Ψ m)) :
      IsOrderedBoundedSequentialControl N B (s₀ :: rest)
        (∑ m, Ψ m ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op m)))

variable {N B : ℕ} {X Y Z : Fin N → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
  [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
  {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}

/-- The site list of a fixed-order bounded sequential control map is duplicate-free. -/
theorem IsOrderedBoundedSequentialControl.nodup {order : List (Fin N)}
    (h : IsOrderedBoundedSequentialControl N B order Φ) : order.Nodup := by
  induction h with
  | done hnd _ => exact hnd
  | onsite _ _ _ _ _ ih => exact ih
  | measure _ _ hs₀ hrest _ _ _ _ _ _ => exact List.nodup_cons.mpr ⟨hs₀, hrest⟩

/-- Input and output bases of `IsOrderedBoundedSequentialControl` have size in `1..B`. -/
theorem IsOrderedBoundedSequentialControl.dimension_bounds {order : List (Fin N)}
    (h : IsOrderedBoundedSequentialControl N B order Φ) :
    (∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B) ∧
      ∀ s, 0 < Nat.card (Z s) ∧ Nat.card (Z s) ≤ B := by
  induction h with
  | done _ hX => exact ⟨hX, hX⟩
  | onsite _ _ hX _ _ ih => exact ⟨hX, ih.2⟩
  | @measure X' _ _ _ _ _ s₀ _ _ _ M hM hX _ _ ih =>
    have : Nonempty (X' s₀) := (Nat.card_pos_iff.mp (hX s₀).1).1
    obtain ⟨m₀⟩ := hM.nonempty_index
    exact ⟨hX, (ih m₀).2⟩

/-- Monotonicity of `IsOrderedBoundedSequentialControl` in the dimension bound `B`. -/
theorem IsOrderedBoundedSequentialControl.mono {B' : ℕ} {order : List (Fin N)}
    (h : IsOrderedBoundedSequentialControl N B order Φ) (hB : B ≤ B') :
    IsOrderedBoundedSequentialControl N B' order Φ := by
  induction h with
  | done hnd hX => exact .done hnd fun s ↦ ⟨(hX s).1, (hX s).2.trans hB⟩
  | onsite o ho hX hY _ ih =>
    exact .onsite o ho (fun s ↦ ⟨(hX s).1, (hX s).2.trans hB⟩)
      (fun s ↦ ⟨(hY s).1, (hY s).2.trans hB⟩) ih
  | measure s₀ rest hs₀ hrest M hM hX Ψ _ ih =>
    exact .measure s₀ rest hs₀ hrest M hM (fun s ↦ ⟨(hX s).1, (hX s).2.trans hB⟩) Ψ ih

/-- Post-composing an onsite trace-preserving layer with fixed-order sequential control preserves
the measurement order. -/
theorem IsOrderedBoundedSequentialControl.comp_left_onsite {W : Fin N → Type}
    [∀ s, Fintype (W s)] [∀ s, DecidableEq (W s)] {order : List (Fin N)}
    (h : IsOrderedBoundedSequentialControl N B order Φ)
    (o : (s : Fin N) → KrausFamily (Z s) (W s)) (ho : ∀ s, (o s).IsTP)
    (hW : ∀ s, 0 < Nat.card (W s) ∧ Nat.card (W s) ≤ B) :
    IsOrderedBoundedSequentialControl N B order
      ((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
        KrausGate.ev ∘ₗ Φ) := by
  induction h with
  | done hnd hX =>
    simpa only [LinearMap.comp_id, LinearMap.id_comp] using
      IsOrderedBoundedSequentialControl.onsite o ho hX hW (.done hnd hW)
  | onsite o' ho' hX hY _ ih => rw [← LinearMap.comp_assoc]; exact .onsite o' ho' hX hY (ih o ho)
  | measure s₀ rest hs₀ hrest M hM hX Ψ _ ih =>
    have hsum : (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
          KrausGate.ev ∘ₗ (∑ m, Ψ m ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op m))) =
        ∑ m, ((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
          KrausGate.ev ∘ₗ Ψ m) ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op m)) := by
      ext1 ρ; simp [map_sum]
    rw [hsum]; exact .measure s₀ rest hs₀ hrest M hM hX _ fun m ↦ ih m o ho

/-- Forgetful embedding of fixed-order into general bounded sequential classical control. -/
theorem IsOrderedBoundedSequentialControl.isBoundedSequentialControl {order : List (Fin N)}
    (h : IsOrderedBoundedSequentialControl N B order Φ) :
    IsBoundedSequentialControl N B order.toFinset Φ := by
  induction h with
  | done _ hX => exact .done hX
  | onsite o ho hX hY _ ih => exact .onsite o ho hX hY ih
  | measure s₀ rest hs₀ _ M hM hX Ψ _ ih =>
    have herase : (s₀ :: rest).toFinset.erase s₀ = rest.toFinset := by
      rw [List.toFinset_cons, Finset.erase_insert (List.mem_toFinset.not.mpr hs₀)]
    exact .measure s₀ (by simp) M hM hX Ψ fun m ↦ herase ▸ ih m

variable (N B) in
/-- **One fixed-order bounded `QCcc` block on the ring.** -/
def IsOrderedBoundedQCccBlock (T : ℕ)
    (Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) : Prop :=
  ∃ (order : List (Fin N)) (Y : Fin N → Type) (_ : ∀ s, Fintype (Y s)) (_ : ∀ s, DecidableEq (Y s))
    (Φ_Q : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ)
    (Φ_C : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ),
    order.Nodup ∧ IsBoundedProtocol (Geometry.ring N) B T Φ_Q ∧
    IsOrderedBoundedSequentialControl N B order Φ_C ∧ Φ = Φ_C ∘ₗ Φ_Q

/-- **`K`-block fixed-order bounded adaptive protocol on the ring.** -/
inductive IsOrderedBoundedAdaptiveProtocol (N B : ℕ) :
    (K T : ℕ) → {X Z : Fin N → Type} →
    [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
    [∀ s, Fintype (Z s)] → [∀ s, DecidableEq (Z s)] →
    (Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) → Prop
  | zero {T : ℕ} {X Z : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
      [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
      {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ} :
      IsBoundedProtocol (Geometry.ring N) B T Φ → IsOrderedBoundedAdaptiveProtocol N B 0 T Φ
  | succ {K T₁ T₂ T : ℕ} {X Y Z : Fin N → Type}
      [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
      [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
      [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
      {Φ₁ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ}
      {Φ₂ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ} :
      IsOrderedBoundedQCccBlock N B T₁ Φ₁ → IsOrderedBoundedAdaptiveProtocol N B K T₂ Φ₂ →
      T₁ + T₂ ≤ T → IsOrderedBoundedAdaptiveProtocol N B (K + 1) T (Φ₂ ∘ₗ Φ₁)

theorem IsOrderedBoundedQCccBlock.isBoundedQCccBlock {T : ℕ}
    (h : IsOrderedBoundedQCccBlock N B T Φ) : IsBoundedQCccBlock N B T Φ := by
  obtain ⟨_, Y, i₁, i₂, Φ_Q, Φ_C, -, hQ, hC, rfl⟩ := h
  exact ⟨Y, i₁, i₂, Φ_Q, Φ_C, hQ, hC.isBoundedSequentialControl.mono le_rfl (Finset.subset_univ _),
    rfl⟩

theorem IsOrderedBoundedQCccBlock.mono {B' T T' : ℕ} (h : IsOrderedBoundedQCccBlock N B T Φ)
    (hB : B ≤ B') (hT : T ≤ T') : IsOrderedBoundedQCccBlock N B' T' Φ := by
  obtain ⟨order, Y, i₁, i₂, Φ_Q, Φ_C, hnd, hQ, hC, rfl⟩ := h
  exact ⟨order, Y, i₁, i₂, Φ_Q, Φ_C, hnd, hQ.mono hB hT, hC.mono hB, rfl⟩

theorem IsOrderedBoundedAdaptiveProtocol.isBoundedAdaptiveProtocol {K T : ℕ}
    (h : IsOrderedBoundedAdaptiveProtocol N B K T Φ) : IsBoundedAdaptiveProtocol N B K T Φ := by
  induction h with
  | zero hΦ => exact .zero hΦ
  | succ h₁ _ hsum ih => exact .succ h₁.isBoundedQCccBlock ih hsum

theorem IsOrderedBoundedAdaptiveProtocol.dimension_bounds {K T : ℕ}
    (h : IsOrderedBoundedAdaptiveProtocol N B K T Φ) :
    (∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B) ∧
      ∀ s, 0 < Nat.card (Z s) ∧ Nat.card (Z s) ≤ B := h.isBoundedAdaptiveProtocol.dimension_bounds

theorem IsOrderedBoundedAdaptiveProtocol.isAdaptiveProtocol {K T : ℕ}
    (h : IsOrderedBoundedAdaptiveProtocol N B K T Φ) : IsAdaptiveProtocol (Geometry.ring N) T Φ :=
  h.isBoundedAdaptiveProtocol.isAdaptiveProtocol

theorem IsOrderedBoundedAdaptiveProtocol.mono {B' K K' T T' : ℕ}
    (h : IsOrderedBoundedAdaptiveProtocol N B K T Φ) (hB : B ≤ B') (hK : K ≤ K') (hT : T ≤ T') :
    IsOrderedBoundedAdaptiveProtocol N B' K' T' Φ := by
  obtain ⟨dK, rfl⟩ := Nat.exists_eq_add_of_le hK; clear hK
  have hbase : IsOrderedBoundedAdaptiveProtocol N B' K T' Φ := by
    clear dK
    induction h generalizing T' with
    | zero hΦ => exact .zero (hΦ.mono hB hT)
    | succ h₁ _ hsum ih => exact .succ (h₁.mono hB le_rfl) (ih le_rfl) (hsum.trans hT)
  induction dK with
  | zero => exact hbase
  | succ dK ih =>
    have hX' := ih.dimension_bounds.1
    have hid : IsOrderedBoundedQCccBlock N B' 0
        (LinearMap.id : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] _) :=
      ⟨[], X, inferInstance, inferInstance, LinearMap.id, LinearMap.id, List.nodup_nil,
        IsBoundedProtocol.id hX', .done List.nodup_nil hX', by simp⟩
    rw [show K + (dK + 1) = (K + dK) + 1 by omega]
    simpa using IsOrderedBoundedAdaptiveProtocol.succ hid ih (by omega)

theorem IsOrderedBoundedAdaptiveProtocol.comp {K₁ K₂ T₁ T₂ : ℕ}
    {Φ₁ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ}
    {Φ₂ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h₁ : IsOrderedBoundedAdaptiveProtocol N B K₁ T₁ Φ₁)
    (h₂ : IsOrderedBoundedAdaptiveProtocol N B K₂ T₂ Φ₂) :
    IsOrderedBoundedAdaptiveProtocol N B (K₁ + K₂) (T₁ + T₂) (Φ₂ ∘ₗ Φ₁) := by
  induction h₁ with
  | @zero T₁' X₁ Y₁ _ _ _ _ Φ₁' hΦ₁ =>
    cases h₂ with
    | zero hΦ₂ => exact .zero (hΦ₁.comp hΦ₂)
    | @succ K₂' T₂a T₂b T₂' _ Y' _ _ _ _ _ _ _ Φ₂a Φ₂b h₂a h₂b hsum =>
      obtain ⟨ord, W, iW₁, iW₂, Φ_Q, Φ_C, hnd, hQ, hC, rfl⟩ := h₂a
      simpa [zero_add, LinearMap.comp_assoc] using IsOrderedBoundedAdaptiveProtocol.succ
        ⟨ord, W, iW₁, iW₂, Φ_Q ∘ₗ Φ₁', Φ_C, hnd, hΦ₁.comp hQ, hC, by simp⟩ h₂b (by omega)
  | @succ K₁' T₁a T₁b T₁' _ Y' _ _ _ _ _ _ _ Φ₁a Φ₁b h₁a h₁b hsum ih =>
    rw [show K₁' + 1 + K₂ = (K₁' + K₂) + 1 by omega, ← LinearMap.comp_assoc]
    exact .succ h₁a (ih h₂) (by omega)

/-- Approximate conversion by a `K`-block fixed-order bounded adaptive protocol on the ring. -/
def IsOrderedBoundedAdaptiveApproxConversion (N B K T : ℕ) (ε : ℝ)
    {X Z : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (ρ : Matrix (Config X) (Config X) ℂ) (σ : Matrix (Config Z) (Config Z) ℂ) : Prop :=
  ∃ Φ, IsOrderedBoundedAdaptiveProtocol N B K T Φ ∧ rectangularTraceNorm (Φ ρ - σ) ≤ ε

section OrderedAsymptotic

variable {X Y Z : ∀ N, Fin N → Type}
  [∀ N s, Fintype (X N s)] [∀ N s, DecidableEq (X N s)]
  [∀ N s, Fintype (Y N s)] [∀ N s, DecidableEq (Y N s)]
  [∀ N s, Fintype (Z N s)] [∀ N s, DecidableEq (Z N s)]

/-- **Uniform-`(B, K)` fixed-order bounded adaptive asymptotic conversion on the ring.**
Both `B` and `K` are quantified strictly before `N`. Source: arXiv:2103.13367, paragraph
"Phases of matter". -/
def IsOrderedBoundedAdaptiveAsymptoticConversion
    (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ)
    (σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ) : Prop :=
  ∃ (B K p : ℕ) (C : ℝ) (ε : ℕ → ℝ), 0 ≤ C ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ N : ℕ in atTop, ∃ T : ℕ, (T : ℝ) ≤ C * (1 + Real.log ((N : ℝ) + 1)) ^ p ∧
      IsOrderedBoundedAdaptiveApproxConversion N B K T (ε N) (ρ N) (σ N)

/-- **Fixed-order bounded adaptive phase equivalence:** mutual asymptotic conversion. -/
def IsOrderedBoundedAdaptivePhaseEquivalent
    (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ)
    (σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ) : Prop :=
  IsOrderedBoundedAdaptiveAsymptoticConversion ρ σ ∧
    IsOrderedBoundedAdaptiveAsymptoticConversion σ ρ

theorem IsOrderedBoundedAdaptiveAsymptoticConversion.isBoundedAdaptiveAsymptoticConversion
    {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
    {σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ}
    (h : IsOrderedBoundedAdaptiveAsymptoticConversion ρ σ) :
    IsBoundedAdaptiveAsymptoticConversion ρ σ := by
  obtain ⟨B, K, p, C, ε, hC, hε, hev⟩ := h
  refine ⟨B, K, p, C, ε, hC, hε, ?_⟩
  filter_upwards [hev] with N ⟨T, hT, Φ, hΦ, herr⟩
  exact ⟨T, hT, Φ, hΦ.isBoundedAdaptiveProtocol, herr⟩

theorem IsOrderedBoundedAdaptiveAsymptoticConversion.refl
    {B : ℕ} (hX : ∀ᶠ N in atTop, ∀ s, 0 < Nat.card (X N s) ∧ Nat.card (X N s) ≤ B)
    (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ) :
    IsOrderedBoundedAdaptiveAsymptoticConversion ρ ρ := by
  refine ⟨B, 0, 0, 0, fun _ ↦ 0, le_rfl, tendsto_const_nhds, ?_⟩
  filter_upwards [hX] with N hXN
  exact ⟨0, by simp, LinearMap.id, .zero (IsBoundedProtocol.id hXN),
    by simp [rectangularTraceNorm_zero]⟩

theorem IsOrderedBoundedAdaptiveAsymptoticConversion.trans
    {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
    {σ : ∀ N, Matrix (Config (Y N)) (Config (Y N)) ℂ}
    {τ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ}
    (h₁ : IsOrderedBoundedAdaptiveAsymptoticConversion ρ σ)
    (h₂ : IsOrderedBoundedAdaptiveAsymptoticConversion σ τ) :
    IsOrderedBoundedAdaptiveAsymptoticConversion ρ τ := by
  obtain ⟨B₁, K₁, p₁, C₁, ε₁, hC₁, hε₁, hN₁⟩ := h₁
  obtain ⟨B₂, K₂, p₂, C₂, ε₂, hC₂, hε₂, hN₂⟩ := h₂
  refine ⟨max B₁ B₂, K₁ + K₂, max p₁ p₂, C₁ + C₂, ε₁ + ε₂, add_nonneg hC₁ hC₂,
    by rw [← add_zero (0 : ℝ)]; exact hε₁.add hε₂, ?_⟩
  filter_upwards [hN₁, hN₂] with N ⟨T₁, hT₁, Φ₁, hΦ₁, herr₁⟩ ⟨T₂, hT₂, Φ₂, hΦ₂, herr₂⟩
  refine ⟨T₁ + T₂, ?_, Φ₂ ∘ₗ Φ₁, (hΦ₁.mono (le_max_left B₁ B₂) le_rfl le_rfl).comp
      (hΦ₂.mono (le_max_right B₁ B₂) le_rfl le_rfl), ?_⟩
  · have hL : 1 ≤ 1 + Real.log ((N : ℝ) + 1) :=
      le_add_of_nonneg_right (Real.log_nonneg (by linarith [N.cast_nonneg (α := ℝ)]))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_left p₁ p₂)) hC₁,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_right p₁ p₂)) hC₂]
  · obtain ⟨c₂, hc₂, -, rfl⟩ := hΦ₂.isAdaptiveProtocol
    rw [LinearMap.comp_apply,
      show c₂.map KrausGate.ev (Φ₁ (ρ N)) - τ N =
        c₂.map KrausGate.ev (Φ₁ (ρ N) - σ N) + (c₂.map KrausGate.ev (σ N) - τ N) by
          rw [map_sub]; abel]
    exact (rectangularTraceNorm_add_le _ _).trans (add_le_add
      (((c₂.isTP_krausFamily KrausGate.ev hc₂).rectangularTraceNorm_map_le _).trans herr₁) herr₂)

end OrderedAsymptotic

/-- Fixed-order bounded adaptive phase equivalence is an equivalence relation on qudits. -/
theorem isOrderedBoundedAdaptivePhaseEquivalent_equivalence {d : ℕ} [NeZero d] :
    Equivalence (fun ρ σ : ∀ N, Matrix (Config (Qudits (Fin N) d))
        (Config (Qudits (Fin N) d)) ℂ ↦
      IsOrderedBoundedAdaptivePhaseEquivalent ρ σ) where
  refl ρ :=
    have hX : ∀ᶠ N in atTop, ∀ s : Fin N, 0 < Nat.card (Qudits (Fin N) d s) ∧
        Nat.card (Qudits (Fin N) d s) ≤ d :=
      Eventually.of_forall fun _ _ ↦ ⟨by simpa [Qudits] using NeZero.pos d, by simp [Qudits]⟩
    ⟨.refl hX ρ, .refl hX ρ⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

end OrderedBoundedAdaptive

/-! ### Part 1: Converse embedding (`IsQCccProtocol` on the ring with `D = ∅`) -/

section ConverseEmbedding

variable {N B : ℕ} {X Y Z : Fin N → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
  [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
  {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}

/-- Every sequential site LOCC circuit on `Geometry.ring N` with local dimensions in `1..B`
realizes a fixed-order bounded sequential classical-control map along the exact same `sites`. -/
theorem IsSequentialSiteLOCC.isOrderedBoundedSequentialControl {sites : List (Fin N)}
    {c : Circuit (Geometry.ring N) KrausGate Y Y}
    (h : IsSequentialSiteLOCC (Geometry.ring N) sites c)
    (hY : ∀ s, 0 < Nat.card (Y s) ∧ Nat.card (Y s) ≤ B) :
    IsOrderedBoundedSequentialControl N B sites (c.map KrausGate.ev) := by
  induction h with
  | nil V hV =>
    simpa only [LinearMap.id_comp, onsiteUnitaryLayer] using
      IsOrderedBoundedSequentialControl.onsite (fun s ↦ KrausFamily.single (V s))
        (fun s ↦ (KrausFamily.isUnitary_single (hV s)).isTP) hY hY (.done List.nodup_nil hY)
  | cons s rest hs hrest V hV next _ ih =>
    rw [map_step_const]
    refine .onsite (fun t ↦ KrausFamily.single (V t))
      (fun t ↦ (KrausFamily.isUnitary_single (hV t)).isTP) hY hY ?_
    let e := singleSiteMeasureLayerIndexEquiv (Γ := Geometry.ring N) (Y := Y) s
    have hmap : (Circuit.step (singleSiteMeasureLayer (Y := Y) (Geometry.ring N) s) next).map
          KrausGate.ev =
        ∑ y : Y s, (next (e.symm y)).map KrausGate.ev ∘ₗ
          singleKrausMap (placeSingleSite s ((KrausFamily.measure (Y s)).op y)) := by
      ext1 ρ
      simp only [Circuit.map_step, LinearMap.sum_apply, LinearMap.comp_apply,
        singleKrausMap_apply, singleSiteMeasureLayer_kraus]
      refine Fintype.sum_equiv e _ _ fun i ↦ by rw [e.symm_apply_apply]; rfl
    rw [hmap]
    exact .measure s rest hs hrest (KrausFamily.measure (Y s))
      KrausFamily.isUnitaryOrMeasurement_measure.isTP hY _ fun y ↦ ih (e.symm y)

/-- Every sequential site LOCC circuit on `Geometry.ring N` with local dimensions in `1..B`
realizes a bounded sequential classical-control map on `sites.toFinset`. -/
theorem IsSequentialSiteLOCC.isBoundedSequentialControl {sites : List (Fin N)}
    {c : Circuit (Geometry.ring N) KrausGate Y Y}
    (h : IsSequentialSiteLOCC (Geometry.ring N) sites c)
    (hY : ∀ s, 0 < Nat.card (Y s) ∧ Nat.card (Y s) ≤ B) :
    IsBoundedSequentialControl N B sites.toFinset (c.map KrausGate.ev) :=
  (h.isOrderedBoundedSequentialControl hY).isBoundedSequentialControl

/-- Every `QCcc` block on `Geometry.ring N` with `D = ∅` is a fixed-order bounded `QCcc` block. -/
theorem IsQCccBlock.isOrderedBoundedQCccBlock_empty {ℓ : ℕ}
    (h : IsQCccBlock (Geometry.ring N) ∅ B ℓ Φ) : IsOrderedBoundedQCccBlock N B ℓ Φ := by
  obtain ⟨E, F, _, _, _, _, e₀, u, sites, c, hD, hdim, hu, hub, hd, hnd, hlocc, rfl⟩ := h
  have hdim' : u.IsDimBounded Finset.univ B := by simpa using hdim
  have hE1 : ∀ s, Nat.card (E s) = 1 := fun s ↦
    have := (hD s (Finset.notMem_empty s)).1
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨e₀ s⟩⟩
  have hX : ∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B := fun s ↦ by
    have hXE := hdim'.input s (Finset.mem_univ s); rwa [Nat.card_prod, hE1 s, mul_one] at hXE
  obtain ⟨p⟩ := Circuit.nonempty_unique_index KrausGate.ev (hu.mono fun _ hK ↦ hK.1)
  have hZF : ∀ s, 0 < Nat.card (Z s × F s) ∧ Nat.card (Z s × F s) ≤ B :=
    fun s ↦ hdim'.output p.default s (Finset.mem_univ s)
  have hF1 : ∀ s, Nat.card (F s) = 1 := fun s ↦
    have := (hD s (Finset.notMem_empty s)).2
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨(Nat.card_pos_iff.mp (hZF s).1).1.some.2⟩⟩
  have hZ : ∀ s, 0 < Nat.card (Z s) ∧ Nat.card (Z s) ≤ B := fun s ↦ by
    have hZF' := hZF s; rwa [Nat.card_prod, hF1 s, mul_one] at hZF'
  have hQ : IsBoundedProtocol (Geometry.ring N) B ℓ
      (u.map KrausGate.ev ∘ₗ (Circuit.ofLayer (qcccPrepareLayer (Geometry.ring N) e₀)).map
        KrausGate.ev) := by
    have hprepTP : (Circuit.ofLayer (qcccPrepareLayer (X := X) (Geometry.ring N) e₀)).Forall
        KrausGate.ev KrausFamily.IsTP := ⟨forall_qcccPrepareLayer e₀, fun _ ↦ trivial⟩
    refine ⟨(Circuit.ofLayer (qcccPrepareLayer (Geometry.ring N) e₀)).comp u,
      hprepTP.comp _ (hu.mono fun _ hK ↦ hK.isTP), ?_, Circuit.map_comp _ _ _,
      (Circuit.isUnbranched_ofLayer _).comp hub,
      (Circuit.isDimBounded_ofLayer _ (fun s _ ↦ hX s) hdim'.input).comp hdim'⟩
    calc ((Circuit.ofLayer (qcccPrepareLayer (Geometry.ring N) e₀)).comp u).depth
        ≤ (Circuit.ofLayer (qcccPrepareLayer (Geometry.ring N) e₀)).depth + u.depth :=
          Circuit.depth_comp _ _
      _ = u.depth := by rw [Circuit.depth_ofLayer, qcccPrepareLayer, Layer.depth_ofOnsite, zero_add]
      _ ≤ ℓ := hd
  exact ⟨sites, fun s ↦ Z s × F s, inferInstance, inferInstance, _, _, hnd, hQ,
    (hlocc.isOrderedBoundedSequentialControl hZF).comp_left_onsite
      (fun s ↦ KrausFamily.traceRight (Z s) (F s)) (fun _ ↦ KrausFamily.isTP_traceRight) hZ,
    by simp [qcccTraceLayer, LinearMap.comp_assoc]⟩

/-- Every `QCcc` block on `Geometry.ring N` with `D = ∅` is a bounded `QCcc` block. -/
theorem IsQCccBlock.isBoundedQCccBlock_empty {ℓ : ℕ}
    (h : IsQCccBlock (Geometry.ring N) ∅ B ℓ Φ) : IsBoundedQCccBlock N B ℓ Φ :=
  h.isOrderedBoundedQCccBlock_empty.isBoundedQCccBlock

/-- Every `k`-block `QCcc` protocol on `Geometry.ring N` with `D = ∅` and input bases in `1..B`
is a `k`-block fixed-order bounded adaptive protocol of total depth `k * ℓ`. -/
theorem IsQCccProtocol.isOrderedBoundedAdaptiveProtocol_empty {k ℓ : ℕ}
    (h : IsQCccProtocol (Geometry.ring N) ∅ B k ℓ Φ)
    (hX : ∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B) :
    IsOrderedBoundedAdaptiveProtocol N B k (k * ℓ) Φ := by
  induction h with
  | zero _ => rw [zero_mul]; exact .zero (IsBoundedProtocol.id hX)
  | @succ k' ℓ _ _ _ _ _ _ _ _ _ _ _ h₁ _ ih =>
    have h₁' := h₁.isOrderedBoundedQCccBlock_empty
    have ⟨_, _, _, _, _, _, _, _, hC, _⟩ := h₁'
    exact .succ h₁' (ih hC.dimension_bounds.2) (by rw [Nat.succ_mul]; omega)

/-- Every `k`-block `QCcc` protocol on `Geometry.ring N` with `D = ∅` and input bases in `1..B`
is a `k`-block bounded adaptive protocol of total depth `k * ℓ`. -/
theorem IsQCccProtocol.isBoundedAdaptiveProtocol_empty {k ℓ : ℕ}
    (h : IsQCccProtocol (Geometry.ring N) ∅ B k ℓ Φ)
    (hX : ∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B) :
    IsBoundedAdaptiveProtocol N B k (k * ℓ) Φ :=
  (h.isOrderedBoundedAdaptiveProtocol_empty hX).isBoundedAdaptiveProtocol

section ConverseAsymptotic

variable {X Z : ∀ N, Fin N → Type} [∀ N s, Fintype (X N s)] [∀ N s, DecidableEq (X N s)]
  [∀ N s, Fintype (Z N s)] [∀ N s, DecidableEq (Z N s)]

/-- Asymptotic `QCcc` conversions on `Geometry.ring N` with `D = ∅` embed into fixed-order
bounded adaptive asymptotic conversions. -/
theorem IsQCccAsymptoticConversion.isOrderedBoundedAdaptiveAsymptoticConversion_empty
    {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
    {σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ}
    (h : IsQCccAsymptoticConversion (fun N ↦ Geometry.ring N) (fun _ ↦ ∅) B ρ σ)
    (hX : ∀ᶠ N : ℕ in atTop, ∀ s, 0 < Nat.card (X N s) ∧ Nat.card (X N s) ≤ B) :
    IsOrderedBoundedAdaptiveAsymptoticConversion ρ σ := by
  obtain ⟨k, p, C, ε, hC, hε, hev⟩ := h
  refine ⟨B, k, p, (k : ℝ) * C, ε, by positivity, hε, ?_⟩
  filter_upwards [hev, hX] with N ⟨ℓ, hℓ, Φ, hΦ, herr⟩ hXN
  refine ⟨k * ℓ, ?_, Φ, hΦ.isOrderedBoundedAdaptiveProtocol_empty hXN, herr⟩
  push_cast
  calc (k : ℝ) * (ℓ : ℝ) ≤ (k : ℝ) * (C * (1 + Real.log ((N : ℝ) + 1)) ^ p) :=
        mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg k)
    _ = ((k : ℝ) * C) * (1 + Real.log ((N : ℝ) + 1)) ^ p := by ring

/-- Asymptotic `QCcc` conversions on `Geometry.ring N` with `D = ∅` embed into bounded adaptive
asymptotic conversions. -/
theorem IsQCccAsymptoticConversion.isBoundedAdaptiveAsymptoticConversion_empty
    {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
    {σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ}
    (h : IsQCccAsymptoticConversion (fun N ↦ Geometry.ring N) (fun _ ↦ ∅) B ρ σ)
    (hX : ∀ᶠ N : ℕ in atTop, ∀ s, 0 < Nat.card (X N s) ∧ Nat.card (X N s) ≤ B) :
    IsBoundedAdaptiveAsymptoticConversion ρ σ :=
  (h.isOrderedBoundedAdaptiveAsymptoticConversion_empty hX).isBoundedAdaptiveAsymptoticConversion

end ConverseAsymptotic

end ConverseEmbedding

/-! ### Prepending a unitary dilation to a `QCcc` block -/

section CompDilationBlock

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}

private def swapTailEquiv' (A B C : Type) : (A × B) × C ≃ (A × C) × B where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

section CircuitReassociation
variable {X Y Z A B C : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
  [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)] [∀ s, Fintype (B s)] [∀ s, DecidableEq (B s)]
  [∀ s, Fintype (C s)] [∀ s, DecidableEq (C s)]

private theorem map_relabel_prepare' (a₀ : ∀ s, A s) (b₀ : ∀ s, B s)
    (ρ : Matrix (Config X) (Config X) ℂ) :
    (relabelCircuit Γ fun s ↦ (Equiv.prodAssoc (X s) (A s) (B s)).symm).map KrausGate.ev
        ((prepareCircuit Γ fun s ↦ (a₀ s, b₀ s)).map KrausGate.ev ρ) =
      ((prepareCircuit Γ a₀).map KrausGate.ev ρ ⊗ₖ Matrix.single b₀ b₀ (1 : ℂ)).submatrix
        (Equiv.arrowProdEquivProdArrow S (fun s ↦ X s × A s) B)
        (Equiv.arrowProdEquivProdArrow S (fun s ↦ X s × A s) B) := by
  ext w w'
  rw [map_relabelCircuit_apply, map_prepareCircuit_apply, submatrix_apply, kronecker_apply,
    map_prepareCircuit_apply]
  simp only [Equiv.arrowProdEquivProdArrow_apply, Matrix.single_apply, funext_iff, Prod.ext_iff,
    Equiv.symm_symm, Equiv.prodAssoc_apply, mul_ite, mul_one, mul_zero]
  split_ifs <;> grind

private theorem map_trace_relabel' (Q : Matrix (Config fun s ↦ (Z s × B s) × C s)
    (Config fun s ↦ (Z s × B s) × C s) ℂ) :
    (traceCircuit Γ Z fun s ↦ B s × C s).map KrausGate.ev
        ((relabelCircuit Γ fun s ↦ Equiv.prodAssoc (Z s) (B s) (C s)).map KrausGate.ev Q) =
      (traceCircuit Γ Z B).map KrausGate.ev
        ((traceCircuit Γ (fun s ↦ Z s × B s) C).map KrausGate.ev Q) := by
  ext y y'; simp only [map_traceCircuit_apply, map_relabelCircuit_apply]
  rw [← (Equiv.arrowProdEquivProdArrow S B C).symm.sum_comp, Fintype.sum_prod_type]; rfl

private theorem map_trace_relabel_prepare' (b₀ : ∀ s, B s)
    (M : Matrix (Config fun s ↦ Y s × C s) (Config fun s ↦ Y s × C s) ℂ) :
    (traceCircuit Γ (fun s ↦ Y s × B s) C).map KrausGate.ev
        ((relabelCircuit Γ fun s ↦ swapTailEquiv' (Y s) (C s) (B s)).map KrausGate.ev
          ((M ⊗ₖ Matrix.single b₀ b₀ (1 : ℂ)).submatrix
            (Equiv.arrowProdEquivProdArrow S (fun s ↦ Y s × C s) B)
            (Equiv.arrowProdEquivProdArrow S (fun s ↦ Y s × C s) B))) =
      (prepareCircuit Γ b₀).map KrausGate.ev ((traceCircuit Γ Y C).map KrausGate.ev M) := by
  ext w w'
  simp only [map_traceCircuit_apply, map_relabelCircuit_apply, map_prepareCircuit_apply,
    submatrix_apply, Equiv.arrowProdEquivProdArrow_apply, kroneckerMap_apply, Matrix.single_apply,
    swapTailEquiv', Equiv.coe_fn_symm_mk, funext_iff]
  by_cases h1 : ∀ s, (w s).2 = b₀ s <;> by_cases h2 : ∀ s, (w' s).2 = b₀ s <;>
    simp [h1, h2, eq_comm]

private theorem placeSingleSite_single_sandwich_apply (s : S) (y : Y s)
    (M : Matrix (Config Y) (Config Y) ℂ) (a b : Config Y) :
    (placeSingleSite s (Matrix.single y y (1 : ℂ)) * M *
      (placeSingleSite s (Matrix.single y y (1 : ℂ)))ᴴ) a b =
      if a s = y ∧ b s = y then M a b else 0 := by
  have hdiag : placeSingleSite s (Matrix.single y y (1 : ℂ)) =
      Matrix.diagonal fun z : Config Y ↦ if z s = y then (1 : ℂ) else 0 := by
    ext u v; rw [placeSingleSite, piKronecker_apply, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv; rw [ite_eq_left rfl, Finset.prod_eq_single s]
      · simp [Matrix.single_apply, eq_comm]
      · intro t _ ht; simp [ht, one_apply]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right huv]; obtain ⟨t, ht⟩ := Function.ne_iff.mp huv
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      by_cases hts : t = s
      · subst hts; simp only [↓reduceDIte, Matrix.single_apply]
        exact ite_eq_right fun ⟨h1, h2⟩ ↦ ht (h1.symm.trans h2)
      · simp [hts, one_apply, ht]
  rw [hdiag, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  by_cases ha : a s = y <;> by_cases hb : b s = y <;> simp [ha, hb]

end CircuitReassociation

/-- Lifting a sequential site LOCC circuit past a spectator environment `F₁` that will be traced
out at the end: every onsite unitary acts as `V s ⊗ 1`, and every measurement ignores the `F₁`
outcome when choosing the continuation. -/
private theorem lift_isSequentialSiteLOCC {Z F₂ F₁ : S → Type}
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    [∀ s, Fintype (F₂ s)] [∀ s, DecidableEq (F₂ s)]
    [∀ s, Fintype (F₁ s)] [∀ s, DecidableEq (F₁ s)]
    {sites : List S} {c₂ : Circuit Γ KrausGate (fun s ↦ Z s × F₂ s) (fun s ↦ Z s × F₂ s)}
    (h : IsSequentialSiteLOCC Γ sites c₂) :
    ∃ c : Circuit Γ KrausGate (fun s ↦ Z s × (F₂ s × F₁ s)) (fun s ↦ Z s × (F₂ s × F₁ s)),
      IsSequentialSiteLOCC Γ sites c ∧
      (traceCircuit Γ Z fun s ↦ F₂ s × F₁ s).map KrausGate.ev ∘ₗ c.map KrausGate.ev ∘ₗ
          (relabelCircuit Γ fun s ↦ Equiv.prodAssoc (Z s) (F₂ s) (F₁ s)).map KrausGate.ev =
        (traceCircuit Γ Z F₂).map KrausGate.ev ∘ₗ c₂.map KrausGate.ev ∘ₗ
          (traceCircuit Γ (fun s ↦ Z s × F₂ s) F₁).map KrausGate.ev := by
  let R := relabelCircuit Γ fun s ↦ Equiv.prodAssoc (Z s) (F₂ s) (F₁ s)
  have hons (V : ∀ s, Matrix (Z s × F₂ s) (Z s × F₂ s) ℂ)
      (hV : ∀ s, V s ∈ unitaryGroup (Z s × F₂ s) ℂ) :
      let V' : ∀ s, Matrix (Z s × (F₂ s × F₁ s)) (Z s × (F₂ s × F₁ s)) ℂ :=
        fun s ↦ Matrix.reindex (Equiv.prodAssoc (Z s) (F₂ s) (F₁ s))
          (Equiv.prodAssoc (Z s) (F₂ s) (F₁ s)) (V s ⊗ₖ 1)
      (∀ s, V' s ∈ unitaryGroup _ ℂ) ∧
        (Circuit.ofLayer (onsiteUnitaryLayer Γ V')).map KrausGate.ev ∘ₗ R.map KrausGate.ev =
          R.map KrausGate.ev ∘ₗ
            ((Circuit.ofLayer (onsiteUnitaryLayer Γ V)).tensorRight F₁).map KrausGate.ev := by
    intro V'
    refine ⟨fun s ↦ submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary (hV s) (one_mem _)), ?_⟩
    set ea := Equiv.arrowProdEquivProdArrow S (fun s ↦ Z s × F₂ s) F₁
    let r := reindexLinearEquiv ℂ ℂ ea.symm ea.symm
    have key : (Circuit.ofLayer (onsiteUnitaryLayer Γ V')).map KrausGate.ev ∘ₗ
          R.map KrausGate.ev ∘ₗ r.toLinearMap =
        R.map KrausGate.ev ∘ₗ
          ((Circuit.ofLayer (onsiteUnitaryLayer Γ V)).tensorRight F₁).map KrausGate.ev ∘ₗ
          r.toLinearMap := by
      refine linearMap_ext_kronecker fun A ω ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, show r (A ⊗ₖ ω) =
        (A ⊗ₖ ω).submatrix ea ea from rfl]
      rw [Circuit.map_tensorRight]
      simp only [onsiteUnitaryLayer, Circuit.map_ofLayer_ofOnsite_single]
      let e := Equiv.piCongrRight fun s ↦ (Equiv.prodAssoc (Z s) (F₂ s) (F₁ s)).symm
      have hRmap (B : Matrix (Config fun s ↦ (Z s × F₂ s) × F₁ s)
          (Config fun s ↦ (Z s × F₂ s) × F₁ s) ℂ) : R.map KrausGate.ev B = B.submatrix e e := by
        ext w w'; exact map_relabelCircuit_apply _ B w w'
      have hpk : piKronecker V' =
          (piKronecker V ⊗ₖ (1 : Matrix (Config F₁) (Config F₁) ℂ)).submatrix
            (e.trans ea) (e.trans ea) := by
        ext a b
        simp only [piKronecker_apply, submatrix_apply, kroneckerMap_apply, one_apply, V',
          Equiv.trans_apply, Equiv.prodAssoc_symm_apply, reindex_apply]
        dsimp only [ea, e]
        simp only [Equiv.arrowProdEquivProdArrow_apply, Equiv.piCongrRight_apply, Pi.map_apply,
          Equiv.prodAssoc_symm_apply]
        by_cases hf : (fun s ↦ (a s).2.2) = fun s ↦ (b s).2.2
        · rw [ite_eq_left hf, mul_one]
          exact Finset.prod_congr rfl fun s _ ↦ by rw [ite_eq_left (congrFun hf s), mul_one]
        · rw [ite_eq_right hf, mul_zero]; obtain ⟨s, hs⟩ := Function.ne_iff.mp hf
          exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
      rw [hRmap, hRmap, submatrix_submatrix, submatrix_submatrix,
        show (ea ∘ e : _ → _) = ⇑(e.trans ea) from rfl, hpk, conjTranspose_submatrix,
        submatrix_mul_equiv (e₁ := e.trans ea) (e₂ := e.trans ea) (e₃ := e.trans ea),
        submatrix_mul_equiv (e₁ := e.trans ea) (e₂ := e.trans ea) (e₃ := e.trans ea),
        conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
    exact LinearMap.ext fun M ↦ by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun key (r.symm M)
  induction h with
  | nil V hV =>
    obtain ⟨hV', hcomm⟩ := hons V hV
    refine ⟨Circuit.ofLayer (onsiteUnitaryLayer Γ _), .nil _ hV', LinearMap.ext fun M ↦ ?_⟩
    have hcm := LinearMap.congr_fun hcomm M
    simp only [LinearMap.comp_apply] at hcm ⊢
    rw [hcm, map_trace_relabel', map_traceCircuit_map_tensorRight]
  | cons s rest hs hrest V hV next _ ih =>
    obtain ⟨hV', hcomm⟩ := hons V hV
    choose next' hnext' hmap' using ih
    let e₁ := singleSiteMeasureLayerIndexEquiv (Γ := Γ) (Y := fun t ↦ Z t × (F₂ t × F₁ t)) s
    let e₂ := singleSiteMeasureLayerIndexEquiv (Γ := Γ) (Y := fun t ↦ Z t × F₂ t) s
    let proj : (singleSiteMeasureLayer (Y := fun t ↦ Z t × (F₂ t × F₁ t)) Γ s).Index →
        (singleSiteMeasureLayer (Y := fun t ↦ Z t × F₂ t) Γ s).Index :=
      fun i ↦ e₂.symm ((e₁ i).1, (e₁ i).2.1)
    refine ⟨Circuit.step (onsiteUnitaryLayer Γ _)
        (fun _ ↦ Circuit.step (singleSiteMeasureLayer (Y := fun t ↦ Z t × (F₂ t × F₁ t)) Γ s)
          fun i ↦ next' (proj i)),
      .cons s rest hs hrest _ hV' _ fun i ↦ hnext' (proj i), ?_⟩
    rw [map_step_const, map_step_const]
    refine LinearMap.ext fun M ↦ ?_
    have hcm := LinearMap.congr_fun hcomm M
    simp only [LinearMap.comp_apply] at hcm ⊢
    rw [hcm]
    set N := ((Circuit.ofLayer (onsiteUnitaryLayer Γ V)).tensorRight F₁).map KrausGate.ev M
    have hNtr : (traceCircuit Γ (fun t ↦ Z t × F₂ t) F₁).map KrausGate.ev N =
        (Circuit.ofLayer (onsiteUnitaryLayer Γ V)).map KrausGate.ev
          ((traceCircuit Γ (fun t ↦ Z t × F₂ t) F₁).map KrausGate.ev M) :=
      map_traceCircuit_map_tensorRight _ M
    let P (q : (Z s × F₂ s) × F₁ s) : Matrix (Config fun t ↦ (Z t × F₂ t) × F₁ t)
        (Config fun t ↦ (Z t × F₂ t) × F₁ t) ℂ := placeSingleSite s (Matrix.single q q (1 : ℂ))
    rw [← hNtr, Circuit.map_step, Circuit.map_step, map_sum, map_sum]
    have hcomm_proj (i : (singleSiteMeasureLayer (Y := fun t ↦ Z t × (F₂ t × F₁ t)) Γ s).Index) :
        (singleSiteMeasureLayer (Y := fun t ↦ Z t × (F₂ t × F₁ t)) Γ s).kraus KrausGate.ev i *
            R.map KrausGate.ev N *
            ((singleSiteMeasureLayer (Y := fun t ↦ Z t × (F₂ t × F₁ t)) Γ s).kraus
              KrausGate.ev i)ᴴ =
          R.map KrausGate.ev (P (((e₁ i).1, (e₁ i).2.1), (e₁ i).2.2) * N *
            (P (((e₁ i).1, (e₁ i).2.1), (e₁ i).2.2))ᴴ) := by
      rw [singleSiteMeasureLayer_kraus]; ext w w'; dsimp only [R, P]
      rw [placeSingleSite_single_sandwich_apply, map_relabelCircuit_apply,
        map_relabelCircuit_apply, placeSingleSite_single_sandwich_apply]
      simp [e₁, Equiv.prodAssoc, Prod.ext_iff, and_assoc]
    simp_rw [hcomm_proj, show ∀ i, (traceCircuit Γ Z fun t ↦ F₂ t × F₁ t).map KrausGate.ev
        ((next' (proj i)).map KrausGate.ev (R.map KrausGate.ev
          (P (((e₁ i).1, (e₁ i).2.1), (e₁ i).2.2) * N *
            (P (((e₁ i).1, (e₁ i).2.1), (e₁ i).2.2))ᴴ))) =
        (traceCircuit Γ Z F₂).map KrausGate.ev ((next (proj i)).map KrausGate.ev
          ((traceCircuit Γ (fun t ↦ Z t × F₂ t) F₁).map KrausGate.ev
            (P (((e₁ i).1, (e₁ i).2.1), (e₁ i).2.2) * N *
              (P (((e₁ i).1, (e₁ i).2.1), (e₁ i).2.2))ᴴ))) from
      fun i ↦ LinearMap.congr_fun (hmap' (proj i)) _]
    let ePair : (singleSiteMeasureLayer (Y := fun t ↦ Z t × (F₂ t × F₁ t)) Γ s).Index ≃
        (singleSiteMeasureLayer (Y := fun t ↦ Z t × F₂ t) Γ s).Index × F₁ s :=
      e₁.trans ((Equiv.prodAssoc (Z s) (F₂ s) (F₁ s)).symm.trans (e₂.symm.prodCongr (Equiv.refl _)))
    rw [Fintype.sum_equiv ePair _ (fun p ↦ (traceCircuit Γ Z F₂).map KrausGate.ev
        ((next p.1).map KrausGate.ev ((traceCircuit Γ (fun t ↦ Z t × F₂ t) F₁).map KrausGate.ev
          (P (e₂ p.1, p.2) * N * (P (e₂ p.1, p.2))ᴴ))))
        (fun i ↦ by rw [show ePair i = (proj i, (e₁ i).2.2) from rfl, e₂.apply_symm_apply]),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only; rw [← map_sum, ← map_sum, singleSiteMeasureLayer_kraus]
    congr 2; ext y y'
    rw [Matrix.sum_apply, placeSingleSite_single_sandwich_apply, map_traceCircuit_apply]
    simp only [map_traceCircuit_apply]; rw [Finset.sum_comm]
    have hsumf (f : Config F₁) :
        (∑ f₁ : F₁ s, (P (e₂ j, f₁) * N * (P (e₂ j, f₁))ᴴ)
          (fun t ↦ (y t, f t)) (fun t ↦ (y' t, f t))) =
          if y s = e₂ j ∧ y' s = e₂ j then N (fun t ↦ (y t, f t)) (fun t ↦ (y' t, f t)) else 0 := by
      simp_rw [show ∀ f₁, (P (e₂ j, f₁) * N * (P (e₂ j, f₁))ᴴ)
          (fun t ↦ (y t, f t)) (fun t ↦ (y' t, f t)) =
          if y s = e₂ j ∧ y' s = e₂ j ∧ f s = f₁ then
            N (fun t ↦ (y t, f t)) (fun t ↦ (y' t, f t)) else 0 from fun f₁ ↦ by
        dsimp only [P]; rw [placeSingleSite_single_sandwich_apply]; simp only [Prod.mk.injEq]
        by_cases h1 : y s = e₂ j <;> by_cases h2 : y' s = e₂ j <;> by_cases h3 : f s = f₁ <;>
          simp [h1, h2, h3]]
      rw [Finset.sum_eq_single (f s) (fun _ _ h ↦ by simp [Ne.symm h])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases h1 : y s = e₂ j <;> by_cases h2 : y' s = e₂ j <;> simp [h1, h2]
    simp_rw [hsumf]
    by_cases h1 : y s = e₂ j <;> by_cases h2 : y' s = e₂ j <;> simp [e₂, h1, h2]

/-- **Prepending a unitary dilation to a `QCcc` block stays in one `QCcc` block.**
Composes the unitary circuits (carrying each environment past the other) and lifts the sequential
site LOCC circuit past the first dilation's environment `F₁`, adding the two quantum depths. -/
theorem IsUnitaryDilation.comp_isQCccBlock {D : Finset S} {B T₁ T₂ : ℕ}
    {X Y Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ₁ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ}
    {Φ₂ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h₁ : IsUnitaryDilation Γ D B T₁ Φ₁) (h₂ : IsQCccBlock Γ D B T₂ Φ₂) :
    IsQCccBlock Γ D B (T₁ + T₂) (Φ₂ ∘ₗ Φ₁) := by
  obtain ⟨E₁, F₁, _, _, _, _, e₁, u₁, hD₁, hB₁, hu₁, hb₁, hd₁, rfl⟩ := h₁
  obtain ⟨E₂, F₂, _, _, _, _, e₂, u₂, sites, c₂, hD₂, hB₂, hu₂, hb₂, hd₂, hnd, hlocc₂, rfl⟩ := h₂
  obtain ⟨c, hlocc, hcmap⟩ := lift_isSequentialSiteLOCC (F₁ := F₁) hlocc₂
  have i₁ := (Circuit.nonempty_unique_index KrausGate.ev (hu₁.mono fun _ h ↦ h.1)).some.default
  have i₂ := (Circuit.nonempty_unique_index KrausGate.ev (hu₂.mono fun _ h ↦ h.1)).some.default
  have hE₂ : ∀ s ∈ Dᶜ, Nat.card (E₂ s) = 1 := fun s hs ↦
    have := (hD₂ s (Finset.mem_compl.1 hs)).1; Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨e₂ s⟩⟩
  have hF₁ : ∀ s ∈ Dᶜ, Nat.card (F₁ s) = 1 := fun s hs ↦
    have := (hD₁ s (Finset.mem_compl.1 hs)).2
    Nat.card_eq_one_iff_unique.2
      ⟨inferInstance, ⟨(Nat.card_pos_iff.1 (hB₁.output i₁ s hs).1).1.some.2⟩⟩
  let R₁ := relabelCircuit Γ fun s ↦ (Equiv.prodAssoc (X s) (E₁ s) (E₂ s)).symm
  let R₂ := relabelCircuit Γ fun s ↦ swapTailEquiv' (Y s) (F₁ s) (E₂ s)
  let R₃ := relabelCircuit Γ fun s ↦ Equiv.prodAssoc (Z s) (F₂ s) (F₁ s)
  refine ⟨fun s ↦ E₁ s × E₂ s, fun s ↦ F₂ s × F₁ s, inferInstance, inferInstance, inferInstance,
    inferInstance, fun s ↦ (e₁ s, e₂ s),
    R₁.comp ((u₁.tensorRight E₂).comp (R₂.comp ((u₂.tensorRight F₁).comp R₃))),
    sites, c, fun s hs ↦ ?_, ?_, ?_, ?_, ?_, hnd, hlocc, ?_⟩
  · obtain ⟨_, _⟩ := hD₁ s hs; obtain ⟨_, _⟩ := hD₂ s hs; exact ⟨inferInstance, inferInstance⟩
  · refine (isDimBounded_relabelCircuit _ fun s hs ↦ ?_).comp ((hB₁.tensorRight E₂ hE₂).comp
      ((isDimBounded_relabelCircuit _ fun s hs ↦ ?_).comp ((hB₂.tensorRight F₁ hF₁).comp
        (isDimBounded_relabelCircuit _ fun s hs ↦ ?_))))
    · rw [Nat.card_prod, Nat.card_prod, hE₂ s hs, mul_one, ← Nat.card_prod]; exact hB₁.input s hs
    · rw [Nat.card_prod _ (E₂ s), hE₂ s hs, mul_one]; exact hB₁.output i₁ s hs
    · rw [Nat.card_prod _ (F₁ s), hF₁ s hs, mul_one]; exact hB₂.output i₂ s hs
  · exact (forall_isUnitary_relabelCircuit _).comp _ ((Circuit.forall_isUnitary_tensorRight _
      hu₁).comp _ ((forall_isUnitary_relabelCircuit _).comp _
        ((Circuit.forall_isUnitary_tensorRight _ hu₂).comp _ (forall_isUnitary_relabelCircuit _))))
  · exact (isUnbranched_relabelCircuit _).comp ((Circuit.isUnbranched_mapLayers _ hb₁).comp
      ((isUnbranched_relabelCircuit _).comp ((Circuit.isUnbranched_mapLayers _ hb₂).comp
        (isUnbranched_relabelCircuit _))))
  · refine (Circuit.depth_comp _ _).trans ?_; rw [depth_relabelCircuit, zero_add]
    refine (Circuit.depth_comp _ _).trans (add_le_add ((Circuit.depth_tensorRight _ _).trans_le hd₁)
      ((Circuit.depth_comp _ _).trans ?_))
    rw [depth_relabelCircuit, zero_add]; refine (Circuit.depth_comp _ _).trans ?_
    rw [depth_relabelCircuit, add_zero]; exact (Circuit.depth_tensorRight _ _).trans_le hd₂
  · refine LinearMap.ext fun ρ ↦ ?_
    simp only [LinearMap.comp_apply, Circuit.map_comp]
    rw [show Circuit.ofLayer (qcccTraceLayer Γ Z F₂) = traceCircuit Γ Z F₂ from rfl,
      show Circuit.ofLayer (qcccTraceLayer Γ Z fun s ↦ F₂ s × F₁ s) =
        traceCircuit Γ Z fun s ↦ F₂ s × F₁ s from rfl,
      show Circuit.ofLayer (qcccPrepareLayer Γ e₂) = prepareCircuit Γ e₂ from rfl,
      show Circuit.ofLayer (qcccPrepareLayer Γ fun s ↦ (e₁ s, e₂ s)) =
        prepareCircuit Γ fun s ↦ (e₁ s, e₂ s) from rfl]
    symm
    have hcm := LinearMap.congr_fun hcmap ((u₂.tensorRight F₁).map KrausGate.ev
      (R₂.map KrausGate.ev ((u₁.tensorRight E₂).map KrausGate.ev
        (R₁.map KrausGate.ev ((prepareCircuit Γ fun s ↦ (e₁ s, e₂ s)).map KrausGate.ev ρ)))))
    simp only [LinearMap.comp_apply] at hcm
    rw [hcm, map_traceCircuit_map_tensorRight]; dsimp only [R₁, R₂]
    rw [map_relabel_prepare', Circuit.map_tensorRight, map_trace_relabel_prepare']

end CompDilationBlock

end QuantumCircuit
