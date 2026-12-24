/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Data.Nat.Log
public import QICLean.Circuit.Compile.PortCode
public import QICLean.Circuit.Model.Measurement

/-!
# Bounded adaptive QCcc protocols compiled to physical ports

Formalizes source-structured bounded adaptive protocols on `Geometry.ring N` and compiles them to
fixed-physical-qudit adaptive protocols on `Geometry.portRing N (2 * k + 1)` with preserved source
block count `K` (independent of `N`) and explicit quantum intersite depth overhead `2 * k`
(`k = ⌈log_d B⌉`), closing the physical gate-cost and source-block boundaries of arXiv:2103.13367.

## Main definitions and results

* `QuantumCircuit.IsControlProtocol`, `QuantumCircuit.IsControlFamily` — `K` blocks over a class
  of classical control, and what their composition uses of the class.
* `QuantumCircuit.IsBoundedSequentialControl`, `QuantumCircuit.IsBoundedQCccBlock`,
  `QuantumCircuit.IsBoundedAdaptiveProtocol` — bounded `QCcc` blocks and `K`-block adaptive
  protocols on the ring (internal causal control order, one measurement per site, local dim `1..B`).
* `QuantumCircuit.IsPortSequentialControl`, `QuantumCircuit.IsPortQCccBlock`,
  `QuantumCircuit.IsPortAdaptiveProtocol` — fixed-physical-qudit `portRing` counterparts.
* `QuantumCircuit.IsOneRoundConversion.exists_isBoundedAdaptiveProtocol` — bridges
  `IsOneRoundConversion` on the ring to a `1`-block `IsBoundedAdaptiveProtocol` of depth `T₁ + T₂`.
* `QuantumCircuit.IsBoundedAdaptiveProtocol.exists_portRing_of_code` — compiles every `B`-bounded
  `K`-block adaptive protocol (`B ≤ d ^ k`) to a `K`-block `portRing` adaptive protocol of depth
  `2 * k * T` realizing the exact same channel on encoded inputs.
* `QuantumCircuit.IsBoundedAdaptiveAsymptoticConversion.exists_portRing` — compiles uniform-`(B, K)`
  asymptotic adaptive conversions to `O(polylog N)`-depth `portRing` adaptive protocols.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text ("Quantum circuits and LOCC",
  "State transformations with QC and LOCC", "Phases of matter") and Supplement, Prop. 2, p. 8.
-/

@[expose] public section

open Matrix ManyBody Filter Topology
open scoped BigOperators

namespace QuantumCircuit

/-! ### Single-site placement and basis-inclusion intertwining -/

section SingleSite

/-- Place a single-site operator `K` at site `s₀` with identity at all other sites `s ≠ s₀`. -/
def placeSingleSite {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] (s₀ : S) (K : Matrix (X s₀) (X s₀) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  piKronecker fun s ↦ if h : s = s₀ then h ▸ K else 1

private theorem placeSingleSite_mul_basisInclusion {S : Type} [Fintype S] [DecidableEq S]
    {X X' : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (X' s)] [∀ s, DecidableEq (X' s)] (e : ∀ s, X s ↪ X' s) (s₀ : S)
    (K : Matrix (X s₀) (X s₀) ℂ) (K' : Matrix (X' s₀) (X' s₀) ℂ)
    (hK : K' * basisInclusion (e s₀) = basisInclusion (e s₀) * K) :
    placeSingleSite s₀ K' * basisInclusion (Function.Embedding.piCongrRight e) =
      basisInclusion (Function.Embedding.piCongrRight e) * placeSingleSite s₀ K := by
  rw [placeSingleSite, placeSingleSite, (Matrix.piKronecker_basisInclusion e).symm, piKronecker_mul,
    piKronecker_mul]
  congr 1; funext s; by_cases h : s = s₀
  · subst h; simpa using hK
  · simp [h]

private theorem placeSingleSite_mul_basisInclusion_eq_zero {S : Type} [Fintype S] [DecidableEq S]
    {X X' : S → Type} [∀ s, Fintype (X' s)] [∀ s, DecidableEq (X' s)] (e : ∀ s, X s ↪ X' s)
    (s₀ : S) (K' : Matrix (X' s₀) (X' s₀) ℂ) (hK : K' * basisInclusion (e s₀) = 0) :
    placeSingleSite s₀ K' * basisInclusion (Function.Embedding.piCongrRight e) = 0 := by
  rw [placeSingleSite, (Matrix.piKronecker_basisInclusion e).symm, piKronecker_mul]
  ext y' x; rw [piKronecker_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hK])

private theorem reindex_mul_basisInclusion {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    reindex e e A * basisInclusion e.toEmbedding = basisInclusion e.toEmbedding * A := by
  ext b a
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (e a),
    Finset.sum_eq_single (e.symm b)]
  · simp [reindex_apply, basisInclusion, Matrix.one_apply]
  · intro x _ hx; rw [basisInclusion, submatrix_apply, id_eq, Matrix.one_apply,
    Equiv.coe_toEmbedding,
      ite_eq_right fun h ↦ hx (e.symm_apply_eq.mpr h).symm, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · intro y _ hy; simp [basisInclusion, hy]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

private theorem krausFamily_op_cast {α β : Type} (F G : KrausFamily α β) (h : F = G) (i : F.Index) :
    F.op i = G.op (Equiv.cast (congrArg KrausFamily.Index h) i) := by subst h; rfl

end SingleSite

/-! ### Bounded sequential classical control and `K`-block adaptive protocols on the ring -/

section BoundedAdaptive

/-- **Bounded sequential classical control on the ring.** Represents the classical-communication
phase of one `QCcc` block on `Geometry.ring N` with uniform local dimension bound `B` and remaining
unmeasured sites `rem`, enforcing internal causal order and the one-measurement-per-site rule
(`rem → rem.erase s₀`) of arXiv:2103.13367, paragraph "State transformations with QC and LOCC". -/
inductive IsBoundedSequentialControl (N B : ℕ) :
    (rem : Finset (Fin N)) → {X Z : Fin N → Type} →
    [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
    [∀ s, Fintype (Z s)] → [∀ s, DecidableEq (Z s)] →
    (Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) → Prop
  | done {rem : Finset (Fin N)} {X : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] :
      (∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B) →
      IsBoundedSequentialControl N B rem (LinearMap.id : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] _)
  | onsite {rem : Finset (Fin N)} {X Y Z : Fin N → Type}
      [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
      [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
      (o : (s : Fin N) → KrausFamily (X s) (Y s)) (ho : ∀ s, (o s).IsTP)
      (hX : ∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B)
      (hY : ∀ s, 0 < Nat.card (Y s) ∧ Nat.card (Y s) ≤ B)
      {Ψ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
      (hΨ : IsBoundedSequentialControl N B rem Ψ) :
      IsBoundedSequentialControl N B rem
        (Ψ ∘ₗ (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
          KrausGate.ev)
  | measure {rem : Finset (Fin N)} {X Z : Fin N → Type}
      [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
      (s₀ : Fin N) (hs₀ : s₀ ∈ rem) (M : KrausFamily (X s₀) (X s₀)) (hM : M.IsTP)
      (hX : ∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B)
      (Ψ : M.Index → Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ)
      (hΨ : ∀ m, IsBoundedSequentialControl N B (rem.erase s₀) (Ψ m)) :
      IsBoundedSequentialControl N B rem
        (∑ m, Ψ m ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op m)))

variable {N B : ℕ} {X Y Z : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]

/-- Input and output bases of `IsBoundedSequentialControl` have between `1` and `B` elements. -/
theorem IsBoundedSequentialControl.dimension_bounds {rem : Finset (Fin N)}
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsBoundedSequentialControl N B rem Φ) :
    (∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B) ∧
      ∀ s, 0 < Nat.card (Z s) ∧ Nat.card (Z s) ≤ B := by
  induction h with
  | done hX => exact ⟨hX, hX⟩
  | onsite _ _ hX _ _ ih => exact ⟨hX, ih.2⟩
  | @measure _ X' _ _ _ _ _ s₀ _ M hM hX _ _ ih =>
    have : Nonempty (X' s₀) := (Nat.card_pos_iff.mp (hX s₀).1).1
    obtain ⟨m₀⟩ := hM.nonempty_index; exact ⟨hX, (ih m₀).2⟩

/-- Monotonicity of `IsBoundedSequentialControl` in `B` and `rem`. -/
theorem IsBoundedSequentialControl.mono {B' : ℕ} {rem rem' : Finset (Fin N)}
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsBoundedSequentialControl N B rem Φ) (hB : B ≤ B') (hrem : rem ⊆ rem') :
    IsBoundedSequentialControl N B' rem' Φ := by
  induction h generalizing rem' with
  | done hX => exact .done fun s ↦ ⟨(hX s).1, (hX s).2.trans hB⟩
  | onsite o ho hX hY _ ih =>
    exact .onsite o ho (fun s ↦ ⟨(hX s).1, (hX s).2.trans hB⟩)
      (fun s ↦ ⟨(hY s).1, (hY s).2.trans hB⟩) (ih hrem)
  | measure s₀ hs₀ M hM hX Ψ _ ih =>
    exact .measure s₀ (hrem hs₀) M hM (fun s ↦ ⟨(hX s).1, (hX s).2.trans hB⟩) Ψ
      fun m ↦ ih m (Finset.erase_subset_erase s₀ hrem)

/-- Every bounded sequential classical-control map is an adaptive protocol of depth `0`. -/
theorem IsBoundedSequentialControl.isAdaptiveProtocol {rem : Finset (Fin N)}
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsBoundedSequentialControl N B rem Φ) : IsAdaptiveProtocol (Geometry.ring N) 0 Φ := by
  induction h with
  | done _ => exact IsAdaptiveProtocol.id
  | onsite o ho _ _ _ ih =>
    simpa [Circuit.map_ofLayer_ofOnsite] using (IsProtocol.ofOnsite ho).adaptive.comp ih
  | @measure _ X' _ _ _ _ _ s₀ _ M hM _ Ψ _ ih =>
    let o : (s : Fin N) → KrausFamily (X' s) (X' s) :=
      fun s ↦ if h : s = s₀ then h ▸ M else KrausFamily.single 1
    have hself : o s₀ = M := dite_eq_left rfl
    have hne (s : Fin N) (hs : s ≠ s₀) : o s = KrausFamily.single 1 := dite_eq_right hs
    let L : Layer (Geometry.ring N) KrausGate X' X' := Layer.ofOnsite o
    have hLTP : L.Forall KrausGate.ev KrausFamily.IsTP := Layer.forall_ofOnsite KrausGate.ev fun s ↦
      if hs : s = s₀ then hs ▸ hself ▸ hM
      else (hne s hs) ▸ (KrausFamily.isUnitary_single (one_mem _)).isTP
    let s₀' : L.Free := ⟨s₀, by simp [L, Layer.ofOnsite]⟩
    let e₀ : (o s₀).Index ≃ M.Index := Equiv.cast (congrArg KrausFamily.Index hself)
    let eIdx : L.Index ≃ M.Index :=
      { toFun := fun p ↦ e₀ (p.2 s₀')
        invFun := fun m ↦ (fun b ↦ absurd b.property (Finset.notMem_empty _), fun ⟨s, _⟩ ↦
          if hs : s = s₀ then cast (congrArg (fun t ↦ (o t).Index) hs.symm) (e₀.symm m)
          else (Equiv.cast (congrArg KrausFamily.Index (hne s hs))).symm PUnit.unit)
        left_inv := fun ⟨_, p₂⟩ ↦ Prod.ext (funext fun b ↦ absurd b.property
          (Finset.notMem_empty _))
          (funext fun ⟨s, hs⟩ ↦ by
            by_cases hss : s = s₀
            · subst hss; rw [show (⟨s, hs⟩ : L.Free) = s₀' from Subtype.ext rfl]
              dsimp only [s₀']; simp only [↓reduceDIte]
              change cast rfl (e₀.symm (e₀ (p₂ s₀'))) = p₂ s₀'; exact e₀.symm_apply_apply _
            · simp only [hss, ↓reduceDIte]
              exact (Equiv.cast (congrArg KrausFamily.Index (hne s hss))).injective
                (Subsingleton.elim (α := PUnit) _ _))
        right_inv := fun m ↦ by
          dsimp only [s₀']; simp only [↓reduceDIte]
          change e₀ (cast rfl (e₀.symm m)) = m; exact e₀.apply_symm_apply m }
    have hstep := IsAdaptiveProtocol.step L hLTP (Ψ := fun p ↦ Ψ (eIdx p)) (fun p ↦ ih (eIdx p))
    rw [show L.depth + 0 = 0 by rw [add_zero]; exact Layer.depth_ofOnsite _] at hstep
    have hkraus (p : L.Index) : L.kraus KrausGate.ev p = placeSingleSite s₀ (M.op (eIdx p)) := by
      rw [Layer.kraus_ofOnsite, placeSingleSite]; congr 1; funext s; by_cases hs : s = s₀
      · subst hs; simp only [↓reduceDIte]; exact krausFamily_op_cast (o s) M hself (p.2 s₀')
      · rw [dite_eq_right hs]
        exact (krausFamily_op_cast (o s) (KrausFamily.single 1) (hne s hs) _).trans rfl
    exact (show (∑ p : L.Index, Ψ (eIdx p) ∘ₗ singleKrausMap (L.kraus KrausGate.ev p)) =
        ∑ m : M.Index, Ψ m ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op m)) by
      simp_rw [hkraus]; exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl) ▸ hstep

/-! #### Blocks over a class of classical control

A block is a bounded quantum circuit followed by a depth-`0` classical control from a given class.
The class is a parameter: here the measurement order may depend on earlier outcomes, and in
`QCccAdaptiveEquiv` it is fixed in advance. -/

/-- A class of linear maps between the operators of two systems on `N` sites. -/
abbrev SiteMapClass (N : ℕ) : Type 1 :=
  ∀ ⦃X Z : Fin N → Type⦄ [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)],
    (Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) → Prop

/-- What the composition of blocks uses of the classes `C N B` of classical control with local
dimension bound `B`: they increase with `B`, contain the identity, and consist of adaptive
protocols of depth `0`. -/
structure IsControlFamily (C : ∀ N, ℕ → SiteMapClass N) : Prop where
  mono {N B B' : ℕ} (hB : B ≤ B') {X Z : Fin N → Type} [∀ s, Fintype (X s)]
    [∀ s, DecidableEq (X s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ} :
    C N B Φ → C N B' Φ
  id {N B : ℕ} {X : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (hX : ∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B) :
    C N B (LinearMap.id : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] _)
  isAdaptiveProtocol {N B : ℕ} {X Z : Fin N → Type} [∀ s, Fintype (X s)]
    [∀ s, DecidableEq (X s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ} :
    C N B Φ → IsAdaptiveProtocol (Geometry.ring N) 0 Φ

/-- **One block over the control class `C`.** A `B`-bounded depth-`T` quantum circuit
(`IsBoundedProtocol`) followed by a classical control in `C`.
Source: arXiv:2103.13367, paragraph "State transformations with QC and LOCC". -/
def IsControlBlock (N B : ℕ) (C : SiteMapClass N) (T : ℕ) {X Z : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) : Prop :=
  ∃ (Y : Fin N → Type) (_ : ∀ s, Fintype (Y s)) (_ : ∀ s, DecidableEq (Y s))
    (Φ_Q : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ)
    (Φ_C : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ),
    IsBoundedProtocol (Geometry.ring N) B T Φ_Q ∧ C Φ_C ∧ Φ = Φ_C ∘ₗ Φ_Q

/-- **`K` blocks over the control class `C`.** Composes `K` blocks and a trailing `B`-bounded
quantum circuit, of total quantum depth at most `T`. Source: arXiv:2103.13367, paragraphs "State
transformations with QC and LOCC" and "Phases of matter". -/
inductive IsControlProtocol (N B : ℕ) (C : SiteMapClass N) :
    (K T : ℕ) → {X Z : Fin N → Type} →
    [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
    [∀ s, Fintype (Z s)] → [∀ s, DecidableEq (Z s)] →
    (Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) → Prop
  | zero {T : ℕ} {X Z : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
      [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
      {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ} :
      IsBoundedProtocol (Geometry.ring N) B T Φ → IsControlProtocol N B C 0 T Φ
  | succ {K T₁ T₂ T : ℕ} {X Y Z : Fin N → Type}
      [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
      [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
      {Φ₁ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ}
      {Φ₂ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ} :
      IsControlBlock N B C T₁ Φ₁ → IsControlProtocol N B C K T₂ Φ₂ → T₁ + T₂ ≤ T →
      IsControlProtocol N B C (K + 1) T (Φ₂ ∘ₗ Φ₁)

section Control

variable {C C' : SiteMapClass N}
  {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}

/-- Blocks increase with the control class, the dimension bound and the depth. -/
theorem IsControlBlock.imp {B' T T' : ℕ} (h : IsControlBlock N B C T Φ)
    (hC : ∀ ⦃X Z : Fin N → Type⦄ [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
      [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
      (Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ), C Φ → C' Φ)
    (hB : B ≤ B') (hT : T ≤ T') : IsControlBlock N B' C' T' Φ := by
  obtain ⟨Y, i₁, i₂, Φ_Q, Φ_C, hQ, h, rfl⟩ := h
  exact ⟨Y, i₁, i₂, Φ_Q, Φ_C, hQ.mono hB hT, hC _ h, rfl⟩

/-- Protocols increase with the control class, the dimension bound and the depth. -/
theorem IsControlProtocol.imp {B' K T T' : ℕ} (h : IsControlProtocol N B C K T Φ)
    (hC : ∀ ⦃X Z : Fin N → Type⦄ [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
      [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
      (Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ), C Φ → C' Φ)
    (hB : B ≤ B') (hT : T ≤ T') : IsControlProtocol N B' C' K T' Φ := by
  induction h generalizing T' with
  | zero hΦ => exact .zero (hΦ.mono hB hT)
  | succ h₁ _ hsum ih => exact .succ (h₁.imp hC hB le_rfl) (ih le_rfl) (hsum.trans hT)

/-- The input and output bases of a protocol have between `1` and `B` elements. -/
theorem IsControlProtocol.dimension_bounds {K T : ℕ} (h : IsControlProtocol N B C K T Φ) :
    (∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B) ∧
      ∀ s, 0 < Nat.card (Z s) ∧ Nat.card (Z s) ≤ B := by
  induction h with
  | zero hΦ => exact hΦ.dimension_bounds
  | succ h₁ _ _ ih => obtain ⟨_, _, _, _, _, hQ, -, -⟩ := h₁; exact ⟨hQ.dimension_bounds.1, ih.2⟩

/-- Protocols over the same control class compose additively in `(K, T)`: the trailing circuit of
the first joins the first circuit of the second. -/
theorem IsControlProtocol.comp {K₁ K₂ T₁ T₂ : ℕ}
    {Φ₁ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ}
    {Φ₂ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h₁ : IsControlProtocol N B C K₁ T₁ Φ₁) (h₂ : IsControlProtocol N B C K₂ T₂ Φ₂) :
    IsControlProtocol N B C (K₁ + K₂) (T₁ + T₂) (Φ₂ ∘ₗ Φ₁) := by
  induction h₁ with
  | @zero T₁' X₁ Y₁ _ _ _ _ Φ₁' hΦ₁ =>
    cases h₂ with
    | zero hΦ₂ => exact .zero (hΦ₁.comp hΦ₂)
    | @succ K₂' T₂a T₂b T₂' _ Y' _ _ _ _ _ _ _ Φ₂a Φ₂b h₂a h₂b hsum =>
      obtain ⟨W, iW₁, iW₂, Φ_Q, Φ_C, hQ, hC, rfl⟩ := h₂a
      simpa [zero_add, LinearMap.comp_assoc] using IsControlProtocol.succ
        ⟨W, iW₁, iW₂, Φ_Q ∘ₗ Φ₁', Φ_C, hΦ₁.comp hQ, hC, by simp⟩ h₂b (by omega)
  | @succ K₁' T₁a T₁b T₁' _ Y' _ _ _ _ _ _ _ Φ₁a Φ₁b h₁a h₁b hsum ih =>
    rw [show K₁' + 1 + K₂ = (K₁' + K₂) + 1 by omega, ← LinearMap.comp_assoc]
    exact .succ h₁a (ih h₂) (by omega)

variable {F : ∀ N, ℕ → SiteMapClass N}

/-- For a control family, protocols increase with `(B, K, T)`: a missing block is the identity. -/
theorem IsControlProtocol.mono (hF : IsControlFamily F) {B' K K' T T' : ℕ}
    (h : IsControlProtocol N B (F N B) K T Φ) (hB : B ≤ B') (hK : K ≤ K') (hT : T ≤ T') :
    IsControlProtocol N B' (F N B') K' T' Φ := by
  obtain ⟨dK, rfl⟩ := Nat.exists_eq_add_of_le hK; clear hK
  induction dK with
  | zero => exact h.imp (fun _ _ _ _ _ _ _ ↦ hF.mono hB) hB hT
  | succ dK ih =>
    have hX' := ih.dimension_bounds.1
    have hid : IsControlBlock N B' (F N B') 0
        (LinearMap.id : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] _) :=
      ⟨X, inferInstance, inferInstance, LinearMap.id, LinearMap.id,
        IsBoundedProtocol.id hX', hF.id hX', by simp⟩
    rw [show K + (dK + 1) = (K + dK) + 1 by omega]
    simpa using IsControlProtocol.succ hid ih (by omega)

/-- For a control family, a `K`-block protocol is an `IsAdaptiveProtocol` of the same depth. -/
theorem IsControlProtocol.isAdaptiveProtocol (hF : IsControlFamily F) {K T : ℕ}
    (h : IsControlProtocol N B (F N B) K T Φ) : IsAdaptiveProtocol (Geometry.ring N) T Φ := by
  induction h with
  | zero hΦ => exact hΦ.isProtocol.adaptive
  | succ h₁ _ hsum ih =>
    obtain ⟨_, _, _, _, _, hQ, hC, rfl⟩ := h₁
    exact ((hQ.isProtocol.adaptive.comp (hF.isAdaptiveProtocol hC)).comp ih).mono (by omega)

end Control

/-! #### Measurement order depending on earlier outcomes -/

/-- The bounded sequential classical controls that may measure every site once. -/
def boundedControl (N B : ℕ) : SiteMapClass N :=
  fun _ _ _ _ _ _ Φ ↦ IsBoundedSequentialControl N B Finset.univ Φ

theorem isControlFamily_boundedControl : IsControlFamily boundedControl where
  mono hB _ _ _ _ _ _ _ h := IsBoundedSequentialControl.mono h hB subset_rfl
  id hX := .done hX
  isAdaptiveProtocol h := IsBoundedSequentialControl.isAdaptiveProtocol h

variable (N B) in
/-- **One bounded `QCcc` block on the ring.** A `B`-bounded depth-`T` quantum circuit
(`IsBoundedProtocol`) followed by `IsBoundedSequentialControl N B Finset.univ`.
Source: arXiv:2103.13367, paragraph "State transformations with QC and LOCC". -/
abbrev IsBoundedQCccBlock (T : ℕ)
    (Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) : Prop :=
  IsControlBlock N B (boundedControl N B) T Φ

variable (N B) in
/-- **`K`-block bounded adaptive protocol on the ring.** Composes `K` source `QCcc` blocks
(with a trailing `B`-bounded quantum circuit at `K = 0`) of total quantum depth at most `T` and
uniform local dimension bound `B`. Source: arXiv:2103.13367, paragraphs "State transformations
with QC and LOCC" and "Phases of matter". -/
abbrev IsBoundedAdaptiveProtocol (K T : ℕ)
    (Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) : Prop :=
  IsControlProtocol N B (boundedControl N B) K T Φ

/-- One bounded `QCcc` block is a `1`-block bounded adaptive protocol of the same depth. -/
theorem IsBoundedQCccBlock.isBoundedAdaptiveProtocol {T : ℕ}
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsBoundedQCccBlock N B T Φ) : IsBoundedAdaptiveProtocol N B 1 T Φ := by
  have ⟨_, _, _, _, _, _, hC, _⟩ := h
  simpa using IsControlProtocol.succ h
    (.zero (IsBoundedProtocol.id (IsBoundedSequentialControl.dimension_bounds hC).2)) (by omega)

end BoundedAdaptive

/-! ### Bridge from `IsOneRoundConversion` to `1`-block bounded adaptive protocols -/

section OneRoundBridge

private theorem place_single_eq_diagonal {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
    [∀ s, DecidableEq (X s)] (D : Finset S) (m : RegionConfig X D) :
    place D (single m m (1 : ℂ)) =
      Matrix.diagonal fun y : Config X ↦ if (fun v : {v // v ∈ D} ↦ y v.val) = m then 1 else 0 := by
  ext y z; rw [place_apply, Matrix.diagonal_apply]; by_cases hyz : y = z
  · subst hyz; simp [single_apply, eq_comm]
  · rw [ite_eq_right hyz]; by_cases h1 : ∀ v ∉ D, y v = z v
    · rw [ite_eq_left h1, single_apply]
      refine ite_eq_right fun ⟨hy, hz⟩ ↦ hyz (funext fun v ↦ if hv : v ∈ D then
        (congrFun hy ⟨v, hv⟩).symm.trans (congrFun hz ⟨v, hv⟩) else h1 v hv)
    · rw [ite_eq_right h1]

/-- A diagonal matrix placed at the site `s₀` is diagonal. -/
theorem placeSingleSite_diagonal {S : Type} [Fintype S] [DecidableEq S]
    {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] (s₀ : S) (d : X s₀ → ℂ) :
    placeSingleSite s₀ (Matrix.diagonal d) = Matrix.diagonal fun y : Config X ↦ d (y s₀) := by
  ext y z; rw [placeSingleSite, piKronecker_apply, Matrix.diagonal_apply]; by_cases hyz : y = z
  · subst hyz; rw [ite_eq_left rfl, Finset.prod_eq_single s₀]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hyz]; obtain ⟨s, hs⟩ := Function.ne_iff.mp hyz
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_; by_cases hss : s = s₀
    · subst hss; simp [hs]
    · simp [hss, hs]

/-- Placing the rank-one basis projector `Matrix.single x x 1` at site `s₀` yields the diagonal
projector onto configurations taking value `x` at `s₀`. -/
theorem placeSingleSite_single_eq_diagonal {S : Type} [Fintype S] [DecidableEq S]
    {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] (s₀ : S) (x : X s₀) :
    placeSingleSite s₀ (single x x (1 : ℂ)) =
      Matrix.diagonal fun y : Config X ↦ if y s₀ = x then 1 else 0 := by
  rw [← placeSingleSite_diagonal s₀ fun y : X s₀ ↦ if y = x then (1 : ℂ) else 0]
  congr 1; ext a b
  rw [single_apply, Matrix.diagonal_apply]; grind

private theorem isBoundedSequentialControl_measureCorrect {N B : ℕ} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (hX : ∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B)
    (D rem : Finset (Fin N)) (hD : D ⊆ rem)
    (V : RegionConfig X D → (s : Fin N) → Matrix (X s) (X s) ℂ)
    (hV : ∀ m s, V m s ∈ unitaryGroup (X s) ℂ) :
    IsBoundedSequentialControl N B rem
      (∑ m : RegionConfig X D,
        singleKrausMap (piKronecker (V m) * place D (single m m (1 : ℂ)))) := by
  induction D using Finset.induction_on generalizing rem with
  | empty =>
    let m₀ : RegionConfig X ∅ := fun v ↦ absurd v.property (Finset.notMem_empty _)
    have : Unique (RegionConfig X ∅) :=
      ⟨⟨m₀⟩, fun m ↦ funext fun v ↦ absurd v.property (Finset.notMem_empty _)⟩
    have hplace : place (∅ : Finset (Fin N)) (single m₀ m₀ (1 : ℂ)) = 1 := by
      rw [place_single_eq_diagonal]; ext y z; rw [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : y = z <;> simp [h, Subsingleton.elim _ m₀]
    have hons := IsBoundedSequentialControl.onsite (rem := rem) (N := N) (B := B)
      (fun s ↦ KrausFamily.single (V m₀ s))
      (fun s ↦ (KrausFamily.isUnitary_single (hV m₀ s)).isTP) hX hX (.done hX)
    convert hons using 1
    rw [Fintype.sum_unique, LinearMap.id_comp, Subsingleton.elim default m₀, hplace, Matrix.mul_one]
    ext1 ρ; rw [Circuit.map_ofLayer_ofOnsite_single, singleKrausMap_apply]
  | @insert s₀ D' hs₀ ih =>
    let eReg : X s₀ × RegionConfig X D' ≃ RegionConfig X (insert s₀ D') :=
      { toFun := fun ⟨x, m'⟩ v ↦ if h : v.val = s₀ then cast (congrArg X h.symm) x else
          m' ⟨v.val, (Finset.mem_insert.mp v.property).resolve_left h⟩
        invFun := fun m ↦ (m ⟨s₀, Finset.mem_insert_self _ _⟩,
          fun v ↦ m ⟨v.val, Finset.mem_insert_of_mem v.property⟩)
        left_inv := fun ⟨x, m'⟩ ↦ Prod.ext (by simp) (funext fun ⟨v, hv⟩ ↦ by
          have hne : v ≠ s₀ := fun h ↦ hs₀ (h ▸ hv); simp [hne])
        right_inv := fun m ↦ funext fun ⟨v, hv⟩ ↦ by
          by_cases h : v = s₀
          · subst h; simp
          · simp [h] }
    have hsub : D' ⊆ rem.erase s₀ := fun v hv ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hs₀ (h ▸ hv), hD (Finset.mem_insert_of_mem hv)⟩
    have hmeas := IsBoundedSequentialControl.measure s₀ (hD (Finset.mem_insert_self _ _))
      (KrausFamily.measure (X s₀)) KrausFamily.isUnitaryOrMeasurement_measure.isTP hX
      (fun x ↦ ∑ m' : RegionConfig X D',
        singleKrausMap (piKronecker (V (eReg (x, m'))) * place D' (single m' m' (1 : ℂ))))
      (fun x ↦ ih (rem.erase s₀) hsub (fun m' ↦ V (eReg (x, m'))) fun m' ↦ hV _)
    have hmul (x : X s₀) (m' : RegionConfig X D') :
        place D' (single m' m' (1 : ℂ)) * placeSingleSite s₀ (single x x (1 : ℂ)) =
          place (insert s₀ D') (single (eReg (x, m')) (eReg (x, m')) (1 : ℂ)) := by
      rw [place_single_eq_diagonal, placeSingleSite_single_eq_diagonal,
        Matrix.diagonal_mul_diagonal, place_single_eq_diagonal]; congr 1; funext y
      have hiff : ((fun v : {v // v ∈ D'} ↦ y v.val) = m' ∧ y s₀ = x) ↔
          (fun v : {v // v ∈ insert s₀ D'} ↦ y v.val) = eReg (x, m') := by
        refine ⟨fun ⟨hm', hx⟩ ↦ funext fun ⟨v, hv⟩ ↦ ?_, fun he ↦ ⟨funext fun ⟨v, hv⟩ ↦ ?_, ?_⟩⟩
        · by_cases hvs : v = s₀
          · subst hvs; simpa [eReg] using hx
          · simpa [eReg, hvs] using congrFun hm' ⟨v, (Finset.mem_insert.mp hv).resolve_left hvs⟩
        · have hvs : v ≠ s₀ := fun h ↦ hs₀ (h ▸ hv)
          simpa [eReg, hvs] using congrFun he ⟨v, Finset.mem_insert_of_mem hv⟩
        · simpa [eReg] using congrFun he ⟨s₀, Finset.mem_insert_self _ _⟩
      by_cases h1 : (fun v : {v // v ∈ D'} ↦ y v.val) = m' <;> by_cases h2 : y s₀ = x <;>
        simp [h1, h2, ← hiff]
    convert hmeas using 1; ext1 ρ
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, singleKrausMap_apply]
    rw [← Fintype.sum_prod_type', ← eReg.sum_comp]
    refine Finset.sum_congr rfl fun ⟨x, m'⟩ _ ↦ ?_; dsimp only [KrausFamily.measure]
    rw [← hmul]; simp only [conjTranspose_mul, Matrix.mul_assoc]

private theorem isBoundedProtocol_unitaryCircuit {S : Type} [Fintype S] [DecidableEq S]
    {Γ : Geometry S} {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    {B T : ℕ} (hX : ∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B)
    (u : UnitaryCircuit Γ X) (hd : u.depth ≤ T) :
    IsBoundedProtocol Γ B T (singleKrausMap u.op) := by
  have hdim : ∀ Ls : List (Layer Γ KrausGate X X), (Circuit.seq Ls).IsDimBounded Finset.univ B := by
    intro Ls; induction Ls with
    | nil => exact fun s _ ↦ hX s
    | cons _ _ ih => exact ⟨fun s _ ↦ hX s, fun _ ↦ ih⟩
  refine ⟨u.toCircuit, u.forall_isTP, hd, ?_, u.isUnbranched, hdim u.layers⟩
  ext1 ρ
  rw [Circuit.map_eq_of_subsingleton _ _ default, u.kraus_eq_smul_op default, singleKrausMap_apply,
    conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, star_star,
    Complex.mul_star_self_of_norm_eq_one u.norm_phase, one_smul]

/-- **One-round measurement conversions are `1`-block bounded adaptive protocols.** Every
`IsOneRoundConversion (Geometry.ring N) T₁ T₂ φ ψ` on unit-trace pure states with local bases
bounded by `B` is realized by a `1`-block `B`-bounded adaptive protocol of total depth `T₁ + T₂`.
-/
theorem IsOneRoundConversion.exists_isBoundedAdaptiveProtocol {N B T₁ T₂ : ℕ} {X : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (hX : ∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B)
    {φ ψ : Config X → ℂ} (h : IsOneRoundConversion (Geometry.ring N) T₁ T₂ φ ψ)
    (hφ : (vecMulVec φ (star φ)).trace = 1) (hψ : (vecMulVec ψ (star ψ)).trace = 1) :
    ∃ Φ, IsBoundedAdaptiveProtocol N B 1 (T₁ + T₂) Φ ∧
      Φ (vecMulVec φ (star φ)) = vecMulVec ψ (star ψ) := by
  obtain ⟨-, U, U', D, V, ⟨u, hud, rfl⟩, ⟨u', hu'd, rfl⟩, hV, hψm⟩ := h
  let Φ_C := ∑ m : RegionConfig X D,
    singleKrausMap (piKronecker (V m) * place D (single m m (1 : ℂ)))
  let Φ := singleKrausMap u'.op ∘ₗ (Φ_C ∘ₗ singleKrausMap u.op)
  have hΦ : IsBoundedAdaptiveProtocol N B 1 (T₁ + T₂) Φ :=
    .succ ⟨X, inferInstance, inferInstance, singleKrausMap u.op, Φ_C,
      isBoundedProtocol_unitaryCircuit hX u hud,
      isBoundedSequentialControl_measureCorrect hX D Finset.univ (Finset.subset_univ D) V hV, rfl⟩
      (.zero (isBoundedProtocol_unitaryCircuit hX u' hu'd)) le_rfl
  refine ⟨Φ, hΦ, ?_⟩; choose z hz using hψm
  have hmap : Φ (vecMulVec φ (star φ)) =
      (∑ m : RegionConfig X D, z m * star (z m)) • vecMulVec ψ (star ψ) := by
    simp only [Φ, Φ_C, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, singleKrausMap_apply]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc _ = (u'.op * piKronecker (V m) * place D (single m m 1) * u.op) * vecMulVec φ (star φ) *
          (u'.op * piKronecker (V m) * place D (single m m 1) * u.op)ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, hz m, star_smul, smul_vecMulVec,
          vecMulVec_smul, smul_smul]
  have htr := (hΦ.isAdaptiveProtocol isControlFamily_boundedControl).isChannel.tp
    (vecMulVec φ (star φ))
  rw [hmap, trace_smul, hψ, hφ, smul_eq_mul, mul_one] at htr; rw [hmap, htr, one_smul]

end OneRoundBridge

/-! ### Fixed-physical-qudit adaptive protocols on `portRing` and exact compilation -/

section PortAdaptive

/-- **Sequential classical control on `Geometry.portRing N (2 * k + 1)`.** Every onsite operation
has a depth-`0` unitary dilation with environments in `D` and wire dimension `d` outside `D`; every
measurement acts strictly inside one site `Sum.inl s₀` (zero intersite gates, depth `0`), and each
site is measured at most once (`rem → rem.erase s₀`). -/
inductive IsPortSequentialControl (N k d : ℕ) [NeZero d] (D : Finset (Fin N × Fin (2 * k + 1))) :
    (rem : Finset (Fin N)) → Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin (2 * k + 1)) d))
      (Config (Qudits (Fin N × Fin (2 * k + 1)) d)) ℂ) → Prop
  | done {rem : Finset (Fin N)} : IsPortSequentialControl N k d D rem LinearMap.id
  | onsite {rem : Finset (Fin N)} {Θ Ψ : _} :
      IsUnitaryDilation (Geometry.portRing N (2 * k + 1)) D d 0 Θ →
      IsPortSequentialControl N k d D rem Ψ → IsPortSequentialControl N k d D rem (Ψ ∘ₗ Θ)
  | measure {rem : Finset (Fin N)} (s₀ : Fin N) (hs₀ : s₀ ∈ rem)
      (M : KrausFamily (blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s₀)
        (blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s₀))
      (hM : M.IsTP) (Ψ : M.Index → _)
      (hΨ : ∀ q, IsPortSequentialControl N k d D (rem.erase s₀) (Ψ q)) :
      IsPortSequentialControl N k d D rem (∑ q, Ψ q ∘ₗ singleKrausMap
        (reindex (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))
          (placeSingleSite s₀ (M.op q))))

/-- **One `QCcc` block on `Geometry.portRing N (2 * k + 1)`.** -/
def IsPortQCccBlock (N k d : ℕ) [NeZero d] (D : Finset (Fin N × Fin (2 * k + 1))) (T : ℕ)
    (Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin (2 * k + 1)) d))
      (Config (Qudits (Fin N × Fin (2 * k + 1)) d)) ℂ)) : Prop :=
  ∃ Φ'_Q Φ'_C, IsUnitaryDilation (Geometry.portRing N (2 * k + 1)) D d T Φ'_Q ∧
    IsPortSequentialControl N k d D Finset.univ Φ'_C ∧ Φ' = Φ'_C ∘ₗ Φ'_Q

/-- **`K`-block fixed-physical-qudit adaptive protocol on `Geometry.portRing N (2 * k + 1)`.** -/
inductive IsPortAdaptiveProtocol (N k d : ℕ) [NeZero d] (D : Finset (Fin N × Fin (2 * k + 1))) :
    (K T : ℕ) → Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin (2 * k + 1)) d))
      (Config (Qudits (Fin N × Fin (2 * k + 1)) d)) ℂ) → Prop
  | zero {T : ℕ} {Φ' : _} :
      IsUnitaryDilation (Geometry.portRing N (2 * k + 1)) D d T Φ' →
      IsPortAdaptiveProtocol N k d D 0 T Φ'
  | succ {K T₁ T₂ T : ℕ} {Φ₁' Φ₂' : _} :
      IsPortQCccBlock N k d D T₁ Φ₁' → IsPortAdaptiveProtocol N k d D K T₂ Φ₂' → T₁ + T₂ ≤ T →
      IsPortAdaptiveProtocol N k d D (K + 1) T (Φ₂' ∘ₗ Φ₁')

private theorem isAdaptiveProtocol_of_isUnitaryDilation {S : Type} [Fintype S] [DecidableEq S]
    {Γ : Geometry S} {D : Finset S} {q T : ℕ}
    {Φ : Module.End ℂ (Matrix (Config (Qudits S q)) (Config (Qudits S q)) ℂ)}
    (h : IsUnitaryDilation Γ D q T Φ) : IsAdaptiveProtocol Γ T Φ := by
  obtain ⟨E, F, _, _, _, _, e₀, c, -, -, hu, hb, hd, rfl⟩ := h
  have hprep : IsAdaptiveProtocol Γ 0
      ((prepareCircuit Γ (X := Qudits S q) e₀).map KrausGate.ev) := by
    rw [prepareCircuit, encodeCircuit, Circuit.map_ofLayer_ofOnsite]
    exact (IsProtocol.ofOnsite fun _ ↦ KrausFamily.isTP_embed _).adaptive
  have htr : IsAdaptiveProtocol Γ 0 ((traceCircuit Γ (Qudits S q) F).map KrausGate.ev) := by
    rw [traceCircuit, Circuit.map_ofLayer_ofOnsite]
    exact (IsProtocol.ofOnsite fun _ ↦ KrausFamily.isTP_traceRight).adaptive
  simpa only [LinearMap.comp_assoc] using
    ((hprep.comp (IsProtocol.adaptive ⟨c, hu.mono fun _ hK ↦ hK.isTP, hd, rfl, hb⟩)).comp htr).mono
      (by omega)

variable {N k d : ℕ} [NeZero d]

/-- Every `IsPortSequentialControl` map is an adaptive protocol of depth `0` on `portRing`. -/
theorem IsPortSequentialControl.isAdaptiveProtocol {D : Finset (Fin N × Fin (2 * k + 1))}
    {rem : Finset (Fin N)}
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin (2 * k + 1)) d))
      (Config (Qudits (Fin N × Fin (2 * k + 1)) d)) ℂ)}
    (h : IsPortSequentialControl N k d D rem Φ') :
    IsAdaptiveProtocol (Geometry.portRing N (2 * k + 1)) 0 Φ' := by
  induction h with
  | done => exact IsAdaptiveProtocol.id
  | onsite hΘ _ ih => simpa using (isAdaptiveProtocol_of_isUnitaryDilation hΘ).comp ih
  | measure s₀ _ M hM Ψ _ ih =>
    let eqv := blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d)
    have hcell : (Geometry.portRing N (2 * k + 1)).cell (Sum.inl s₀) =
        blockPreimage Prod.fst {s₀} := by
      ext ⟨i, w⟩; simp [Geometry.portRing, blockPreimage, eq_comm]
    let eCell : RegionConfig (Qudits (Fin N × Fin (2 * k + 1)) d)
          ((Geometry.portRing N (2 * k + 1)).cell (Sum.inl s₀)) ≃
        blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s₀ :=
      Equiv.piCongrLeft' _ ⟨fun ⟨w, hw⟩ ↦ ⟨w, hcell ▸ hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, hcell.symm ▸ hw⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    let L : Layer (Geometry.portRing N (2 * k + 1)) KrausGate
        (Qudits (Fin N × Fin (2 * k + 1)) d) (Qudits (Fin N × Fin (2 * k + 1)) d) :=
      Layer.single (Sum.inl s₀) (M.reindex eCell eCell)
    have hLTP : L.Forall KrausGate.ev KrausFamily.IsTP :=
      ⟨fun ⟨b, hb⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hb; exact hM.reindex eCell eCell,
      fun _ ↦ (KrausFamily.isUnitary_single (one_mem _)).isTP⟩
    have hLdepth : L.depth = 0 := by
      rw [Layer.depth, ite_eq_right]; rintro ⟨b, hb⟩; obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
      obtain rfl : b = Sum.inl s₀ := Finset.mem_singleton.mp hb1; simp [Geometry.portRing] at hb2
    let : Unique L.cells := ⟨⟨⟨Sum.inl s₀, Finset.mem_singleton_self _⟩⟩,
      fun b ↦ Subtype.ext (Finset.mem_singleton.mp b.property)⟩
    let eIdx : L.Index ≃ M.Index :=
      { toFun := fun p ↦ p.1 default
        invFun := fun q ↦ (fun ⟨b, hb⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hb; exact q,
          fun _ ↦ PUnit.unit)
        left_inv := fun ⟨_, p₂⟩ ↦ Prod.ext
          (funext fun ⟨b, hb⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hb; rfl)
          (funext fun s ↦ show (PUnit.unit : PUnit) = p₂ s from Subsingleton.elim _ _)
        right_inv := fun _ ↦ rfl }
    have hkraus (p : L.Index) :
        L.kraus KrausGate.ev p = reindex eqv eqv (placeSingleSite s₀ (M.op (eIdx p))) := by
      ext y x
      rw [Layer.kraus_apply, Fintype.prod_unique, reindex_apply, submatrix_apply, placeSingleSite,
        piKronecker_apply]
      have hfree_iff (w : Fin N × Fin (2 * k + 1)) :
          w ∉ L.cells.biUnion (Geometry.portRing N (2 * k + 1)).cell ↔ w.1 ≠ s₀ := by
        rw [Finset.mem_biUnion, not_exists]
        exact ⟨fun h hw ↦ h (Sum.inl s₀) ⟨Finset.mem_singleton_self _,
            hcell ▸ (mem_blockPreimage_singleton _).mpr hw⟩, fun h b ⟨hb, hwb⟩ ↦
          h ((mem_blockPreimage_singleton _).mp (hcell ▸ Finset.mem_singleton.mp hb ▸ hwb))⟩
      have hfree : (∏ s : L.Free, (L.onsite s).op (p.2 s) (y s.val) (x s.val)) =
          if ∀ w : Fin N × Fin (2 * k + 1), w.1 ≠ s₀ → y w = x w then 1 else 0 := by
        simp_rw [show ∀ s : L.Free, (L.onsite s).op (p.2 s) (y s.val) (x s.val) =
            if y s.val = x s.val then 1 else 0 from fun _ ↦ Matrix.one_apply]
        by_cases hc : ∀ w : Fin N × Fin (2 * k + 1), w.1 ≠ s₀ → y w = x w
        · rw [ite_eq_left hc]
          exact Finset.prod_eq_one fun s _ ↦ ite_eq_left (hc s.val ((hfree_iff s.val).mp
            s.property))
        · rw [ite_eq_right hc]; push Not at hc; obtain ⟨w, hw, hne⟩ := hc
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨w, (hfree_iff w).mpr hw⟩) (ite_eq_right hne)
      have hprod_rhs : (∏ s : Fin N, (if h : s = s₀ then h ▸ M.op (eIdx p) else 1)
            (eqv.symm y s) (eqv.symm x s)) = M.op (eIdx p) (eqv.symm y s₀) (eqv.symm x s₀) *
          (if ∀ w : Fin N × Fin (2 * k + 1), w.1 ≠ s₀ → y w = x w then 1 else 0) := by
        by_cases hc : ∀ w : Fin N × Fin (2 * k + 1), w.1 ≠ s₀ → y w = x w
        · rw [ite_eq_left hc, mul_one, Finset.prod_eq_single s₀]
          · simp
          · intro s _ hs; rw [dite_eq_right hs, Matrix.one_apply, ite_eq_left]
            funext ⟨w, hw⟩; exact hc w (by rw [show w.1 = s by simpa using hw]; exact hs)
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
        · rw [ite_eq_right hc, mul_zero]; push Not at hc; obtain ⟨w, hw, hne⟩ := hc
          refine Finset.prod_eq_zero (Finset.mem_univ w.1) ?_
          rw [dite_eq_right hw, Matrix.one_apply]
          exact ite_eq_right fun heq ↦ hne (congrFun heq ⟨w, by simp⟩)
      change (L.gate default).ev (p.1 default) (fun v ↦ y v.val) (fun v ↦ x v.val) *
        (∏ s : L.Free, (L.onsite s).op (p.2 s) (y s.val) (x s.val)) = _
      rw [hfree, hprod_rhs]; rfl
    have hstep := IsAdaptiveProtocol.step L hLTP (Ψ := fun p ↦ Ψ (eIdx p)) (fun p ↦ ih (eIdx p))
    rw [hLdepth, zero_add] at hstep
    exact (show (∑ p : L.Index, Ψ (eIdx p) ∘ₗ singleKrausMap (L.kraus KrausGate.ev p)) =
        ∑ q : M.Index, Ψ q ∘ₗ singleKrausMap (reindex eqv eqv (placeSingleSite s₀ (M.op q))) by
      simp_rw [hkraus]; exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl) ▸ hstep

/-- Every `K`-block `portRing` adaptive protocol of depth `T` is an `IsAdaptiveProtocol` of depth
`T` on `portRing`. -/
theorem IsPortAdaptiveProtocol.isAdaptiveProtocol {D : Finset (Fin N × Fin (2 * k + 1))} {K T : ℕ}
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin (2 * k + 1)) d))
      (Config (Qudits (Fin N × Fin (2 * k + 1)) d)) ℂ)}
    (h : IsPortAdaptiveProtocol N k d D K T Φ') :
    IsAdaptiveProtocol (Geometry.portRing N (2 * k + 1)) T Φ' := by
  induction h with
  | zero hΦ => exact isAdaptiveProtocol_of_isUnitaryDilation hΦ
  | succ h₁ _ hsum ih =>
    obtain ⟨_, _, hQ, hC, rfl⟩ := h₁
    exact (((isAdaptiveProtocol_of_isUnitaryDilation hQ).comp hC.isAdaptiveProtocol).comp ih).mono
      (by omega)

variable {X Z : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]

/-- **Compiling bounded sequential classical control to `portRing` at depth `0`.** Preserves the
exact channel on encoded inputs, the internal control order, and the site measurement budget `rem`.
-/
theorem IsBoundedSequentialControl.exists_portRing {B : ℕ} (hB : B ≤ d ^ k) {rem : Finset (Fin N)}
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsBoundedSequentialControl N B rem Φ)
    (a : ∀ s, X s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s)
    (b : ∀ s, Z s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s)
    (D : Finset (Fin N × Fin (2 * k + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ Φ', IsPortSequentialControl N k d D rem Φ' ∧
      Φ' ∘ₗ (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) a).map KrausGate.ev =
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) b).map KrausGate.ev ∘ₗ Φ := by
  induction h with
  | @done rem' X' _ _ hX =>
    have : ∀ s, Nonempty (X' s) := fun s ↦ (Nat.card_pos_iff.mp (hX s).1).1
    obtain ⟨Ψ, hΨ, hm⟩ := exists_portRing_recode a b D hD
    exact ⟨LinearMap.id ∘ₗ Ψ, .onsite hΨ .done, by simpa [LinearMap.comp_assoc] using hm⟩
  | @onsite rem X Y Z _ _ _ _ _ _ o ho hX hY Ψ _ ih =>
    have : ∀ s, Nonempty (X s) := fun s ↦ (Nat.card_pos_iff.mp (hX s).1).1
    let c : ∀ s, Y s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s :=
      fun s ↦ (Classical.choice (nonempty_register_embedding hB (hY s).2)).trans
        (portDataEmbedding N k d s)
    let L_s : Layer (Geometry.sites (Fin N)) KrausGate X Y := Layer.ofOnsite o
    obtain ⟨L', -, hL', hm'⟩ := L_s.exists_encoded (Layer.forall_ofOnsite KrausGate.ev ho) a c
    obtain ⟨Θ, hΘ, hmΘ⟩ := Layer.exists_portRing_sites L' hL' D hD
    obtain ⟨Φ', hΦ', hmΦ'⟩ := ih c b
    refine ⟨Φ' ∘ₗ Θ, .onsite hΘ hΦ', LinearMap.ext fun ρ ↦ ?_⟩
    have h₁ := LinearMap.congr_fun hmΘ ((encodeCircuit (Geometry.ring N) a).map KrausGate.ev ρ)
    have h₂ := LinearMap.congr_fun hm' ρ
    have h₃ := LinearMap.congr_fun hmΦ'
      ((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
        KrausGate.ev ρ)
    simp only [LinearMap.comp_apply] at h₁ h₂ h₃ ⊢
    rw [h₁, map_encodeCircuit_congr (Geometry.sites (Fin N)), h₂,
      map_encodeCircuit_congr (Geometry.ring N), Circuit.map_ofLayer_ofOnsite,
      ← Circuit.map_ofLayer_ofOnsite (Γ := Geometry.ring N) (G := KrausGate), h₃]
  | @measure rem X Z _ _ _ _ s₀ hs₀ M hM hX Ψ _ ih =>
    have : Nonempty (X s₀) := (Nat.card_pos_iff.mp (hX s₀).1).1
    obtain ⟨m₀⟩ := hM.nonempty_index
    let eqv := blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d)
    let emb := (Function.Embedding.piCongrRight a).trans eqv.toEmbedding
    let y₀ := a s₀ (Classical.arbitrary (X s₀))
    let M' := M.encode (a s₀) (a s₀) y₀
    choose Ψ' hΨ' hmΨ' using fun m ↦ ih m a b
    let Ψ_ext : M'.Index → _ := Sum.elim Ψ' fun _ ↦ Ψ' m₀
    refine ⟨∑ q, Ψ_ext q ∘ₗ singleKrausMap (reindex eqv eqv (placeSingleSite s₀ (M'.op q))),
      .measure s₀ hs₀ M' (hM.encode (a s₀) (a s₀) y₀) Ψ_ext
        (fun q ↦ Sum.casesOn q hΨ' fun _ ↦ hΨ' m₀), LinearMap.ext fun ρ ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, AlgEquiv.toLinearMap_apply]
    change (∑ q : M.Index ⊕ blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s₀, _) = _
    rw [Fintype.sum_sum_type]
    have hinr : (∑ z, Ψ_ext (Sum.inr z) (singleKrausMap
        (reindex eqv eqv (placeSingleSite s₀ (M'.op (Sum.inr z))))
        ((reindexAlgEquiv ℂ ℂ eqv) ((encodeCircuit (Geometry.ring N) a).map KrausGate.ev ρ)))) =
        0 := Finset.sum_eq_zero fun z _ ↦ by
      have hzero : reindex eqv eqv (placeSingleSite s₀ (M'.op (Sum.inr z))) *
          ((reindexAlgEquiv ℂ ℂ eqv) ((encodeCircuit (Geometry.ring N) a).map KrausGate.ev ρ)) =
          0 := by
        rw [reindex_map_encodeCircuit, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          ← basisInclusion_mul_basisInclusion, ← Matrix.mul_assoc, reindex_mul_basisInclusion eqv,
          Matrix.mul_assoc (basisInclusion _),
          placeSingleSite_mul_basisInclusion_eq_zero a s₀ _
            (M.encode_op_inr_mul (a s₀) (a s₀) y₀ z),
          Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      rw [singleKrausMap_apply, hzero, Matrix.zero_mul, map_zero]
    rw [hinr, add_zero]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hint : singleKrausMap (reindex eqv eqv (placeSingleSite s₀ (M'.op (Sum.inl m))))
        ((reindexAlgEquiv ℂ ℂ eqv) ((encodeCircuit (Geometry.ring N) a).map KrausGate.ev ρ)) =
        (reindexAlgEquiv ℂ ℂ eqv) ((encodeCircuit (Geometry.ring N) a).map KrausGate.ev
          (singleKrausMap (placeSingleSite s₀ (M.op m)) ρ)) := by
      rw [singleKrausMap_apply, singleKrausMap_apply, reindex_map_encodeCircuit,
        reindex_map_encodeCircuit]
      have hK : reindex eqv eqv (placeSingleSite s₀ (M'.op (Sum.inl m))) * basisInclusion emb =
          basisInclusion emb * placeSingleSite s₀ (M.op m) := by
        rw [← basisInclusion_mul_basisInclusion, ← Matrix.mul_assoc, reindex_mul_basisInclusion eqv,
          Matrix.mul_assoc (basisInclusion _),
          placeSingleSite_mul_basisInclusion a s₀ (M.op m) _
            (M.encode_op_inl_mul (a s₀) (a s₀) y₀ m), ← Matrix.mul_assoc]
      calc _ = (reindex eqv eqv (placeSingleSite s₀ (M'.op (Sum.inl m))) * basisInclusion emb) * ρ *
            (reindex eqv eqv (placeSingleSite s₀ (M'.op (Sum.inl m))) * basisInclusion emb)ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]; rfl
        _ = _ := by rw [hK]; simp only [conjTranspose_mul, Matrix.mul_assoc]; rfl
    change Ψ' m (singleKrausMap _ _) = _; rw [hint]
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun (hmΨ' m)
      (singleKrausMap (placeSingleSite s₀ (M.op m)) ρ)

/-- **Compiling one bounded `QCcc` block to `portRing`.** -/
theorem IsBoundedQCccBlock.exists_portRing_of_code {B T : ℕ} (hN : 2 ≤ N) (hB : B ≤ d ^ k)
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsBoundedQCccBlock N B T Φ)
    (a : ∀ s, X s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s)
    (b : ∀ s, Z s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s)
    (D : Finset (Fin N × Fin (2 * k + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ Φ', IsPortQCccBlock N k d D (2 * k * T) Φ' ∧
      Φ' ∘ₗ (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) a).map KrausGate.ev =
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) b).map KrausGate.ev ∘ₗ Φ := by
  obtain ⟨Y, _, _, Φ_Q, Φ_C, hQ, hC, rfl⟩ := h
  let c s := (Classical.choice (nonempty_register_embedding hB (hQ.dimension_bounds.2 s).2)).trans
    (portDataEmbedding N k d s)
  obtain ⟨Φ'_Q, hΦ'_Q, hmQ⟩ := hQ.exists_portRing_of_code hN hB a c D hD
  obtain ⟨Φ'_C, hΦ'_C, hmC⟩ := IsBoundedSequentialControl.exists_portRing hB hC c b D hD
  refine ⟨Φ'_C ∘ₗ Φ'_Q, ⟨Φ'_Q, Φ'_C, hΦ'_Q, hΦ'_C, rfl⟩, LinearMap.ext fun ρ ↦ ?_⟩
  simpa [LinearMap.comp_apply] using
    (congrArg Φ'_C (LinearMap.congr_fun hmQ ρ)).trans (LinearMap.congr_fun hmC (Φ_Q ρ))

/-- **Compiling a `K`-block bounded adaptive protocol to `portRing`.** Preserves the exact channel
on encoded inputs, exact source block count `K` (independent of `N`), and explicit quantum intersite
depth at most `2 * k * T` (`B ≤ d ^ k`). Source: arXiv:2103.13367, "State transformations with QC
and LOCC", "Phases of matter", and Supplement, Prop. 2, p. 8. -/
theorem IsBoundedAdaptiveProtocol.exists_portRing_of_code {B K T : ℕ} (hN : 2 ≤ N) (hB : B ≤ d ^ k)
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsBoundedAdaptiveProtocol N B K T Φ)
    (a : ∀ s, X s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s)
    (b : ∀ s, Z s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s)
    (D : Finset (Fin N × Fin (2 * k + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ Φ', IsPortAdaptiveProtocol N k d D K (2 * k * T) Φ' ∧
      Φ' ∘ₗ (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) a).map KrausGate.ev =
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) b).map KrausGate.ev ∘ₗ Φ := by
  induction h with
  | zero hΦ =>
    obtain ⟨Φ', hΦ', hm⟩ := hΦ.exists_portRing_of_code hN hB a b D hD
    exact ⟨Φ', .zero hΦ', hm⟩
  | @succ K T₁ T₂ T X Y Z _ _ _ _ _ _ Φ₁ Φ₂ h₁ h₂ hsum ih =>
    let c s := (Classical.choice (nonempty_register_embedding hB (h₂.dimension_bounds.1 s).2)).trans
      (portDataEmbedding N k d s)
    obtain ⟨Φ₁', hΦ₁', hm₁⟩ :=
      IsBoundedQCccBlock.exists_portRing_of_code hN hB h₁ a c D hD
    obtain ⟨Φ₂', hΦ₂', hm₂⟩ := ih c b
    refine ⟨Φ₂' ∘ₗ Φ₁', .succ hΦ₁' hΦ₂' (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hsum),
      LinearMap.ext fun ρ ↦ ?_⟩
    simpa [LinearMap.comp_apply] using
      (congrArg Φ₂' (LinearMap.congr_fun hm₁ ρ)).trans (LinearMap.congr_fun hm₂ (Φ₁ ρ))

end PortAdaptive

/-! ### Uniform-`(B, K)` asymptotic adaptive conversion and compilation -/

section BoundedAdaptiveAsymptotic

/-- An adaptive protocol contracts the trace norm of every matrix. -/
theorem IsAdaptiveProtocol.traceNorm_map_le {S : Type} [Fintype S] [DecidableEq S]
    {Γ : Geometry S} {T : ℕ} {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsAdaptiveProtocol Γ T Φ) (A : Matrix (Config X) (Config X) ℂ) :
    traceNorm (Φ A) ≤ traceNorm A := by
  obtain ⟨c, hc, -, rfl⟩ := h
  exact (c.isTP_krausFamily KrausGate.ev hc).traceNorm_map_le A

section Asymptotic

variable {F : ∀ N, ℕ → SiteMapClass N} {X Y Z : ∀ N, Fin N → Type}
  [∀ N s, Fintype (X N s)] [∀ N s, DecidableEq (X N s)]
  [∀ N s, Fintype (Y N s)] [∀ N s, DecidableEq (Y N s)]
  [∀ N s, Fintype (Z N s)] [∀ N s, DecidableEq (Z N s)]
  {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
  {σ : ∀ N, Matrix (Config (Y N)) (Config (Y N)) ℂ}
  {τ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ}

/-- **Uniform-`(B, K)` asymptotic conversion by blocks over the control family `F`.** Both `B` and
`K` are quantified strictly before `N`, matching arXiv:2103.13367, paragraph "Phases of matter". -/
def IsControlAsymptoticConversion (F : ∀ N, ℕ → SiteMapClass N)
    (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ)
    (σ : ∀ N, Matrix (Config (Y N)) (Config (Y N)) ℂ) : Prop :=
  ∃ B K : ℕ, IsPolylogAsymptoticBy fun N T ε ↦
    IsApproxConversionBy (IsControlProtocol N B (F N B) K T) ε (ρ N) (σ N)

theorem IsControlAsymptoticConversion.refl
    {B : ℕ} (hX : ∀ᶠ N in atTop, ∀ s, 0 < Nat.card (X N s) ∧ Nat.card (X N s) ≤ B)
    (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ) :
    IsControlAsymptoticConversion F ρ ρ :=
  ⟨B, 0, IsPolylogAsymptoticBy.refl <| hX.mono fun N hXN ↦
    ⟨LinearMap.id, .zero (IsBoundedProtocol.id hXN), by simp [traceNorm_zero]⟩⟩

/-- Uniform-`(B, K)` asymptotic conversions compose with `max B₁ B₂` and `K₁ + K₂`. -/
theorem IsControlAsymptoticConversion.trans (hF : IsControlFamily F)
    (h₁ : IsControlAsymptoticConversion F ρ σ) (h₂ : IsControlAsymptoticConversion F σ τ) :
    IsControlAsymptoticConversion F ρ τ :=
  let ⟨B₁, K₁, h₁⟩ := h₁
  let ⟨B₂, K₂, h₂⟩ := h₂
  ⟨max B₁ B₂, K₁ + K₂, IsPolylogAsymptoticBy.trans_add h₁ h₂ fun _ _ _ _ _ h₁ h₂ ↦
    IsApproxConversionBy.trans
      (fun hΦ₁ hΦ₂ ↦ (hΦ₁.mono hF (le_max_left B₁ B₂) le_rfl le_rfl).comp
        (hΦ₂.mono hF (le_max_right B₁ B₂) le_rfl le_rfl))
      (fun hΦ₂ ↦ (hΦ₂.isAdaptiveProtocol hF).traceNorm_map_le) h₁ h₂⟩

/-- **Uniform-`(B, K)` bounded adaptive asymptotic conversion on the ring.** Both `B` and `K` are
quantified strictly before `N`, matching arXiv:2103.13367, paragraph "Phases of matter". -/
abbrev IsBoundedAdaptiveAsymptoticConversion
    (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ)
    (σ : ∀ N, Matrix (Config (Y N)) (Config (Y N)) ℂ) : Prop :=
  IsControlAsymptoticConversion boundedControl ρ σ

end Asymptotic

/-- **Uniform-`(B, K)` bounded adaptive asymptotic conversions compile to `portRing` on the
original physical ports.** Both `B` (hence `k = ⌈log_d B⌉`) and `K` are independent of `N`,
yielding `K`-block fixed-physical-qudit `portRing` adaptive protocols of quantum depth
`2 * ⌈log_d B⌉ * T(N)` and trace-norm error at most `ε(N) → 0`. Source: arXiv:2103.13367,
"Phases of matter" and Supplement, Prop. 2, p. 8. -/
theorem IsBoundedAdaptiveAsymptoticConversion.exists_portRing {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ρ σ : ∀ N, Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ}
    (h : IsBoundedAdaptiveAsymptoticConversion ρ σ) :
    ∃ (B K p : ℕ) (C : ℝ) (ε : ℕ → ℝ),
      1 ≤ Nat.clog d B ∧ B ≤ d ^ Nat.clog d B ∧ 0 ≤ C ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∃ (T : ℕ) (Φ' : _),
        (T : ℝ) ≤ C * (1 + Real.log ((N : ℝ) + 1)) ^ p ∧
        IsPortAdaptiveProtocol N (Nat.clog d B) d (nonPortWires N (2 * Nat.clog d B + 1)) K
          (2 * Nat.clog d B * T) Φ' ∧
        traceNorm
          (Φ' ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst
                (Qudits (Fin N × Fin (2 * Nat.clog d B + 1)) d)))
              ((encodeCircuit (Geometry.ring N)
                (portWireEmbedding N (Nat.clog d B) d)).map KrausGate.ev (ρ N))) -
            (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst
                (Qudits (Fin N × Fin (2 * Nat.clog d B + 1)) d)))
              ((encodeCircuit (Geometry.ring N)
                (portWireEmbedding N (Nat.clog d B) d)).map KrausGate.ev (σ N))) ≤ ε N := by
  obtain ⟨B, K, p, C, ε, hC, hε, hev⟩ := h
  obtain ⟨N₀, ⟨_, _, _, hΦ₀, _⟩, hN₀⟩ := (hev.and (eventually_ge_atTop 2)).exists
  obtain ⟨hk1, hBk⟩ := one_le_clog_and_le_pow_clog hd (hΦ₀.dimension_bounds.1 ⟨0, by omega⟩).2
  set k := Nat.clog d B
  refine ⟨B, K, p, C, ε, hk1, hBk, hC, hε, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 2] with N ⟨T, hT, Φ, hΦ, herr⟩ hN2
  obtain ⟨Φ', hΦ', hm⟩ := IsBoundedAdaptiveProtocol.exists_portRing_of_code (k := k) hN2 hBk hΦ
    (portWireEmbedding N k d) (portWireEmbedding N k d)
    (nonPortWires N (2 * k + 1)) (exists_mem_nonPortWires (by omega))
  refine ⟨T, Φ', hT, hΦ', ?_⟩
  have hact := LinearMap.congr_fun hm (ρ N)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at hact
  rw [hact, reindex_map_encodeCircuit, reindex_map_encodeCircuit, ← Matrix.sub_mul,
    ← Matrix.mul_sub, traceNorm_isometry_sandwich _ _ _
      (basisInclusion_isIsometry _) (basisInclusion_isIsometry _)]
  exact herr

end BoundedAdaptiveAsymptotic

end QuantumCircuit
