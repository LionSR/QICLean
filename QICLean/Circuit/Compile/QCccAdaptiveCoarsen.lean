/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.QCccAdaptiveLOCCBase
public import QICLean.Circuit.Model.QCcc
import QICLean.Circuit.Compile.QCccAdaptiveEquiv
import QICLean.Circuit.Geometry.Subsets
import QICLean.Circuit.Core.Coarsen

/-!
# Depth-zero `QCcc` coarsening and sublist-permutation counting

Shows that every depth-`0` `QCcc` protocol coarsens to a fixed-order sitewise product-LOCC channel
(`IsSiteProductLOCC`) with bounded per-site measurement multiplicity, and proves the combinatorial
sublist-permutation upper bound. Both coarsenings are instances of one: if every cell of cost `0`
lies in one block of a grouping of the sites into `Fin N`, a depth-`0` `QCcc` block, read on the
blocks, is a sitewise product-LOCC channel.

1. **Port-ring coarsening (`isSiteProductLOCC_of_portRing_isQCccProtocol_depthZero`):** every
   `k`-block depth-`0` `IsQCccProtocol` on `Geometry.portRing N W`, conjugated by
   `blockConfigEquiv Prod.fst`, satisfies `IsSiteProductLOCC N seq` with
   `∀ i : Fin N, seq.count i ≤ k * W`.
2. **Ring coarsening (`isSiteProductLOCC_of_ring_isQCccBlock_depthZero`):** every depth-`0`
   `IsQCccBlock` on `Geometry.ring N` satisfies `IsSiteProductLOCC N sites` with `sites.Nodup`.
3. **Sublist counting (`card_sublist_perms_le`):** at most `∏ i, seq.count (data i)` permutations
   of `Fin m` embed as sublists of `seq` along an injective map `data : Fin m ↪ Fin N`.

## Main results

* `QuantumCircuit.isSiteProductLOCC_of_portRing_isQCccProtocol_depthZero`
* `QuantumCircuit.isSiteProductLOCC_of_ring_isQCccBlock_depthZero`
* `QuantumCircuit.card_sublist_perms_le`

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text ("Quantum circuits and LOCC",
  "State transformations with QC and LOCC").
-/

@[expose] public section

open Matrix ManyBody Complex
open scoped BigOperators Kronecker

namespace QuantumCircuit

section Coarsen

/-! ### Depth-zero coarsening onto blocks

Let `f` group the sites of a geometry into `Fin N` so that every cell of cost `0` lies in one block.
A layer of depth `0` then acts on every block by itself, so a depth-`0` `QCcc` block, read on the
blocks, is a sitewise product-LOCC channel. On the port ring the blocks are the sites
`{i} × Fin W`; on the ring, where every cell has positive cost, they are single sites. -/

section Blocks

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S} {N : ℕ}

/-- A linear map of matrices read on the blocks of `f`. -/
private def onBlocks (f : S → Fin N) {X Y : S → Type}
    (Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ) :
    Matrix (Config (blockSystem f X)) (Config (blockSystem f X)) ℂ →ₗ[ℂ]
      Matrix (Config (blockSystem f Y)) (Config (blockSystem f Y)) ℂ :=
  (reindexLinearEquiv ℂ ℂ (blockConfigEquiv f Y).symm (blockConfigEquiv f Y).symm).toLinearMap ∘ₗ
    Φ ∘ₗ (reindexLinearEquiv ℂ ℂ (blockConfigEquiv f X) (blockConfigEquiv f X)).toLinearMap

omit [DecidableEq S] in
private theorem onBlocks_id (f : S → Fin N) (X : S → Type) :
    onBlocks f (LinearMap.id : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] _) = LinearMap.id := by
  ext ρ; simp [onBlocks]

omit [DecidableEq S] in
private theorem onBlocks_comp (f : S → Fin N) {X Y Z : S → Type}
    (Ψ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ)
    (Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ) :
    onBlocks f (Ψ ∘ₗ Φ) = onBlocks f Ψ ∘ₗ onBlocks f Φ := by
  ext ρ; simp [onBlocks]

/-- A layer whose cells are single sites is a product of Kraus families over the sites. -/
private theorem exists_prodChannel_of_singleton {Γ' : Geometry (Fin N)} {X Y : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ' KrausGate X Y) (hL : ∀ b ∈ L.cells, ∃ s, Γ'.cell b = {s})
    (hTP : L.Forall KrausGate.ev KrausFamily.IsTP) :
    ∃ K : ∀ s, KrausFamily (X s) (Y s), (∀ s, (K s).IsTP) ∧
      (Circuit.ofLayer L).map KrausGate.ev = prodChannel K := by
  have hr' (β : L.Block) : ∃ s, L.region β = {s} := match β with
    | .inl b => hL b b.property
    | .inr s => ⟨s.val, rfl⟩
  have hr (s : Fin N) : L.region (L.blockOf s) = {s} := by
    obtain ⟨t, ht⟩ := hr' (L.blockOf s)
    have hs := L.mem_region_blockOf s
    rw [ht] at hs ⊢
    rw [Finset.mem_singleton.mp hs]
  let eB : Fin N ≃ L.Block := Equiv.ofBijective L.blockOf
    ⟨fun s t h ↦ Finset.singleton_injective
        ((hr s).symm.trans ((congrArg L.region h).trans (hr t))),
      fun β ↦ let ⟨s, hs⟩ := hr' β
        ⟨s, L.blockOf_eq_of_mem (hs ▸ Finset.mem_singleton_self s)⟩⟩
  let e (Z : Fin N → Type) (s : Fin N) : Z s ≃ RegionConfig Z (L.region (L.blockOf s)) :=
    letI : Unique {v // v ∈ L.region (L.blockOf s)} :=
      ⟨⟨⟨s, L.mem_region_blockOf s⟩⟩, fun v ↦
        Subtype.ext (Finset.mem_singleton.mp ((hr s).subset v.property))⟩
    (Equiv.piUnique fun v : {v // v ∈ L.region (L.blockOf s)} ↦ Z v).symm
  have he (Z : Fin N → Type) (z : Config Z) (s : Fin N) :
      e Z s (z s) = fun v : {v // v ∈ L.region (L.blockOf s)} ↦ z v :=
    (e Z s).symm.injective ((e Z s).symm_apply_apply _)
  let K₀ (β : L.Block) : KrausFamily (RegionConfig X (L.region β)) (RegionConfig Y (L.region β)) :=
    ⟨L.BlockIndex β, L.blockKraus KrausGate.ev β⟩
  have hK₀ (β : L.Block) : (K₀ β).IsTP := L.blockEffect_eq_one KrausGate.ev hTP β
  let K (s : Fin N) : KrausFamily (X s) (Y s) := (K₀ (L.blockOf s)).reindex (e X s) (e Y s)
  refine ⟨K, fun s ↦ (hK₀ _).reindex _ _, LinearMap.ext fun ρ ↦ ?_⟩
  let φ : L.Index ≃ ∀ s, (K s).Index := L.indexEquiv.trans (Equiv.piCongrLeft' _ eB.symm)
  have hk (i : L.Index) : L.kraus KrausGate.ev i = piKronecker fun s ↦ (K s).op (φ i s) := by
    ext y x
    rw [L.kraus_apply_eq_prod, piKronecker_apply]
    refine (Fintype.prod_equiv eB _ _ fun s ↦ ?_).symm
    change L.blockKraus KrausGate.ev (L.blockOf s) _ (e Y s (y s)) (e X s (x s)) = _
    rw [he, he]
    rfl
  rw [Circuit.map_ofLayer, prodChannel, KrausFamily.map_apply, KrausFamily.map_apply]
  exact Fintype.sum_equiv φ _ _ fun i ↦ by
    change L.kraus KrausGate.ev i * ρ * (L.kraus KrausGate.ev i)ᴴ = _
    rw [hk]

variable {f : S → Fin N} (hf : ∀ b, Γ.cost b = 0 → ∃ i, (Γ.cell b).image f ⊆ {i})

include hf in
/-- A trace-preserving layer of depth `0` is, read on the blocks, a sitewise product channel: its
cells lie in single blocks, so it coarsens to a layer whose cells are single blocks. -/
private theorem isSiteProductLOCC_layer {X Y : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ KrausGate X Y) (hTP : L.Forall KrausGate.ev KrausFamily.IsTP) (hd : L.depth = 0) :
    IsSiteProductLOCC N [] (onBlocks f ((Circuit.ofLayer L).map KrausGate.ev)) := by
  classical
  have hcost : ∀ b ∈ L.cells, Γ.cost b = 0 := by simpa [Layer.depth, Finset.Nonempty] using hd
  let cover (b : Γ.Cell) : (Geometry.subsets (Fin N)).Cell :=
    if h : Γ.cost b = 0 then {(hf b h).choose} else ∅
  have hcover (b : Γ.Cell) (hb : b ∈ L.cells) : cover b = {(hf b (hcost b hb)).choose} :=
    dite_eq_left (hcost b hb)
  obtain ⟨L', hcells, hTP', hmap⟩ := L.exists_coarsen (Γ' := Geometry.subsets (Fin N)) f cover
    (fun b hb ↦ by rw [hcover b hb]; exact (hf b (hcost b hb)).choose_spec)
    (fun b₁ hb₁ b₂ hb₂ hne ↦ by
      rw [hcover b₁ hb₁, hcover b₂ hb₂] at hne ⊢
      exact Finset.disjoint_singleton.mpr fun h ↦ hne (by rw [h]))
  obtain ⟨K, hK, hLK⟩ := exists_prodChannel_of_singleton L' (fun b hb ↦ by
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp (hcells ▸ hb)
    exact ⟨_, hcover b' hb'⟩) (hTP' hTP)
  have h : onBlocks f ((Circuit.ofLayer L).map KrausGate.ev) = LinearMap.id ∘ₗ prodChannel K := by
    rw [LinearMap.id_comp, ← hLK]
    refine LinearMap.ext fun ρ ↦ ?_
    simpa [onBlocks] using (LinearMap.congr_fun hmap (ρ.submatrix (blockConfigEquiv f X).symm
      (blockConfigEquiv f X).symm)).symm
  rw [h]
  exact .onsite K hK .id

include hf in
/-- A trace-preserving layer of depth `0` may precede a product-LOCC channel. -/
private theorem IsSiteProductLOCC.comp_layer {seq : List (Fin N)} {X Y Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsSiteProductLOCC N seq (onBlocks f Φ)) (L : Layer Γ KrausGate X Y)
    (hTP : L.Forall KrausGate.ev KrausFamily.IsTP) (hd : L.depth = 0) :
    IsSiteProductLOCC N seq (onBlocks f (Φ ∘ₗ (Circuit.ofLayer L).map KrausGate.ev)) := by
  rw [onBlocks_comp]
  simpa using (isSiteProductLOCC_layer hf L hTP hd).comp h

include hf in
/-- An unbranched unitary circuit of depth `0` is a sitewise product channel on the blocks. -/
private theorem isSiteProductLOCC_unitary {X Y : S → Type} (u : Circuit Γ KrausGate X Y) :
    ∀ [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)],
    u.Forall KrausGate.ev KrausFamily.IsUnitary → u.IsUnbranched → u.depth = 0 →
    IsSiteProductLOCC N [] (onBlocks f (u.map KrausGate.ev)) := by
  induction u with
  | done X =>
    intro i₁ i₂ i₃ i₄ _ _ _
    cases Subsingleton.elim i₁ i₃; cases Subsingleton.elim i₂ i₄
    rw [Circuit.map_done, onBlocks_id]
    exact .id
  | step L next ih =>
    intro _ _ _ _ hu hub hd
    let i₀ : L.Index := (fun b ↦ (Classical.choice (hu.1.1 b).1).default,
      fun s ↦ (Classical.choice (hu.1.2 s).1).default)
    rw [Circuit.depth_step, Nat.add_eq_zero_iff] at hd
    rw [show next = fun _ ↦ next i₀ from funext fun i ↦ hub.1 i i₀, map_step_const]
    have hd₀ : (next i₀).depth = 0 := Nat.le_zero.mp
      ((Finset.le_sup (f := fun i ↦ (next i).depth) (Finset.mem_univ i₀)).trans_eq hd.2)
    exact (ih i₀ (hu.2 i₀) (hub.2 i₀) hd₀).comp_layer hf L (hu.1.mono fun _ h ↦ h.isTP) hd.1

/-- The measurement of the site `p`, as an instrument on its block. -/
private def blockMeasure (f : S → Fin N) (Y : S → Type) [∀ s, Fintype (Y s)]
    [∀ s, DecidableEq (Y s)] (p : S) :
    KrausFamily (blockSystem f Y (f p)) (blockSystem f Y (f p)) :=
  ⟨Y p, fun y ↦ Matrix.diagonal fun a ↦ if a ⟨p, by simp⟩ = y then 1 else 0⟩

private theorem isTP_blockMeasure (f : S → Fin N) (Y : S → Type) [∀ s, Fintype (Y s)]
    [∀ s, DecidableEq (Y s)] (p : S) : (blockMeasure f Y p).IsTP := by
  change ∑ y : Y p, (Matrix.diagonal _)ᴴ * Matrix.diagonal _ = 1
  simp_rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

include hf in
/-- A sequential site LOCC circuit is, read on the blocks, a product-LOCC channel measuring the
blocks of its sites in turn. -/
private theorem isSiteProductLOCC_sequential {Y : S → Type} [∀ s, Fintype (Y s)]
    [∀ s, DecidableEq (Y s)] {sites : List S} {c : Circuit Γ KrausGate Y Y}
    (hc : IsSequentialSiteLOCC Γ sites c) :
    IsSiteProductLOCC N (sites.map f) (onBlocks f (c.map KrausGate.ev)) := by
  induction hc with
  | nil V hV =>
    exact isSiteProductLOCC_layer hf _ ((forall_onsiteUnitaryLayer hV).mono fun _ h ↦ h.isTP)
      (Layer.depth_ofOnsite _)
  | cons p rest _ _ V hV next _ ih =>
    let e := singleSiteMeasureLayerIndexEquiv (Γ := Γ) (Y := Y) p
    have hmeas : onBlocks f ((Circuit.step (singleSiteMeasureLayer Γ p) next).map KrausGate.ev) =
        ∑ y : Y p, onBlocks f ((next (e.symm y)).map KrausGate.ev) ∘ₗ
          singleKrausMap (placeSingleSite (f p) ((blockMeasure f Y p).op y)) := by
      refine LinearMap.ext fun ρ ↦ ?_
      simp only [onBlocks, LinearMap.comp_apply, LinearMap.sum_apply, Circuit.map_step, map_sum,
        singleKrausMap_apply]
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      have hK : placeSingleSite (f p) ((blockMeasure f Y p).op (e i)) =
          ((singleSiteMeasureLayer Γ p).kraus KrausGate.ev i).submatrix (blockConfigEquiv f Y)
            (blockConfigEquiv f Y) := by
        change placeSingleSite (f p) (Matrix.diagonal _) = _
        rw [singleSiteMeasureLayer_kraus, placeSingleSite_single_eq_diagonal,
          placeSingleSite_diagonal, submatrix_diagonal_equiv]
        rfl
      rw [Equiv.symm_apply_apply, hK]
      simp [← submatrix_mul_equiv _ _ _ (blockConfigEquiv f Y).symm _, submatrix_submatrix]
    rw [map_step_const]
    refine IsSiteProductLOCC.comp_layer hf ?_ _
      ((forall_onsiteUnitaryLayer hV).mono fun _ h ↦ h.isTP) (Layer.depth_ofOnsite _)
    rw [hmeas]
    exact .measure (f p) _ (isTP_blockMeasure f Y p) _ fun y ↦ ih (e.symm y)

include hf in
/-- A depth-`0` `QCcc` block is, read on the blocks, a product-LOCC channel measuring the blocks of
distinct sites. -/
private theorem isSiteProductLOCC_isQCccBlock {D : Finset S} {B : ℕ} {X Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccBlock Γ D B 0 Φ) :
    ∃ sites : List S, sites.Nodup ∧ IsSiteProductLOCC N (sites.map f) (onBlocks f Φ) := by
  obtain ⟨E, F, _, _, _, _, e₀, u, sites, c, _, _, hu, hub, hd, hnd, hlocc, rfl⟩ := h
  refine ⟨sites, hnd, ?_⟩
  have hu' := isSiteProductLOCC_unitary hf u hu hub (Nat.le_zero.mp hd)
  have htr := isSiteProductLOCC_layer hf (qcccTraceLayer Γ Z F) (forall_qcccTraceLayer Z F)
    (Layer.depth_ofOnsite _)
  have h := (hu'.comp (isSiteProductLOCC_sequential hf hlocc)).comp htr
  rw [← onBlocks_comp, ← onBlocks_comp] at h
  simpa [LinearMap.comp_assoc] using h.comp_layer hf (qcccPrepareLayer Γ e₀)
    (forall_qcccPrepareLayer e₀) (Layer.depth_ofOnsite _)

end Blocks

/-- Every `k`-block depth-`0` `IsQCccProtocol` on `Geometry.portRing N W` coarsens to an
`IsSiteProductLOCC N seq` whose site list visits every site at most `k * W` times. -/
theorem isSiteProductLOCC_of_portRing_isQCccProtocol_depthZero
    {N W B_port k : ℕ} [NeZero W] {D : Finset (Fin N × Fin W)}
    {X Z : Fin N × Fin W → Type}
    [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)]
    [∀ p, Fintype (Z p)] [∀ p, DecidableEq (Z p)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccProtocol (Geometry.portRing N W) D B_port k 0 Φ) :
    ∃ seq : List (Fin N), (∀ i : Fin N, seq.count i ≤ k * W) ∧
      IsSiteProductLOCC N seq
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Z).symm).toLinearMap ∘ₗ
          Φ ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X)).toLinearMap) := by
  change ∃ seq : List (Fin N), _ ∧ IsSiteProductLOCC N seq (onBlocks Prod.fst Φ)
  have hf : ∀ b, (Geometry.portRing N W).cost b = 0 →
      ∃ i, ((Geometry.portRing N W).cell b).image Prod.fst ⊆ {i}
    | .inl i, _ => ⟨i, fun j hj ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
        exact (Finset.mem_product.mp hp).1⟩
    | .inr _, h => absurd h one_ne_zero
  generalize hℓ : (0 : ℕ) = ℓ at h
  induction h with
  | zero => exact ⟨[], fun _ ↦ by simp, by rw [onBlocks_id]; exact .id⟩
  | @succ k _ _ _ _ _ _ _ _ _ _ _ _ h₁ _ ih =>
    subst hℓ
    obtain ⟨sites, hnd, hlocc₁⟩ := isSiteProductLOCC_isQCccBlock hf h₁
    obtain ⟨seq₂, hcnt₂, hlocc₂⟩ := ih rfl
    have hcnt₁ (i : Fin N) : (sites.map Prod.fst).count i ≤ W := by
      have hsnd : ((sites.filter fun p ↦ p.1 = i).map Prod.snd).Nodup :=
        (hnd.filter _).map_on fun a ha b hb hab ↦ Prod.ext
          ((of_decide_eq_true (List.mem_filter.mp ha).2).trans
            (of_decide_eq_true (List.mem_filter.mp hb).2).symm) hab
      calc (sites.map Prod.fst).count i = (sites.filter fun p ↦ p.1 = i).length := by
            rw [List.count, List.countP_map, List.countP_eq_length_filter]
            rfl
        _ ≤ W := by simpa using hsnd.length_le_card
    refine ⟨sites.map Prod.fst ++ seq₂, fun i ↦ ?_, ?_⟩
    swap
    · rw [onBlocks_comp]
      exact hlocc₁.comp hlocc₂
    rw [List.count_append, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (hcnt₂ i) (hcnt₁ i)

/-- A relabelling of the local bases is a sitewise product channel. -/
private theorem isSiteProductLOCC_relabel {N : ℕ} {X Y : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (σ : ∀ s, X s ≃ Y s) :
    IsSiteProductLOCC N [] (reindexLinearEquiv ℂ ℂ (Equiv.piCongrRight σ)
      (Equiv.piCongrRight σ)).toLinearMap := by
  let K (s : Fin N) : KrausFamily (X s) (Y s) := KrausFamily.embed (σ s).toEmbedding
  have h : (reindexLinearEquiv ℂ ℂ (Equiv.piCongrRight σ) (Equiv.piCongrRight σ)).toLinearMap =
      LinearMap.id ∘ₗ prodChannel K := by
    refine LinearMap.ext fun ρ ↦ ?_
    refine (reindexAlgEquiv_eq_basisInclusion_mul (Equiv.piCongrRight σ) ρ).trans ?_
    let : Unique (∀ s, (K s).Index) := ⟨⟨fun _ ↦ ()⟩, fun _ ↦ rfl⟩
    rw [LinearMap.id_comp, prodChannel, KrausFamily.map_apply, Fintype.sum_unique]
    change _ = (piKronecker fun s ↦ basisInclusion (σ s).toEmbedding) * ρ *
      (piKronecker fun s ↦ basisInclusion (σ s).toEmbedding)ᴴ
    rw [piKronecker_basisInclusion]
    rfl
  rw [h]
  exact .onsite K (fun s ↦ KrausFamily.isTP_embed (σ s).toEmbedding) .id

/-- Every depth-`0` `IsQCccBlock` on `Geometry.ring N` (for arbitrary `D, B`) satisfies
`IsSiteProductLOCC N sites` with `sites.Nodup`. -/
theorem isSiteProductLOCC_of_ring_isQCccBlock_depthZero {N B : ℕ} {D : Finset (Fin N)}
    {X Z : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccBlock (Geometry.ring N) D B 0 Φ) :
    ∃ sites : List (Fin N), sites.Nodup ∧ IsSiteProductLOCC N sites Φ := by
  obtain ⟨sites, hnd, hlocc⟩ := isSiteProductLOCC_isQCccBlock (f := id)
    (fun b hb ↦ absurd hb (Geometry.ring_cost_pos b).ne') h
  let σ (Y : Fin N → Type) (s : Fin N) : blockSystem id Y s ≃ Y s :=
    letI : Unique {v // v ∈ blockPreimage id {s}} :=
      ⟨⟨⟨s, by simp⟩⟩, fun v ↦ Subtype.ext ((mem_blockPreimage_singleton id).mp v.property)⟩
    Equiv.piUnique fun v : {v // v ∈ blockPreimage id {s}} ↦ Y v
  have hσ (Y : Fin N → Type) : Equiv.piCongrRight (σ Y) = blockConfigEquiv id Y :=
    Equiv.ext fun _ ↦ rfl
  refine ⟨sites, hnd, ?_⟩
  have h := ((isSiteProductLOCC_relabel fun s ↦ (σ X s).symm).comp hlocc).comp
    (isSiteProductLOCC_relabel (σ Z))
  rw [List.map_id, List.nil_append, List.append_nil] at h
  convert h using 1
  refine LinearMap.ext fun ρ ↦ ?_
  change _ = (reindexLinearEquiv ℂ ℂ (blockConfigEquiv id Z) (blockConfigEquiv id Z))
    (onBlocks id Φ (reindexLinearEquiv ℂ ℂ (blockConfigEquiv id X).symm
      (blockConfigEquiv id X).symm ρ))
  simp [onBlocks]

/-! ### Combinatorial sublist counting and factorial bounds -/

private theorem card_filter_get_eq_count {α : Type} [DecidableEq α] (seq : List α) (a : α) :
    (Finset.univ.filter fun k : Fin seq.length ↦ seq[k] = a).card = seq.count a := by
  have h := Multiset.count_map (f := seq.get) Finset.univ.val a
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_count] at h
  rw [h, Finset.card_def, Finset.filter_val]
  simp [eq_comm]

/-- **Sublist-permutation counting bound:** at most `∏ i, seq.count (data i)` permutations of
`Fin m` appear as sublists of `seq` along the injective site embedding `data : Fin m ↪ Fin N`. -/
theorem card_sublist_perms_le {N m : ℕ} (data : Fin m ↪ Fin N) (seq : List (Fin N)) :
    Fintype.card {π : Equiv.Perm (Fin m) //
        List.Sublist ((List.finRange m).map fun j ↦ data (π j)) seq} ≤
      ∏ i : Fin m, seq.count (data i) := by
  let occ (i : Fin m) : Finset (Fin seq.length) :=
    Finset.univ.filter fun k : Fin seq.length ↦ seq[k] = data i
  have hpos_ex : ∀ π : {π : Equiv.Perm (Fin m) //
      List.Sublist ((List.finRange m).map fun j ↦ data (π j)) seq},
      ∃ pos : Fin m → Fin seq.length,
        StrictMono pos ∧ ∀ j : Fin m, seq[pos j] = data (π.val j) := by
    intro ⟨π, hsub⟩
    obtain ⟨pos, heq⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
    have hlen : ((List.finRange m).map fun j ↦ data (π j)).length = m := by simp
    refine ⟨fun j ↦ pos (j.cast hlen.symm), fun a b hab ↦ pos.strictMono hab, fun j ↦ ?_⟩
    exact (heq (j.cast hlen.symm)).symm.trans (by simp)
  choose pos hpos_sm hpos_eq using hpos_ex
  let F : {π : Equiv.Perm (Fin m) //
      List.Sublist ((List.finRange m).map fun j ↦ data (π j)) seq} →
      (∀ i : Fin m, occ i) := fun π i ↦
    ⟨pos π (π.val.symm i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using hpos_eq π (π.val.symm i)⟩⟩
  have hF_inj : Function.Injective F := fun π₁ π₂ h ↦ by
    have hpos_rel : ∀ j : Fin m, pos π₁ j = pos π₂ (π₂.val.symm (π₁.val j)) := fun j ↦ by
      have hi := congrArg Subtype.val (congrFun h (π₁.val j))
      simpa [F] using hi
    let σ : Equiv.Perm (Fin m) := π₁.val.trans π₂.val.symm
    have hσ_sm : StrictMono σ := fun a b hab ↦ (hpos_sm π₂).lt_iff_lt.mp (by
      dsimp only [σ, Equiv.trans_apply]
      rw [← hpos_rel a, ← hpos_rel b]; exact hpos_sm π₁ hab)
    have hσ_id (j : Fin m) : σ j = j := DFunLike.congr_fun (Subsingleton.elim
      (hσ_sm.orderIsoOfSurjective σ σ.surjective) (OrderIso.refl _)) j
    apply Subtype.ext
    exact Equiv.ext fun j ↦ π₂.val.symm.injective ((hσ_id j).trans (by simp))
  calc
    Fintype.card {π : Equiv.Perm (Fin m) //
        List.Sublist ((List.finRange m).map fun j ↦ data (π j)) seq}
      ≤ Fintype.card (∀ i : Fin m, occ i) := Fintype.card_le_of_injective F hF_inj
    _ = ∏ i : Fin m, (occ i).card := by simp [Fintype.card_pi]
    _ = ∏ i : Fin m, seq.count (data i) :=
        Finset.prod_congr rfl fun i _ ↦ card_filter_get_eq_count seq (data i)

theorem pow_lt_factorial_two_mul_sq_add_one {L : ℕ} (hL : 1 ≤ L) :
    L ^ (2 * L ^ 2 + 1) < (2 * L ^ 2 + 1).factorial := by
  have h1 : L ^ (2 * L ^ 2 + 1) ≤ L ^ (2 * L ^ 2 + 2) := Nat.pow_le_pow_right hL (by omega)
  have h2 : L ^ (2 * L ^ 2 + 2) = (L ^ 2) ^ (L ^ 2 + 1) := by
    rw [← pow_mul, show 2 * (L ^ 2 + 1) = 2 * L ^ 2 + 2 by ring]
  have h3 : (L ^ 2) ^ (L ^ 2 + 1) < (L ^ 2 + 1) ^ (L ^ 2 + 1) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  have h4 : (L ^ 2 + 1) ^ (L ^ 2 + 1) ≤ (L ^ 2 + (L ^ 2 + 1)).factorial :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans Nat.factorial_mul_pow_le_factorial
  have h5 : (L ^ 2 + (L ^ 2 + 1)).factorial = (2 * L ^ 2 + 1).factorial := by
    rw [show L ^ 2 + (L ^ 2 + 1) = 2 * L ^ 2 + 1 by ring]
  omega

theorem factorial_le_two_pow_sq (m : ℕ) : m.factorial ≤ 2 ^ (m * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ]
    have hlt : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self (n := m + 1)).le
    calc
      (m + 1) * m.factorial ≤ 2 ^ (m + 1) * 2 ^ (m * m) := Nat.mul_le_mul hlt ih
      _ = 2 ^ ((m + 1) + m * m) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((m + 1) * (m + 1)) := Nat.pow_le_pow_right (by omega) (by linarith)

end Coarsen

end QuantumCircuit
