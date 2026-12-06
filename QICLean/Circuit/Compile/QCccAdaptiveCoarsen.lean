/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Compile.QCccAdaptiveObstruction

/-!
# Depth-zero `QCcc` coarsening and sublist-permutation counting

Shows that every depth-`0` `QCcc` protocol coarsens to a fixed-order sitewise product-LOCC channel
(`IsSiteProductLOCC`) with bounded per-site measurement multiplicity, and proves the combinatorial
sublist-permutation upper bound:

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

open Matrix ManyBody Complex
open scoped BigOperators Kronecker

namespace QuantumCircuit

section Coarsen

/-! ### Depth-zero coarsening on `Geometry.portRing N W` -/

/-- Every depth-`0` TP layer on `Geometry.portRing N W`, conjugated by `blockConfigEquiv Prod.fst`,
is a sitewise product TP channel (`IsSiteProductLOCC N []`). -/
private theorem isSiteProductLOCC_of_portRing_depthZero_layer {N W : ℕ} [NeZero W]
    {X Y : Fin N × Fin W → Type}
    [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)]
    [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)]
    (L : Layer (Geometry.portRing N W) KrausGate X Y)
    (hTP : L.Forall KrausGate.ev KrausFamily.IsTP) (hd : L.depth = 0) :
    IsSiteProductLOCC N []
      ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y).symm).toLinearMap ∘ₗ
        (Circuit.ofLayer L).map KrausGate.ev ∘ₗ
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X)).toLinearMap) := by
  classical
  let cInl (i : Fin N) : (Geometry.portRing N W).Cell := Sum.inl i
  let cInr (j : Fin N) : (Geometry.portRing N W).Cell := Sum.inr j
  have hno_inr : ∀ j : Fin N, cInr j ∉ L.cells := fun j hj ↦ by
    have hne : (L.cells.filter fun b ↦ 0 < (Geometry.portRing N W).cost b).Nonempty :=
      ⟨cInr j, Finset.mem_filter.mpr ⟨hj, by simp [Geometry.portRing, cInr]⟩⟩
    simp [Layer.depth, hne] at hd
  have hfree : ∀ (i : Fin N) (w : Fin W),
      (i, w) ∉ L.cells.biUnion (Geometry.portRing N W).cell ↔ cInl i ∉ L.cells := fun i w ↦ by
    simp only [Finset.mem_biUnion, not_exists, not_and]
    refine ⟨fun h hi ↦ h (cInl i) hi
      (Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, Finset.mem_univ w⟩),
      fun h b hb hmem ↦ ?_⟩
    rcases b with i' | j
    · have hi' : i = i' := Finset.mem_singleton.mp (Finset.mem_product.mp hmem).1
      exact h (hi' ▸ hb)
    · exact hno_inr j hb
  let pw (i : Fin N) (w : Fin W) : {p // p ∈ blockPreimage Prod.fst {i}} :=
    ⟨(i, w), (mem_blockPreimage_singleton Prod.fst).mpr rfl⟩
  let cellEquiv (T : Fin N × Fin W → Type) (i : Fin N) :
      RegionConfig T ((Geometry.portRing N W).cell (cInl i)) ≃ blockSystem Prod.fst T i :=
    { toFun := fun f ⟨⟨j, w⟩, hj⟩ ↦
        f ⟨(j, w), Finset.mem_product.mpr
          ⟨Finset.mem_singleton.mpr ((mem_blockPreimage_singleton Prod.fst).mp hj),
            Finset.mem_univ w⟩⟩
      invFun := fun g ⟨⟨j, w⟩, hmem⟩ ↦
        g ⟨(j, w), (mem_blockPreimage_singleton Prod.fst).mpr
          (Finset.mem_singleton.mp (Finset.mem_product.mp hmem).1)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let K_site : ∀ i : Fin N,
      KrausFamily (blockSystem Prod.fst X i) (blockSystem Prod.fst Y i) := fun i ↦
    if hi : cInl i ∈ L.cells then
      ⟨(L.gate ⟨cInl i, hi⟩).Index,
        fun idx ↦ ((L.gate ⟨cInl i, hi⟩).op idx).submatrix
          (cellEquiv Y i).symm (cellEquiv X i).symm⟩
    else
      ⟨∀ w : Fin W, (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).Index,
        fun f ↦ Matrix.of fun y x ↦ ∏ w : Fin W,
          (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op (f w) (y (pw i w)) (x (pw i w))⟩
  have hK_site : ∀ i : Fin N, (K_site i).IsTP := fun i ↦ by
    dsimp only [K_site]; split_ifs with hi
    · change ∑ idx, _ = 1
      simp_rw [conjTranspose_submatrix, submatrix_mul_equiv (e₂ := (cellEquiv Y i).symm)]
      have hgtp : (L.gate ⟨cInl i, hi⟩).IsTP := hTP.1 ⟨cInl i, hi⟩
      rw [← submatrix_sum, hgtp, submatrix_one_equiv]
    · change ∑ f, _ = 1
      ext x x'
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
        one_apply]
      have hterm : ∀ f : ∀ w : Fin W,
          (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).Index,
          (∑ y : blockSystem Prod.fst Y i,
            star (∏ w : Fin W, (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op (f w)
              (y (pw i w)) (x (pw i w))) *
            ∏ w : Fin W, (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op (f w)
              (y (pw i w)) (x' (pw i w))) =
          ∏ w : Fin W,
            (((L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op (f w))ᴴ *
              (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op (f w))
              (x (pw i w)) (x' (pw i w)) := fun f ↦ by
        let eW : blockSystem Prod.fst Y i ≃ (∀ w : Fin W, Y (i, w)) :=
          { toFun := fun y w ↦ y (pw i w)
            invFun := fun g ⟨⟨j, w⟩, hj⟩ ↦
              cast (by
                have hji : j = i := (mem_blockPreimage_singleton Prod.fst).mp hj
                subst hji; rfl) (g w)
            left_inv := fun y ↦ funext fun ⟨⟨j, w⟩, hj⟩ ↦ by
              have hji : j = i := (mem_blockPreimage_singleton Prod.fst).mp hj
              subst hji; rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.sum_equiv eW _ (fun g ↦ ∏ w : Fin W,
            star ((L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op (f w)
              (g w) (x (pw i w))) *
            (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op (f w)
              (g w) (x' (pw i w)))
          (fun y ↦ by simp [eW, star_prod, ← Finset.prod_mul_distrib])]
        rw [← Fintype.prod_sum fun w g ↦
            star ((L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op (f w) g (x (pw i w))) *
            (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op (f w) g (x' (pw i w))]
        exact Finset.prod_congr rfl fun w _ ↦ by simp [Matrix.mul_apply, conjTranspose_apply]
      simp_rw [hterm]
      rw [← Fintype.prod_sum fun w idx ↦
        (((L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op idx)ᴴ *
          (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op idx)
            (x (pw i w)) (x' (pw i w))]
      have hw : ∀ w : Fin W,
          (∑ idx, (((L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op idx)ᴴ *
            (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op idx)
              (x (pw i w)) (x' (pw i w))) =
          if x (pw i w) = x' (pw i w) then 1 else 0 := fun w ↦ by
        rw [← Matrix.sum_apply, hTP.2 ⟨(i, w), (hfree i w).mpr hi⟩, one_apply]
      simp_rw [hw]
      by_cases hxx' : x = x'
      · subst hxx'; simp
      · rw [ite_eq_right hxx']
        have hex : ∃ w : Fin W, x (pw i w) ≠ x' (pw i w) := by
          by_contra hall; push Not at hall; apply hxx'
          funext ⟨⟨j, w⟩, hj⟩
          have hji : j = i := (mem_blockPreimage_singleton Prod.fst).mp hj
          subst hji; exact hall w
        obtain ⟨w, hwne⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ w) (ite_eq_right hwne)
  have heq : (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y).symm).toLinearMap ∘ₗ
        (Circuit.ofLayer L).map KrausGate.ev ∘ₗ
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X)).toLinearMap =
      LinearMap.id ∘ₗ prodChannel K_site := by
    let eIdx : L.Index ≃ (∀ i : Fin N, (K_site i).Index) :=
      { toFun := fun idx i ↦
          if hi : cInl i ∈ L.cells then
            cast (by dsimp only [K_site]; simp only [hi, ↓reduceDIte]; rfl) (idx.1 ⟨cInl i, hi⟩)
          else
            cast (by dsimp only [K_site]; simp only [hi, ↓reduceDIte])
              fun w ↦ idx.2 ⟨(i, w), (hfree i w).mpr hi⟩
        invFun := fun f ↦
          (fun ⟨b, hb⟩ ↦ match b, hb with
            | Sum.inl i, hi =>
              have hi' : cInl i ∈ L.cells := hi
              cast (by dsimp only [K_site]; simp only [hi', ↓reduceDIte]; rfl) (f i)
            | Sum.inr j, hj => absurd hj (hno_inr j),
           fun ⟨⟨i, w⟩, hu⟩ ↦
            have hi : cInl i ∉ L.cells := (hfree i w).mp hu
            (cast (by dsimp only [K_site]; simp only [hi, ↓reduceDIte]) (f i) :
              ∀ w : Fin W, (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).Index) w)
        left_inv := fun idx ↦ Prod.ext
          (funext fun ⟨b, hb⟩ ↦ by
            rcases b with i | j
            · have hi' : cInl i ∈ L.cells := hb
              simp only [hi', ↓reduceDIte, cast_cast, cast_eq]; rfl
            · exact absurd hb (hno_inr j))
          (funext fun ⟨⟨i, w⟩, hu⟩ ↦ by
            have hi : cInl i ∉ L.cells := (hfree i w).mp hu
            simp only [hi, ↓reduceDIte, cast_cast, cast_eq])
        right_inv := fun f ↦ funext fun i ↦ by
          by_cases hi : cInl i ∈ L.cells
          · simp only [hi, ↓reduceDIte]
            dsimp only [cInl]
            rw [cast_cast, cast_eq]
          · simp only [hi, ↓reduceDIte]
            have h1 : (fun w : Fin W ↦
                (cast (by dsimp only [K_site]; simp only [hi, ↓reduceDIte]) (f i) :
                  ∀ w : Fin W, (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).Index)
                w) = cast (by dsimp only [K_site]; simp only [hi, ↓reduceDIte]) (f i) := rfl
            rw [h1, cast_cast, cast_eq] }
    have hkraus : ∀ idx : L.Index,
        (L.kraus KrausGate.ev idx).submatrix (blockConfigEquiv Prod.fst Y)
          (blockConfigEquiv Prod.fst X) =
        piKronecker fun i ↦ (K_site i).op (eIdx idx i) := fun idx ↦ by
      ext y x
      simp only [submatrix_apply, Layer.kraus_apply, piKronecker_apply]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin N ↦ cInl i ∈ L.cells)]
      congr 1
      · let eC : {b // b ∈ L.cells} ≃
            {i // i ∈ Finset.univ.filter fun i : Fin N ↦ cInl i ∈ L.cells} :=
          { toFun := fun ⟨b, hb⟩ ↦ match b, hb with
              | Sum.inl i, hi => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
              | Sum.inr j, hj => absurd hj (hno_inr j)
            invFun := fun ⟨i, hi⟩ ↦ ⟨cInl i, (Finset.mem_filter.mp hi).2⟩
            left_inv := fun ⟨b, hb⟩ ↦ by
              rcases b with i | j
              · rfl
              · exact absurd hb (hno_inr j)
            right_inv := fun _ ↦ rfl }
        rw [← Finset.prod_coe_sort (Finset.univ.filter _)]
        refine Fintype.prod_equiv eC _ _ fun ⟨b, hb⟩ ↦ ?_
        rcases b with i | j
        · have hb' : cInl i ∈ L.cells := hb
          dsimp only [eC, Equiv.coe_fn_mk]
          have h2 : (K_site i).op (eIdx idx i) (y i) (x i) =
              ((L.gate ⟨cInl i, hb'⟩).op (idx.1 ⟨cInl i, hb'⟩))
                ((cellEquiv Y i).symm (y i)) ((cellEquiv X i).symm (x i)) := by
            have hK : K_site i = ⟨(L.gate ⟨cInl i, hb'⟩).Index,
                fun j ↦ ((L.gate ⟨cInl i, hb'⟩).op j).submatrix
                  (cellEquiv Y i).symm (cellEquiv X i).symm⟩ := dite_eq_left hb'
            have h1 : eIdx idx i =
                cast (congrArg KrausFamily.Index hK.symm) (idx.1 ⟨cInl i, hb'⟩) := dite_eq_left hb'
            rw [h1]; clear h1
            generalize K_site i = K at hK ⊢
            subst hK
            rfl
          rw [h2]
          have hvy : (fun v : (Geometry.portRing N W).cell (cInl i) ↦
              blockConfigEquiv Prod.fst Y y v.1) = (cellEquiv Y i).symm (y i) := by
            funext ⟨⟨j, w⟩, hmem⟩
            have hj : j = i := Finset.mem_singleton.mp (Finset.mem_product.mp hmem).1
            subst hj; rfl
          have hvx : (fun v : (Geometry.portRing N W).cell (cInl i) ↦
              blockConfigEquiv Prod.fst X x v.1) = (cellEquiv X i).symm (x i) := by
            funext ⟨⟨j, w⟩, hmem⟩
            have hj : j = i := Finset.mem_singleton.mp (Finset.mem_product.mp hmem).1
            subst hj; rfl
          rw [hvy, hvx]; rfl
        · exact absurd hb (hno_inr j)
      · let eU : L.Free ≃
            Σ i : {i // i ∈ Finset.univ.filter fun i : Fin N ↦ cInl i ∉ L.cells}, Fin W :=
          { toFun := fun ⟨⟨i, w⟩, hu⟩ ↦
              ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfree i w).mp hu⟩⟩, w⟩
            invFun := fun ⟨⟨i, hi⟩, w⟩ ↦ ⟨(i, w), (hfree i w).mpr (Finset.mem_filter.mp hi).2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        have hunc_site : ∀ i : {i // i ∈ Finset.univ.filter fun i : Fin N ↦ cInl i ∉ L.cells},
            (K_site i.1).op (eIdx idx i.1) (y i.1) (x i.1) =
              ∏ w : Fin W, (L.onsite
                  ⟨(i.1, w), (hfree i.1 w).mpr (Finset.mem_filter.mp i.2).2⟩).op
                (idx.2 ⟨(i.1, w), (hfree i.1 w).mpr (Finset.mem_filter.mp i.2).2⟩)
                (y i.1 (pw i.1 w)) (x i.1 (pw i.1 w)) := fun ⟨i, hi'⟩ ↦ by
          have hi : cInl i ∉ L.cells := (Finset.mem_filter.mp hi').2
          dsimp only
          have hK : K_site i = ⟨∀ w : Fin W, (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).Index,
              fun f ↦ Matrix.of fun y' x' ↦ ∏ w : Fin W,
                (L.onsite ⟨(i, w), (hfree i w).mpr hi⟩).op (f w) (y' (pw i w)) (x' (pw i w))⟩ :=
            dite_eq_right hi
          have h1 : eIdx idx i = cast (congrArg KrausFamily.Index hK.symm)
              (fun w ↦ idx.2 ⟨(i, w), (hfree i w).mpr hi⟩) := dite_eq_right hi
          rw [h1]; clear h1
          generalize K_site i = K at hK ⊢
          subst hK
          rfl
        rw [← Finset.prod_coe_sort (Finset.univ.filter _)]
        simp_rw [hunc_site]
        rw [Fintype.prod_equiv eU _
          (fun p ↦ (L.onsite (eU.symm p)).op (idx.2 (eU.symm p))
            (y p.1.1 (pw p.1.1 p.2)) (x p.1.1 (pw p.1.1 p.2)))
          (fun ⟨⟨i, w⟩, hu⟩ ↦ rfl)]
        exact Fintype.prod_sigma _
    ext ρ y y'
    simp only [LinearMap.comp_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply,
      coe_reindexAlgEquiv, reindex_apply, Circuit.map_ofLayer, KrausFamily.map_apply,
      prodChannel, Matrix.sum_apply, submatrix_apply, Layer.krausFamily]
    refine Fintype.sum_equiv eIdx _ _ fun idx ↦ ?_
    have hk := hkraus idx
    have hmul : (L.kraus KrausGate.ev idx *
          ρ.submatrix (blockConfigEquiv Prod.fst X).symm (blockConfigEquiv Prod.fst X).symm *
          (L.kraus KrausGate.ev idx)ᴴ).submatrix
        (blockConfigEquiv Prod.fst Y) (blockConfigEquiv Prod.fst Y) =
        (piKronecker fun i ↦ (K_site i).op (eIdx idx i)) * ρ *
          (piKronecker fun i ↦ (K_site i).op (eIdx idx i))ᴴ := by
      rw [← submatrix_mul_equiv _ _ _ (blockConfigEquiv Prod.fst X) _,
        ← submatrix_mul_equiv _ _ _ (blockConfigEquiv Prod.fst X) _,
        ← conjTranspose_submatrix, hk]
      simp [submatrix_submatrix]
    simpa [submatrix_apply] using congrFun (congrFun hmul y) y'
  rw [heq]
  exact IsSiteProductLOCC.onsite K_site hK_site IsSiteProductLOCC.id

/-- Every depth-`0` unbranched unitary circuit on `Geometry.portRing N W`, conjugated by
`blockConfigEquiv Prod.fst`, satisfies `IsSiteProductLOCC N []`. -/
private theorem isSiteProductLOCC_of_portRing_depthZero_unitary {N W : ℕ} [NeZero W]
    {X Y : Fin N × Fin W → Type}
    (u : Circuit (Geometry.portRing N W) KrausGate X Y) :
    ∀ [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)]
      [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)],
    u.Forall KrausGate.ev KrausFamily.IsUnitary → u.IsUnbranched → u.depth ≤ 0 →
    IsSiteProductLOCC N []
      ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y).symm).toLinearMap ∘ₗ
        u.map KrausGate.ev ∘ₗ
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X)).toLinearMap) := by
  induction u with
  | done X =>
    intro i1 i2 i3 i4 _ _ _
    cases Subsingleton.elim i1 i3; cases Subsingleton.elim i2 i4
    have hEq : (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X).symm).toLinearMap ∘ₗ
        (Circuit.done X : Circuit (Geometry.portRing N W) KrausGate X X).map KrausGate.ev ∘ₗ
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X)).toLinearMap = LinearMap.id := by
      rw [Circuit.map_done]
      ext ρ; simp
    rw [hEq]; exact IsSiteProductLOCC.id
  | step L next ih =>
    intro _ _ _ _ hU hub hd
    have hL_ne : Nonempty L.Index :=
      ⟨(fun b ↦ (Classical.choice (hU.1.1 b).1).default,
        fun s ↦ (Classical.choice (hU.1.2 s).1).default)⟩
    obtain ⟨idx₀⟩ := hL_ne
    have hconst : next = fun _ ↦ next idx₀ := funext fun idx ↦ hub.1 idx idx₀
    have hd_step := hd
    rw [Circuit.depth_step] at hd_step
    have hL_d : L.depth = 0 := by omega
    have hn_d : (next idx₀).depth ≤ 0 := by
      have hle : (next idx₀).depth ≤ Finset.univ.sup fun i ↦ (next i).depth :=
        Finset.le_sup (f := fun i ↦ (next i).depth) (Finset.mem_univ idx₀)
      omega
    have h1 := isSiteProductLOCC_of_portRing_depthZero_layer L
      ⟨fun b ↦ (hU.1.1 b).isTP, fun s ↦ (hU.1.2 s).isTP⟩ hL_d
    have h2 := ih idx₀ (hU.2 idx₀) (hub.2 idx₀) hn_d
    have hcomp : (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst _).symm).toLinearMap ∘ₗ
          (Circuit.step L next).map KrausGate.ev ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst _)).toLinearMap =
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst _).symm).toLinearMap ∘ₗ
          (next idx₀).map KrausGate.ev ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst _)).toLinearMap) ∘ₗ
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst _).symm).toLinearMap ∘ₗ
          (Circuit.ofLayer L).map KrausGate.ev ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst _)).toLinearMap) := by
      rw [hconst, map_step_const]
      ext ρ; simp [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    rw [hcomp]
    simpa using h1.comp h2

/-- Every `IsSequentialSiteLOCC` circuit on `Geometry.portRing N W` along `sites` coarsens to
`IsSiteProductLOCC N (sites.map Prod.fst)`. -/
private theorem isSiteProductLOCC_of_portRing_sequentialSiteLOCC {N W : ℕ} [NeZero W]
    {Y : Fin N × Fin W → Type} [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)]
    {sites : List (Fin N × Fin W)}
    {c : Circuit (Geometry.portRing N W) KrausGate Y Y}
    (hc : IsSequentialSiteLOCC (Geometry.portRing N W) sites c) :
    IsSiteProductLOCC N (sites.map Prod.fst)
      ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y).symm).toLinearMap ∘ₗ
        c.map KrausGate.ev ∘ₗ
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y)).toLinearMap) := by
  induction hc with
  | nil V hV =>
    exact isSiteProductLOCC_of_portRing_depthZero_layer _
      ((forall_onsiteUnitaryLayer hV).mono fun _ h ↦ h.isTP)
      (by simp [onsiteUnitaryLayer, Layer.depth_ofOnsite])
  | cons p rest _ _ V hV next _ ih =>
    rcases p with ⟨s₀, w₀⟩
    have hV_locc := isSiteProductLOCC_of_portRing_depthZero_layer (onsiteUnitaryLayer _ V)
      ((forall_onsiteUnitaryLayer hV).mono fun _ h ↦ h.isTP)
      (by simp [onsiteUnitaryLayer, Layer.depth_ofOnsite])
    let pw0 : {p // p ∈ blockPreimage Prod.fst {s₀}} :=
      ⟨(s₀, w₀), (mem_blockPreimage_singleton Prod.fst).mpr rfl⟩
    let M : KrausFamily (blockSystem Prod.fst Y s₀) (blockSystem Prod.fst Y s₀) :=
      ⟨Y (s₀, w₀), fun y ↦ Matrix.diagonal fun cfg ↦ if cfg pw0 = y then 1 else 0⟩
    have hM_tp : M.IsTP := by
      change ∑ y : Y (s₀, w₀), (M.op y)ᴴ * M.op y = 1
      ext cfg cfg'
      simp only [M, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.diagonal_apply,
        one_apply]
      by_cases h : cfg = cfg'
      · subst h
        rw [Finset.sum_eq_single (cfg pw0)]
        · rw [Finset.sum_eq_single cfg]
          · simp
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy; exact Finset.sum_eq_zero fun c _ ↦ by
            by_cases hc' : c = cfg
            · subst hc'; simp [hy.symm]
            · simp [hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right h]
        exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun c _ ↦ by
          by_cases h1 : c = cfg
          · subst h1; simp [h]
          · simp [h1]
    let eMeas := singleSiteMeasureLayerIndexEquiv (Γ := Geometry.portRing N W) (Y := Y) (s₀, w₀)
    have hmeas_eq : (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y).symm).toLinearMap ∘ₗ
          (Circuit.step (singleSiteMeasureLayer (Geometry.portRing N W) (s₀, w₀)) next).map
            KrausGate.ev ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y)).toLinearMap =
        ∑ y : Y (s₀, w₀),
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y).symm).toLinearMap ∘ₗ
            (next (eMeas.symm y)).map KrausGate.ev ∘ₗ
            (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y)).toLinearMap) ∘ₗ
          singleKrausMap (placeSingleSite s₀ (M.op y)) := by
      ext ρ z z'
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, AlgEquiv.toLinearMap_apply,
        Circuit.map_step, map_sum, singleKrausMap_apply, Matrix.sum_apply]
      refine Fintype.sum_equiv eMeas _ _ fun idx ↦ ?_
      rw [Equiv.symm_apply_apply]
      have hK : ((singleSiteMeasureLayer (Geometry.portRing N W) (s₀, w₀)).kraus KrausGate.ev idx) =
          placeSingleSite (s₀, w₀) (Matrix.single (eMeas idx) (eMeas idx) (1 : ℂ)) :=
        singleSiteMeasureLayer_kraus _ _
      rw [hK]
      have hconj : placeSingleSite s₀ (M.op (eMeas idx)) =
          (placeSingleSite (s₀, w₀)
            (Matrix.single (eMeas idx) (eMeas idx) (1 : ℂ))).submatrix
            (blockConfigEquiv Prod.fst Y) (blockConfigEquiv Prod.fst Y) := by
        ext a b
        simp only [placeSingleSite, piKronecker_apply, submatrix_apply, M]
        by_cases hab : a = b
        · subst hab
          have h1 : (∏ s : Fin N, (if h : s = s₀ then
                h ▸ Matrix.diagonal fun cfg : blockSystem Prod.fst Y s₀ ↦
                  if cfg pw0 = eMeas idx then (1 : ℂ) else 0
              else 1) (a s) (a s)) =
              if a s₀ pw0 = eMeas idx then 1 else 0 := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀),
              Finset.prod_eq_one fun s hs ↦ by
                simp only [(Finset.mem_erase.mp hs).1, ↓reduceDIte, one_apply_eq],
              mul_one]
            simp only [↓reduceDIte, Matrix.diagonal_apply_eq]
          have h2 : (∏ p : Fin N × Fin W, (if h : p = (s₀, w₀) then
                h ▸ Matrix.single (eMeas idx) (eMeas idx) (1 : ℂ) else 1)
                (blockConfigEquiv Prod.fst Y a p)
                (blockConfigEquiv Prod.fst Y a p)) =
              if a s₀ pw0 = eMeas idx then 1 else 0 := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (s₀, w₀)),
              Finset.prod_eq_one fun p hp ↦ by
                simp only [(Finset.mem_erase.mp hp).1, ↓reduceDIte, one_apply_eq],
              mul_one]
            simp [Matrix.single_apply, blockConfigEquiv_apply, pw0, eq_comm]
          rw [h1, h2]
        · obtain ⟨s, hs⟩ := Function.ne_iff.mp hab
          have h1 : (∏ t : Fin N, (if h : t = s₀ then
                h ▸ Matrix.diagonal fun cfg : blockSystem Prod.fst Y s₀ ↦
                  if cfg pw0 = eMeas idx then (1 : ℂ) else 0
              else 1) (a t) (b t)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
            by_cases hs0 : s = s₀
            · subst hs0; simp only [↓reduceDIte, Matrix.diagonal_apply_ne _ hs]
            · simp only [hs0, ↓reduceDIte, one_apply_ne hs]
          have h2 : (∏ p : Fin N × Fin W, (if h : p = (s₀, w₀) then
                h ▸ Matrix.single (eMeas idx) (eMeas idx) (1 : ℂ) else 1)
                (blockConfigEquiv Prod.fst Y a p)
                (blockConfigEquiv Prod.fst Y b p)) = 0 := by
            have hne_cfg : blockConfigEquiv Prod.fst Y a ≠ blockConfigEquiv Prod.fst Y b :=
              fun h ↦ hab ((blockConfigEquiv _ _).injective h)
            obtain ⟨p, hp⟩ := Function.ne_iff.mp hne_cfg
            refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
            by_cases hp0 : p = (s₀, w₀)
            · subst hp0
              simp only [↓reduceDIte, Matrix.single_apply]
              exact ite_eq_right fun ⟨h1', h2'⟩ ↦ hp (h1'.symm.trans h2')
            · simp only [hp0, ↓reduceDIte, one_apply_ne hp]
          rw [h1, h2]
      have harg : (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y))
            (placeSingleSite s₀ (M.op (eMeas idx)) * ρ * (placeSingleSite s₀ (M.op (eMeas idx)))ᴴ) =
          placeSingleSite (s₀, w₀) (Matrix.single (eMeas idx) (eMeas idx) (1 : ℂ)) *
            (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y)) ρ *
            (placeSingleSite (s₀, w₀) (Matrix.single (eMeas idx) (eMeas idx) (1 : ℂ)))ᴴ := by
        simp only [hconj, coe_reindexAlgEquiv, reindex_apply]
        rw [← submatrix_mul_equiv _ _ _ (blockConfigEquiv Prod.fst Y).symm _,
          ← submatrix_mul_equiv _ _ _ (blockConfigEquiv Prod.fst Y).symm _,
          conjTranspose_submatrix]
        simp [submatrix_submatrix]
      rw [← harg]
    have hstep_locc : IsSiteProductLOCC N (s₀ :: rest.map Prod.fst)
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y).symm).toLinearMap ∘ₗ
          (Circuit.step (singleSiteMeasureLayer (Geometry.portRing N W) (s₀, w₀)) next).map
            KrausGate.ev ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y)).toLinearMap) := by
      rw [hmeas_eq]
      exact IsSiteProductLOCC.measure s₀ M hM_tp _ fun y ↦ ih (eMeas.symm y)
    have hcomp_eq : (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y).symm).toLinearMap ∘ₗ
          (Circuit.step (onsiteUnitaryLayer (Geometry.portRing N W) V)
            (fun _ ↦ Circuit.step (singleSiteMeasureLayer (Geometry.portRing N W) (s₀, w₀))
              next)).map KrausGate.ev ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y)).toLinearMap =
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y).symm).toLinearMap ∘ₗ
          (Circuit.step (singleSiteMeasureLayer (Geometry.portRing N W) (s₀, w₀)) next).map
            KrausGate.ev ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y)).toLinearMap) ∘ₗ
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y).symm).toLinearMap ∘ₗ
          (Circuit.ofLayer (onsiteUnitaryLayer (Geometry.portRing N W) V)).map KrausGate.ev ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y)).toLinearMap) := by
      rw [map_step_const]; ext ρ; simp [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    rw [hcomp_eq]
    simpa using hV_locc.comp hstep_locc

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
  generalize hℓ : (0 : ℕ) = ℓ at h
  induction h with
  | @zero X₀ _ _ =>
    refine ⟨[], fun _ ↦ by simp, ?_⟩
    have hEq : (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X₀).symm).toLinearMap ∘ₗ
        LinearMap.id ∘ₗ (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X₀)).toLinearMap =
        LinearMap.id := by ext ρ; simp
    rw [hEq]; exact IsSiteProductLOCC.id
  | @succ k' ℓ X₁ Y₁ Z₁ _ _ _ _ _ _ Φ₁ Φ₂ h₁ h₂ ih =>
    subst hℓ
    obtain ⟨E, F, _, _, _, _, e₀, u, sites, c, _, _, hu, hub, hd, hnd, hlocc, rfl⟩ := h₁
    have hprep := isSiteProductLOCC_of_portRing_depthZero_layer
      (qcccPrepareLayer (Geometry.portRing N W) (X := X₁) e₀)
      (forall_qcccPrepareLayer (X := X₁) e₀)
      (by simp [qcccPrepareLayer, Layer.depth_ofOnsite])
    have hu_locc := isSiteProductLOCC_of_portRing_depthZero_unitary u hu hub hd
    have hc_locc := isSiteProductLOCC_of_portRing_sequentialSiteLOCC hlocc
    have htr := isSiteProductLOCC_of_portRing_depthZero_layer
      (qcccTraceLayer (Geometry.portRing N W) Y₁ F) (forall_qcccTraceLayer Y₁ F)
      (by simp [qcccTraceLayer, Layer.depth_ofOnsite])
    obtain ⟨seq₂, hcnt₂, hlocc₂⟩ := ih rfl
    have hblock_eq : (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y₁).symm).toLinearMap ∘ₗ
          ((Circuit.ofLayer (qcccTraceLayer (Geometry.portRing N W) Y₁ F)).map KrausGate.ev ∘ₗ
            c.map KrausGate.ev ∘ₗ u.map KrausGate.ev ∘ₗ
            (Circuit.ofLayer (qcccPrepareLayer (Geometry.portRing N W) e₀)).map KrausGate.ev) ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X₁)).toLinearMap =
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y₁).symm).toLinearMap ∘ₗ
            (Circuit.ofLayer (qcccTraceLayer (Geometry.portRing N W) Y₁ F)).map KrausGate.ev ∘ₗ
            (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst _)).toLinearMap) ∘ₗ
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst _).symm).toLinearMap ∘ₗ
            c.map KrausGate.ev ∘ₗ
            (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst _)).toLinearMap) ∘ₗ
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst _).symm).toLinearMap ∘ₗ
            u.map KrausGate.ev ∘ₗ
            (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst _)).toLinearMap) ∘ₗ
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst _).symm).toLinearMap ∘ₗ
            (Circuit.ofLayer (qcccPrepareLayer (Geometry.portRing N W) e₀)).map KrausGate.ev ∘ₗ
            (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X₁)).toLinearMap) := by
      ext ρ; simp [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    have hblock : IsSiteProductLOCC N (sites.map Prod.fst)
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y₁).symm).toLinearMap ∘ₗ
          ((Circuit.ofLayer (qcccTraceLayer (Geometry.portRing N W) Y₁ F)).map KrausGate.ev ∘ₗ
            c.map KrausGate.ev ∘ₗ u.map KrausGate.ev ∘ₗ
            (Circuit.ofLayer (qcccPrepareLayer (Geometry.portRing N W) e₀)).map KrausGate.ev) ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X₁)).toLinearMap) := by
      rw [hblock_eq]
      simpa using ((hprep.comp hu_locc).comp hc_locc).comp htr
    have hcnt₁ : ∀ i : Fin N, (sites.map Prod.fst).count i ≤ W := fun i ↦ by
      have hflt : ∀ l : List (Fin N × Fin W),
          (l.map Prod.fst).count i = (l.filter fun p ↦ p.1 = i).length := fun l ↦ by
        induction l with
        | nil => simp
        | cons p ps ihs =>
          simp only [List.map_cons, List.count_cons, List.filter_cons]
          by_cases hpi : p.1 = i <;> simp [hpi, ihs]
      rw [hflt sites, ← List.length_map (f := Prod.snd)]
      have hnd_snd : ((sites.filter fun p ↦ p.1 = i).map Prod.snd).Nodup :=
        (hnd.filter _).map_on fun a ha b hb hab ↦ by
          have ha' := (List.mem_filter.mp ha).2
          have hb' := (List.mem_filter.mp hb).2
          exact Prod.ext ((of_decide_eq_true ha').trans (of_decide_eq_true hb').symm) hab
      simpa [Fintype.card_fin] using hnd_snd.length_le_card
    refine ⟨sites.map Prod.fst ++ seq₂, fun i ↦ ?_, ?_⟩
    · rw [List.count_append]
      calc (sites.map Prod.fst).count i + seq₂.count i
          ≤ W + k' * W := Nat.add_le_add (hcnt₁ i) (hcnt₂ i)
        _ = (k' + 1) * W := by ring
    · let Φ_blk :=
        (Circuit.ofLayer (qcccTraceLayer (Geometry.portRing N W) Y₁ F)).map KrausGate.ev ∘ₗ
          c.map KrausGate.ev ∘ₗ u.map KrausGate.ev ∘ₗ
          (Circuit.ofLayer (qcccPrepareLayer (Geometry.portRing N W) (X := X₁) e₀)).map KrausGate.ev
      have htot_eq : (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Z₁).symm).toLinearMap ∘ₗ
            (Φ₂ ∘ₗ Φ_blk) ∘ₗ (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X₁)).toLinearMap =
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Z₁).symm).toLinearMap ∘ₗ Φ₂ ∘ₗ
            (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y₁)).toLinearMap) ∘ₗ
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst Y₁).symm).toLinearMap ∘ₗ Φ_blk ∘ₗ
            (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst X₁)).toLinearMap) := by
        ext ρ; simp [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
      rw [htot_eq]
      exact hblock.comp hlocc₂

/-! ### Depth-zero coarsening on `Geometry.ring N` -/

private theorem isSiteProductLOCC_of_ring_depthZero_layer {N : ℕ}
    {X Y : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer (Geometry.ring N) KrausGate X Y)
    (hTP : L.Forall KrausGate.ev KrausFamily.IsTP) (hd : L.depth = 0) :
    IsSiteProductLOCC N [] ((Circuit.ofLayer L).map KrausGate.ev) := by
  have hcells : L.cells = ∅ := by simpa [Layer.depth] using hd
  have hno : ∀ b : L.cells, False := fun ⟨b, hb⟩ ↦ by
    rw [hcells] at hb; exact Finset.notMem_empty b hb
  have hfree : ∀ s : Fin N, s ∉ L.cells.biUnion (Geometry.ring N).cell := fun s ↦ by simp [hcells]
  let K : ∀ s : Fin N, KrausFamily (X s) (Y s) := fun s ↦ L.onsite ⟨s, hfree s⟩
  have heq : (Circuit.ofLayer L).map KrausGate.ev = LinearMap.id ∘ₗ prodChannel K := by
    let eIdx : L.Index ≃ (∀ s : Fin N, (K s).Index) :=
      { toFun := fun idx s ↦ idx.2 ⟨s, hfree s⟩
        invFun := fun f ↦ (fun b ↦ (hno b).elim, fun s ↦ f s.1)
        left_inv := fun idx ↦ Prod.ext (funext fun b ↦ (hno b).elim) (funext fun _ ↦ rfl)
        right_inv := fun _ ↦ rfl }
    ext ρ y y'
    simp only [Circuit.map_ofLayer, KrausFamily.map_apply, LinearMap.comp_apply,
      LinearMap.id_apply, prodChannel, Matrix.sum_apply, Layer.krausFamily]
    refine Fintype.sum_equiv eIdx _ _ fun idx ↦ ?_
    have hk : L.kraus KrausGate.ev idx = piKronecker fun s ↦ (K s).op (eIdx idx s) := by
      ext a b
      simp only [Layer.kraus_apply, piKronecker_apply, K, eIdx]
      have h1 : (∏ c : L.cells,
          KrausGate.ev (L.gate c) (idx.1 c) (fun v ↦ a v.1) (fun v ↦ b v.1)) = 1 :=
        Finset.prod_eq_one fun c _ ↦ (hno c).elim
      rw [h1, one_mul]
      let eS : L.Free ≃ Fin N :=
        { toFun := Subtype.val, invFun := fun s ↦ ⟨s, hfree s⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact Fintype.prod_equiv eS _ _ fun _ ↦ rfl
    rw [hk]
  rw [heq]
  exact IsSiteProductLOCC.onsite K (fun s ↦ hTP.2 ⟨s, hfree s⟩) IsSiteProductLOCC.id

private theorem isSiteProductLOCC_of_ring_depthZero_unitary {N : ℕ}
    {X Y : Fin N → Type} (u : Circuit (Geometry.ring N) KrausGate X Y) :
    ∀ [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
      [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)],
    u.Forall KrausGate.ev KrausFamily.IsUnitary → u.IsUnbranched → u.depth ≤ 0 →
    IsSiteProductLOCC N [] (u.map KrausGate.ev) := by
  induction u with
  | done X =>
    intro i1 i2 i3 i4 _ _ _
    cases Subsingleton.elim i1 i3; cases Subsingleton.elim i2 i4
    rw [Circuit.map_done]; exact IsSiteProductLOCC.id
  | step L next ih =>
    intro _ _ _ _ hu hub hd
    obtain ⟨idx₀⟩ : Nonempty L.Index :=
      ⟨(fun b ↦ (Classical.choice (hu.1.1 b).1).default,
        fun s ↦ (Classical.choice (hu.1.2 s).1).default)⟩
    have hconst : next = fun _ ↦ next idx₀ := funext fun idx ↦ hub.1 idx idx₀
    have hd_step := hd; rw [Circuit.depth_step] at hd_step
    have hL_d : L.depth = 0 := by omega
    have hn_d : (next idx₀).depth ≤ 0 := by
      have hle : (next idx₀).depth ≤ Finset.univ.sup fun i ↦ (next i).depth :=
        Finset.le_sup (f := fun i ↦ (next i).depth) (Finset.mem_univ idx₀)
      omega
    have h1 := isSiteProductLOCC_of_ring_depthZero_layer L
      ⟨fun b ↦ (hu.1.1 b).isTP, fun s ↦ (hu.1.2 s).isTP⟩ hL_d
    have h2 := ih idx₀ (hu.2 idx₀) (hub.2 idx₀) hn_d
    rw [hconst, map_step_const]
    simpa using h1.comp h2

/-- Every depth-`0` `IsQCccBlock` on `Geometry.ring N` (for arbitrary `D, B`) satisfies
`IsSiteProductLOCC N sites` with `sites.Nodup`. -/
theorem isSiteProductLOCC_of_ring_isQCccBlock_depthZero {N B : ℕ} {D : Finset (Fin N)}
    {X Z : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsQCccBlock (Geometry.ring N) D B 0 Φ) :
    ∃ sites : List (Fin N), sites.Nodup ∧ IsSiteProductLOCC N sites Φ := by
  obtain ⟨E, F, _, _, _, _, e₀, u, sites, c, _, _, hu, hub, hd, hnd, hlocc, rfl⟩ := h
  have hprep := isSiteProductLOCC_of_ring_depthZero_layer
    (qcccPrepareLayer (Geometry.ring N) (X := X) e₀) (forall_qcccPrepareLayer (X := X) e₀)
    (by simp [qcccPrepareLayer, Layer.depth_ofOnsite])
  have hu_locc := isSiteProductLOCC_of_ring_depthZero_unitary u hu hub hd
  have hc_locc : IsSiteProductLOCC N sites (c.map KrausGate.ev) := by
    induction hlocc with
    | nil V hV =>
      exact isSiteProductLOCC_of_ring_depthZero_layer _
        ((forall_onsiteUnitaryLayer hV).mono fun _ h ↦ h.isTP)
        (by simp [onsiteUnitaryLayer, Layer.depth_ofOnsite])
    | cons s₀ rest _ hrest V hV next _ ih =>
      have hV_locc := isSiteProductLOCC_of_ring_depthZero_layer (onsiteUnitaryLayer _ V)
        ((forall_onsiteUnitaryLayer hV).mono fun _ h ↦ h.isTP)
        (by simp [onsiteUnitaryLayer, Layer.depth_ofOnsite])
      let eMeas := singleSiteMeasureLayerIndexEquiv (Γ := Geometry.ring N)
        (Y := fun s ↦ Z s × F s) s₀
      have hmeas_eq : (Circuit.step (singleSiteMeasureLayer (Geometry.ring N) s₀) next).map
            KrausGate.ev =
          ∑ y : Z s₀ × F s₀, (next (eMeas.symm y)).map KrausGate.ev ∘ₗ
            singleKrausMap (placeSingleSite s₀ (Matrix.single y y (1 : ℂ))) := by
        ext ρ z z'
        simp only [Circuit.map_step, LinearMap.sum_apply, LinearMap.comp_apply,
          singleKrausMap_apply, Matrix.sum_apply]
        refine Fintype.sum_equiv eMeas _ _ fun idx ↦ ?_
        rw [Equiv.symm_apply_apply, singleSiteMeasureLayer_kraus]
      have hstep : IsSiteProductLOCC N (s₀ :: rest)
          ((Circuit.step (singleSiteMeasureLayer (Geometry.ring N) s₀) next).map KrausGate.ev) := by
        rw [hmeas_eq]
        have hM_tp : (KrausFamily.measure (Z s₀ × F s₀)).IsTP := by
          rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
          simp only [KrausFamily.measure, conjTranspose_single, star_one, single_mul_single_same,
            mul_one]
          exact sum_single_one
        exact IsSiteProductLOCC.measure s₀ (KrausFamily.measure (Z s₀ × F s₀))
          hM_tp _ fun y ↦ ih (eMeas.symm y) hrest
      rw [map_step_const]
      simpa using hV_locc.comp hstep
  have htr := isSiteProductLOCC_of_ring_depthZero_layer
    (qcccTraceLayer (Geometry.ring N) Z F) (forall_qcccTraceLayer Z F)
    (by simp [qcccTraceLayer, Layer.depth_ofOnsite])
  refine ⟨sites, hnd, ?_⟩
  simpa [LinearMap.comp_assoc] using ((hprep.comp hu_locc).comp hc_locc).comp htr

/-! ### Combinatorial sublist counting and factorial bounds -/

private theorem exists_strictMono_of_sublist {α : Type} {l seq : List α} (h : List.Sublist l seq) :
    ∃ pos : Fin l.length → Fin seq.length,
      StrictMono pos ∧ ∀ j : Fin l.length, seq[pos j] = l[j] := by
  induction h with
  | slnil => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨pos, hsm, heq⟩ := ih
    refine ⟨fun j ↦ (pos j).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hsm hij), fun j ↦ ?_⟩
    simpa using heq j
  | @cons_cons a l₁ l₂ _ ih =>
    obtain ⟨pos, hsm, heq⟩ := ih
    refine ⟨Fin.cases 0 (fun j ↦ (pos j).succ), ?_, ?_⟩
    · intro i j hij
      refine Fin.cases (fun j hij ↦ ?_) (fun i' j hij ↦ ?_) i j hij
      · refine Fin.cases (fun hij ↦ absurd hij (lt_irrefl _)) (fun j' _ ↦ Fin.succ_pos _) j hij
      · refine Fin.cases (fun hij ↦ absurd hij (Fin.not_lt_zero _))
          (fun j' hij ↦ Fin.succ_lt_succ_iff.mpr (hsm (Fin.succ_lt_succ_iff.mp hij))) j hij
    · intro j
      refine Fin.cases rfl (fun j' ↦ by simpa using heq j') j

private theorem card_filter_get_eq_count {α : Type} [DecidableEq α] (seq : List α) (a : α) :
    (Finset.univ.filter fun k : Fin seq.length ↦ seq[k] = a).card = seq.count a := by
  induction seq with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons]
    let s := Finset.univ.filter fun k : Fin (x :: xs).length ↦ (x :: xs)[k] = a
    have hsplit : s = (if x = a then {(0 : Fin (x :: xs).length)} else ∅) ∪
        (Finset.univ.filter fun k : Fin xs.length ↦ xs[k] = a).map
          ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext k; refine Fin.cases ?_ (fun k' ↦ ?_) k
      · by_cases hxa : x = a <;> simp [s, hxa]
      · by_cases hxa : x = a <;> simp [s, hxa]
    have hdisj : Disjoint (if x = a then {(0 : Fin (x :: xs).length)} else ∅)
        ((Finset.univ.filter fun k : Fin xs.length ↦ xs[k] = a).map
          ⟨Fin.succ, Fin.succ_injective _⟩) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      obtain ⟨k', -, rfl⟩ := Finset.mem_map.mp hk2
      split_ifs at hk1 <;> simp at hk1
    rw [show (Finset.univ.filter fun k : Fin (x :: xs).length ↦ (x :: xs)[k] = a) = s from rfl,
      hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, ih]
    by_cases hxa : x = a <;> simp [hxa, add_comm]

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
      ∃ pos : Fin m → Fin seq.length, StrictMono pos ∧ ∀ j : Fin m, seq[pos j] = data (π.1 j) := by
    intro ⟨π, hsub⟩
    obtain ⟨pos, hsm, heq⟩ := exists_strictMono_of_sublist hsub
    have hlen : ((List.finRange m).map fun j ↦ data (π j)).length = m := by simp
    refine ⟨fun j ↦ pos (j.cast hlen.symm), fun a b hab ↦ hsm hab, fun j ↦ ?_⟩
    rw [heq (j.cast hlen.symm)]
    simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map, List.getElem_finRange]
    rfl
  choose pos hpos_sm hpos_eq using hpos_ex
  let F : {π : Equiv.Perm (Fin m) //
      List.Sublist ((List.finRange m).map fun j ↦ data (π j)) seq} →
      (∀ i : Fin m, occ i) := fun π i ↦
    ⟨pos π (π.1.symm i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using hpos_eq π (π.1.symm i)⟩⟩
  have hF_inj : Function.Injective F := fun π₁ π₂ h ↦ by
    have hpos_rel : ∀ j : Fin m, pos π₁ j = pos π₂ (π₂.1.symm (π₁.1 j)) := fun j ↦ by
      have hi := congrArg Subtype.val (congrFun h (π₁.1 j))
      simpa [F] using hi
    let σ : Equiv.Perm (Fin m) := π₁.1.trans π₂.1.symm
    have hσ_sm : StrictMono σ := fun a b hab ↦ (hpos_sm π₂).lt_iff_lt.mp (by
      dsimp only [σ, Equiv.trans_apply]
      rw [← hpos_rel a, ← hpos_rel b]; exact hpos_sm π₁ hab)
    have hσ_id : σ = Equiv.refl _ := by
      ext j
      have hge : ∀ k : ℕ, ∀ x : Fin m, x.1 = k → (σ x).1 = x.1 := fun k ↦ by
        induction k using Nat.strong_induction_on with
        | _ k ihk =>
          intro x hxk
          have hle1 : x.1 ≤ (σ x).1 := by
            by_contra hlt; push Not at hlt
            have hlt' : σ x < x := hlt
            have h1 := ihk (σ x).1 (by omega) (σ x) rfl
            exact (hσ_sm.injective.ne hlt'.ne) (Fin.ext h1)
          have hle2 : (σ x).1 ≤ x.1 := by
            by_contra hlt; push Not at hlt
            let y := σ.symm x
            have hy_ne : y ≠ x := fun hy ↦ by
              have : σ x = x := by simpa [y] using congrArg σ hy.symm
              omega
            have hy_lt : y < x := by
              by_contra hge'; push Not at hge'
              have : x < y := lt_of_le_of_ne hge' hy_ne.symm
              have := hσ_sm this
              simp only [y, Equiv.apply_symm_apply] at this
              exact lt_asymm hlt this
            have h1 := ihk y.1 (by omega) y rfl
            simp only [y, Equiv.apply_symm_apply] at h1
            exact hy_lt.ne (Fin.ext h1.symm)
          omega
      exact hge j.1 j rfl
    apply Subtype.ext
    exact Equiv.ext fun j ↦ by
      have h1 := congrFun (congrArg DFunLike.coe hσ_id) j
      exact π₂.1.symm.injective (by simpa [σ] using h1)
  calc
    Fintype.card {π : Equiv.Perm (Fin m) //
        List.Sublist ((List.finRange m).map fun j ↦ data (π j)) seq}
      ≤ Fintype.card (∀ i : Fin m, occ i) := Fintype.card_le_of_injective F hF_inj
    _ = ∏ i : Fin m, (occ i).card := by simp [Fintype.card_pi]
    _ = ∏ i : Fin m, seq.count (data i) :=
        Finset.prod_congr rfl fun i _ ↦ card_filter_get_eq_count seq (data i)

private theorem pow_le_factorial_add (a b : ℕ) : (a + 1) ^ b ≤ (a + b).factorial := by
  induction b with
  | zero => exact Nat.succ_le_of_lt (Nat.factorial_pos a)
  | succ b ih =>
    rw [pow_succ, ← Nat.add_assoc, Nat.factorial_succ, mul_comm ((a + 1) ^ b)]
    exact Nat.mul_le_mul (by omega) ih

theorem pow_lt_factorial_two_mul_sq_add_one {L : ℕ} (hL : 1 ≤ L) :
    L ^ (2 * L ^ 2 + 1) < (2 * L ^ 2 + 1).factorial := by
  have h1 : L ^ (2 * L ^ 2 + 1) ≤ L ^ (2 * L ^ 2 + 2) := Nat.pow_le_pow_right hL (by omega)
  have h2 : L ^ (2 * L ^ 2 + 2) = (L ^ 2) ^ (L ^ 2 + 1) := by
    rw [← pow_mul, show 2 * (L ^ 2 + 1) = 2 * L ^ 2 + 2 by ring]
  have h3 : (L ^ 2) ^ (L ^ 2 + 1) < (L ^ 2 + 1) ^ (L ^ 2 + 1) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  have h4 : (L ^ 2 + 1) ^ (L ^ 2 + 1) ≤ (L ^ 2 + (L ^ 2 + 1)).factorial :=
    pow_le_factorial_add (L ^ 2) (L ^ 2 + 1)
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
      _ ≤ 2 ^ ((m + 1) * (m + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)

end Coarsen

end QuantumCircuit
