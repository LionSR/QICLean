/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Geometry.Port
public import QICLean.Circuit.Geometry.Ring
public import QICLean.Circuit.Model.Protocol
public import QICLean.ManyBody.Sites.CutMatrix
import QICLean.Circuit.Compile.PortEntanglementBound
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Circuit.Model.Channel
import QICLean.ManyBody.Sites.SystemUpdate

/-!
# Separation between unrestricted enlarged-site protocols and fixed-port circuits

An enlarged-site protocol of depth `1` on `Geometry.ring N` (`N ≥ 2`) can prepare a maximally
entangled pair of arbitrary Schmidt rank `m` across site `0` by placing a basis of size `m` on
sites `0` and `1` (`exists_depth_one_ring_protocol_schmidtRank`). By the physical-port
entanglement-capacity bound (`Circuit.cutSchmidtRank_portRing_le`), any circuit on
`Geometry.portRing N W` whose port wires `(i, 0)` lie outside `D` and have dimension at most `d`
must satisfy `m ≤ d ^ (4 * c.depth)` to transform a product input into an isometrically encoded
copy of that state alongside any nonzero environment `η`, regardless of how large the onsite
memory wires and ancillas on `D` are (`portRing_depth_lower_bound_of_product_input`).

Taking `m = d ^ (4 * T) + 1` proves that no uniform physical-port depth bound `T` can simulate
all depth-`1` enlarged-site protocols without first imposing a uniform bound `B` on intermediate
local dimensions quantified before the chain length `N`
(`not_exists_uniform_portRing_depth_bound`).

## Main definitions

* `QuantumCircuit.bellOutputBasis` — output basis placing `Fin m` on sites `0` and `1` and
  `Unit` elsewhere.

## Main results

* `QuantumCircuit.exists_depth_one_ring_protocol_schmidtRank` — depth-`1` enlarged-site ring
  protocols achieve arbitrary Schmidt rank `m`.
* `QuantumCircuit.portRing_depth_lower_bound_of_product_input` — lower bound `m ≤ d ^ (4 * T)`
  for fixed-port realization of a state of Schmidt rank `m`.
* `QuantumCircuit.not_exists_uniform_portRing_depth_bound` — no uniform physical-port depth bound
  exists without bounding local dimensions before `N`.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, Supplement, Proposition 2, pp. 7–8.
-/

@[expose] public section

open Matrix ManyBody

namespace QuantumCircuit

/-- Output basis for the depth-`1` maximally entangled pair on sites `0` and `1`: `Fin m` on
sites `0` and `1` and `Unit` on every other site. -/
def bellOutputBasis (N m : ℕ) (i : Fin N) : Type :=
  if i.val = 0 ∨ i.val = 1 then Fin m else Unit

instance instFintypeBellOutputBasis (N m : ℕ) (i : Fin N) : Fintype (bellOutputBasis N m i) := by
  unfold bellOutputBasis
  split_ifs <;> infer_instance

instance instDecidableEqBellOutputBasis (N m : ℕ) (i : Fin N) :
    DecidableEq (bellOutputBasis N m i) := by
  unfold bellOutputBasis
  split_ifs <;> infer_instance

section BellLayer
variable {N m : ℕ}

/-- On the sites `0` and `1` the output basis is `Fin m`. -/
private def bellSiteEquiv {i : Fin N} (h : i.val = 0 ∨ i.val = 1) : bellOutputBasis N m i ≃ Fin m :=
  Equiv.cast (ite_eq_left h)

/-- On the sites other than `0` and `1` the output basis has one element. -/
private theorem nonempty_unique_bellOutputBasis {i : Fin N} (h : ¬(i.val = 0 ∨ i.val = 1)) :
    Nonempty (Unique (bellOutputBasis N m i)) :=
  ⟨(Equiv.cast (ite_eq_right h) : bellOutputBasis N m i ≃ Unit).unique⟩

/-- The output configurations of the region `{0, 1}` are pairs of elements of `Fin m`. -/
private def bellPairEquiv (hN : 2 ≤ N) {D : Finset (Fin N)}
    (hD : D = {⟨0, by omega⟩, ⟨1, by omega⟩}) :
    RegionConfig (bellOutputBasis N m) D ≃ Fin m × Fin m :=
  (pairConfigEquiv (bellOutputBasis N m) (by simp) hD).trans
    ((bellSiteEquiv (Or.inl rfl)).prodCongr (bellSiteEquiv (Or.inr rfl)))

/-- The amplitudes of the maximally entangled pair `m^{-1/2} ∑ₐ |a a⟩`, read through the map `e`
to pairs. -/
private noncomputable def entangledPair {R : Type} (e : R → Fin m × Fin m) : R → ℂ := fun z ↦
  if (e z).1 = (e z).2 then ((Real.sqrt m : ℝ) : ℂ)⁻¹ else 0

/-- The maximally entangled pair is a unit vector. -/
private theorem sum_star_entangledPair_mul_self (hm : 1 ≤ m) {R : Type} [Fintype R]
    (e : R ≃ Fin m × Fin m) : ∑ z, star (entangledPair e z) * entangledPair e z = 1 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : star ((Real.sqrt m : ℝ) : ℂ)⁻¹ * ((Real.sqrt m : ℝ) : ℂ)⁻¹ = (m : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [entangledPair, Equiv.apply_symm_apply, apply_ite star, star_zero, mul_ite, ite_mul,
    mul_zero, zero_mul, hc]
  simp [hm0]

/-- The preparation `K = |v⟩⟨·|` of a unit vector `v` from a system with one basis element is
trace-preserving. -/
private theorem isTP_single_of_sum_star_mul_self {α β : Type} [DecidableEq α] [Subsingleton α]
    [Fintype β] {v : β → ℂ} (hv : ∑ z, star (v z) * v z = 1) :
    (KrausFamily.single (Matrix.of fun z (_ : α) ↦ v z)).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  refine (Fintype.sum_unique (ι := Unit) _).trans (Matrix.ext fun a b ↦ ?_)
  obtain rfl := Subsingleton.elim a b
  rw [Matrix.one_apply_eq]
  exact hv

/-- The cell of the ring at the site `0` is `{0, 1}`. -/
private theorem ring_cell_zero_eq (hN : 2 ≤ N) :
    (Geometry.ring N).cell ⟨0, by omega⟩ = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  have : NeZero N := ⟨by omega⟩
  rw [Geometry.ring_cell, show (⟨0, by omega⟩ : Fin N) + 1 = ⟨1, by omega⟩ from
    Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < N by omega)])]

/-- The layer on the ring preparing the maximally entangled pair on the cell `{0, 1}` and the only
basis vector at every other site. -/
private noncomputable def bellLayer (hN : 2 ≤ N) :
    Layer (Geometry.ring N) KrausGate (fun _ ↦ Unit) (bellOutputBasis N m) where
  cells := {⟨0, by omega⟩}
  pairwiseDisjoint := by simp
  gate b := KrausFamily.single (Matrix.of fun z _ ↦ entangledPair (bellPairEquiv hN
    ((congrArg _ (Finset.mem_singleton.mp b.property)).trans (ring_cell_zero_eq hN))) z)
  onsite _ := KrausFamily.single (Matrix.of fun _ _ ↦ 1)

/-- A site met by no cell of the layer `bellLayer` is neither `0` nor `1`. -/
private theorem val_free_bellLayer (hN : 2 ≤ N) (s : (bellLayer (m := m) hN).Free) :
    ¬(s.val.val = 0 ∨ s.val.val = 1) := fun h ↦ s.property <| Finset.mem_biUnion.mpr
  ⟨_, Finset.mem_singleton_self _, by
    rw [ring_cell_zero_eq hN, Finset.mem_insert, Finset.mem_singleton]
    exact h.imp Fin.ext Fin.ext⟩

/-- The layer `bellLayer` is trace-preserving. -/
private theorem isTP_bellLayer (hN : 2 ≤ N) (hm : 1 ≤ m) :
    (bellLayer (m := m) hN).Forall KrausGate.ev KrausFamily.IsTP := by
  refine ⟨fun b ↦ isTP_single_of_sum_star_mul_self (sum_star_entangledPair_mul_self hm _),
    fun s ↦ ?_⟩
  obtain ⟨_⟩ := nonempty_unique_bellOutputBasis (m := m) (val_free_bellLayer hN s)
  exact isTP_single_of_sum_star_mul_self (α := Unit) (by simp)

/-- The maximally entangled pair on the sites `0` and `1`, with the only basis vector at every
other site. -/
private noncomputable def bellVector (hN : 2 ≤ N) : Config (bellOutputBasis N m) → ℂ :=
  entangledPair fun z ↦ (bellSiteEquiv (Or.inl rfl) (z ⟨0, by omega⟩),
    bellSiteEquiv (Or.inr rfl) (z ⟨1, by omega⟩))

/-- The Kraus operators of the layer send the vector `1` of the trivial system to the maximally
entangled pair. -/
private theorem kraus_bellLayer_mulVec_one (hN : 2 ≤ N) (p : (bellLayer (m := m) hN).Index) :
    (bellLayer hN).kraus KrausGate.ev p *ᵥ (fun _ ↦ 1) = bellVector (m := m) hN := by
  have : Unique (Config fun _ : Fin N ↦ Unit) := Pi.unique
  have : Unique (bellLayer (m := m) hN).cells := inferInstanceAs (Unique ({_} : Finset _))
  funext z
  rw [Matrix.mulVec, dotProduct, Fintype.sum_unique, mul_one, Layer.kraus_apply,
    Fintype.prod_unique]
  exact (congrArg _ (Finset.prod_eq_one fun _ _ ↦ rfl)).trans (mul_one (M := ℂ) _)

/-- The maximally entangled pair has Schmidt rank `m` across `{0}`. -/
private theorem cutRank_bellVector (hN : 2 ≤ N) (hm : 1 ≤ m) :
    cutRank ({⟨0, by omega⟩} : Finset (Fin N)) (bellVector (m := m) hN) = m := by
  refine le_antisymm ?_ ?_
  · refine (cutRank_le_prod_card _).trans_eq ?_
    rw [Finset.prod_singleton, Fintype.card_congr (bellSiteEquiv (Or.inl rfl)), Fintype.card_fin]
  · let w (a : Fin m) (i : Fin N) : bellOutputBasis N m i :=
      if h : i.val = 0 ∨ i.val = 1 then (bellSiteEquiv h).symm a
      else (nonempty_unique_bellOutputBasis h).some.default
    have hw (a : Fin m) {i : Fin N} (h : i.val = 0 ∨ i.val = 1) : bellSiteEquiv h (w a i) = a := by
      simp only [w, dite_eq_left h, Equiv.apply_symm_apply]
    have hsub : (cutMatrix {⟨0, by omega⟩} (bellVector (m := m) hN)).submatrix
        (fun a v ↦ w a v) (fun b v ↦ w b v) =
        ((Real.sqrt m : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext a b
      rw [Matrix.submatrix_apply, cutMatrix_apply, bellVector, entangledPair,
        cutEquiv_symm_apply_mem _ _ (Finset.mem_singleton_self _),
        cutEquiv_symm_apply_not_mem _ _ (by simp), hw, hw, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hc : ((Real.sqrt m : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero <| Complex.ofReal_ne_zero.mpr <|
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega))
    calc m = (((Real.sqrt m : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ)).rank := by
          rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc),
            Matrix.rank_one, Fintype.card_fin]
      _ ≤ _ := hsub ▸ Matrix.rank_submatrix_le_of_finite_width _ _ _

end BellLayer

/-- **Unrestricted depth-1 ring protocols generate arbitrary Schmidt rank.** On `Geometry.ring N`
(`N ≥ 2`), for every `m ≥ 1`, there exists a depth-`1` protocol `Φ` mapping the trivial basis
`fun _ ↦ Unit` to `bellOutputBasis N m` whose image on `|0⟩⟨0|` is the pure state `|Ω⟩⟨Ω|` of a
unit vector `Ω` with Schmidt rank `m` across `{0}`.

Source: arXiv:2103.13367, Supplement, Proposition 2, pp. 7–8 (contrasting unrestricted local
dimension growth with fixed physical ports). -/
theorem exists_depth_one_ring_protocol_schmidtRank {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) :
    ∃ (Φ : Matrix (Config fun _ : Fin N ↦ Unit) (Config fun _ : Fin N ↦ Unit) ℂ →ₗ[ℂ]
        Matrix (Config (bellOutputBasis N m)) (Config (bellOutputBasis N m)) ℂ)
      (Ω : EuclideanSpace ℂ (Config (bellOutputBasis N m))),
      IsProtocol (Geometry.ring N) 1 Φ ∧
      ‖Ω‖ = 1 ∧
      cutRank ({⟨0, by omega⟩} : Finset (Fin N)) (WithLp.ofLp Ω) = m ∧
      Φ (vecMulVec (fun _ ↦ (1 : ℂ)) (star (fun _ ↦ (1 : ℂ)))) =
        vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) := by
  let c := Circuit.ofLayer (bellLayer (m := m) hN)
  let Ω : EuclideanSpace ℂ (Config (bellOutputBasis N m)) := WithLp.toLp 2 (bellVector hN)
  have hc : c.Forall KrausGate.ev KrausFamily.IsTP := ⟨isTP_bellLayer hN hm, fun _ ↦ trivial⟩
  have : Unique (Config fun _ : Fin N ↦ Unit) := Pi.unique
  have hout : c.map KrausGate.ev (vecMulVec (fun _ ↦ 1) (star fun _ ↦ 1)) =
      vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) := by
    obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev
      (show c.Forall KrausGate.ev fun K ↦ Nonempty (Unique K.Index) from
        ⟨⟨fun _ ↦ ⟨inferInstanceAs (Unique Unit)⟩, fun _ ↦ ⟨inferInstanceAs (Unique Unit)⟩⟩,
          fun _ ↦ trivial⟩)
    rw [Circuit.map_eq_of_subsingleton _ _ u.default, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.star_mulVec, Circuit.kraus_ofLayer, kraus_bellLayer_mulVec_one]
  refine ⟨c.map KrausGate.ev, Ω, ⟨c, hc, ?_, rfl, Circuit.isUnbranched_ofLayer _⟩, ?_,
    cutRank_bellVector hN hm, hout⟩
  · exact (Circuit.depth_ofLayer _).trans_le (Layer.depth_le_one _)
  · have htr := Circuit.trace_map KrausGate.ev c hc (vecMulVec (fun _ ↦ 1) (star fun _ ↦ 1))
    rw [hout, Matrix.trace_vecMulVec_self_star] at htr
    have h1 : (‖Ω‖ : ℂ) ^ 2 = 1 :=
      htr.trans (by simp [Matrix.trace_vecMulVec, dotProduct])
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg Ω) two_ne_zero).mp (by exact_mod_cast h1)

/-- **Fixed-port depth lower bound against arbitrary local-dimension growth.** Let `c` be any
circuit on `Geometry.portRing N W` (`N ≥ 2`, port wires outside `D` bounded by `d ≥ 1`) that
transforms a product input `ψ₀` (Schmidt rank at most `1` across `{0} ×ˢ univ`) along some branch
`p` into an output `(J *ᵥ Ω) ⊗ η` where `J` is a sitewise embedding into the wires of each site
(arbitrary memory dimensions on `D`), `Ω` has Schmidt rank `m` across `{0}`, and `η ≠ 0`. Then
`m ≤ d ^ (4 * c.depth)`.

Source: arXiv:2103.13367, Supplement, Proposition 2, pp. 7–8. -/
theorem portRing_depth_lower_bound_of_product_input {N W d m : ℕ} [NeZero W]
    (hN : 2 ≤ N) (hd : 1 ≤ d)
    {D : Finset (Fin N × Fin W)} (hportD : ∀ i : Fin N, (i, 0) ∉ D)
    {Z : Fin N → Type} [∀ i, Fintype (Z i)]
    {X Y F : Fin N × Fin W → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Finite (Y s)] [∀ s, DecidableEq (Y s)] [∀ s, Finite (F s)]
    (a : ∀ i : Fin N, Z i ↪ blockSystem Prod.fst Y i)
    (c : Circuit (Geometry.portRing N W) KrausGate X (fun s ↦ Y s × F s))
    (hdim : c.IsDimBounded Dᶜ d) (p : c.Index)
    (ψ₀ : Config X → ℂ) (hψ₀ : cutRank ({⟨0, by omega⟩} ×ˢ Finset.univ) ψ₀ ≤ 1)
    (Ω : Config Z → ℂ) (hΩ : cutRank ({⟨0, by omega⟩} : Finset (Fin N)) Ω = m)
    (η : Config F → ℂ) (hη : η ≠ 0)
    (hout : c.kraus KrausGate.ev p *ᵥ ψ₀ = fun w ↦
      (basisInclusion ((Function.Embedding.piCongrRight a).trans
        (blockConfigEquiv Prod.fst Y).toEmbedding) *ᵥ Ω) (fun s ↦ (w s).1) *
        η (fun s ↦ (w s).2)) :
    m ≤ d ^ (4 * c.depth) := by
  classical
  let _ : ∀ s, Fintype (Y s) := fun s ↦ Fintype.ofFinite (Y s)
  let _ : ∀ s, Fintype (F s) := fun s ↦ Fintype.ofFinite (F s)
  let i₀ : Fin N := ⟨0, by omega⟩
  let A : Finset (Fin N × Fin W) := {i₀} ×ˢ Finset.univ
  have hbound := c.cutSchmidtRank_portRing_le hd hportD ({i₀} : Finset (Fin N)) hdim p ψ₀
  have hrb : ringBoundaryCount N ({i₀} : Finset (Fin N)) = 2 :=
    ringBoundaryCount_singleton_zero hN
  rw [hrb, ← pow_mul, show 2 * 2 * c.depth = 4 * c.depth by ring] at hbound
  have hrhs : cutRank A (c.kraus KrausGate.ev p *ᵥ ψ₀) ≤ d ^ (4 * c.depth) := by
    calc
      cutRank A (c.kraus KrausGate.ev p *ᵥ ψ₀)
        ≤ d ^ (4 * c.depth) * cutRank A ψ₀ := hbound
      _ ≤ d ^ (4 * c.depth) * 1 := Nat.mul_le_mul_left _ hψ₀
      _ = d ^ (4 * c.depth) := Nat.mul_one _
  let Ωenc : Config Y → ℂ :=
    basisInclusion ((Function.Embedding.piCongrRight a).trans
      (blockConfigEquiv Prod.fst Y).toEmbedding) *ᵥ Ω
  have hten : cutRank A Ωenc ≤ cutRank A (c.kraus KrausGate.ev p *ᵥ ψ₀) := by
    rw [hout]
    exact cutSchmidtRank_le_tensor A Ωenc η hη
  have hblock : cutRank A Ωenc =
      cutRank ({i₀} : Finset (Fin N))
        (basisInclusion (Function.Embedding.piCongrRight a) *ᵥ Ω) := by
    let eL : RegionConfig Y A ≃ RegionConfig (blockSystem Prod.fst Y) ({i₀} : Finset (Fin N)) :=
      { toFun := fun yA i w ↦ yA ⟨w.val, Finset.mem_product.mpr
          ⟨by
            have hwi : w.val.1 = i.val := (mem_blockPreimage_singleton Prod.fst).mp w.property
            exact hwi.symm ▸ i.property, Finset.mem_univ _⟩⟩
        invFun := fun bA w ↦ bA ⟨w.val.1, (Finset.mem_product.mp w.property).1⟩
          ⟨w.val, (mem_blockPreimage_singleton Prod.fst).mpr rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun bA ↦ by
          funext ⟨i, hi⟩ ⟨w, hw⟩
          have hwi : w.1 = i := (mem_blockPreimage_singleton Prod.fst).mp hw
          cases hwi
          rfl }
    let eR : ComplConfig Y A ≃ ComplConfig (blockSystem Prod.fst Y) ({i₀} : Finset (Fin N)) :=
      { toFun := fun yC i w ↦ yC ⟨w.val, fun hmem ↦ i.property (by
          have h1 := (Finset.mem_product.mp hmem).1
          have h2 : w.val.1 = i.val := (mem_blockPreimage_singleton Prod.fst).mp w.property
          rwa [← h2])⟩
        invFun := fun bC w ↦
          bC ⟨w.val.1, fun hi ↦ w.property (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)⟩
            ⟨w.val, (mem_blockPreimage_singleton Prod.fst).mpr rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun bC ↦ by
          funext ⟨i, hi⟩ ⟨w, hw⟩
          have hwi : w.1 = i := (mem_blockPreimage_singleton Prod.fst).mp hw
          cases hwi
          rfl }
    have hcoeff : Matrix.schmidtCoeffMatrix (fun p : RegionConfig Y A × ComplConfig Y A ↦
        Ωenc ((cutEquiv Y A).symm p)) =
        Matrix.reindex eL.symm eR.symm (Matrix.schmidtCoeffMatrix
          (fun q : RegionConfig (blockSystem Prod.fst Y) {i₀} ×
              ComplConfig (blockSystem Prod.fst Y) {i₀} ↦
            (basisInclusion (Function.Embedding.piCongrRight a) *ᵥ Ω)
              ((cutEquiv (blockSystem Prod.fst Y) {i₀}).symm q))) := by
      ext yA yC
      simp only [Matrix.schmidtCoeffMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Ωenc, Matrix.mulVec, dotProduct, basisInclusion, Matrix.one_apply, id_eq]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      congr 1
      have hiff : (cutEquiv Y A).symm (yA, yC) =
          blockConfigEquiv Prod.fst Y (fun i ↦ a i (z i)) ↔
          (cutEquiv (blockSystem Prod.fst Y) {i₀}).symm (eL yA, eR yC) =
            fun i ↦ a i (z i) := by
        constructor
        · intro h
          funext i
          funext ⟨w, hw⟩
          have hwi : w.1 = i := (mem_blockPreimage_singleton Prod.fst).mp hw
          have hw_eq := congrFun h w
          by_cases hi : i ∈ ({i₀} : Finset (Fin N))
          · have hwA : w ∈ A := Finset.mem_product.mpr ⟨hwi ▸ hi, Finset.mem_univ _⟩
            rw [cutEquiv_symm_apply_mem _ _ hwA,
              blockConfigEquiv_apply_of_eq Prod.fst _ hwi] at hw_eq
            rw [cutEquiv_symm_apply_mem _ _ hi]
            exact hw_eq
          · have hwA : w ∉ A := fun hm ↦ hi (hwi ▸ (Finset.mem_product.mp hm).1)
            rw [cutEquiv_symm_apply_not_mem _ _ hwA,
              blockConfigEquiv_apply_of_eq Prod.fst _ hwi] at hw_eq
            rw [cutEquiv_symm_apply_not_mem _ _ hi]
            exact hw_eq
        · intro h
          funext w
          have hw_eq :=
            congrFun (congrFun h w.1) ⟨w, (mem_blockPreimage_singleton Prod.fst).mpr rfl⟩
          rw [blockConfigEquiv_apply]
          by_cases hwA : w ∈ A
          · have hi : w.1 ∈ ({i₀} : Finset (Fin N)) := (Finset.mem_product.mp hwA).1
            rw [cutEquiv_symm_apply_mem _ _ hi] at hw_eq
            rw [cutEquiv_symm_apply_mem _ _ hwA]
            exact hw_eq
          · have hi : w.1 ∉ ({i₀} : Finset (Fin N)) := fun hm ↦
              hwA (Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩)
            rw [cutEquiv_symm_apply_not_mem _ _ hi] at hw_eq
            rw [cutEquiv_symm_apply_not_mem _ _ hwA]
            exact hw_eq
      change (if (cutEquiv Y A).symm (yA, yC) =
            blockConfigEquiv Prod.fst Y (fun i ↦ a i (z i)) then (1 : ℂ) else 0) =
          if (cutEquiv (blockSystem Prod.fst Y) {i₀}).symm (eL yA, eR yC) =
            (fun i ↦ a i (z i)) then 1 else 0
      by_cases h : (cutEquiv Y A).symm (yA, yC) =
          blockConfigEquiv Prod.fst Y (fun i ↦ a i (z i))
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hiff.mpr h'))]
    change (Matrix.schmidtCoeffMatrix fun p ↦ Ωenc ((cutEquiv Y A).symm p)).rank =
      (Matrix.schmidtCoeffMatrix fun q ↦
        (basisInclusion (Function.Embedding.piCongrRight a) *ᵥ Ω)
          ((cutEquiv (blockSystem Prod.fst Y) {i₀}).symm q)).rank
    rw [hcoeff, Matrix.rank_reindex]
  have henc : cutRank A Ωenc = m := by
    rw [hblock, cutSchmidtRank_basisInclusion_eq, hΩ]
  rw [henc] at hten
  exact hten.trans hrhs

/-- **No uniform physical-port depth bound for unrestricted enlarged-site protocols.** For any
ring length `N ≥ 2`, port dimension `d ≥ 1`, wire count `W ≥ 1`, and target depth `T`, there
exists a depth-`1` enlarged-site protocol `Φ` on `Geometry.ring N` whose pure output `Ω` cannot be
produced (under any sitewise wire encoding with arbitrary non-port memory and any output
environment `η ≠ 0`) from a product input by any `Geometry.portRing N W` circuit of depth at most
`T` whose port wires have dimension at most `d`. -/
theorem not_exists_uniform_portRing_depth_bound {N W d T : ℕ} [NeZero W]
    (hN : 2 ≤ N) (hd : 1 ≤ d)
    {D : Finset (Fin N × Fin W)} (hportD : ∀ i : Fin N, (i, 0) ∉ D) :
    ∃ (Φ : Matrix (Config fun _ : Fin N ↦ Unit) (Config fun _ : Fin N ↦ Unit) ℂ →ₗ[ℂ]
        Matrix (Config (bellOutputBasis N (d ^ (4 * T) + 1)))
          (Config (bellOutputBasis N (d ^ (4 * T) + 1))) ℂ)
      (Ω : EuclideanSpace ℂ (Config (bellOutputBasis N (d ^ (4 * T) + 1)))),
      IsProtocol (Geometry.ring N) 1 Φ ∧ ‖Ω‖ = 1 ∧
      Φ (vecMulVec (fun _ ↦ (1 : ℂ)) (star (fun _ ↦ (1 : ℂ)))) =
        vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) ∧
      ¬ ∃ (X' Y F : Fin N × Fin W → Type)
          (_ : ∀ s, Fintype (X' s)) (_ : ∀ s, DecidableEq (X' s))
          (_ : ∀ s, Fintype (Y s)) (_ : ∀ s, DecidableEq (Y s))
          (_ : ∀ s, Fintype (F s)) (_ : ∀ s, DecidableEq (F s))
          (a : ∀ i : Fin N, bellOutputBasis N (d ^ (4 * T) + 1) i ↪ blockSystem Prod.fst Y i)
          (c : Circuit (Geometry.portRing N W) KrausGate X' (fun s ↦ Y s × F s))
          (p : c.Index) (ψ₀ : Config X' → ℂ) (η : Config F → ℂ),
          c.IsDimBounded Dᶜ d ∧ c.depth ≤ T ∧
          cutRank ({⟨0, by omega⟩} ×ˢ Finset.univ) ψ₀ ≤ 1 ∧ η ≠ 0 ∧
          c.kraus KrausGate.ev p *ᵥ ψ₀ = fun w ↦
            (basisInclusion ((Function.Embedding.piCongrRight a).trans
              (blockConfigEquiv Prod.fst Y).toEmbedding) *ᵥ WithLp.ofLp Ω) (fun s ↦ (w s).1) *
              η (fun s ↦ (w s).2) := by
  let m := d ^ (4 * T) + 1
  obtain ⟨Φ, Ω, hΦ, hΩnorm, hΩrank, hΦout⟩ :=
    exists_depth_one_ring_protocol_schmidtRank (N := N) (m := m) hN (by omega)
  refine ⟨Φ, Ω, hΦ, hΩnorm, hΦout, ?_⟩
  rintro ⟨X', Y, F, _, _, _, _, _, _, a, c, p, ψ₀, η, hdim, hcT, hψ₀, hη, hout⟩
  have hle := portRing_depth_lower_bound_of_product_input hN hd hportD a c hdim p ψ₀ hψ₀
    (WithLp.ofLp Ω) hΩrank η hη hout
  have hpow : d ^ (4 * c.depth) ≤ d ^ (4 * T) :=
    Nat.pow_le_pow_right hd (Nat.mul_le_mul_left 4 hcT)
  omega

end QuantumCircuit
