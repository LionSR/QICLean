/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Compile.PortEntanglementBound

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

/-- Away from sites `0` and `1`, the Bell output basis is `Unit`. -/
private lemma bellOutputBasis_eq_unit {N m : ℕ} {i : Fin N} (h0 : i.val ≠ 0) (h1 : i.val ≠ 1) :
    bellOutputBasis N m i = Unit := by
  simp only [bellOutputBasis, ite_eq_right (not_or.mpr ⟨h0, h1⟩)]

/-- The Bell vector `z ↦ c₀ [z₀ = z₁]` on `bellOutputBasis N m` has unit norm whenever
`m ‖c₀‖² = 1`. -/
private theorem norm_bellVector {N m : ℕ} {i₀ i₁ : Fin N} (hi₀ : i₀.val = 0) (hi₁ : i₁.val = 1)
    (hZ0 : bellOutputBasis N m i₀ = Fin m) (hZ1 : bellOutputBasis N m i₁ = Fin m) {c₀ : ℂ}
    (hc₀ : (m : ℝ) * ‖c₀‖ ^ 2 = 1) :
    ‖(WithLp.toLp 2 (fun z : Config (bellOutputBasis N m) ↦
      if cast hZ0 (z i₀) = cast hZ1 (z i₁) then c₀ else 0) :
        EuclideanSpace ℂ (Config (bellOutputBasis N m)))‖ = 1 := by
  let Z := bellOutputBasis N m
  let Ωv : Config Z → ℂ := fun z ↦ if cast hZ0 (z i₀) = cast hZ1 (z i₁) then c₀ else 0
  let Ω : EuclideanSpace ℂ (Config Z) := WithLp.toLp 2 Ωv
  change ‖Ω‖ = 1
  have hne01 : i₀ ≠ i₁ := fun h ↦ by simpa [hi₀, hi₁] using congrArg Fin.val h
  have hunit : ∀ i : Fin N, i ≠ i₀ → i ≠ i₁ → Z i = Unit := fun i h0 h1i ↦
    bellOutputBasis_eq_unit (fun h ↦ h0 (Fin.ext (h.trans hi₀.symm)))
      (fun h ↦ h1i (Fin.ext (h.trans hi₁.symm)))
  let cfgEquiv : Config Z ≃ Fin m × Fin m :=
    { toFun := fun z ↦ (cast hZ0 (z i₀), cast hZ1 (z i₁))
      invFun := fun p i ↦
        if h0 : i = i₀ then cast (h0 ▸ hZ0.symm) p.1
        else if h1i : i = i₁ then cast (h1i ▸ hZ1.symm) p.2
        else cast (hunit i h0 h1i).symm ()
      left_inv := fun z ↦ by
        funext i
        by_cases h0 : i = i₀
        · subst h0; simp
        · by_cases h1i : i = i₁
          · subst h1i; simp [h0]
          · simp only [h0, h1i, ↓reduceDIte]
            let _ : Subsingleton (Z i) := hunit i h0 h1i ▸ inferInstanceAs (Subsingleton Unit)
            exact Subsingleton.elim _ _
      right_inv := fun ⟨a, b⟩ ↦ by
        ext <;> simp [hne01.symm] }
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  have hsum : ∑ z : Config Z, ‖Ω z‖ ^ 2 =
      ∑ p : Fin m × Fin m, if p.1 = p.2 then ‖c₀‖ ^ 2 else 0 := by
    rw [← cfgEquiv.symm.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h0 : cast hZ0 (cfgEquiv.symm p i₀) = p.1 :=
      congrArg Prod.fst (cfgEquiv.apply_symm_apply p)
    have h1' : cast hZ1 (cfgEquiv.symm p i₁) = p.2 :=
      congrArg Prod.snd (cfgEquiv.apply_symm_apply p)
    change ‖Ωv (cfgEquiv.symm p)‖ ^ 2 = _
    simp only [Ωv, h0, h1']
    split_ifs <;> simp
  rw [hsum, Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq, hc₀]

/-- The Bell vector `z ↦ c₀ [z₀ = z₁]` on `bellOutputBasis N m` has Schmidt rank `m` across
`{i₀}` whenever `c₀ ≠ 0`. -/
private theorem cutSchmidtRank_bellVector {N m : ℕ} {i₀ i₁ : Fin N} (hi₀ : i₀.val = 0)
    (hi₁ : i₁.val = 1) (hZ0 : bellOutputBasis N m i₀ = Fin m)
    (hZ1 : bellOutputBasis N m i₁ = Fin m) {c₀ : ℂ} (hc₀_ne : c₀ ≠ 0) :
    cutSchmidtRank ({i₀} : Finset (Fin N)) (fun z : Config (bellOutputBasis N m) ↦
      if cast hZ0 (z i₀) = cast hZ1 (z i₁) then c₀ else 0) = m := by
  let Z := bellOutputBasis N m
  let Ωv : Config Z → ℂ := fun z ↦ if cast hZ0 (z i₀) = cast hZ1 (z i₁) then c₀ else 0
  change cutSchmidtRank ({i₀} : Finset (Fin N)) Ωv = m
  have hne01 : i₀ ≠ i₁ := fun h ↦ by simpa [hi₀, hi₁] using congrArg Fin.val h
  have hunit : ∀ i : Fin N, i ≠ i₀ → i ≠ i₁ → Z i = Unit := fun i h0 h1i ↦
    bellOutputBasis_eq_unit (fun h ↦ h0 (Fin.ext (h.trans hi₀.symm)))
      (fun h ↦ h1i (Fin.ext (h.trans hi₁.symm)))
  let eL : RegionConfig Z ({i₀} : Finset (Fin N)) ≃ Fin m :=
    { toFun := fun zL ↦ cast hZ0 (zL ⟨i₀, Finset.mem_singleton_self i₀⟩)
      invFun := fun a s ↦
        cast (hZ0.symm.trans (congrArg Z (Finset.mem_singleton.mp s.property).symm)) a
      left_inv := fun zL ↦ by
        funext ⟨s, hs⟩
        obtain rfl : s = i₀ := Finset.mem_singleton.mp hs
        simp
      right_inv := fun a ↦ by simp }
  let eR : ComplConfig Z ({i₀} : Finset (Fin N)) ≃ Fin m :=
    { toFun := fun zR ↦ cast hZ1 (zR ⟨i₁, by simp [hne01.symm]⟩)
      invFun := fun b s ↦
        if h1s : s.val = i₁ then cast (h1s ▸ hZ1.symm) b
        else cast (hunit s.val (Finset.mem_singleton.not.mp s.property) h1s).symm ()
      left_inv := fun zR ↦ by
        funext ⟨s, hs⟩
        have h0s : s ≠ i₀ := Finset.mem_singleton.not.mp hs
        by_cases h1s : s = i₁
        · subst h1s; simp
        · simp only [h1s, ↓reduceDIte]
          let _ : Subsingleton (Z s) := hunit s h0s h1s ▸ inferInstanceAs (Subsingleton Unit)
          exact Subsingleton.elim _ _
      right_inv := fun b ↦ by simp }
  have hcoeff : Matrix.schmidtCoeffMatrix (fun p : RegionConfig Z {i₀} × ComplConfig Z {i₀} ↦
      Ωv ((cutEquiv Z {i₀}).symm p)) =
      Matrix.reindex eL.symm eR.symm (c₀ • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    ext zL zR
    simp only [Matrix.schmidtCoeffMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Equiv.symm_symm, Ωv]
    have h0 : (cutEquiv Z {i₀}).symm (zL, zR) i₀ = zL ⟨i₀, Finset.mem_singleton_self i₀⟩ :=
      cutEquiv_symm_apply_mem zL zR (Finset.mem_singleton_self i₀)
    have h1' : (cutEquiv Z {i₀}).symm (zL, zR) i₁ = zR ⟨i₁, by simp [hne01.symm]⟩ :=
      cutEquiv_symm_apply_not_mem zL zR (by simp [hne01.symm])
    simp only [h0, h1']
    rfl
  change (Matrix.schmidtCoeffMatrix _).rank = m
  rw [hcoeff, Matrix.rank_reindex,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc₀_ne),
    Matrix.rank_one, Fintype.card_fin]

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
      cutSchmidtRank ({⟨0, by omega⟩} : Finset (Fin N)) (WithLp.ofLp Ω) = m ∧
      Φ (vecMulVec (fun _ ↦ (1 : ℂ)) (star (fun _ ↦ (1 : ℂ)))) =
        vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  have h1 : (1 : Fin N).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hrot0 : finRotate N i₀ = i₁ := by
    rw [finRotate_apply]
    ext
    change (i₀.val + (1 : Fin N).val) % N = 1
    rw [h1, show i₀.val = 0 from rfl, zero_add, Nat.mod_eq_of_lt (by omega)]
  let X : Fin N → Type := fun _ ↦ Unit
  let Z : Fin N → Type := bellOutputBasis N m
  have hZ0 : Z i₀ = Fin m := by simp [Z, bellOutputBasis, i₀]
  have hZ1 : Z i₁ = Fin m := by simp [Z, bellOutputBasis, i₁]
  have hcell0 : (Geometry.ring N).cell i₀ = {i₀, i₁} := by
    change ({i₀, finRotate N i₀} : Finset (Fin N)) = {i₀, i₁}
    rw [hrot0]
  let hval0 (z : RegionConfig Z ((Geometry.ring N).cell i₀)) : Fin m :=
    cast hZ0 (z ⟨i₀, by rw [hcell0]; exact Finset.mem_insert_self _ _⟩)
  let hval1 (z : RegionConfig Z ((Geometry.ring N).cell i₀)) : Fin m :=
    cast hZ1 (z ⟨i₁, by rw [hcell0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  let c₀ : ℂ := ((Real.sqrt (m : ℝ))⁻¹ : ℝ)
  have hc₀_sq : (m : ℂ) * (star c₀ * c₀) = 1 := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hsq : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt hm_pos.le
    have hreal : (m : ℝ) * ((Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹) = 1 := by
      rw [← mul_inv, ← sq, hsq, mul_inv_cancel₀ hm_pos.ne']
    have : (m : ℂ) * (star c₀ * c₀) =
        (((m : ℝ) * ((Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹) : ℝ) : ℂ) := by
      simp [c₀]
    rw [this, hreal, Complex.ofReal_one]
  let ωcell : RegionConfig Z ((Geometry.ring N).cell i₀) → ℂ := fun z ↦
    if hval0 z = hval1 z then c₀ else 0
  let gate0 : KrausGate ((Geometry.ring N).cell i₀) X Z :=
    KrausFamily.single (Matrix.of fun z _ ↦ ωcell z)
  have hgate0_tp : gate0.IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
    change ∑ _ : Unit,
      (Matrix.of fun z (_ : RegionConfig X ((Geometry.ring N).cell i₀)) ↦ ωcell z)ᴴ *
        (Matrix.of fun z _ ↦ ωcell z) = 1
    rw [Fintype.sum_unique]
    ext u v
    have huv : u = v := funext fun _ ↦ Subsingleton.elim _ _
    subst huv
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq]
    let pairEquiv : RegionConfig Z ((Geometry.ring N).cell i₀) ≃ Fin m × Fin m :=
      { toFun := fun z ↦ (hval0 z, hval1 z)
        invFun := fun p s ↦
          if h : s.val = i₀ then cast (hZ0.symm.trans (congrArg Z h.symm)) p.1
          else
            have h1s : s.val = i₁ := by
              have hs : s.val ∈ ({i₀, i₁} : Finset (Fin N)) := hcell0 ▸ s.property
              rw [Finset.mem_insert, Finset.mem_singleton] at hs
              exact hs.resolve_left h
            cast (hZ1.symm.trans (congrArg Z h1s.symm)) p.2
        left_inv := fun z ↦ by
          funext ⟨s, hs⟩
          have hs' : s ∈ (Geometry.ring N).cell i₀ := hs
          rw [hcell0, Finset.mem_insert, Finset.mem_singleton] at hs'
          rcases hs' with rfl | rfl
          · simp [hval0]
          · simp [hne01.symm, hval1]
        right_inv := fun ⟨a, b⟩ ↦ by
          ext
          · simp [hval0]
          · simp [hval1, hne01.symm] }
    rw [← pairEquiv.symm.sum_comp, Fintype.sum_prod_type]
    have hpair : ∀ a b : Fin m,
        star (ωcell (pairEquiv.symm (a, b))) * ωcell (pairEquiv.symm (a, b)) =
          if a = b then star c₀ * c₀ else 0 := by
      intro a b
      have h0 : hval0 (pairEquiv.symm (a, b)) = a := by
        simpa [pairEquiv] using congrArg Prod.fst (pairEquiv.apply_symm_apply (a, b))
      have h1' : hval1 (pairEquiv.symm (a, b)) = b := by
        simpa [pairEquiv] using congrArg Prod.snd (pairEquiv.apply_symm_apply (a, b))
      simp only [ωcell, h0, h1']
      split_ifs <;> simp
    simp_rw [hpair]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact hc₀_sq
  let L : Layer (Geometry.ring N) KrausGate X Z :=
    { cells := {i₀}
      pairwiseDisjoint := by simp
      gate := fun b ↦ (Finset.mem_singleton.mp b.property).symm ▸ gate0
      onsite := fun s ↦ KrausFamily.single (Matrix.of fun (_ : Z s.val) (_ : X s.val) ↦ (1 : ℂ)) }
  have hL_tp : L.Forall KrausGate.ev KrausFamily.IsTP := by
    refine ⟨fun b ↦ ?_, fun s ↦ ?_⟩
    · have hb : b.val = i₀ := Finset.mem_singleton.mp b.property
      have hsub : b = ⟨i₀, Finset.mem_singleton_self i₀⟩ := Subtype.ext hb
      subst hsub
      exact hgate0_tp
    · have hnot : ¬ (s.val.val = 0 ∨ s.val.val = 1) := by
        rintro (h | h)
        · apply s.property
          rw [Finset.mem_biUnion]
          exact ⟨i₀, Finset.mem_singleton_self i₀, by
            rw [hcell0]; exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))⟩
        · apply s.property
          rw [Finset.mem_biUnion]
          exact ⟨i₀, Finset.mem_singleton_self i₀, by
            rw [hcell0]
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h)))⟩
      have hZs : Z s.val = Unit := by simp only [Z, bellOutputBasis, ite_eq_right hnot]
      let _ : Unique (Z s.val) := hZs ▸ inferInstanceAs (Unique Unit)
      change (L.onsite s).IsTP
      rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
      change ∑ _ : Unit,
        (Matrix.of fun (_ : Z s.val) (_ : X s.val) ↦ (1 : ℂ))ᴴ *
          (Matrix.of fun (_ : Z s.val) (_ : X s.val) ↦ (1 : ℂ)) = 1
      rw [Fintype.sum_unique]
      ext u v
      have huv : u = v := Subsingleton.elim _ _
      subst huv
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  let c := Circuit.ofLayer L
  let Ωv : Config Z → ℂ := fun z ↦
    if cast hZ0 (z i₀) = cast hZ1 (z i₁) then c₀ else 0
  let Ω : EuclideanSpace ℂ (Config Z) := WithLp.toLp 2 Ωv
  let _ : Unique (Config X) := ⟨⟨fun _ ↦ ()⟩, fun f ↦ funext fun _ ↦ rfl⟩
  let hLcell : Unique L.cells :=
    ⟨⟨⟨i₀, Finset.mem_singleton_self i₀⟩⟩, fun b ↦ Subtype.ext (Finset.mem_singleton.mp b.property)⟩
  let hLidx : Unique L.Index :=
    ⟨⟨(fun b ↦ by
        have hb : b = ⟨i₀, Finset.mem_singleton_self i₀⟩ := hLcell.uniq b
        subst hb; exact (), fun _ ↦ ())⟩, fun idx ↦ by
      refine Prod.ext (funext fun b ↦ ?_) (funext fun _ ↦ rfl)
      have hb : b = ⟨i₀, Finset.mem_singleton_self i₀⟩ := hLcell.uniq b
      subst hb; rfl⟩
  let hcIdx : Unique c.Index :=
    ⟨⟨⟨hLidx.default, ()⟩⟩, fun ⟨i, u⟩ ↦ by
      have hu : u = PUnit.unit := by cases u; rfl
      exact Sigma.ext (hLidx.uniq i) (heq_of_eq hu)⟩
  let _ : Unique c.Index := hcIdx
  have hkraus : ∀ p : c.Index, c.kraus KrausGate.ev p *ᵥ (fun _ : Config X ↦ (1 : ℂ)) = Ωv := by
    intro p
    funext z
    rw [Circuit.kraus_ofLayer]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, Layer.kraus_apply, mul_one]
    rw [Fintype.prod_unique]
    have hfree : ∏ s : L.Free, (L.onsite s).op (p.1.2 s) (z s) () = 1 :=
      Finset.prod_eq_one fun _ _ ↦ rfl
    rw [hfree, mul_one]
    rfl
  have hc₀_norm : (m : ℝ) * ‖c₀‖ ^ 2 = 1 := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hsq : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt hm_pos.le
    have hc0n : ‖c₀‖ = (Real.sqrt (m : ℝ))⁻¹ := by
      simp [c₀]
    rw [hc0n, inv_pow, hsq, mul_inv_cancel₀ hm_pos.ne']
  have hc₀_ne : c₀ ≠ 0 := by
    intro h
    rw [h, mul_zero, mul_zero] at hc₀_sq
    exact zero_ne_one hc₀_sq
  have hΩ_norm : ‖Ω‖ = 1 := norm_bellVector rfl rfl hZ0 hZ1 hc₀_norm
  have hΩ_rank : cutSchmidtRank ({i₀} : Finset (Fin N)) (WithLp.ofLp Ω) = m :=
    cutSchmidtRank_bellVector rfl rfl hZ0 hZ1 hc₀_ne
  refine ⟨c.map KrausGate.ev, Ω, ⟨c, ⟨hL_tp, fun _ ↦ trivial⟩, ?_, rfl,
    Circuit.isUnbranched_ofLayer L⟩, hΩ_norm, hΩ_rank, ?_⟩
  · rw [Circuit.depth_ofLayer, Layer.depth]
    split_ifs <;> omega
  · let _ : Unique (c.krausFamily KrausGate.ev).Index := hcIdx
    rw [Circuit.map, KrausFamily.map_apply, Fintype.sum_unique]
    change c.kraus KrausGate.ev hcIdx.default *
        vecMulVec (fun _ ↦ (1 : ℂ)) (star (fun _ ↦ (1 : ℂ))) *
        (c.kraus KrausGate.ev hcIdx.default)ᴴ = _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, hkraus hcIdx.default]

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
    (ψ₀ : Config X → ℂ) (hψ₀ : cutSchmidtRank ({⟨0, by omega⟩} ×ˢ Finset.univ) ψ₀ ≤ 1)
    (Ω : Config Z → ℂ) (hΩ : cutSchmidtRank ({⟨0, by omega⟩} : Finset (Fin N)) Ω = m)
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
  have hrhs : cutSchmidtRank A (c.kraus KrausGate.ev p *ᵥ ψ₀) ≤ d ^ (4 * c.depth) := by
    calc
      cutSchmidtRank A (c.kraus KrausGate.ev p *ᵥ ψ₀)
        ≤ d ^ (4 * c.depth) * cutSchmidtRank A ψ₀ := hbound
      _ ≤ d ^ (4 * c.depth) * 1 := Nat.mul_le_mul_left _ hψ₀
      _ = d ^ (4 * c.depth) := Nat.mul_one _
  let Ωenc : Config Y → ℂ :=
    basisInclusion ((Function.Embedding.piCongrRight a).trans
      (blockConfigEquiv Prod.fst Y).toEmbedding) *ᵥ Ω
  have hten : cutSchmidtRank A Ωenc ≤ cutSchmidtRank A (c.kraus KrausGate.ev p *ᵥ ψ₀) := by
    rw [hout]
    exact cutSchmidtRank_le_tensor A Ωenc η hη
  have hblock : cutSchmidtRank A Ωenc =
      cutSchmidtRank ({i₀} : Finset (Fin N))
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
    change (Matrix.schmidtCoeffMatrix _).rank = (Matrix.schmidtCoeffMatrix _).rank
    rw [hcoeff, Matrix.rank_reindex]
  have henc : cutSchmidtRank A Ωenc = m := by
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
          cutSchmidtRank ({⟨0, by omega⟩} ×ˢ Finset.univ) ψ₀ ≤ 1 ∧ η ≠ 0 ∧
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
