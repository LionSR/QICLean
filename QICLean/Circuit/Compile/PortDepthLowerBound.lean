/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QICLean.Analysis.Isometry.IsometricDomainExtension
public import QICLean.Analysis.Real.LogPowerAbsorption
public import QICLean.Circuit.Compile.DilationOutput
public import QICLean.Circuit.Compile.PortLightCone
public import QICLean.Circuit.Geometry.Graph
public import QICLean.Circuit.Geometry.Ring
public import QICLean.Circuit.Model.Approximate

/-!
# Bell pairs on enlarged sites and their encodings into ports

The `B`-dimensional Bell pair `bellState N B` between sites `0` and `1` of a ring or chain has cut
rank `B` and is prepared at depth `1` when a site may have dimension `B`; for `B(N) = d ^ N` this is
an exact asymptotic conversion from product states. `portEncodedPure` is a pure state encoded into
ports of fixed dimension. The depth needed to prepare the encoded pair there is bounded below in
`QICLean.Circuit.Compile.QCccDepthLowerBound`.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, Supplemental Material, proof of Proposition 2,
  p. 8, and main text, paragraph "Phases of matter".
-/

@[expose] public section

open Matrix ManyBody Filter Topology
open scoped BigOperators InnerProductSpace

namespace QuantumCircuit

/-! ### Explicit depth-1 enlarged-site Bell pair -/

section BellState

/-- The `B`-dimensional maximally entangled Bell pair on sites `0` and `1` of `N ≥ 2` sites, with
other sites in `0`: `|Φ_B⟩ = B^{-1/2} ∑_{b : Fin B} |b⟩_0 |b⟩_1 ⊗ |0⟩^{⊗(N-2)}`. -/
noncomputable def bellState (N B : ℕ) [NeZero B] (hN : 2 ≤ N) :
    Config (Qudits (Fin N) B) → ℂ := fun σ ↦
  if σ ⟨0, by omega⟩ = σ ⟨1, by omega⟩ ∧ ∀ i : Fin N, 2 ≤ i.val → σ i = 0
  then ((Real.sqrt (B : ℝ) : ℂ))⁻¹ else 0

/-- The configuration `|b⟩_0 |b⟩_1 ⊗ |0⟩^{⊗(N-2)}`, one of the `B` terms of the Bell pair. -/
def bellConfig (N : ℕ) {B : ℕ} [NeZero B] (b : Fin B) : Config (Qudits (Fin N) B) :=
  fun i ↦ if i.val < 2 then b else 0

private theorem eq_bellConfig_iff {N B : ℕ} [NeZero B] (hN : 2 ≤ N)
    (σ : Config (Qudits (Fin N) B)) :
    (σ ⟨0, by omega⟩ = σ ⟨1, by omega⟩ ∧ ∀ i : Fin N, 2 ≤ i.val → σ i = 0) ↔
      σ = bellConfig N (σ ⟨0, by omega⟩) := by
  refine ⟨fun ⟨h01, hr⟩ ↦ funext fun i ↦ ?_, fun h ↦
    ⟨by simpa [bellConfig] using (congrFun h ⟨1, by omega⟩).symm, fun i hi ↦ ?_⟩⟩
  · by_cases hi : i.val < 2
    · rcases (show i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ by
          simp only [Fin.ext_iff]; omega) with h | h <;> (rw [h]; simp [bellConfig, h01])
    · dsimp only [bellConfig]; rw [ite_eq_right hi, hr i (by omega)]
  · have hhi := congrFun h i; dsimp only [bellConfig] at hhi
    rwa [ite_eq_right (show ¬ i.val < 2 by omega)] at hhi

/-- The Bell pair as the sum of its `B` terms. -/
theorem bellState_eq_smul_sum {N B : ℕ} [NeZero B] (hN : 2 ≤ N) :
    bellState N B hN =
      ((Real.sqrt (B : ℝ) : ℂ))⁻¹ • ∑ b : Fin B, Pi.single (bellConfig N b) (1 : ℂ) := by
  funext σ
  have hb (b : Fin B) (h : σ = bellConfig N b) : σ ⟨0, by omega⟩ = b := by
    rw [h]; simp [bellConfig]
  simp only [bellState, eq_bellConfig_iff hN σ, Pi.smul_apply, Finset.sum_apply, Pi.single_apply,
    smul_eq_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (σ ⟨0, by omega⟩) (fun b _ hne ↦ ite_eq_right fun h' ↦
      hne (hb b h').symm) (fun h' ↦ (h' (Finset.mem_univ _)).elim), ite_eq_left h, mul_one]
  · rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h' ↦ h (by rwa [hb b h']), mul_zero]

/-- The pure state `|v⟩⟨v|` encoded on `Fin N × Fin W` along a sitewise code `e`. -/
noncomputable def portEncodedPure {N W d : ℕ} {α : Fin N → Type} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)]
    (e : ∀ i, α i ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (v : Config α → ℂ) :
    Matrix (Config (Qudits (Fin N × Fin W) d)) (Config (Qudits (Fin N × Fin W) d)) ℂ :=
  reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d))
    ((encodeCircuit (Geometry.ring N) e).map KrausGate.ev (vecMulVec v (star v)))

/-- The Bell state `bellState N B hN` has unit Euclidean norm. -/
theorem norm_bellState {N B : ℕ} [NeZero B] (hN : 2 ≤ N) :
    ‖(WithLp.toLp 2 (bellState N B hN) :
      EuclideanSpace ℂ (Config (Qudits (Fin N) B)))‖ = 1 := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
  have hsq : ‖(WithLp.toLp 2 (bellState N B hN) :
      EuclideanSpace ℂ (Config (Qudits (Fin N) B)))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_of_injective (bellConfig N)
      (fun _ _ h ↦ by simpa [bellConfig] using congrFun h ⟨0, by omega⟩) _ _
      (fun σ hσ ↦ by
        change ‖bellState N B hN σ‖ ^ 2 = 0; unfold bellState
        rw [ite_eq_right fun hc ↦ hσ ⟨σ ⟨0, by omega⟩, ((eq_bellConfig_iff hN σ).mp hc).symm⟩]
        simp)
      fun _ ↦ rfl]
    have hterm (b : Fin B) : ‖bellState N B hN (bellConfig N b)‖ ^ 2 = (B : ℝ)⁻¹ := by
      unfold bellState
      rw [ite_eq_left ((eq_bellConfig_iff hN _).mpr (by simp [bellConfig])),
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hBpos.le]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hBpos.ne']
  nlinarith only [hsq,
    norm_nonneg (WithLp.toLp 2 (bellState N B hN) :
    EuclideanSpace ℂ (Config (Qudits (Fin N) B)))]

/-- The Bell state `bellState N B hN` has exact cut Schmidt rank `B` across `{0}`. -/
theorem cutRank_bellState {N B : ℕ} [NeZero B] (hN : 2 ≤ N) :
    cutRank (interval N 0 1) (bellState N B hN) = B := by
  refine le_antisymm ?_ ?_
  · have hcard : (interval N 0 1).card = 1 := by
      rw [show interval N 0 1 = {⟨0, by omega⟩} by ext i; simp [Fin.ext_iff],
        Finset.card_singleton]
    simpa [Qudits, hcard] using cutRank_le_prod_card (D := interval N 0 1) (bellState N B hN)
  · let rEmb : Fin B → RegionConfig (Qudits (Fin N) B) (interval N 0 1) := fun b _ ↦ b
    let cEmb : Fin B → ComplConfig (Qudits (Fin N) B) (interval N 0 1) :=
      fun b v ↦ if v.val.val = 1 then b else 0
    have hsub : (cutMatrix (interval N 0 1) (bellState N B hN)).submatrix rEmb cEmb =
        ((Real.sqrt (B : ℝ) : ℂ))⁻¹ • (1 : Matrix (Fin B) (Fin B) ℂ) := by
      ext a b
      simp only [submatrix_apply, cutMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, bellState]
      rw [cutEquiv_symm_apply_mem (rEmb a) (cEmb b) (by simp),
        cutEquiv_symm_apply_not_mem (rEmb a) (cEmb b) (by simp)]
      refine if_congr ⟨And.left, fun h ↦ ⟨h, fun i hi ↦ ?_⟩⟩ rfl rfl
      rw [cutEquiv_symm_apply_not_mem (rEmb a) (cEmb b) (by simp; omega)]
      simp [cEmb, show i.val ≠ 1 by omega]
    have hne : ((Real.sqrt (B : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos B)))
    have hle : B ≤ (((Real.sqrt (B : ℝ) : ℂ))⁻¹ • (1 : Matrix (Fin B) (Fin B) ℂ)).rank := by
      calc B = (1 : Matrix (Fin B) (Fin B) ℂ).rank := by
            simpa only [Fintype.card_fin] using (Matrix.rank_one (n := Fin B) (R := ℂ)).symm
        _ = ((((Real.sqrt (B : ℝ) : ℂ))⁻¹ • (1 : Matrix (Fin B) (Fin B) ℂ)) *
              ((Real.sqrt (B : ℝ) : ℂ) • (1 : Matrix (Fin B) (Fin B) ℂ))).rank := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul,
              Matrix.one_mul]
        _ ≤ _ := Matrix.rank_mul_le_left _ _
    exact hle.trans (hsub ▸ Matrix.rank_submatrix_le _ _ _)

private abbrev resetFamily {α β : Type} [Fintype α] [DecidableEq α] (v : β → ℂ) :
    KrausFamily α β where
  Index := α
  op x := Matrix.of fun y a ↦ if a = x then v y else 0

private theorem isTP_resetFamily {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    {v : β → ℂ} (hv : ∑ y : β, star (v y) * v y = 1) : (resetFamily (α := α) v).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]; ext a b
  change (∑ x : α, (Matrix.of fun y c ↦ if c = x then v y else 0)ᴴ *
    Matrix.of fun y c ↦ if c = x then v y else 0) a b = (1 : Matrix α α ℂ) a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  have hterm (x : α) : ((Matrix.of fun y c ↦ if c = x then v y else 0)ᴴ *
      Matrix.of fun y c ↦ if c = x then v y else 0) a b = if a = x ∧ b = x then 1 else 0 := by
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
    by_cases hax : a = x <;> by_cases hbx : b = x <;>
      [simpa [hax, hbx] using hv; simp [hax, hbx]; simp [hax, hbx]; simp [hax, hbx]]
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right hab]
    exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)

private theorem map_vecMulVec_ofLayer {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
    {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ KrausGate X Y) (v : Config X → ℂ) :
    (Circuit.ofLayer L).map KrausGate.ev (vecMulVec v (star v)) =
      ∑ p : L.Index, vecMulVec (L.kraus KrausGate.ev p *ᵥ v)
        (star (L.kraus KrausGate.ev p *ᵥ v)) := by
  rw [Circuit.map_ofLayer]
  change ∑ p : L.Index, L.kraus KrausGate.ev p * vecMulVec v (star v) *
    (L.kraus KrausGate.ev p)ᴴ = _
  simp_rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec]

private theorem isBoundedProtocol_bellState_of_cell {N B d : ℕ} [NeZero B] [NeZero d]
    (hN : 2 ≤ N) {Γ : Geometry (Fin N)} (b₀ : Γ.Cell)
    (hb₀ : Γ.cell b₀ = {⟨0, by omega⟩, ⟨1, by omega⟩}) :
    ∃ Φ, IsBoundedProtocol Γ (max d B) 1 Φ ∧
      Φ (vecMulVec (Pi.single (0 : Config (Qudits (Fin N) d)) 1)
          (star (Pi.single (0 : Config (Qudits (Fin N) d)) 1))) =
        vecMulVec (bellState N B hN) (star (bellState N B hN)) := by
  let e0 : Fin B → ℂ := Pi.single (0 : Fin B) (1 : ℂ)
  have h0sum : ∑ y : Fin B, star (e0 y) * e0 y = 1 := by
    rw [Finset.sum_eq_single 0] <;> simp [e0, Pi.single_apply]
  let L₀ : Layer Γ KrausGate (Qudits (Fin N) d) (Qudits (Fin N) B) :=
    Layer.ofOnsite fun _ ↦ resetFamily e0
  let vCell : RegionConfig (Qudits (Fin N) B) (Γ.cell b₀) → ℂ := fun σ ↦
    if σ ⟨⟨0, by omega⟩, hb₀ ▸ Finset.mem_insert_self _ _⟩ =
        σ ⟨⟨1, by omega⟩, hb₀ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    then ((Real.sqrt (B : ℝ) : ℂ))⁻¹ else 0
  have hvCell : ∑ σ : RegionConfig (Qudits (Fin N) B) (Γ.cell b₀),
      star (vCell σ) * vCell σ = 1 := by
    have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
    let eCell : RegionConfig (Qudits (Fin N) B) (Γ.cell b₀) ≃ Fin B × Fin B :=
      { toFun := fun σ ↦ (σ ⟨⟨0, by omega⟩, hb₀ ▸ Finset.mem_insert_self _ _⟩,
          σ ⟨⟨1, by omega⟩,
            hb₀ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
        invFun := fun p v ↦ if v.val.val = 0 then p.1 else p.2
        left_inv := fun σ ↦ funext fun ⟨v, hv⟩ ↦ by
          rw [hb₀, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> simp
        right_inv := fun ⟨_, _⟩ ↦ by simp }
    rw [← eCell.symm.sum_comp, Fintype.sum_prod_type]
    have hterm (a : Fin B) :
        ∑ b : Fin B, star (vCell (eCell.symm (a, b))) * vCell (eCell.symm (a, b)) =
          (B : ℂ)⁻¹ := by
      rw [Finset.sum_eq_single a]
      · rw [show vCell (eCell.symm (a, a)) = ((Real.sqrt (B : ℝ) : ℂ))⁻¹ by simp [vCell, eCell],
          star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hBpos.le, Complex.ofReal_natCast]
      · intro b _ hba; simp [vCell, eCell, Ne.symm hba]
      · intro h; exact (h (Finset.mem_univ a)).elim
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne B))]
  let L₁ : Layer Γ KrausGate (Qudits (Fin N) B) (Qudits (Fin N) B) :=
    Layer.single b₀ (resetFamily vCell)
  let circ : Circuit Γ KrausGate (Qudits (Fin N) d) (Qudits (Fin N) B) :=
    (Circuit.ofLayer L₀).comp (Circuit.ofLayer L₁)
  refine ⟨circ.map KrausGate.ev, ⟨circ, ?_, ?_, rfl, ?_, ?_⟩, ?_⟩
  · refine Circuit.Forall.comp _ ⟨Layer.forall_ofOnsite _ fun _ ↦ isTP_resetFamily h0sum,
      fun _ ↦ trivial⟩
      ⟨⟨fun ⟨b, hb⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hb; exact isTP_resetFamily hvCell,
        fun _ ↦ (KrausFamily.isUnitary_single (one_mem _)).isTP⟩, fun _ ↦ trivial⟩
  · refine (Circuit.depth_comp _ _).trans ?_
    rw [Circuit.depth_ofLayer, Circuit.depth_ofLayer, Layer.depth_ofOnsite, zero_add]
    exact Layer.depth_le_one _
  · exact (Circuit.isUnbranched_ofLayer _).comp (Circuit.isUnbranched_ofLayer _)
  · refine (Circuit.isDimBounded_ofLayer L₀ (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)).comp
      (Circuit.isDimBounded_ofLayer L₁ (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)) <;>
      simp [Qudits, NeZero.pos]
  · rw [Circuit.map_comp, LinearMap.comp_apply]
    let p₀ : L₀.Index := (fun b ↦ (Finset.notMem_empty _ b.property).elim, fun _ ↦ (0 : Fin d))
    have hL₀ : (Circuit.ofLayer L₀).map KrausGate.ev
        (vecMulVec (Pi.single (0 : Config (Qudits (Fin N) d)) 1)
          (star (Pi.single (0 : Config (Qudits (Fin N) d)) 1))) =
        vecMulVec (Pi.single (0 : Config (Qudits (Fin N) B)) 1)
          (star (Pi.single (0 : Config (Qudits (Fin N) B)) 1)) := by
      rw [map_vecMulVec_ofLayer, Finset.sum_eq_single p₀]
      · have hp₀ : L₀.kraus KrausGate.ev p₀ *ᵥ Pi.single (0 : Config (Qudits (Fin N) d)) 1 =
            Pi.single (0 : Config (Qudits (Fin N) B)) 1 := by
          funext y; simp only [mulVec_single, MulOpposite.op_one, one_smul, col_apply]
          dsimp only [L₀]; rw [Layer.kraus_ofOnsite, piKronecker_apply]
          change (∏ s : Fin N, if (0 : Fin d) = 0 then e0 (y s) else 0) = _
          by_cases hy : y = 0
          · subst hy; simp [e0]
          · obtain ⟨s, hs⟩ := Function.ne_iff.mp hy
            rw [Pi.single_eq_of_ne hy]
            exact Finset.prod_eq_zero (Finset.mem_univ s) (by simpa [e0, Pi.single_apply] using hs)
        rw [hp₀]
      · intro p _ hp
        have ⟨s, hs⟩ : ∃ s : L₀.Free, p.2 s ≠ (0 : Fin d) := by
          by_contra hall; push Not at hall
          exact hp (Prod.ext (funext fun b ↦ (Finset.notMem_empty _ b.property).elim) (funext hall))
        have hz : L₀.kraus KrausGate.ev p *ᵥ Pi.single (0 : Config (Qudits (Fin N) d)) 1 = 0 := by
          funext y; simp only [mulVec_single, MulOpposite.op_one, one_smul, col_apply]
          dsimp only [L₀]; rw [Layer.kraus_ofOnsite, piKronecker_apply]
          let x : Fin d := p.2 s
          exact Finset.prod_eq_zero (Finset.mem_univ s.val) (by
            change (if (0 : Fin d) = x then e0 (y s.val) else 0) = 0
            exact ite_eq_right fun h ↦ hs h.symm)
        rw [hz, star_zero, vecMulVec_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL₀, map_vecMulVec_ofLayer]
    let : Unique L₁.cells := ⟨⟨⟨b₀, Finset.mem_singleton_self b₀⟩⟩,
      fun b ↦ Subtype.ext (Finset.mem_singleton.mp b.property)⟩
    let q₀ : L₁.Index := (fun ⟨b', hb'⟩ ↦ by
      obtain rfl := Finset.mem_singleton.mp hb'
      exact (0 : RegionConfig (Qudits (Fin N) B) (Γ.cell b')), fun _ ↦ ())
    have hq₀_def : q₀.1 default = (0 : RegionConfig (Qudits (Fin N) B) (Γ.cell b₀)) := rfl
    rw [Finset.sum_eq_single q₀]
    · have hq₀_vec : L₁.kraus KrausGate.ev q₀ *ᵥ Pi.single (0 : Config (Qudits (Fin N) B)) 1 =
          bellState N B hN := by
        funext y
        simp only [mulVec_single, MulOpposite.op_one, one_smul, col_apply, Layer.kraus_apply]
        rw [Fintype.prod_unique]
        have hcell : (L₁.gate default).ev (q₀.1 default) (fun v ↦ y v.val) (fun _ ↦ 0) =
            vCell (fun v ↦ y v.val) := by
          let x : RegionConfig (Qudits (Fin N) B) (Γ.cell b₀) := q₀.1 default
          change (if (0 : RegionConfig (Qudits (Fin N) B) (Γ.cell b₀)) = x then
            vCell (fun v ↦ y v.val) else 0) = _
          have hx : x = 0 := hq₀_def; simp only [hx, ↓reduceIte]
        have hiff (i : Fin N) : i ∉ L₁.cells.biUnion Γ.cell ↔ 2 ≤ i.val := by
          rw [Layer.free_single_iff, hb₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            Fin.ext_iff]; change ¬ (i.val = 0 ∨ i.val = 1) ↔ 2 ≤ i.val; omega
        have hfree : (∏ s : L₁.Free, (L₁.onsite s).op (q₀.2 s) (y s.val) 0) =
            if ∀ i : Fin N, 2 ≤ i.val → y i = 0 then 1 else 0 := by
          have h1 (s : L₁.Free) : (L₁.onsite s).op (q₀.2 s) (y s.val) 0 =
              if y s.val = 0 then 1 else 0 := by
            change (1 : Matrix (Fin B) (Fin B) ℂ) (y s.val) 0 = _; exact Matrix.one_apply
          simp_rw [h1]
          by_cases hc : ∀ i : Fin N, 2 ≤ i.val → y i = 0
          · rw [ite_eq_left hc]
            exact Finset.prod_eq_one fun s _ ↦ ite_eq_left (hc s.val ((hiff s.val).mp s.property))
          · rw [ite_eq_right hc]; push Not at hc; obtain ⟨i, hi, hne⟩ := hc
            exact Finset.prod_eq_zero (Finset.mem_univ ⟨i, (hiff i).mpr hi⟩) (ite_eq_right hne)
        change (L₁.gate default).ev (q₀.1 default) (fun v ↦ y v.val) (fun _ ↦ 0) *
          (∏ s : L₁.Free, (L₁.onsite s).op (q₀.2 s) (y s.val) 0) = _
        rw [hcell, hfree]; simp only [bellState, vCell]
        by_cases h1 : y ⟨0, by omega⟩ = y ⟨1, by omega⟩ <;>
          by_cases h2 : ∀ i : Fin N, 2 ≤ i.val → y i = 0 <;> simp [h1, h2]
      rw [hq₀_vec]
    · intro q _ hq
      have hne : q.1 default ≠ (0 : RegionConfig (Qudits (Fin N) B) (Γ.cell b₀)) := fun heq ↦
        hq (Prod.ext (funext fun b ↦ by rw [Unique.eq_default b]; exact heq.trans hq₀_def.symm)
          (funext fun s ↦ show q.2 s = q₀.2 s from Subsingleton.elim (α := PUnit) _ _))
      have hz : L₁.kraus KrausGate.ev q *ᵥ Pi.single (0 : Config (Qudits (Fin N) B)) 1 = 0 := by
        funext y
        simp only [mulVec_single, MulOpposite.op_one, one_smul, col_apply, Layer.kraus_apply]
        rw [Fintype.prod_unique]
        let x : RegionConfig (Qudits (Fin N) B) (Γ.cell b₀) := q.1 default
        change (if (0 : RegionConfig (Qudits (Fin N) B) (Γ.cell b₀)) = x
          then vCell (fun v ↦ y v.val) else 0) * _ = 0
        rw [ite_eq_right fun heq ↦ hne heq.symm, zero_mul]
      rw [hz, star_zero, vecMulVec_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Depth-`1` enlarged-site preparation of the `B`-Bell pair on the ring.** -/
theorem isBoundedProtocol_bellState_ring {N B d : ℕ} [NeZero B] [NeZero d] (hN : 2 ≤ N) :
    ∃ Φ, IsBoundedProtocol (Geometry.ring N) (max d B) 1 Φ ∧
      Φ (vecMulVec (Pi.single (0 : Config (Qudits (Fin N) d)) 1)
          (star (Pi.single (0 : Config (Qudits (Fin N) d)) 1))) =
        vecMulVec (bellState N B hN) (star (bellState N B hN)) := by
  have : NeZero N := ⟨by omega⟩
  refine isBoundedProtocol_bellState_of_cell hN (⟨0, by omega⟩ : (Geometry.ring N).Cell) ?_
  rw [Geometry.ring_cell, show (⟨0, by omega⟩ : Fin N) + 1 = ⟨1, by omega⟩ from
    Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < N by omega)])]

/-- **Depth-`1` enlarged-site preparation of the `B`-Bell pair on the open chain.** -/
theorem isBoundedProtocol_bellState_chain {N B d : ℕ} [NeZero B] [NeZero d] (hN : 2 ≤ N) :
    ∃ Φ, IsBoundedProtocol (Geometry.graph (SimpleGraph.pathGraph N)) (max d B) 1 Φ ∧
      Φ (vecMulVec (Pi.single (0 : Config (Qudits (Fin N) d)) 1)
          (star (Pi.single (0 : Config (Qudits (Fin N) d)) 1))) =
        vecMulVec (bellState N B hN) (star (bellState N B hN)) :=
  isBoundedProtocol_bellState_of_cell hN
    (Geometry.pathCell (p := ⟨0, by omega⟩) (p' := ⟨1, by omega⟩) rfl)
    (Geometry.pathCell_cell rfl)

end BellState

/-- `portEncodedPure e v` is the pure state `|J_e v⟩⟨J_e v|` for the sitewise basis inclusion. -/
theorem portEncodedPure_eq {N W d : ℕ} {α : Fin N → Type} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)]
    (e : ∀ i, α i ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (v : Config α → ℂ) :
    portEncodedPure e v =
      vecMulVec
        (basisInclusion ((Function.Embedding.piCongrRight e).trans
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding) *ᵥ v)
        (star (basisInclusion ((Function.Embedding.piCongrRight e).trans
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding) *ᵥ v)) := by
  unfold portEncodedPure
  rw [map_encodeCircuit, reindexAlgEquiv_eq_basisInclusion_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, basisInclusion_mul_basisInclusion,
    Matrix.mul_assoc (basisInclusion _ * _), ← conjTranspose_mul,
    basisInclusion_mul_basisInclusion, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]

/-! ### Asymptotic preparation for unbounded intermediate dimension `B(N) = d ^ N` -/

/-- **Depth-`1` enlarged-site asymptotic conversion for unbounded `B(N) = d ^ N`.** -/
theorem isAsymptoticConversion_bellState_unbounded_ring {d : ℕ} [NeZero d] :
    IsAsymptoticConversion (fun N ↦ Geometry.ring N)
      (X := fun N ↦ Qudits (Fin N) d) (Z := fun N ↦ Qudits (Fin N) (d ^ N))
      (fun N ↦ vecMulVec (Pi.single (0 : Config (Qudits (Fin N) d)) 1)
        (star (Pi.single (0 : Config (Qudits (Fin N) d)) 1)))
      (fun N ↦ if hN : 2 ≤ N then
        vecMulVec (bellState N (d ^ N) hN) (star (bellState N (d ^ N) hN)) else 0) := by
  refine ⟨0, 1, fun _ ↦ 0, zero_le_one, tendsto_const_nhds, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  obtain ⟨Φ, hΦ, hmap⟩ := isBoundedProtocol_bellState_ring (N := N) (B := d ^ N) (d := d) hN
  refine ⟨1, by simp, Φ, hΦ.isProtocol, ?_⟩
  rw [dite_eq_left hN, hmap, sub_self, traceNorm_zero]

end QuantumCircuit
