/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QICLean.Analysis.Isometry.IsometricDomainExtension
import QICLean.Analysis.Real.LogPowerAbsorption
import QICLean.Circuit.Compile.DilationOutput
import QICLean.Circuit.Compile.PortLightCone
import QICLean.Circuit.Geometry.Graph
import QICLean.Circuit.Geometry.Ring
import QICLean.Circuit.Model.Approximate

/-!
# Depth lower bounds and unbounded-dimension sharpness on port geometries

Combining the cut Schmidt-rank light cones of `PortLightCone` with an explicit depth-`1`
enlarged-site preparation of the `B`-dimensional Bell pair `bellState N B` proves:

* **Quantitative tightness:** any fixed-physical-qudit unitary dilation on `portRing` or
  `portChain` with arbitrary local ancillas realizing the encoded `B`-Bell pair to trace-norm
  error `ε` satisfies `(1 - 2ε) B ≤ d ^ (4 * T)` (`portRing`) and
  `(1 - 2ε) B ≤ d ^ (2 * T)` (`portChain`), giving `log B / (4 log d) ≤ T` and
  `log B / (2 log d) ≤ T` at `ε = 0` (`2 ≤ d`), matching the `2 ⌈log_d B⌉` compiler overhead
  up to a universal constant.
* **Asymptotic separation for unbounded `B(N)`:** for `B(N) = d ^ N` (`2 ≤ d`), a depth-`1`
  enlarged-site protocol achieves an exact asymptotic conversion, whereas no `O(polylog N)`-depth
  fixed-physical-qudit `portRing` or `portChain` unitary dilation with arbitrary local ancillas
  can approximate these states with vanishing trace-norm error.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, Supplemental Material, proof of Proposition 2,
  p. 8, and main text, paragraph "Phases of matter".
-/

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
  let cfg (b : Fin B) : Config (Qudits (Fin N) B) := fun i ↦ if i.val < 2 then b else 0
  have heq (σ : Config (Qudits (Fin N) B)) :
      (σ ⟨0, by omega⟩ = σ ⟨1, by omega⟩ ∧ ∀ i : Fin N, 2 ≤ i.val → σ i = 0) ↔
        σ = cfg (σ ⟨0, by omega⟩) := by
    refine ⟨fun ⟨h01, hr⟩ ↦ funext fun i ↦ ?_, fun h ↦
      ⟨by simpa [cfg] using (congrFun h ⟨1, by omega⟩).symm, fun i hi ↦ ?_⟩⟩
    · by_cases hi : i.val < 2
      · rcases (show i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ by
            simp only [Fin.ext_iff]; omega) with h | h <;> (rw [h]; simp [cfg, h01])
      · dsimp only [cfg]; rw [ite_eq_right hi, hr i (by omega)]
    · have hhi := congrFun h i; dsimp only [cfg] at hhi
      rwa [ite_eq_right (show ¬ i.val < 2 by omega)] at hhi
  have hsq : ‖(WithLp.toLp 2 (bellState N B hN) :
      EuclideanSpace ℂ (Config (Qudits (Fin N) B)))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_of_injective cfg
      (fun _ _ h ↦ by simpa [cfg] using congrFun h ⟨0, by omega⟩) _ _
      (fun σ hσ ↦ by
        change ‖bellState N B hN σ‖ ^ 2 = 0; unfold bellState
        rw [ite_eq_right fun hc ↦ hσ ⟨σ ⟨0, by omega⟩, ((heq σ).mp hc).symm⟩]; simp)
      fun _ ↦ rfl]
    have hterm (b : Fin B) : ‖bellState N B hN (cfg b)‖ ^ 2 = (B : ℝ)⁻¹ := by
      unfold bellState
      rw [ite_eq_left ((heq _).mpr (by rw [show cfg b ⟨0, by omega⟩ = b by simp [cfg]])),
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hBpos.le]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hBpos.ne']
  nlinarith [norm_nonneg (WithLp.toLp 2 (bellState N B hN) :
    EuclideanSpace ℂ (Config (Qudits (Fin N) B)))]

/-- The Bell state `bellState N B hN` has exact cut Schmidt rank `B` across `{0}`. -/
theorem cutRank_bellState {N B : ℕ} [NeZero B] (hN : 2 ≤ N) :
    cutRank (prefixSites N 1) (bellState N B hN) = B := by
  refine le_antisymm ?_ ?_
  · have hcard : (prefixSites N 1).card = 1 := by
      rw [show prefixSites N 1 = {⟨0, by omega⟩} by ext i; simp [Fin.ext_iff],
        Finset.card_singleton]
    simpa [Qudits, hcard] using cutRank_le_prod_card (D := prefixSites N 1) (bellState N B hN)
  · let rEmb : Fin B → RegionConfig (Qudits (Fin N) B) (prefixSites N 1) := fun b _ ↦ b
    let cEmb : Fin B → ComplConfig (Qudits (Fin N) B) (prefixSites N 1) :=
      fun b v ↦ if v.1.val = 1 then b else 0
    have hsub : (cutMatrix (prefixSites N 1) (bellState N B hN)).submatrix rEmb cEmb =
        ((Real.sqrt (B : ℝ) : ℂ))⁻¹ • (1 : Matrix (Fin B) (Fin B) ℂ) := by
      ext a b
      simp only [submatrix_apply, cutMatrix_apply, Matrix.smul_apply, one_apply, smul_eq_mul,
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
            rw [Matrix.rank, Matrix.mulVecLin_one, LinearMap.range_id, finrank_top,
              Module.finrank_fin_fun]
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
  rw [Matrix.sum_apply, one_apply]
  have hterm (x : α) : ((Matrix.of fun y c ↦ if c = x then v y else 0)ᴴ *
      Matrix.of fun y c ↦ if c = x then v y else 0) a b = if a = x ∧ b = x then 1 else 0 := by
    simp only [mul_apply, conjTranspose_apply, Matrix.of_apply]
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
        invFun := fun p v ↦ if v.1.val = 0 then p.1 else p.2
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
    let p₀ : L₀.Index := (fun b ↦ (Finset.notMem_empty _ b.2).elim, fun _ ↦ (0 : Fin d))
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
          exact hp (Prod.ext (funext fun b ↦ (Finset.notMem_empty _ b.2).elim) (funext hall))
        have hz : L₀.kraus KrausGate.ev p *ᵥ Pi.single (0 : Config (Qudits (Fin N) d)) 1 = 0 := by
          funext y; simp only [mulVec_single, MulOpposite.op_one, one_smul, col_apply]
          dsimp only [L₀]; rw [Layer.kraus_ofOnsite, piKronecker_apply]
          let x : Fin d := p.2 s
          exact Finset.prod_eq_zero (Finset.mem_univ s.1) (by
            change (if (0 : Fin d) = x then e0 (y s.1) else 0) = 0
            exact ite_eq_right fun h ↦ hs h.symm)
        rw [hz, star_zero, vecMulVec_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL₀, map_vecMulVec_ofLayer]
    let : Unique L₁.cells := ⟨⟨⟨b₀, Finset.mem_singleton_self b₀⟩⟩,
      fun b ↦ Subtype.ext (Finset.mem_singleton.mp b.2)⟩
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
        have hcell : (L₁.gate default).ev (q₀.1 default) (fun v ↦ y v.1) (fun _ ↦ 0) =
            vCell (fun v ↦ y v.1) := by
          let x : RegionConfig (Qudits (Fin N) B) (Γ.cell b₀) := q₀.1 default
          change (if (0 : RegionConfig (Qudits (Fin N) B) (Γ.cell b₀)) = x then
            vCell (fun v ↦ y v.1) else 0) = _
          have hx : x = 0 := hq₀_def; simp only [hx, ↓reduceIte]
        have hiff (i : Fin N) : i ∉ L₁.cells.biUnion Γ.cell ↔ 2 ≤ i.val := by
          rw [Layer.free_single_iff, hb₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            Fin.ext_iff]; change ¬ (i.val = 0 ∨ i.val = 1) ↔ 2 ≤ i.val; omega
        have hfree : (∏ s : L₁.Free, (L₁.onsite s).op (q₀.2 s) (y s.1) 0) =
            if ∀ i : Fin N, 2 ≤ i.val → y i = 0 then 1 else 0 := by
          have h1 (s : L₁.Free) : (L₁.onsite s).op (q₀.2 s) (y s.1) 0 =
              if y s.1 = 0 then 1 else 0 := by
            change (1 : Matrix (Fin B) (Fin B) ℂ) (y s.1) 0 = _; exact one_apply
          simp_rw [h1]
          by_cases hc : ∀ i : Fin N, 2 ≤ i.val → y i = 0
          · rw [ite_eq_left hc]
            exact Finset.prod_eq_one fun s _ ↦ ite_eq_left (hc s.1 ((hiff s.1).mp s.2))
          · rw [ite_eq_right hc]; push Not at hc; obtain ⟨i, hi, hne⟩ := hc
            exact Finset.prod_eq_zero (Finset.mem_univ ⟨i, (hiff i).mpr hi⟩) (ite_eq_right hne)
        change (L₁.gate default).ev (q₀.1 default) (fun v ↦ y v.1) (fun _ ↦ 0) *
          (∏ s : L₁.Free, (L₁.onsite s).op (q₀.2 s) (y s.1) 0) = _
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
          then vCell (fun v ↦ y v.1) else 0) * _ = 0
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

/-! ### Quantitative depth lower bounds on `portRing` and `portChain` -/

section DepthLowerBound

private theorem cutRank_single_le_one {S : Type*} [Fintype S] [DecidableEq S]
    {X : S → Type*} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (A : Finset S) (w₀ : Config X) :
    cutRank A (fun w ↦ if w = w₀ then (1 : ℂ) else 0) ≤ 1 := by
  let p₀ := cutEquiv X A w₀
  let u : RegionConfig X A → ℂ := fun σ ↦ if σ = p₀.1 then 1 else 0
  have hsub : LinearMap.range
      (cutMatrix A (fun w ↦ if w = w₀ then (1 : ℂ) else 0)).mulVecLin ≤ Submodule.span ℂ {u} := by
    rintro _ ⟨v, rfl⟩; rw [Submodule.mem_span_singleton]
    refine ⟨v p₀.2, funext fun σ ↦ ?_⟩
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, cutMatrix_apply, Pi.smul_apply,
      smul_eq_mul, u]
    rw [Finset.sum_eq_single p₀.2]
    · by_cases hσ : σ = p₀.1
      · rw [ite_eq_left hσ, ite_eq_left (by rw [hσ]; exact (cutEquiv X A).symm_apply_apply w₀)]
        ring
      · rw [ite_eq_right hσ, ite_eq_right fun hc ↦
          hσ (congrArg Prod.fst ((Equiv.symm_apply_eq _).mp hc))]; ring
    · intro τ _ hτ
      rw [ite_eq_right fun hc ↦ hτ (congrArg Prod.snd ((Equiv.symm_apply_eq _).mp hc)), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [cutRank, Matrix.rank]
  exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card ({u} : Set _)).trans (by simp))

private theorem sum_comp_le_of_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (f : κ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ x : ι, f (e x) ≤ ∑ y : κ, f y := by
  classical
  rw [← Finset.sum_image (g := e) fun _ _ _ _ h ↦ e.injective h]
  exact Finset.sum_le_univ_sum_of_nonneg hf

private theorem bell_rank_approx_lower_bound {B : ℕ} [NeZero B]
    {α β : Type*} [Fintype α] [Fintype β] {N_sub : Matrix (Fin B × α) (Fin B × β) ℂ}
    {η : α × β → ℂ} (hη : ∑ x : α × β, ‖η x‖ ^ 2 = 1)
    {r : ℕ} (hr : N_sub.rank ≤ r) {δ : ℝ}
    (herr : ∑ i : Fin B × α, ∑ j : Fin B × β,
      ‖N_sub i j -
        (if i.1 = j.1 then ((Real.sqrt (B : ℝ) : ℂ))⁻¹ * η (i.2, j.2) else 0)‖ ^ 2 ≤
          δ) :
    (1 - δ) * (B : ℝ) ≤ (r : ℝ) := by
  classical
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
  have hη' : ∑ y : β, ∑ x : α, ‖η (x, y)‖ ^ 2 = 1 := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun p : α × β ↦ ‖η p‖ ^ 2)]
    exact hη
  let M_sub : Matrix (Fin B × α) (Fin B × β) ℂ := fun i j ↦
    if i.1 = j.1 then ((Real.sqrt (B : ℝ) : ℂ))⁻¹ * η (i.2, j.2) else 0
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin B × α)) :=
    LinearMap.range (Matrix.toEuclideanLin N_sub)
  have hfin : Module.finrank ℂ K ≤ r := by
    have : N_sub.rank = Module.finrank ℂ K := by
      rw [Matrix.rank_eq_finrank_range_toLin N_sub
        (EuclideanSpace.basisFun (Fin B × α) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin B × β) ℂ).toBasis]; rfl
    exact this ▸ hr
  let bK := stdOrthonormalBasis ℂ K
  let mCol (j : Fin B × β) : EuclideanSpace ℂ (Fin B × α) := WithLp.toLp 2 (fun i ↦ M_sub i j)
  let nCol (j : Fin B × β) : EuclideanSpace ℂ (Fin B × α) := WithLp.toLp 2 (fun i ↦ N_sub i j)
  have hnMem (j : Fin B × β) : nCol j ∈ K := ⟨WithLp.toLp 2 (Pi.single j 1), by
    ext i; simp [nCol, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, mulVec,
      dotProduct, Pi.single_apply]⟩
  have hsumP : ∑ j : Fin B × β, ‖mCol j - K.starProjection (mCol j)‖ ^ 2 ≤ δ := by
    refine (Finset.sum_le_sum (g := fun j ↦ ‖mCol j - nCol j‖ ^ 2) fun j _ ↦ ?_).trans ?_
    · have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
        (Submodule.inner_left_of_mem_orthogonal
          (K.sub_mem (Submodule.starProjection_apply_mem K (mCol j)) (hnMem j))
          (Submodule.sub_starProjection_mem_orthogonal (mCol j)))
      rw [sub_add_sub_cancel] at hadd; simp only [← sq] at hadd
      linarith [sq_nonneg ‖K.starProjection (mCol j) - nCol j‖]
    · have hrew : ∑ j : Fin B × β, ‖mCol j - nCol j‖ ^ 2 =
          ∑ i : Fin B × α, ∑ j : Fin B × β, ‖N_sub i j - M_sub i j‖ ^ 2 := by
        simp_rw [EuclideanSpace.norm_sq_eq]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          change ‖M_sub i j - N_sub i j‖ ^ 2 = ‖N_sub i j - M_sub i j‖ ^ 2; rw [norm_sub_rev]
      exact hrew ▸ herr
  have hsumM : ∑ j : Fin B × β, ‖mCol j‖ ^ 2 = 1 := by
    simp_rw [EuclideanSpace.norm_sq_eq]; rw [Fintype.sum_prod_type]
    have hinner (b : Fin B) : ∑ y : β, ∑ p : Fin B × α, ‖M_sub p (b, y)‖ ^ 2 = (B : ℝ)⁻¹ := by
      have hdiag (y : β) : ∑ p : Fin B × α, ‖M_sub p (b, y)‖ ^ 2 =
          (B : ℝ)⁻¹ * ∑ x : α, ‖η (x, y)‖ ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
            simp [M_sub, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
              inv_pow, Real.sq_sqrt hBpos.le]
        · intro a _ hab; exact Finset.sum_eq_zero fun x _ ↦ by simp [M_sub, hab]
        · intro h; exact (h (Finset.mem_univ b)).elim
      simp_rw [hdiag, ← Finset.mul_sum]; rw [hη', mul_one]
    change ∑ b : Fin B, ∑ y : β, ∑ p : Fin B × α, ‖M_sub p (b, y)‖ ^ 2 = 1
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hBpos.ne']
  have hunit (e : EuclideanSpace ℂ (Fin B × α)) (he : ‖e‖ = 1) :
      ∑ j : Fin B × β, ‖⟪e, mCol j⟫_ℂ‖ ^ 2 ≤ (B : ℝ)⁻¹ := by
    rw [Fintype.sum_prod_type]
    have hterm (b : Fin B) (y : β) : ‖⟪e, mCol (b, y)⟫_ℂ‖ ^ 2 ≤
        (B : ℝ)⁻¹ * (∑ x : α, ‖e (b, x)‖ ^ 2) * (∑ x : α, ‖η (x, y)‖ ^ 2) := by
      have hinner : ⟪e, mCol (b, y)⟫_ℂ =
          ((Real.sqrt (B : ℝ) : ℂ))⁻¹ * ∑ x : α, star (e (b, x)) * η (x, y) := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
            simp only [mCol, M_sub, ↓reduceIte, RCLike.inner_apply, Complex.star_def]; ring
        · intro a _ hab; exact Finset.sum_eq_zero fun x _ ↦ by simp [mCol, M_sub, hab]
        · intro h; exact (h (Finset.mem_univ b)).elim
      rw [hinner, norm_mul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hBpos.le, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ by rw [norm_mul, norm_star])) 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x ↦ ‖e (b, x)‖) (fun x ↦ ‖η (x, y)‖)))
        (inv_nonneg.mpr hBpos.le)
    have hesq : ∑ b : Fin B, ∑ x : α, ‖e (b, x)‖ ^ 2 = 1 := by
      have h := congrArg (· ^ 2) he
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h; simpa using h
    calc ∑ b : Fin B, ∑ y : β, ‖⟪e, mCol (b, y)⟫_ℂ‖ ^ 2
        ≤ ∑ b : Fin B, ∑ y : β,
            (B : ℝ)⁻¹ * (∑ x : α, ‖e (b, x)‖ ^ 2) * (∑ x : α, ‖η (x, y)‖ ^ 2) :=
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun y _ ↦ hterm b y
      _ = (B : ℝ)⁻¹ * (∑ b : Fin B, ∑ x : α, ‖e (b, x)‖ ^ 2) *
            (∑ y : β, ∑ x : α, ‖η (x, y)‖ ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = (B : ℝ)⁻¹ := by rw [hesq, hη', mul_one, mul_one]
  have hsumQ : ∑ j : Fin B × β, ‖K.starProjection (mCol j)‖ ^ 2 ≤ (r : ℝ) * (B : ℝ)⁻¹ := by
    have hparseval (j : Fin B × β) : ‖K.starProjection (mCol j)‖ ^ 2 =
        ∑ t : Fin (Module.finrank ℂ K),
          ‖⟪(bK t : EuclideanSpace ℂ (Fin B × α)), mCol j⟫_ℂ‖ ^ 2 := by
      rw [show ‖K.starProjection (mCol j)‖ = ‖K.orthogonalProjectionOnto (mCol j)‖ from rfl,
        ← bK.sum_sq_norm_inner_right (K.orthogonalProjectionOnto (mCol j))]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ?_
      have horth := Submodule.inner_right_of_mem_orthogonal (bK t).2
        (Submodule.sub_starProjection_mem_orthogonal (mCol j))
      rw [inner_sub_right, sub_eq_zero] at horth; exact horth.symm
    simp_rw [hparseval]; rw [Finset.sum_comm]
    calc _ ≤ ∑ _t : Fin (Module.finrank ℂ K), (B : ℝ)⁻¹ :=
          Finset.sum_le_sum fun t _ ↦ hunit _ (bK.orthonormal.1 t)
      _ = (Module.finrank ℂ K : ℝ) * (B : ℝ)⁻¹ := by simp
      _ ≤ (r : ℝ) * (B : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfin) (inv_nonneg.mpr hBpos.le)
  have h1 : (1 : ℝ) ≤ (r : ℝ) * (B : ℝ)⁻¹ + δ := by
    calc (1 : ℝ) = ∑ j : Fin B × β, ‖mCol j‖ ^ 2 := hsumM.symm
      _ = (∑ j : Fin B × β, ‖K.starProjection (mCol j)‖ ^ 2) +
            ∑ j : Fin B × β, ‖mCol j - K.starProjection (mCol j)‖ ^ 2 := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
            (Submodule.inner_right_of_mem_orthogonal
              (Submodule.starProjection_apply_mem K (mCol j))
              (Submodule.sub_starProjection_mem_orthogonal (mCol j)))
          rw [add_sub_cancel] at hadd; simpa only [← sq] using hadd
      _ ≤ (r : ℝ) * (B : ℝ)⁻¹ + δ := add_le_add hsumQ hsumP
  have h2 : (1 - δ) * (B : ℝ) ≤ ((r : ℝ) * (B : ℝ)⁻¹) * (B : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hBpos.le
  rwa [mul_assoc, inv_mul_cancel₀ hBpos.ne', mul_one] at h2

private theorem portEncodedPure_eq {N W d : ℕ} {α : Fin N → Type} [∀ i, Fintype (α i)]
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

private theorem bell_approx_rank_of_vec {N W B d R : ℕ} [NeZero W] [NeZero B] [NeZero d]
    (hN : 2 ≤ N) (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    {F : Fin N × Fin W → Type} [∀ s, Fintype (F s)]
    {φ' : Config (Qudits (Fin N × Fin W) d) → ℂ}
    (hφ'_eval : ∀ σ : Config (Qudits (Fin N) B),
      φ' (((Function.Embedding.piCongrRight b).trans
        (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding) σ) =
          bellState N B hN σ)
    {Ω : Config (fun s ↦ Qudits (Fin N × Fin W) d s × F s) → ℂ}
    {η : EuclideanSpace ℂ (Config F)} (hη_norm : ‖η‖ = 1)
    (hΩ_rank : cutRank (siteCut (prefixSites N 1) W) Ω ≤ R) {ε : ℝ}
    (happrox_sq : ∑ w : Config (fun s ↦ Qudits (Fin N × Fin W) d s × F s),
      ‖Ω w - φ' (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)‖ ^ 2 ≤ 2 * ε) :
    (1 - 2 * ε) * (B : ℝ) ≤ (R : ℝ) := by
  let A := siteCut (prefixSites N 1) W
  let embB := (Function.Embedding.piCongrRight b).trans
    (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding
  let rowMap : Fin B × RegionConfig F A ↪
      RegionConfig (fun s ↦ Qudits (Fin N × Fin W) d s × F s) A :=
    { toFun := fun p v ↦ (b v.1.1 p.1 ⟨v.1, by simp⟩, p.2 v)
      inj' := fun ⟨a₁, f₁⟩ ⟨a₂, f₂⟩ h ↦ Prod.ext
        ((b ⟨0, by omega⟩).injective (funext fun ⟨⟨i, j⟩, hw⟩ ↦ by
          have hi : i = ⟨0, by omega⟩ := by simpa using hw
          subst hi
          exact congrArg Prod.fst (congrFun h ⟨(⟨0, by omega⟩, j), by simp [A]⟩)))
        (funext fun v ↦ congrArg Prod.snd (congrFun h v)) }
  let colMap : Fin B × ComplConfig F A ↪
      ComplConfig (fun s ↦ Qudits (Fin N × Fin W) d s × F s) A :=
    { toFun := fun p v ↦ (b v.1.1 (if v.1.1.val = 1 then p.1 else 0) ⟨v.1, by simp⟩, p.2 v)
      inj' := fun ⟨a₁, f₁⟩ ⟨a₂, f₂⟩ h ↦ Prod.ext
        ((b ⟨1, by omega⟩).injective (funext fun ⟨⟨i, j⟩, hw⟩ ↦ by
          have hi : i = ⟨1, by omega⟩ := by simpa using hw
          subst hi
          simpa using congrArg Prod.fst (congrFun h ⟨(⟨1, by omega⟩, j), by simp [A]⟩)))
        (funext fun v ↦ congrArg Prod.snd (congrFun h v)) }
  let N_sub : Matrix (Fin B × RegionConfig F A) (Fin B × ComplConfig F A) ℂ :=
    (cutMatrix A Ω).submatrix rowMap colMap
  let η_cut : RegionConfig F A × ComplConfig F A → ℂ := fun p ↦ η ((cutEquiv F A).symm p)
  have hη_sq : ∑ p : RegionConfig F A × ComplConfig F A, ‖η_cut p‖ ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hη_norm
    rw [EuclideanSpace.norm_sq_eq, ← (cutEquiv F A).symm.sum_comp] at h; simpa [η_cut] using h
  let pairMap : (Fin B × RegionConfig F A) × (Fin B × ComplConfig F A) ↪
      Config (fun s ↦ Qudits (Fin N × Fin W) d s × F s) :=
    (rowMap.prodMap colMap).trans (cutEquiv _ A).symm.toEmbedding
  have htarget (p : (Fin B × RegionConfig F A) × (Fin B × ComplConfig F A)) :
      φ' (fun s ↦ (pairMap p s).1) * η (fun s ↦ (pairMap p s).2) =
        if p.1.1 = p.2.1 then
          ((Real.sqrt (B : ℝ) : ℂ))⁻¹ * η_cut (p.1.2, p.2.2) else 0 := by
    have hp : pairMap p = (cutEquiv _ A).symm (rowMap p.1, colMap p.2) := rfl
    have hF_eq : (fun s ↦ (pairMap p s).2) = (cutEquiv F A).symm (p.1.2, p.2.2) :=
      funext fun s ↦ by
        rw [hp]
        by_cases hs : s ∈ A
        · rw [cutEquiv_symm_apply_mem (rowMap p.1) (colMap p.2) hs,
            cutEquiv_symm_apply_mem p.1.2 p.2.2 hs]; rfl
        · rw [cutEquiv_symm_apply_not_mem (rowMap p.1) (colMap p.2) hs,
            cutEquiv_symm_apply_not_mem p.1.2 p.2.2 hs]; rfl
    let σ_ij : Config (Qudits (Fin N) B) :=
      fun s ↦ if s.val = 0 then p.1.1 else if s.val = 1 then p.2.1 else 0
    have hZ_eq : (fun s ↦ (pairMap p s).1) = embB σ_ij := funext fun s ↦ by
      rw [hp]; change ((cutEquiv _ A).symm (rowMap p.1, colMap p.2) s).1 =
        b s.1 (σ_ij s.1) ⟨s, by simp⟩
      by_cases hs : s ∈ A
      · have hs0 : s.1.val = 0 := by rw [mem_siteCut, mem_prefixSites] at hs; omega
        rw [cutEquiv_symm_apply_mem (rowMap p.1) (colMap p.2) hs]
        change b s.1 p.1.1 ⟨s, _⟩ = b s.1 (if s.1.val = 0 then p.1.1 else _) ⟨s, _⟩
        rw [ite_eq_left hs0]
      · have hs0 : s.1.val ≠ 0 := by rw [mem_siteCut, mem_prefixSites] at hs; omega
        rw [cutEquiv_symm_apply_not_mem (rowMap p.1) (colMap p.2) hs]
        change b s.1 (if s.1.val = 1 then p.2.1 else 0) ⟨s, _⟩ =
          b s.1 (if s.1.val = 0 then p.1.1 else if s.1.val = 1 then p.2.1 else 0) ⟨s, _⟩
        rw [ite_eq_right hs0]
    have hbell : bellState N B hN σ_ij =
        if p.1.1 = p.2.1 then ((Real.sqrt (B : ℝ) : ℂ))⁻¹ else 0 := by
      unfold bellState; dsimp only [σ_ij]
      refine if_congr ⟨And.left, fun h ↦ ⟨h, fun s hs ↦ ?_⟩⟩ rfl rfl
      simp [show s.val ≠ 0 by omega, show s.val ≠ 1 by omega]
    rw [hZ_eq, hF_eq, hφ'_eval σ_ij, hbell]; split_ifs <;> simp [η_cut]
  have hfrob : ∑ i : Fin B × RegionConfig F A, ∑ j : Fin B × ComplConfig F A,
      ‖N_sub i j -
        (if i.1 = j.1 then ((Real.sqrt (B : ℝ) : ℂ))⁻¹ * η_cut (i.2, j.2) else 0)‖ ^ 2 ≤
        2 * ε := by
    refine le_trans ?_ happrox_sq
    rw [← Fintype.sum_prod_type (f := fun p : (Fin B × RegionConfig F A) ×
      (Fin B × ComplConfig F A) ↦ ‖N_sub p.1 p.2 - (if p.1.1 = p.2.1 then
        ((Real.sqrt (B : ℝ) : ℂ))⁻¹ * η_cut (p.1.2, p.2.2) else 0)‖ ^ 2)]
    have hterm (p : (Fin B × RegionConfig F A) × (Fin B × ComplConfig F A)) :
        ‖N_sub p.1 p.2 - (if p.1.1 = p.2.1 then
            ((Real.sqrt (B : ℝ) : ℂ))⁻¹ * η_cut (p.1.2, p.2.2) else 0)‖ ^ 2 =
        ‖Ω (pairMap p) - φ' (fun s ↦ (pairMap p s).1) * η (fun s ↦ (pairMap p s).2)‖ ^ 2 := by
      rw [← htarget p]; rfl
    simp_rw [hterm]
    exact sum_comp_le_of_embedding pairMap
      (fun w ↦ ‖Ω w - φ' (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)‖ ^ 2) fun _ ↦ sq_nonneg _
  exact bell_rank_approx_lower_bound hη_sq ((Matrix.rank_submatrix_le _ _ _).trans hΩ_rank) hfrob

private theorem bellState_approx_bound_of_cutRank {N W B d : ℕ} [NeZero W] [NeZero B] [NeZero d]
    (hN : 2 ≤ N) {Γ : Geometry (Fin N × Fin W)} {D : Finset (Fin N × Fin W)} {T : ℕ}
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsUnitaryDilation Γ D d T Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i) {ε : ℝ}
    (herr : rectangularTraceNorm
      (Φ' (portEncodedPure a (Pi.single 0 1)) - portEncodedPure b (bellState N B hN)) ≤ ε)
    {R : ℕ}
    (hcut : ∀ {E F : Fin N × Fin W → Type} [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]
      [∀ s, Fintype (F s)] [∀ s, DecidableEq (F s)]
      (c : Circuit Γ KrausGate (fun s ↦ Qudits (Fin N × Fin W) d s × E s)
        (fun s ↦ Qudits (Fin N × Fin W) d s × F s)),
      c.IsDimBounded Dᶜ d → c.depth ≤ T →
      ∀ (p : c.Index) (v : Config (fun s ↦ Qudits (Fin N × Fin W) d s × E s) → ℂ),
        cutRank (siteCut (prefixSites N 1) W) (c.kraus KrausGate.ev p *ᵥ v) ≤
          R * cutRank (siteCut (prefixSites N 1) W) v) :
    (1 - 2 * ε) * (B : ℝ) ≤ (R : ℝ) := by
  let embA := (Function.Embedding.piCongrRight a).trans
    (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding
  let embB := (Function.Embedding.piCongrRight b).trans
    (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).toEmbedding
  let ψ₀ : EuclideanSpace ℂ (Config (Qudits (Fin N) d)) :=
    WithLp.toLp 2 (Pi.single (0 : Config (Qudits (Fin N) d)) 1)
  have hψ₀ : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (0 : Config (Qudits (Fin N) d))] <;>
        simp [ψ₀, Pi.single_apply]
    nlinarith [norm_nonneg ψ₀]
  let φ₀ : EuclideanSpace ℂ (Config (Qudits (Fin N) B)) := WithLp.toLp 2 (bellState N B hN)
  let ψ' : EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)) :=
    WithLp.toLp 2 (basisInclusion embA *ᵥ WithLp.ofLp ψ₀)
  let φ' : EuclideanSpace ℂ (Config (Qudits (Fin N × Fin W) d)) :=
    WithLp.toLp 2 (basisInclusion embB *ᵥ WithLp.ofLp φ₀)
  have herr' : rectangularTraceNorm (Φ' (vecMulVec (WithLp.ofLp ψ') (star (WithLp.ofLp ψ'))) -
      vecMulVec (WithLp.ofLp φ') (star (WithLp.ofLp φ'))) ≤ ε := by
    rwa [portEncodedPure_eq, portEncodedPure_eq] at herr
  have hε : 0 ≤ ε := (rectangularTraceNorm_nonneg _).trans herr'
  obtain ⟨E, F, _, _, _, _, e₀, c, -, hB', hu, -, hd, -, hη_all⟩ :=
    hΦ'.exists_unit_product_approx ψ' φ'
      ((norm_toLp_mulVec_of_isometry _ (basisInclusion_isIsometry _) ψ₀).trans hψ₀)
      ((norm_toLp_mulVec_of_isometry _ (basisInclusion_isIsometry _) φ₀).trans
        (norm_bellState hN)) herr'
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev (hu.mono fun _ h ↦ h.1)
  obtain ⟨η, hη_norm, happrox⟩ := hη_all u.default
  let vIn : Config (fun s ↦ Qudits (Fin N × Fin W) d s × E s) → ℂ := fun w ↦
    if (fun s ↦ (w s).2) = e₀ then ψ' (fun s ↦ (w s).1) else 0
  have hvIn_eq : vIn = fun w ↦ if w = (fun s ↦ (embA 0 s, e₀ s)) then (1 : ℂ) else 0 := by
    funext w
    have hψ'_s : ψ' (fun s ↦ (w s).1) = if (fun s ↦ (w s).1) = embA 0 then 1 else 0 := by
      change (basisInclusion embA *ᵥ Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ)) _ = _
      simp only [mulVec_single, MulOpposite.op_one, one_smul, col_apply, basisInclusion,
        submatrix_apply, id_eq, one_apply]
    simp only [vIn, hψ'_s]
    have hc : ((fun s ↦ (w s).2) = e₀ ∧ (fun s ↦ (w s).1) = embA 0) ↔
        w = fun s ↦ (embA 0 s, e₀ s) :=
      ⟨fun ⟨h2, h1⟩ ↦ funext fun s ↦ Prod.ext (congrFun h1 s) (congrFun h2 s),
        fun h ↦ by rw [h]; exact ⟨rfl, rfl⟩⟩
    by_cases h2 : (fun s ↦ (w s).2) = e₀
    · by_cases h1 : (fun s ↦ (w s).1) = embA 0
      · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left (hc.mp ⟨h2, h1⟩)]
      · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right fun h ↦ h1 (hc.mpr h).2]
    · rw [ite_eq_right h2, ite_eq_right fun h ↦ h2 (hc.mpr h).1]
  have hΩ_rank :
      cutRank (siteCut (prefixSites N 1) W) (c.kraus KrausGate.ev u.default *ᵥ vIn) ≤ R := by
    have h1 := cutRank_single_le_one (siteCut (prefixSites N 1) W) (fun s ↦ (embA 0 s, e₀ s))
    rw [← hvIn_eq] at h1
    exact (hcut c hB' hd u.default vIn).trans (by simpa using Nat.mul_le_mul_left R h1)
  have hφ'_eval (σ : Config (Qudits (Fin N) B)) :
      (WithLp.ofLp φ') (embB σ) = bellState N B hN σ := by
    change (basisInclusion embB *ᵥ bellState N B hN) (embB σ) = _
    rw [mulVec, dotProduct, Finset.sum_eq_single σ]
    · simp [basisInclusion, one_apply]
    · intro x _ hx; simp [basisInclusion, one_apply, hx.symm]
    · simp
  have happrox_sq : ∑ w : Config (fun s ↦ Qudits (Fin N × Fin W) d s × F s),
      ‖(c.kraus KrausGate.ev u.default *ᵥ vIn) w -
        (WithLp.ofLp φ') (fun s ↦ (w s).1) * η (fun s ↦ (w s).2)‖ ^ 2 ≤ 2 * ε := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) happrox 2
    rw [Real.sq_sqrt (by linarith), EuclideanSpace.norm_sq_eq] at hsq
    simpa only [PiLp.sub_apply, WithLp.ofLp_toLp] using hsq
  exact bell_approx_rank_of_vec hN b hφ'_eval hη_norm hΩ_rank happrox_sq

/-- **Approximate depth lower bound on `portRing`:** `(1 - 2ε) B ≤ d ^ (4 * T)`. -/
theorem IsUnitaryDilation.bellState_approx_bound_portRing {N W B d T : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsUnitaryDilation (Geometry.portRing N W) D d T Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i) {ε : ℝ}
    (herr : rectangularTraceNorm
      (Φ' (portEncodedPure a (Pi.single 0 1)) - portEncodedPure b (bellState N B hN)) ≤ ε) :
    (1 - 2 * ε) * (B : ℝ) ≤ (d : ℝ) ^ (4 * T) := by
  exact_mod_cast bellState_approx_bound_of_cutRank hN hΦ' a b herr (R := d ^ (4 * T))
    fun c hB' hd p v ↦ by
      rw [← intervalSites_zero N 1]
      exact (c.cutRank_kraus_mulVec_le_portRing KrausGate.ev
          (hB'.mono (Finset.subset_compl_iff_disjoint_left.mpr hD) le_rfl) 0 1 p v).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right NeZero.one_le (by omega)))

/-- **Approximate depth lower bound on `portChain`:** `(1 - 2ε) B ≤ d ^ (2 * T)`. -/
theorem IsUnitaryDilation.bellState_approx_bound_portChain {N W B d T : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsUnitaryDilation (Geometry.portChain N W) D d T Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i) {ε : ℝ}
    (herr : rectangularTraceNorm
      (Φ' (portEncodedPure a (Pi.single 0 1)) - portEncodedPure b (bellState N B hN)) ≤ ε) :
    (1 - 2 * ε) * (B : ℝ) ≤ (d : ℝ) ^ (2 * T) := by
  exact_mod_cast bellState_approx_bound_of_cutRank hN hΦ' a b herr (R := d ^ (2 * T))
    fun c hB' hd p v ↦
      (c.cutRank_kraus_mulVec_le_portChain KrausGate.ev
          (hB'.mono (Finset.subset_compl_iff_disjoint_left.mpr hD) le_rfl) 1 p v).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right NeZero.one_le (by omega)))

private theorem depth_lower_bound_of_pow {B d c T : ℕ} [NeZero B] (hc : 0 < c)
    (h : (B : ℝ) ≤ (d : ℝ) ^ (c * T)) :
    B ≤ d ^ (c * T) ∧
      (2 ≤ d → Real.log (B : ℝ) / ((c : ℝ) * Real.log (d : ℝ)) ≤ (T : ℝ)) := by
  refine ⟨by exact_mod_cast h, fun hd2 ↦ ?_⟩
  have hdlog : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos B)) h
  rw [Real.log_pow, Nat.cast_mul] at hlog
  rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hc) hdlog)]; linarith

/-- **Exact depth lower bound on `portRing` (tightness of `2 ⌈log_d B⌉`).** -/
theorem IsUnitaryDilation.bellState_depth_lower_bound_portRing {N W B d T : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsUnitaryDilation (Geometry.portRing N W) D d T Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (hexact : Φ' (portEncodedPure a (Pi.single 0 1)) = portEncodedPure b (bellState N B hN)) :
    B ≤ d ^ (4 * T) ∧ (2 ≤ d → Real.log (B : ℝ) / (4 * Real.log (d : ℝ)) ≤ (T : ℝ)) := by
  have hreal := hΦ'.bellState_approx_bound_portRing hN hD a b
    (by rw [hexact, sub_self, rectangularTraceNorm_zero])
  simpa using depth_lower_bound_of_pow (c := 4) (by omega) (by simpa using hreal)

/-- **Exact depth lower bound on `portChain` (tightness of `2 ⌈log_d B⌉`).** -/
theorem IsUnitaryDilation.bellState_depth_lower_bound_portChain {N W B d T : ℕ}
    [NeZero W] [NeZero B] [NeZero d] (hN : 2 ≤ N)
    {D : Finset (Fin N × Fin W)} (hD : Disjoint D (portWires N W))
    {Φ' : Module.End ℂ (Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ)}
    (hΦ' : IsUnitaryDilation (Geometry.portChain N W) D d T Φ')
    (a : ∀ i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (b : ∀ i, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) i)
    (hexact : Φ' (portEncodedPure a (Pi.single 0 1)) = portEncodedPure b (bellState N B hN)) :
    B ≤ d ^ (2 * T) ∧ (2 ≤ d → Real.log (B : ℝ) / (2 * Real.log (d : ℝ)) ≤ (T : ℝ)) := by
  have hreal := hΦ'.bellState_approx_bound_portChain hN hD a b
    (by rw [hexact, sub_self, rectangularTraceNorm_zero])
  simpa using depth_lower_bound_of_pow (c := 2) (by omega) (by simpa using hreal)

end DepthLowerBound

/-! ### Asymptotic separation for unbounded intermediate dimension `B(N) = d ^ N` -/

section AsymptoticSeparation

private theorem not_eventually_linear_le_polylog {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (p : ℕ) :
    ¬ ∀ᶠ N : ℕ in atTop, ((N : ℝ) - 1) / c ≤ C * (1 + Real.log ((N : ℝ) + 1)) ^ p := by
  intro hev; obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let K : ℝ := c * (C + 1); have hK : 0 < K := by positivity
  let r : ℝ := 1 / ((p + 1 : ℕ) : ℝ)
  obtain ⟨A, hA1, hAM, hbound⟩ := Real.exists_log_rpow_absorption 2 1 ((1 / (2 * K)) ^ r)
    (max (N₀ : ℝ) 4) r zero_le_one (by positivity) (by positivity)
  let N : ℕ := Nat.ceil A
  have hNA : A ≤ (N : ℝ) := Nat.le_ceil A
  have hNN₀ : N₀ ≤ N := by exact_mod_cast (le_max_left (N₀ : ℝ) 4).trans (hAM.trans hNA)
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := (le_max_right (N₀ : ℝ) 4).trans (hAM.trans hNA)
  have hNA1 : (N : ℝ) ≤ A + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hstep : 1 + Real.log ((N : ℝ) + 1) ≤ 2 + 1 * Real.log (A + 1) := by
    have hlog := Real.log_le_log (by linarith) (show (N : ℝ) + 1 ≤ 2 * (A + 1) by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog; linarith
  have hlogN : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpow := pow_le_pow_left₀ (by linarith) (hstep.trans hbound) (p + 1)
  rw [mul_pow, show ((1 / (2 * K)) ^ r) ^ (p + 1) = 1 / (2 * K) by
      simpa [r, one_div] using Real.rpow_inv_natCast_pow (by positivity : 0 ≤ 1 / (2 * K))
        (Nat.succ_ne_zero p),
    show (A ^ r) ^ (p + 1) = A by
      simpa [r, one_div] using Real.rpow_inv_natCast_pow (by linarith : 0 ≤ A)
        (Nat.succ_ne_zero p)] at hpow
  have h1 : (N : ℝ) - 1 ≤ c * C * (1 + Real.log ((N : ℝ) + 1)) ^ p := by
    have h := hN₀ N hNN₀; rw [div_le_iff₀ hc] at h; linarith
  have h2 : c * C * (1 + Real.log ((N : ℝ) + 1)) ^ p ≤ K * (1 / (2 * K) * A) :=
    (mul_le_mul_of_nonneg_right (by dsimp only [K]; nlinarith) (pow_nonneg (by linarith) p)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.le_succ p)) hK.le).trans
        (mul_le_mul_of_nonneg_left hpow hK.le))
  have h3 : K * (1 / (2 * K) * A) = A / 2 := by field_simp [hK.ne']
  linarith

private theorem not_polylog_of_approx_bound {d c : ℕ} [NeZero d] (hd : 2 ≤ d) (hc : 0 < c)
    {P : (N : ℕ) → 2 ≤ N → ℕ → ℝ → Prop}
    (hbound : ∀ N (hN : 2 ≤ N) T ε,
      P N hN T ε → (1 - 2 * ε) * ((d ^ N : ℕ) : ℝ) ≤ (d : ℝ) ^ (c * T)) :
    ¬ ∃ (p : ℕ) (C : ℝ) (ε : ℕ → ℝ), 0 ≤ C ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ (hN : 2 ≤ N), ∃ T : ℕ,
        (T : ℝ) ≤ C * (1 + Real.log ((N : ℝ) + 1)) ^ p ∧ P N hN T (ε N) := by
  rintro ⟨p, C, ε, hC, hε, hev⟩
  have hεsmall : ∀ᶠ N in atTop, ε N ≤ 1 / 4 :=
    (hε.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  refine not_eventually_linear_le_polylog (Nat.cast_pos.mpr hc) hC p ?_
  filter_upwards [hev, hεsmall, eventually_ge_atTop 2] with N hN hεN hN2
  obtain ⟨T, hT, hP⟩ := hN hN2
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpow_le : (d : ℝ) ^ (N - 1) ≤ (d : ℝ) ^ (c * T) := by
    have hstep : (d : ℝ) ^ (N - 1) ≤ (1 / 2 : ℝ) * (d : ℝ) ^ N := by
      conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ d by positivity) (N - 1)]
    exact hstep.trans ((by push_cast; gcongr; linarith :
      (1 / 2 : ℝ) * (d : ℝ) ^ N ≤ (1 - 2 * ε N) * ((d ^ N : ℕ) : ℝ)).trans
        (hbound N hN2 T (ε N) hP))
  have hnat : N - 1 ≤ c * T :=
    (Nat.pow_le_pow_iff_right (show 1 < d by omega)).mp (by exact_mod_cast hpow_le)
  have hreal : ((N : ℝ) - 1) / (c : ℝ) ≤ (T : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hc)]
    have h1 : ((N - 1 : ℕ) : ℝ) ≤ ((c * T : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul] at h1; linarith
  exact hreal.trans hT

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
  rw [dite_eq_left hN, hmap, sub_self, rectangularTraceNorm_zero]

/-- **Asymptotic separation on `portRing` for unbounded `B(N) = d ^ N`.** No `O(polylog N)`-depth
family of fixed-physical-qudit unitary dilations on `portRing` with arbitrary local ancillas can
approximate `bellState N (d ^ N)` with vanishing trace-norm error. -/
theorem not_polylog_portRing_bellState_unbounded {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : ℕ → ℕ) [∀ N, NeZero (W N)]
    (D : ∀ N, Finset (Fin N × Fin (W N))) (hD : ∀ N, Disjoint (D N) (portWires N (W N)))
    (a : ∀ N i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i)
    (b : ∀ N i, Fin (d ^ N) ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i) :
    ¬ ∃ (p : ℕ) (C : ℝ) (ε : ℕ → ℝ), 0 ≤ C ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ (hN : 2 ≤ N), ∃ (T : ℕ) (Φ' : _),
        (T : ℝ) ≤ C * (1 + Real.log ((N : ℝ) + 1)) ^ p ∧
        IsUnitaryDilation (Geometry.portRing N (W N)) (D N) d T Φ' ∧
        rectangularTraceNorm
          (Φ' (portEncodedPure (a N) (Pi.single 0 1)) -
            portEncodedPure (b N) (bellState N (d ^ N) hN)) ≤ ε N := by
  rintro ⟨p, C, ε, hC, hε, hev⟩
  exact not_polylog_of_approx_bound hd (c := 4) (by omega)
    (P := fun N hN T δ ↦ ∃ Φ', IsUnitaryDilation (Geometry.portRing N (W N)) (D N) d T Φ' ∧
      rectangularTraceNorm
        (Φ' (portEncodedPure (a N) (Pi.single 0 1)) -
          portEncodedPure (b N) (bellState N (d ^ N) hN)) ≤ δ)
    (fun N hN T δ ⟨Φ', hΦ', herr⟩ ↦
      hΦ'.bellState_approx_bound_portRing hN (hD N) (a N) (b N) herr)
    ⟨p, C, ε, hC, hε, hev.mono fun _ hN h2 ↦
      let ⟨T, Φ', hT, hΦ', herr⟩ := hN h2; ⟨T, hT, Φ', hΦ', herr⟩⟩

/-- **Asymptotic separation on `portChain` for unbounded `B(N) = d ^ N`.** -/
theorem not_polylog_portChain_bellState_unbounded {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : ℕ → ℕ) [∀ N, NeZero (W N)]
    (D : ∀ N, Finset (Fin N × Fin (W N))) (hD : ∀ N, Disjoint (D N) (portWires N (W N)))
    (a : ∀ N i, Fin d ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i)
    (b : ∀ N i, Fin (d ^ N) ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (W N)) d) i) :
    ¬ ∃ (p : ℕ) (C : ℝ) (ε : ℕ → ℝ), 0 ≤ C ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ (hN : 2 ≤ N), ∃ (T : ℕ) (Φ' : _),
        (T : ℝ) ≤ C * (1 + Real.log ((N : ℝ) + 1)) ^ p ∧
        IsUnitaryDilation (Geometry.portChain N (W N)) (D N) d T Φ' ∧
        rectangularTraceNorm
          (Φ' (portEncodedPure (a N) (Pi.single 0 1)) -
            portEncodedPure (b N) (bellState N (d ^ N) hN)) ≤ ε N := by
  rintro ⟨p, C, ε, hC, hε, hev⟩
  exact not_polylog_of_approx_bound hd (c := 2) (by omega)
    (P := fun N hN T δ ↦ ∃ Φ',
      IsUnitaryDilation (Geometry.portChain N (W N)) (D N) d T Φ' ∧
      rectangularTraceNorm
        (Φ' (portEncodedPure (a N) (Pi.single 0 1)) -
          portEncodedPure (b N) (bellState N (d ^ N) hN)) ≤ δ)
    (fun N hN T δ ⟨Φ', hΦ', herr⟩ ↦
      hΦ'.bellState_approx_bound_portChain hN (hD N) (a N) (b N) herr)
    ⟨p, C, ε, hC, hε, hev.mono fun _ hN h2 ↦
      let ⟨T, Φ', hT, hΦ', herr⟩ := hN h2; ⟨T, hT, Φ', hΦ', herr⟩⟩

end AsymptoticSeparation

end QuantumCircuit
