/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QICLean.Circuit.Compile.PortLightCone
public import QICLean.Circuit.Geometry.Graph
public import QICLean.Circuit.Geometry.Ring
public import QICLean.Circuit.Model.Approximate
public import QICLean.Circuit.Compile.Dilation
import QICLean.Analysis.Isometry.IsometricDomainExtension
import QICLean.Analysis.Real.LogPowerAbsorption
import QICLean.Circuit.Compile.DilationOutput
import QICLean.Circuit.Model.Channel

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
    exact hle.trans (hsub ▸ Matrix.rank_submatrix_le_of_finite_width _ _ _)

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

/-- The maximally entangled vector on the sites of `D`: equal amplitudes on the configurations with
the same letter at every site. -/
private noncomputable def equalAmplitude {S : Type} (B : ℕ) (D : Finset S) :
    RegionConfig (Qudits S B) D → ℂ :=
  fun σ ↦ if ∃ z : Fin B, σ = fun _ ↦ z then ((Real.sqrt (B : ℝ) : ℂ))⁻¹ else 0

private theorem sum_star_equalAmplitude_mul {S : Type} [DecidableEq S] {B : ℕ} [NeZero B]
    {D : Finset S} (hD : D.Nonempty) :
    ∑ σ, star (equalAmplitude B D σ) * equalAmplitude B D σ = 1 := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
  have hinj : Function.Injective fun (z : Fin B) (_ : D) ↦ z := fun _ _ h ↦
    congrFun h ⟨_, hD.choose_spec⟩
  rw [← Fintype.sum_of_injective _ hinj (fun _ ↦ (B : ℂ)⁻¹) _
    (fun σ hσ ↦ by
      have h : equalAmplitude B D σ = 0 := ite_eq_right fun ⟨z, h⟩ ↦ hσ ⟨z, h.symm⟩
      rw [h, mul_zero]) fun z ↦ ?_]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne B))]
  · rw [equalAmplitude, ite_eq_left ⟨z, rfl⟩, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hBpos.le, Complex.ofReal_natCast]

/-- One layer prepares the pair: the gate on the cell `{0, 1}` resets it to the maximally entangled
vector, and every other site is reset to `0`. -/
private theorem isBoundedProtocol_bellState_of_cell {N B d : ℕ} [NeZero B] [NeZero d]
    (hN : 2 ≤ N) {Γ : Geometry (Fin N)} (b₀ : Γ.Cell)
    (hb₀ : Γ.cell b₀ = {⟨0, by omega⟩, ⟨1, by omega⟩}) :
    ∃ Φ, IsBoundedProtocol Γ (max d B) 1 Φ ∧
      Φ (vecMulVec (Pi.single (0 : Config (Qudits (Fin N) d)) 1)
          (star (Pi.single (0 : Config (Qudits (Fin N) d)) 1))) =
        vecMulVec (bellState N B hN) (star (bellState N B hN)) := by
  let e0 : Fin B → ℂ := Pi.single (0 : Fin B) (1 : ℂ)
  let L : Layer Γ KrausGate (Qudits (Fin N) d) (Qudits (Fin N) B) :=
    { cells := {b₀}
      pairwiseDisjoint := by simp
      gate := fun b ↦ resetFamily (equalAmplitude B (Γ.cell b))
      onsite := fun _ ↦ resetFamily e0 }
  refine ⟨(Circuit.ofLayer L).map KrausGate.ev, ⟨Circuit.ofLayer L, ?_, ?_, rfl,
    Circuit.isUnbranched_ofLayer L, Circuit.isDimBounded_ofLayer L (by simp [Qudits, NeZero.pos])
      (by simp [Qudits, NeZero.pos])⟩, ?_⟩
  · refine ⟨⟨fun b ↦ isTP_resetFamily (sum_star_equalAmplitude_mul ?_),
      fun _ ↦ isTP_resetFamily (by simp [e0, Pi.single_apply])⟩, fun _ ↦ trivial⟩
    rw [Finset.mem_singleton.mp b.property, hb₀]
    exact Finset.insert_nonempty _ _
  · rw [Circuit.depth_ofLayer]
    exact Layer.depth_le_one _
  · let : Unique L.cells := ⟨⟨⟨b₀, Finset.mem_singleton_self b₀⟩⟩,
      fun b ↦ Subtype.ext (Finset.mem_singleton.mp b.property)⟩
    let q : L.Index := (fun b ↦ (0 : RegionConfig (Qudits (Fin N) d) (Γ.cell b)),
      fun _ ↦ (0 : Fin d))
    have hentry (p : L.Index) (y : Config (Qudits (Fin N) B)) :
        (L.kraus KrausGate.ev p *ᵥ Pi.single (0 : Config (Qudits (Fin N) d)) 1) y =
          (if (0 : RegionConfig (Qudits (Fin N) d) (Γ.cell b₀)) = p.1 default then
            equalAmplitude B (Γ.cell b₀) (fun v ↦ y v) else 0) *
          ∏ s : L.Free, if (0 : Fin d) = p.2 s then e0 (y s) else 0 := by
      simp only [mulVec_single, MulOpposite.op_one, one_smul, col_apply, Layer.kraus_apply]
      rw [Fintype.prod_unique]
      rfl
    have hfree (i : Fin N) : i ∉ L.cells.biUnion Γ.cell ↔ 2 ≤ i.val := by
      simp only [L, Finset.singleton_biUnion, hb₀, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    have hq : L.kraus KrausGate.ev q *ᵥ Pi.single (0 : Config (Qudits (Fin N) d)) 1 =
        bellState N B hN := by
      funext y
      have hcell : (∃ z : Fin B, (fun v : Γ.cell b₀ ↦ y v) = fun _ ↦ z) ↔
          y ⟨0, by omega⟩ = y ⟨1, by omega⟩ := by
        refine ⟨fun ⟨z, hz⟩ ↦ (congrFun hz ⟨_, by simp [hb₀]⟩).trans
          (congrFun hz ⟨_, by simp [hb₀]⟩).symm, fun h ↦ ⟨y ⟨0, by omega⟩, funext fun v ↦ ?_⟩⟩
        have hv : v.val = ⟨0, by omega⟩ ∨ v.val = ⟨1, by omega⟩ := by
          simpa [hb₀] using v.property
        rcases hv with hv | hv <;> rw [hv]
        exact h.symm
      have hrest : ∏ s : L.Free, e0 (y s) =
          if ∀ i : Fin N, 2 ≤ i.val → y i = 0 then 1 else 0 := by
        simp only [e0, Pi.single_apply, Finset.prod_ite_zero, Finset.prod_const_one,
          Finset.mem_univ, true_implies, Subtype.forall, hfree]
      rw [hentry]
      change (if (0 : RegionConfig (Qudits (Fin N) d) (Γ.cell b₀)) = 0 then _ else 0) *
        (∏ s : L.Free, if (0 : Fin d) = 0 then e0 (y s) else 0) = _
      simp only [↓reduceIte, hrest, equalAmplitude, hcell, bellState, ite_and, mul_ite, mul_one,
        mul_zero]
      split_ifs <;> rfl
    rw [map_vecMulVec_ofLayer, Finset.sum_eq_single q (fun p _ hp ↦ ?_)
      fun h ↦ (h (Finset.mem_univ _)).elim, hq]
    suffices hz : L.kraus KrausGate.ev p *ᵥ Pi.single (0 : Config (Qudits (Fin N) d)) 1 = 0 by
      rw [hz, star_zero, vecMulVec_zero]
    funext y
    rw [hentry, Pi.zero_apply]
    by_contra hne
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    refine hp (Prod.ext (funext fun b ↦ ?_) (funext fun s ↦ ?_))
    · rw [Unique.eq_default b]
      exact (not_not.mp fun h ↦ h₁ (ite_eq_right h)).symm
    · exact (not_not.mp fun h ↦ Finset.prod_ne_zero_iff.mp h₂ s (Finset.mem_univ s)
        (ite_eq_right h)).symm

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
