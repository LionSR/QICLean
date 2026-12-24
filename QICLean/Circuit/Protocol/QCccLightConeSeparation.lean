/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.ComplexSqrt
public import QICLean.Circuit.Compile.PortLightCone
public import QICLean.Circuit.Model.QCcc
public import QICLean.Circuit.Protocol.GHZ
import QICLean.Analysis.Real.LogPowerAbsorption
import QICLean.Circuit.Compile.QCccLightCone
import QICLean.Circuit.Model.ProductPreparation
import QICLean.Circuit.Protocol.WeightedGHZ
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Circuit.Model.Conversion
import QICLean.Circuit.Model.QCccOneRound
import QICLean.ManyBody.Sites.Lattice.Ring

/-!
# Classical-feedforward light-cone violations and `QCcc` phase separation

While measurement-free `QCcc` protocols obey a strict site-cut light cone on `Geometry.portRing`
(`QICLean.Circuit.Compile.QCccLightCone`), even a single within-block measurement with classical
feedforward breaks correlation factorization at unbounded distance and strictly enlarges accessible
phases of matter:

1. **Minimal `k = 1, ℓ = 0` mixed-state counterexample on `Geometry.portRing N W`:**
   `exists_isQCccBlock_depth_zero_correlated_portRing` (one depth-`0` block preparing a state with
   `tr(σ AB) = 1/2 ≠ 1/4 = tr(σ A) tr(σ B)` on `siteCut {0} W` and `siteCut {j} W`) and
   `exists_isQCccAsymptoticConversion_not_tendsto_connectedCorrelation_portRing` (antipodal
   separation `⌊N / 2⌋ - 1 → ∞`, refuting both asymptotic correlation decay and non-adaptive
   `IsAsymptoticConversion`).
2. **Pure-state `|GHZ⟩` witness at `k = 1, ℓ = 2` and strict `QCcc` vs. non-adaptive phase
   separation on `Geometry.ring (M * 2)`:** `exists_isQCccBlock_withZeroAncillas_ghzState`,
   `exists_isQCccProtocol_ghzState_connectedCorrelation` (connected correlation `1/4` at separation
   `2 ⌊M / 2⌋ - 1 → ∞`), `isQCccPhaseEquivalent_zero_withZeroAncillas_ghzState`, and
   `not_isAsymptoticConversion_zero_withZeroAncillas_ghzState` /
   `not_isBoundedAsymptoticConversion_zero_withZeroAncillas_ghzState`.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, Proposition 2, Example 1 ("The GHZ and `W`
  states"), and paragraph "Phases of matter".
-/

@[expose] public section

open Matrix ManyBody Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumCircuit

/-! ### Auxiliary matrix, projection, and asymptotic lemmas -/

section AuxiliaryLemmas

private theorem trace_single_diag_mul {α : Type*} [Fintype α] [DecidableEq α]
    (x : α) (M : Matrix α α ℂ) : (Matrix.single x x (1 : ℂ) * M).trace = M x x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single x (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
    (fun h ↦ (h (Finset.mem_univ _)).elim), Finset.sum_eq_single x (fun _ _ h ↦ by simp [Ne.symm h])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp

private theorem piSingle_eq_prod {S : Type} [Fintype S] {Y : S → Type} [∀ s, DecidableEq (Y s)]
    (x : Config Y) : (Pi.single x (1 : ℂ) : Config Y → ℂ) =
      fun z ↦ ∏ s, (Pi.single (x s) (1 : ℂ) : Y s → ℂ) (z s) := by
  classical
  funext z; simp only [Pi.single_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  exact if_congr ⟨fun h s ↦ congrFun h s, fun h ↦ funext h⟩ rfl rfl

private theorem vecMulVec_piSingle_eq_single {α : Type*} [DecidableEq α] (x : α) :
    vecMulVec (Pi.single x (1 : ℂ)) (star (Pi.single x (1 : ℂ))) = Matrix.single x x 1 := by
  ext a b; simp only [vecMulVec_apply, Pi.star_apply, Pi.single_apply, Matrix.single_apply]
  by_cases ha : a = x
  · subst ha; by_cases hb : b = a <;> simp [hb, Ne.symm]
  · simp [ha, Ne.symm ha]

private theorem traceNorm_single_diag {α : Type*} [Fintype α] [DecidableEq α]
    (x : α) : traceNorm (Matrix.single x x (1 : ℂ)) = 1 := by
  have hpsd : (Matrix.single x x (1 : ℂ)).PosSemidef := by
    rw [← vecMulVec_piSingle_eq_single]; exact Matrix.posSemidef_vecMulVec_self_star _
  rw [traceNorm_eq_re_trace_of_posSemidef hpsd, Matrix.trace_single_eq_same,
    Complex.one_re]

private theorem place_singleton_single_zero_eq_diagonal {S : Type} [Fintype S] [DecidableEq S]
    {d : ℕ} [NeZero d] (s₀ : S) :
    place (X := Qudits S d) {s₀} (Matrix.single (fun _ ↦ (0 : Fin d)) (fun _ ↦ 0) (1 : ℂ)) =
      Matrix.diagonal (fun x : Config (Qudits S d) ↦ if x s₀ = 0 then (1 : ℂ) else 0) := by
  ext y x; rw [place_apply, Matrix.single_apply, Matrix.diagonal_apply]
  by_cases hxy : y = x
  · subst hxy; rw [ite_eq_left (fun _ _ ↦ rfl), ite_eq_left rfl]
    refine if_congr ⟨fun h ↦ (congrFun h.1 ⟨s₀, Finset.mem_singleton_self s₀⟩).symm, fun h ↦
      ⟨funext fun ⟨_, hs⟩ ↦ by cases Finset.mem_singleton.mp hs; exact h.symm,
       funext fun ⟨_, hs⟩ ↦ by cases Finset.mem_singleton.mp hs; exact h.symm⟩⟩ rfl rfl
  · rw [ite_eq_right hxy]
    by_cases h1 : ∀ s ∉ ({s₀} : Finset S), y s = x s
    · rw [ite_eq_left h1, ite_eq_right]; rintro ⟨hy, hx⟩
      exact hxy (funext fun s ↦ if hs : s = s₀ then
        hs ▸ (congrFun hy ⟨s₀, Finset.mem_singleton_self s₀⟩).symm.trans
          (congrFun hx ⟨s₀, Finset.mem_singleton_self s₀⟩)
        else h1 s (Finset.notMem_singleton.mpr hs))
    · rw [ite_eq_right h1]

private theorem isStarProjection_place_single {S : Type} [Fintype S] [DecidableEq S]
    {d : ℕ} [NeZero d] (s₀ : S) :
    IsStarProjection (place (X := Qudits S d) {s₀}
      (Matrix.single (fun _ ↦ (0 : Fin d)) (fun _ ↦ 0) (1 : ℂ))) := by
  rw [place_singleton_single_zero_eq_diagonal]
  refine ⟨?_, ?_⟩
  · change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext x; by_cases hx : x s₀ = 0 <;> simp [hx]
  · change (Matrix.diagonal _)ᴴ = Matrix.diagonal _
    rw [Matrix.diagonal_conjTranspose]; congr 1; funext x; by_cases hx : x s₀ = 0 <;> simp [hx]

private noncomputable def hadamardOnTwo (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b ↦
    if a.val = 0 ∧ b.val = 0 then Complex.invSqrtTwo
    else if a.val = 0 ∧ b.val = 1 then Complex.invSqrtTwo
    else if a.val = 1 ∧ b.val = 0 then Complex.invSqrtTwo
    else if a.val = 1 ∧ b.val = 1 then -Complex.invSqrtTwo
    else if a = b then 1 else 0

private theorem hadamardOnTwo_mem_unitaryGroup {d : ℕ} (hd : 2 ≤ d) :
    hadamardOnTwo d ∈ unitaryGroup (Fin d) ℂ := by
  have hH_selfAdj : (hadamardOnTwo d)ᴴ = hadamardOnTwo d := by
    ext a b
    simp only [Matrix.conjTranspose_apply, hadamardOnTwo, Matrix.of_apply, Complex.star_def]
    by_cases ha0 : a.val = 0 <;> by_cases ha1 : a.val = 1 <;>
      by_cases hb0 : b.val = 0 <;> by_cases hb1 : b.val = 1
    all_goals simp [ha0, ha1, hb0, hb1, eq_comm]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hH_selfAdj]
  let i0 : Fin d := ⟨0, by omega⟩; let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hsq : Complex.invSqrtTwo * Complex.invSqrtTwo = 2⁻¹ := Complex.invSqrtTwo_mul_self
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases ha : a = i0 ∨ a = i1
  · rw [Finset.sum_eq_add i0 i1 h01 (fun k _ ⟨hk0, hk1⟩ ↦ by
        have h0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have h1 : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        rcases ha with rfl | rfl
        · simp [hadamardOnTwo, i0, h0, h1, Ne.symm hk0]
        · simp [hadamardOnTwo, i1, h0, h1, Ne.symm hk1])
      (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    by_cases hb0 : b = i0
    · subst hb0; rcases ha with rfl | rfl
      · simp [hadamardOnTwo, i0, i1, hsq]; norm_num
      · simp [hadamardOnTwo, i0, i1, h01.symm]
    · by_cases hb1 : b = i1
      · subst hb1; rcases ha with rfl | rfl
        · simp [hadamardOnTwo, i0, i1, h01]
        · simp [hadamardOnTwo, i0, i1, hsq]; norm_num
      · have h0 : b.val ≠ 0 := fun h ↦ hb0 (Fin.ext h)
        have h1 : b.val ≠ 1 := fun h ↦ hb1 (Fin.ext h)
        rcases ha with rfl | rfl <;> simp [hadamardOnTwo, i0, i1, h0, h1, Ne.symm hb0, Ne.symm hb1]
  · push Not at ha
    have ha0 : a.val ≠ 0 := fun h ↦ ha.1 (Fin.ext h)
    have ha1 : a.val ≠ 1 := fun h ↦ ha.2 (Fin.ext h)
    rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [hadamardOnTwo, ha0, ha1, Ne.symm h])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    by_cases hab : a = b
    · subst hab; simp [hadamardOnTwo, ha0, ha1]
    · simp [hadamardOnTwo, ha0, ha1, hab]

private theorem hadamardOnTwo_mulVec_single_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    hadamardOnTwo d *ᵥ Pi.single (0 : Fin d) (1 : ℂ) =
      Complex.invSqrtTwo • (Pi.single (0 : Fin d) 1 + Pi.single ⟨1, by omega⟩ 1) := by
  let d1 : Fin d := ⟨1, by omega⟩
  have h01 : (0 : Fin d) ≠ d1 := by simp [d1, Fin.ext_iff]
  change _ = Complex.invSqrtTwo • (Pi.single (0 : Fin d) 1 + Pi.single d1 1)
  funext a; rw [Matrix.mulVec_single_one, Pi.smul_apply, Pi.add_apply, Pi.single_apply,
    Pi.single_apply, smul_eq_mul]
  by_cases ha0 : a.val = 0
  · have ha : a = 0 := Fin.ext ha0; subst ha; simp [hadamardOnTwo, h01]
  · by_cases ha1 : a.val = 1
    · have ha : a = d1 := Fin.ext ha1; subst ha; simp [hadamardOnTwo, d1, h01.symm]
    · have h0 : a ≠ 0 := fun h ↦ ha0 (congrArg Fin.val h)
      have h1 : a ≠ d1 := fun h ↦ ha1 (congrArg Fin.val h)
      simp [hadamardOnTwo, ha1, h0, h1]

private theorem absurd_quarter_le_approx_bound {ε a b : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 16)
    (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h : (1 : ℝ) / 4 ≤ ε * a * b * (1 + 2 * 1 + ε)) : False := by
  have hab : a * b ≤ 1 := (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)
  have h1 : ε * a * b ≤ ε := by rw [mul_assoc]; exact mul_le_of_le_one_right hε0 hab
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + 2 * 1 + ε)
  nlinarith only [hε0, hε, h, h2]

/-- The one-qudit matrix `U` at the site `s₀`, acting as the identity on a one-dimensional
ancilla, and the identity at every other site. -/
private def onsiteAt {S : Type} [DecidableEq S] {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (s₀ s : S) : Matrix (Fin d × Unit) (Fin d × Unit) ℂ :=
  if s = s₀ then U.submatrix (Equiv.prodPUnit _) (Equiv.prodPUnit _) else 1

/-- If `U` is unitary, then so is every on-site factor of `onsiteAt U s₀`. -/
private theorem onsiteAt_mem_unitaryGroup {S : Type} [DecidableEq S] {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ) (s₀ s : S) :
    onsiteAt U s₀ s ∈ unitaryGroup (Fin d × Unit) ℂ := by
  rw [onsiteAt]; split_ifs
  · exact submatrix_equiv_mem_unitary.mpr hU
  · exact one_mem _

/-- A one-qudit matrix `U` at the site `s₀` maps the basis vector `|y⟩` to
`∑ₐ U a (y s₀) |y_a⟩`, where `y_a` is `y` with the value at `s₀` replaced by `a`. -/
private theorem piKronecker_onsiteAt_mulVec_single {S : Type} [Fintype S] [DecidableEq S] {d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (s₀ : S) (y : Config fun _ : S ↦ Fin d × Unit) :
    piKronecker (onsiteAt U s₀) *ᵥ Pi.single y (1 : ℂ) =
      ∑ a, U a (y s₀).1 • Pi.single (Function.update y s₀ (a, ())) 1 := by
  funext z
  rw [Matrix.mulVec_single_one, Matrix.col_apply, piKronecker_apply, Finset.sum_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
    Finset.prod_congr rfl (fun t ht ↦ by
      simp [onsiteAt, Finset.ne_of_mem_erase ht, Matrix.one_apply] :
        ∀ t ∈ Finset.univ.erase s₀, onsiteAt U s₀ t (z t) (y t) = if z t = y t then 1 else 0),
    Finset.prod_boole, Finset.sum_eq_single (z s₀).1]
  · have hiff : z = Function.update y s₀ ((z s₀).1, ()) ↔
        ∀ t ∈ Finset.univ.erase s₀, z t = y t := by
      rw [Function.eq_update_iff]; simp
    simp [onsiteAt, Pi.single_apply, hiff]
  · intro a _ ha
    have hz : z ≠ Function.update y s₀ (a, ()) := fun h ↦
      ha (by simpa using (congrArg Prod.fst (congrFun h s₀)).symm)
    simp [hz]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- The two-level Hadamard matrix at `s₀` maps `|y⟩` with `y s₀ = 0` to
`(√2)⁻¹ (|y⟩ + |y'⟩)`, where `y'` has the value `1` at `s₀`. -/
private theorem piKronecker_onsiteAt_hadamardOnTwo_mulVec_single {S : Type} [Fintype S]
    [DecidableEq S] {d : ℕ} [NeZero d] (hd : 2 ≤ d) (s₀ : S) (y : Config fun _ : S ↦ Fin d × Unit)
    (hy : y s₀ = (0, ())) :
    piKronecker (onsiteAt (hadamardOnTwo d) s₀) *ᵥ Pi.single y (1 : ℂ) =
      Complex.invSqrtTwo •
        (Pi.single y 1 + Pi.single (Function.update y s₀ (⟨1, by omega⟩, ())) 1) := by
  have hcol (a : Fin d) : hadamardOnTwo d a 0 =
      Complex.invSqrtTwo * ((if a = 0 then 1 else 0) + if a = ⟨1, by omega⟩ then 1 else 0) := by
    simpa [Pi.single_apply] using congrFun (hadamardOnTwo_mulVec_single_zero hd) a
  rw [piKronecker_onsiteAt_mulVec_single, hy]
  simp only [hcol, mul_smul, add_smul, ite_smul, one_smul, zero_smul, ← Finset.smul_sum,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hy, Function.update_eq_self]

/-- The matrix of a permutation `σ` at the site `s₀` maps `|y⟩` to the basis vector with the
value `σ⁻¹ (y s₀)` at `s₀`. -/
private theorem piKronecker_onsiteAt_permMatrix_mulVec_single {S : Type} [Fintype S]
    [DecidableEq S] {d : ℕ} (σ : Equiv.Perm (Fin d)) (s₀ : S)
    (y : Config fun _ : S ↦ Fin d × Unit) :
    piKronecker (onsiteAt (σ.permMatrix ℂ) s₀) *ᵥ Pi.single y (1 : ℂ) =
      Pi.single (Function.update y s₀ (σ.symm (y s₀).1, ())) 1 := by
  rw [piKronecker_onsiteAt_mulVec_single, Finset.sum_eq_single (σ.symm (y s₀).1)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  · intro a _ ha
    have : σ a ≠ (y s₀).1 := fun h ↦ ha (by rw [← h, Equiv.symm_apply_apply])
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, this]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Attaching a one-dimensional ancilla to every site sends the basis projection `|x⟩⟨x|` to the
basis projection of the same configuration. -/
private theorem map_qcccPrepare_unit_single {S : Type} [Fintype S] [DecidableEq S]
    (Γ : Geometry S) {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (x : Config X) :
    (Circuit.ofLayer (qcccPrepareLayer Γ (X := X) fun _ ↦ ())).map KrausGate.ev
      (Matrix.single x x 1) = Matrix.single (fun s ↦ (x s, ())) (fun s ↦ (x s, ())) 1 := by
  ext y y'
  change (prepareCircuit Γ (X := X) fun _ ↦ ()).map KrausGate.ev (Matrix.single x x 1) y y' = _
  rw [map_prepareCircuit_apply, Matrix.single_apply, Matrix.single_apply,
    ite_eq_left ⟨funext fun _ ↦ rfl, funext fun _ ↦ rfl⟩]
  have hiff (z : Config fun s ↦ X s × Unit) : x = (fun s ↦ (z s).1) ↔ (fun s ↦ (x s, ())) = z :=
    ⟨fun h ↦ funext fun s ↦ Prod.ext (congrFun h s) (Subsingleton.elim _ _),
      fun h ↦ funext fun s ↦ congrArg Prod.fst (congrFun h s)⟩
  exact if_congr (and_congr (hiff y) (hiff y')) rfl rfl

/-- Let `y₀` and `y₁` be configurations with different values at `s₀`. Measuring the site `s₀` of
`c (|y₀⟩ + |y₁⟩)` and applying in the branch of outcome `u` the on-site matrices `V u`, which send
`|y₀⟩` to `|b₀⟩` for `u = y₀ s₀` and `|y₁⟩` to `|b₁⟩` for `u = y₁ s₀`, gives the mixture
`c c̄ (|b₀⟩⟨b₀| + |b₁⟩⟨b₁|)`. -/
private theorem map_step_singleSiteMeasure_superposition {S : Type} [Fintype S] [DecidableEq S]
    (Γ : Geometry S) {Y : S → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] {s₀ : S}
    (V : Y s₀ → ∀ s, Matrix (Y s) (Y s) ℂ) {y₀ y₁ b₀ b₁ : Config Y} (hne : y₀ s₀ ≠ y₁ s₀)
    (h₀ : piKronecker (V (y₀ s₀)) *ᵥ Pi.single y₀ (1 : ℂ) = Pi.single b₀ 1)
    (h₁ : piKronecker (V (y₁ s₀)) *ᵥ Pi.single y₁ (1 : ℂ) = Pi.single b₁ 1) (c : ℂ) :
    (Circuit.step (singleSiteMeasureLayer (Y := Y) Γ s₀) fun i ↦
        Circuit.ofLayer (onsiteUnitaryLayer Γ (V (singleSiteMeasureLayerIndexEquiv s₀ i)))).map
          KrausGate.ev
      (vecMulVec (c • (Pi.single y₀ 1 + Pi.single y₁ 1))
        (star (c • (Pi.single y₀ 1 + Pi.single y₁ 1)))) =
      (c * star c) • (Matrix.single b₀ b₀ 1 + Matrix.single b₁ b₁ 1) := by
  let g : Y s₀ → Matrix (Config Y) (Config Y) ℂ := fun u ↦
    if y₀ s₀ = u then (c * star c) • Matrix.single b₀ b₀ 1
    else if y₁ s₀ = u then (c * star c) • Matrix.single b₁ b₁ 1 else 0
  have hK (i : (singleSiteMeasureLayer (Y := Y) Γ s₀).Index) (z : Config Y) :
      (singleSiteMeasureLayer (Y := Y) Γ s₀).kraus KrausGate.ev i *ᵥ Pi.single z (1 : ℂ) =
        if z s₀ = singleSiteMeasureLayerIndexEquiv s₀ i then Pi.single z 1 else 0 := by
    funext w; rw [Matrix.mulVec_single_one, Matrix.col_apply, kraus_singleSiteMeasureLayer]
    by_cases hz : z s₀ = singleSiteMeasureLayerIndexEquiv s₀ i <;> simp [hz, Pi.single_apply]
  have hterm (i : (singleSiteMeasureLayer (Y := Y) Γ s₀).Index) :
      (Circuit.ofLayer (onsiteUnitaryLayer Γ (V (singleSiteMeasureLayerIndexEquiv s₀ i)))).map
          KrausGate.ev
        ((singleSiteMeasureLayer (Y := Y) Γ s₀).kraus KrausGate.ev i *
          vecMulVec (c • (Pi.single y₀ 1 + Pi.single y₁ 1))
            (star (c • (Pi.single y₀ 1 + Pi.single y₁ 1))) *
          ((singleSiteMeasureLayer (Y := Y) Γ s₀).kraus KrausGate.ev i)ᴴ) =
        g (singleSiteMeasureLayerIndexEquiv s₀ i) := by
    rw [onsiteUnitaryLayer, Circuit.map_ofLayer_ofOnsite_single, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.star_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, hK, hK]
    have hsmul (b : Config Y) :
        vecMulVec (c • (Pi.single b 1 : Config Y → ℂ)) (star (c • (Pi.single b 1 : Config Y → ℂ))) =
          (c * star c) • Matrix.single b b (1 : ℂ) := by
      rw [star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul,
        vecMulVec_piSingle_eq_single]
    dsimp only [g]
    by_cases hu₀ : y₀ s₀ = singleSiteMeasureLayerIndexEquiv s₀ i
    · rw [ite_eq_left hu₀, ite_eq_left hu₀, ite_eq_right fun h ↦ hne (hu₀.trans h.symm), add_zero,
        Matrix.mulVec_smul, ← hu₀, h₀, hsmul]
    · rw [ite_eq_right hu₀, ite_eq_right hu₀, zero_add]
      by_cases hu₁ : y₁ s₀ = singleSiteMeasureLayerIndexEquiv s₀ i
      · rw [ite_eq_left hu₁, ite_eq_left hu₁, Matrix.mulVec_smul, ← hu₁, h₁, hsmul]
      · simp [hu₁]
  rw [Circuit.map_step, Finset.sum_congr rfl fun i _ ↦ hterm i,
    Fintype.sum_bijective _ (singleSiteMeasureLayerIndexEquiv s₀).bijective _ g
      (fun _ ↦ rfl),
    Finset.sum_eq_add (y₀ s₀) (y₁ s₀) hne
      (fun u _ ⟨hu0, hu1⟩ ↦ by simp [g, hu0.symm, hu1.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [g, ite_true, hne, ite_false, smul_add]

end AuxiliaryLemmas

/-! ### First obstruction: Minimal `k = 1, ℓ = 0` classical-feedforward counterexample -/

section DepthZeroFeedforwardCounterexample

/-- **Minimal `k = 1, ℓ = 0` classical-feedforward violation of light-cone factorization on
`portRing`.**
For every `N ≥ 2`, `W ≥ 1`, `d ≥ 2`, every ancilla set `D`, and every site `j ≠ 0`, a `1`-block
depth-`0` `QCcc` channel `Φ` on `Geometry.portRing N W` (Hadamard on `{0, 1}` at `(0, 0)`,
measurement at `(0, 0)`, conditional `0 ↔ 1` swap at `(j, 0)`) maps `|0…0⟩⟨0…0|` to a state `σ`
whose `|0⟩⟨0|` projectors `A, B` on `siteCut {0} W` and `siteCut {j} W` satisfy `tr(σ AB) = 1/2`
and `tr(σ A) tr(σ B) = 1/4`, hence `tr(σ AB) ≠ tr(σ A) tr(σ B)`.

Source: Piroli–Styliaris–Cirac, arXiv:2103.13367, Proposition 2 & paragraph "State transformations
with QC and LOCC". -/
theorem exists_isQCccBlock_depth_zero_correlated_portRing {N W d : ℕ} (hN : 2 ≤ N) [NeZero W]
    [NeZero d] (hd : 2 ≤ d) (D : Finset (Fin N × Fin W)) {j : Fin N} (hj : j ≠ ⟨0, by omega⟩) :
  let s₀ : Fin N × Fin W := (⟨0, by omega⟩, 0)
  let sj : Fin N × Fin W := (j, 0)
  let ρ₀ := piKronecker (fun _ : Fin N × Fin W ↦ Matrix.single (0 : Fin d) (0 : Fin d) (1 : ℂ))
  let A := place (X := Qudits (Fin N × Fin W) d) {s₀}
    (Matrix.single (fun _ ↦ (0 : Fin d)) (fun _ ↦ 0) (1 : ℂ))
  let B := place (X := Qudits (Fin N × Fin W) d) {sj}
    (Matrix.single (fun _ ↦ (0 : Fin d)) (fun _ ↦ 0) (1 : ℂ))
  ∃ Φ : Matrix (Config (Qudits (Fin N × Fin W) d)) (Config (Qudits (Fin N × Fin W) d)) ℂ →ₗ[ℂ]
        Matrix (Config (Qudits (Fin N × Fin W) d)) (Config (Qudits (Fin N × Fin W) d)) ℂ,
    IsQCccBlock (Geometry.portRing N W) D d 0 Φ ∧
    A ∈ supportedOperators (Qudits (Fin N × Fin W) d) (siteCut {⟨0, by omega⟩} W) ∧
    B ∈ supportedOperators (Qudits (Fin N × Fin W) d) (siteCut {j} W) ∧
    ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ (Φ ρ₀ * (A * B)).trace = (1 : ℂ) / 2 ∧
    (Φ ρ₀ * A).trace * (Φ ρ₀ * B).trace = (1 : ℂ) / 4 ∧
    (Φ ρ₀ * (A * B)).trace ≠ (Φ ρ₀ * A).trace * (Φ ρ₀ * B).trace := by
  intro s₀ sj ρ₀ A B
  have hs0j : s₀ ≠ sj := fun h ↦ hj (congrArg Prod.fst h).symm
  let d1 : Fin d := ⟨1, by omega⟩
  have hd01 : (0 : Fin d) ≠ d1 := by simp [d1, Fin.ext_iff]
  let Γ := Geometry.portRing N W
  let X := Qudits (Fin N × Fin W) d; let Y : Fin N × Fin W → Type := fun _ ↦ Fin d × Unit
  let V₁ (t : Fin N × Fin W) : Matrix (Y t) (Y t) ℂ := onsiteAt (hadamardOnTwo d) s₀ t
  let V₂ (u : Y s₀) (t : Fin N × Fin W) : Matrix (Y t) (Y t) ℂ :=
    onsiteAt ((if u.1 = d1 then Equiv.swap 0 d1 else 1).permMatrix ℂ) sj t
  let next : (singleSiteMeasureLayer (Y := Y) Γ s₀).Index → Circuit Γ KrausGate Y Y := fun i ↦
    Circuit.ofLayer (onsiteUnitaryLayer Γ (V₂ (singleSiteMeasureLayerIndexEquiv s₀ i)))
  let cLocc : Circuit Γ KrausGate Y Y :=
    Circuit.step (onsiteUnitaryLayer Γ V₁) fun _ ↦
      Circuit.step (singleSiteMeasureLayer (Y := Y) Γ s₀) next
  let Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ :=
    (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))).map KrausGate.ev ∘ₗ
      cLocc.map KrausGate.ev ∘ₗ (Circuit.done (Γ := Γ) Y).map KrausGate.ev ∘ₗ
      (Circuit.ofLayer (qcccPrepareLayer Γ fun _ ↦ ())).map KrausGate.ev
  have hΦ : IsQCccBlock Γ D d 0 Φ :=
    ⟨fun _ ↦ Unit, fun _ ↦ Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ ↦ (), Circuit.done (Γ := Γ) Y, [s₀], cLocc,
      fun _ _ ↦ ⟨inferInstance, inferInstance⟩, fun _ _ ↦ by simp [X, Qudits, NeZero.pos],
      trivial, trivial, le_rfl, List.nodup_singleton s₀,
      IsSequentialSiteLOCC.cons s₀ [] (by simp) List.nodup_nil V₁
        (onsiteAt_mem_unitaryGroup (hadamardOnTwo_mem_unitaryGroup hd) s₀) next
        (fun i ↦ IsSequentialSiteLOCC.nil _
          (onsiteAt_mem_unitaryGroup (Equiv.Perm.permMatrix_mem_unitaryGroup _) sj)), rfl⟩
  let cfg0 : Config X := fun _ ↦ 0
  let cfg1 : Config X := Function.update (Function.update cfg0 s₀ d1) sj d1
  let y0 : Config Y := fun s ↦ (cfg0 s, ()); let y1 : Config Y := Function.update y0 s₀ (d1, ())
  let y11 : Config Y := fun s ↦ (cfg1 s, ())
  have hsw0 : piKronecker (V₂ (y0 s₀)) *ᵥ Pi.single y0 (1 : ℂ) = Pi.single y0 1 := by
    refine (piKronecker_onsiteAt_permMatrix_mulVec_single _ sj y0).trans ?_
    rw [ite_eq_right hd01]
    exact congrArg (Pi.single · 1) (Function.update_eq_self sj y0)
  have hsw1 : piKronecker (V₂ (y1 s₀)) *ᵥ Pi.single y1 (1 : ℂ) = Pi.single y11 1 := by
    refine (piKronecker_onsiteAt_permMatrix_mulVec_single _ sj y1).trans ?_
    have h1 : (y1 s₀).1 = d1 := by simp [y1]
    have h2 : (y1 sj).1 = 0 := by simp [y1, y0, cfg0, hs0j.symm]
    rw [ite_eq_left h1, h2, Equiv.symm_swap, Equiv.swap_apply_left]
    congr 1; funext t
    by_cases htj : t = sj
    · subst htj; simp [y11, cfg1]
    · by_cases ht0 : t = s₀
      · subst ht0; simp [y11, y1, cfg1, htj]
      · simp [y11, y1, y0, cfg1, htj, ht0]
  have hΦρ : Φ ρ₀ =
      ((1 : ℂ) / 2) • (Matrix.single cfg0 cfg0 1 + Matrix.single cfg1 cfg1 1) := by
    have hc : cLocc = (Circuit.ofLayer (onsiteUnitaryLayer Γ V₁)).comp
        (Circuit.step (singleSiteMeasureLayer (Y := Y) Γ s₀) next) :=
      Circuit.step_eq_ofLayer_comp _ (fun _ _ ↦ rfl)
        ⟨fun b ↦ (Finset.notMem_empty b.val b.property).elim, fun _ ↦ ()⟩
    have hL1 : (Circuit.ofLayer (onsiteUnitaryLayer Γ V₁)).map KrausGate.ev
        (Matrix.single y0 y0 1) =
        vecMulVec (Complex.invSqrtTwo • (Pi.single y0 1 + Pi.single y1 1))
          (star (Complex.invSqrtTwo • (Pi.single y0 1 + Pi.single y1 1))) := by
      rw [onsiteUnitaryLayer, Circuit.map_ofLayer_ofOnsite_single, ← vecMulVec_piSingle_eq_single,
        Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
        piKronecker_onsiteAt_hadamardOnTwo_mulVec_single hd s₀ y0 rfl]
    have hhalf : Complex.invSqrtTwo * star Complex.invSqrtTwo = (1 : ℂ) / 2 := by
      rw [Complex.star_def, Complex.conj_invSqrtTwo, Complex.invSqrtTwo_mul_self, one_div]
    rw [show ρ₀ = Matrix.single cfg0 cfg0 1 from piKronecker_single_zero]
    simp only [Φ, LinearMap.comp_apply, Circuit.map_done, LinearMap.id_apply]
    rw [map_qcccPrepare_unit_single, hc, Circuit.map_comp, LinearMap.comp_apply, hL1,
      map_step_singleSiteMeasure_superposition Γ V₂
        (fun h ↦ hd01 (by simpa [y0, y1, cfg0] using congrArg Prod.fst h)) hsw0 hsw1,
      hhalf, map_smul, map_add]
    exact congrArg _ (congrArg₂ _ (map_qcccTrace_unit_single Γ cfg0)
      (map_qcccTrace_unit_single Γ cfg1))
  have htr (M : Matrix (Config X) (Config X) ℂ) :
      (Φ ρ₀ * M).trace = ((1 : ℂ) / 2) * (M cfg0 cfg0 + M cfg1 cfg1) := by
    rw [hΦρ, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      trace_single_diag_mul, trace_single_diag_mul, smul_eq_mul]
  have hA_diag := place_singleton_single_zero_eq_diagonal (S := Fin N × Fin W) (d := d) s₀
  have hB_diag := place_singleton_single_zero_eq_diagonal (S := Fin N × Fin W) (d := d) sj
  have hcfg1_s0 : cfg1 s₀ = d1 := by simp [cfg1, hs0j]
  have hcfg1_sj : cfg1 sj = d1 := by simp [cfg1]
  have htrAB : (Φ ρ₀ * (A * B)).trace = (1 : ℂ) / 2 := by
    change (Φ ρ₀ * (place {s₀} _ * place {sj} _)).trace = _
    rw [htr, hA_diag, hB_diag, Matrix.diagonal_mul_diagonal]
    simp [cfg0, hcfg1_sj, hd01.symm]
  have htrA : (Φ ρ₀ * A).trace = (1 : ℂ) / 2 := by
    change (Φ ρ₀ * place {s₀} _).trace = _; rw [htr, hA_diag]; simp [cfg0, hcfg1_s0, hd01.symm]
  have htrB : (Φ ρ₀ * B).trace = (1 : ℂ) / 2 := by
    change (Φ ρ₀ * place {sj} _).trace = _; rw [htr, hB_diag]; simp [cfg0, hcfg1_sj, hd01.symm]
  refine ⟨Φ, hΦ, supportedOperators_mono (Finset.singleton_subset_iff.mpr (by simp [s₀]))
      (place_mem_supportedOperators _),
    supportedOperators_mono (Finset.singleton_subset_iff.mpr (by simp [sj]))
      (place_mem_supportedOperators _),
    (isStarProjection_place_single s₀).norm_le, (isStarProjection_place_single sj).norm_le,
    htrAB, by rw [htrA, htrB]; norm_num, by rw [htrAB, htrA, htrB]; norm_num⟩

/-- **Asymptotic negation of connected-correlation decay under `IsQCccAsymptoticConversion` on
`portRing`.**
For every `W ≥ 1`, `d ≥ 2`, and family `D` of ancilla sets, there exist product states
`ρ N = |0…0⟩⟨0…0|`, output states `σ N`, and unit-norm observables `A N`, `B N` on antipodal site
cuts `{0}` and `{⌊N / 2⌋}` (separation `⌊N / 2⌋ - 1 → ∞`) such that `σ` is prepared from `ρ` by
`IsQCccAsymptoticConversion` (`k = 1`, `p = 0`, `C = 0`, `ε = 0`), the connected correlation equals
`1 / 4` for all `N ≥ 2` (so does not tend to `0`), and `¬ IsAsymptoticConversion` holds.

Source: Piroli–Styliaris–Cirac, arXiv:2103.13367, Proposition 2 & paragraph "Phases of matter". -/
theorem exists_isQCccAsymptoticConversion_not_tendsto_connectedCorrelation_portRing
    {W d : ℕ} [NeZero W] [NeZero d] (hd : 2 ≤ d) (D : ∀ N, Finset (Fin N × Fin W)) :
    ∃ (ρ σ A B : ∀ N, Matrix (Config (Qudits (Fin N × Fin W) d))
        (Config (Qudits (Fin N × Fin W) d)) ℂ),
      (∀ N, ρ N = piKronecker (fun _ ↦ Matrix.single (0 : Fin d) 0 (1 : ℂ))) ∧
      IsQCccAsymptoticConversion (fun N ↦ Geometry.portRing N W) D d ρ σ ∧
      (∀ N (hN : 2 ≤ N),
        A N ∈ supportedOperators (Qudits (Fin N × Fin W) d) (siteCut {⟨0, by omega⟩} W) ∧
        B N ∈ supportedOperators (Qudits (Fin N × Fin W) d) (siteCut {⟨N / 2, by omega⟩} W) ∧
        ‖A N‖ ≤ 1 ∧ ‖B N‖ ≤ 1 ∧
        IsGraphSeparated (SimpleGraph.cycleGraph N)
          {⟨0, by omega⟩} {⟨N / 2, by omega⟩} (N / 2 - 1) ∧
        (σ N * (A N * B N)).trace - (σ N * A N).trace * (σ N * B N).trace = (1 : ℂ) / 4) ∧
      ¬ Tendsto (fun N ↦
          ‖(σ N * (A N * B N)).trace - (σ N * A N).trace * (σ N * B N).trace‖)
        atTop (𝓝 0) ∧
      ¬ IsAsymptoticConversion (fun N ↦ Geometry.portRing N W) ρ σ := by
  let ρ (N : ℕ) :=
    piKronecker (fun _ : Fin N × Fin W ↦ Matrix.single (0 : Fin d) (0 : Fin d) (1 : ℂ))
  have hex (N : ℕ) (hN : 2 ≤ N) :=
    exists_isQCccBlock_depth_zero_correlated_portRing (W := W) hN hd (D N)
      (j := ⟨N / 2, by omega⟩) (by simp [Fin.ext_iff]; omega)
  let σ (N : ℕ) := if hN : 2 ≤ N then (hex N hN).choose (ρ N) else ρ N
  let A (N : ℕ) : Matrix (Config (Qudits (Fin N × Fin W) d))
      (Config (Qudits (Fin N × Fin W) d)) ℂ :=
    if hN : 2 ≤ N then place {(⟨0, by omega⟩, (0 : Fin W))}
      (Matrix.single (fun _ ↦ (0 : Fin d)) (fun _ ↦ 0) (1 : ℂ)) else 0
  let B (N : ℕ) : Matrix (Config (Qudits (Fin N × Fin W) d))
      (Config (Qudits (Fin N × Fin W) d)) ℂ :=
    if hN : 2 ≤ N then place {(⟨N / 2, by omega⟩, (0 : Fin W))}
      (Matrix.single (fun _ ↦ (0 : Fin d)) (fun _ ↦ 0) (1 : ℂ)) else 0
  have hdata (N : ℕ) (hN : 2 ≤ N) :
      A N ∈ supportedOperators (Qudits (Fin N × Fin W) d) (siteCut {⟨0, by omega⟩} W) ∧
      B N ∈ supportedOperators (Qudits (Fin N × Fin W) d) (siteCut {⟨N / 2, by omega⟩} W) ∧
      ‖A N‖ ≤ 1 ∧ ‖B N‖ ≤ 1 ∧
      IsGraphSeparated (SimpleGraph.cycleGraph N)
        {⟨0, by omega⟩} {⟨N / 2, by omega⟩} (N / 2 - 1) ∧
      (σ N * (A N * B N)).trace - (σ N * A N).trace * (σ N * B N).trace = (1 : ℂ) / 4 := by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨-, hA, hB, hAn, hBn, htrAB, htrP, -⟩ := (hex N hN).choose_spec
    refine ⟨by simpa [A, hN] using hA, by simpa [B, hN] using hB,
      by simpa [A, hN] using hAn, by simpa [B, hN] using hBn,
      isGraphSeparated_cycleGraph_of_val_bounds (a := 0) (w := 1) (b := N / 2) (w' := 1)
        (fun x hx ↦ by rcases Finset.mem_singleton.mp hx with rfl; exact ⟨le_rfl, by simp⟩)
        (fun y hy ↦ by rcases Finset.mem_singleton.mp hy with rfl; exact ⟨le_rfl, by simp⟩)
        (by omega) (by omega),
      by simp only [σ, A, B, dite_eq_left hN]; rw [htrAB, htrP]; norm_num⟩
  refine ⟨ρ, σ, A, B, fun _ ↦ rfl,
    ⟨1, 0, 0, fun _ ↦ 0, le_rfl, tendsto_const_nhds,
      (eventually_ge_atTop 2).mono fun N hN ↦ ⟨0, by simp, (hex N hN).choose,
        (hex N hN).choose_spec.1.isQCccProtocol, by simp [σ, hN, traceNorm_zero]⟩⟩,
    hdata, ?_, ?_⟩
  · intro ht
    obtain ⟨N, hN2, hNlt⟩ := ((eventually_ge_atTop 2).and
      (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
    rw [(hdata N hN2).2.2.2.2.2] at hNlt; norm_num at hNlt
  · intro ⟨k, C, ε, hC, hε, hev⟩
    refine Real.not_eventually_linear_sub_le_polylog (b := 3)
      (by norm_num : (0 : ℝ) < 1 / 4) hC k ?_
    filter_upwards [eventually_ge_atTop 2, hev,
      hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with N hN2 ⟨T, hT, hconv⟩ hεN
    by_contra hlt; push Not at hlt
    obtain ⟨hA, hB, hAn, hBn, hsep, hcorr⟩ := hdata N hN2
    have h4T : 4 * T + 12 < N := by
      exact_mod_cast (by push_cast; linarith : ((4 * T + 12 : ℕ) : ℝ) < (N : ℝ))
    have hbd := IsApproxConversion.norm_trace_mul_mul_sub_le_of_isGraphSeparated_portRing
      (fun _ ↦ Matrix.trace_single_eq_same _ _) hconv
      (fun x hx y hy ↦ lt_of_le_of_lt (Nat.cast_le.mpr (by omega : 2 * T ≤ N / 2 - 1))
        (hsep x hx y hy)) hA hB
    rw [hcorr, piKronecker_single_zero, traceNorm_single_diag] at hbd
    have hε0 : 0 ≤ ε N := by
      obtain ⟨_, -, herr⟩ := hconv; exact (traceNorm_nonneg _).trans herr
    exact absurd_quarter_le_approx_bound hε0 hεN hAn (norm_nonneg _) hBn
      ((by norm_num : (1 : ℝ) / 4 = ‖(1 : ℂ) / 4‖).trans_le hbd)

end DepthZeroFeedforwardCounterexample

/-! ### Second obstruction: Pure-state `|GHZ⟩` at `k = 1, ℓ = 2` and strict phase separation -/

section PureStateGHZSeparation

private def ancillaSplitEquiv (M : ℕ) :
    (Fin (M * 2) → Fin 2) ≃ (Fin M → Fin 2) × (Fin M → Fin 2) where
  toFun x := (fun n ↦ x (finProdFinEquiv (n, 0)), fun n ↦ x (finProdFinEquiv (n, 1)))
  invFun p j := if (finProdFinEquiv.symm j).2 = 0 then p.1 (finProdFinEquiv.symm j).1
    else p.2 (finProdFinEquiv.symm j).1
  left_inv x := funext fun j ↦ by
    dsimp only
    rcases h : finProdFinEquiv.symm j with ⟨n, r⟩
    have hj : finProdFinEquiv (n, r) = j := by rw [← h, finProdFinEquiv.apply_symm_apply]
    have hr : r = 0 ∨ r = 1 := by have := r.isLt; simp only [Fin.ext_iff]; omega
    rcases hr with rfl | rfl <;> simp [hj]
  right_inv p := by
    ext n <;> simp only [finProdFinEquiv.symm_apply_apply, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false]

private theorem ancillaSplitEquiv_symm_zero {M : ℕ} (u v : Fin M → Fin 2) (n : Fin M) :
    (ancillaSplitEquiv M).symm (u, v) (finProdFinEquiv (n, 0)) = u n := by
  simp only [ancillaSplitEquiv, Equiv.coe_fn_symm_mk, finProdFinEquiv.symm_apply_apply, ite_true]

private theorem withZeroAncillas_symm {M : ℕ} (ψ : (Fin M → Fin 2) → ℂ)
    (u v : Fin M → Fin 2) :
    withZeroAncillas ψ ((ancillaSplitEquiv M).symm (u, v)) = if v = 0 then ψ u else 0 := by
  simp only [withZeroAncillas, ancillaSplitEquiv, Equiv.coe_fn_symm_mk,
    finProdFinEquiv.symm_apply_apply, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    Finset.prod_boole, Finset.mem_univ, true_implies]
  by_cases hv : v = 0
  · subst hv; simp
  · rw [ite_eq_right hv, ite_eq_right (fun h ↦ hv (funext fun i ↦ h i)), mul_zero]

private theorem norm_withZeroAncillas_ghzState {M : ℕ} [NeZero M] :
    ‖(WithLp.toLp 2 (withZeroAncillas
        (ghzState (ι := Fin M) ![Complex.invSqrtTwo, Complex.invSqrtTwo])) :
      EuclideanSpace ℂ (Fin (M * 2) → Fin 2))‖ = 1 := by
  have hab : star Complex.invSqrtTwo * Complex.invSqrtTwo +
      star Complex.invSqrtTwo * Complex.invSqrtTwo = 1 := by
    rw [Complex.star_def, Complex.conj_invSqrtTwo, Complex.invSqrtTwo_mul_self]; norm_num
  have hghz_sq := congrArg (· ^ 2) (norm_ghzState_two (N := M) hab)
  rw [EuclideanSpace.norm_sq_eq, one_pow] at hghz_sq
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← (ancillaSplitEquiv M).symm.sum_comp, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hghz_sq
  rw [Finset.sum_eq_single (0 : Fin M → Fin 2) (fun v _ hv ↦ by
      change ‖withZeroAncillas _ ((ancillaSplitEquiv M).symm (u, v))‖ ^ 2 = 0
      rw [withZeroAncillas_symm, ite_eq_right hv, norm_zero, zero_pow two_ne_zero])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  change ‖withZeroAncillas _ ((ancillaSplitEquiv M).symm (u, 0))‖ ^ 2 = _
  rw [withZeroAncillas_symm, ite_eq_left rfl]

/-- **Pure-state `|GHZ⟩` preparation in a single `QCcc` block of depth `2` (`D = ∅`, `B = 2`).**
On `Geometry.ring (M * 2)` (`M ≥ 1`), `|0…0⟩⟨0…0|` is mapped to
`withZeroAncillas (ghzState ![(√2)⁻¹, (√2)⁻¹])` by one `QCcc` block of depth `2` with `D = ∅`.

Source: Piroli–Styliaris–Cirac, arXiv:2103.13367, Example 1 ("The GHZ and `W` states"). -/
theorem exists_isQCccBlock_withZeroAncillas_ghzState {M : ℕ} [NeZero M] :
    let α : Fin 2 → ℂ := ![Complex.invSqrtTwo, Complex.invSqrtTwo]
    let ψ := withZeroAncillas (ghzState (ι := Fin M) α)
    ∃ Φ : Matrix (Config (Qudits (Fin (M * 2)) 2)) (Config (Qudits (Fin (M * 2)) 2)) ℂ →ₗ[ℂ]
          Matrix (Config (Qudits (Fin (M * 2)) 2)) (Config (Qudits (Fin (M * 2)) 2)) ℂ,
      IsQCccBlock (Geometry.ring (M * 2)) ∅ 2 2 Φ ∧
      Φ (piKronecker (fun _ ↦ Matrix.single (0 : Fin 2) 0 (1 : ℂ))) = vecMulVec ψ (star ψ) := by
  intro α ψ
  have hα : α ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp only [α, Matrix.cons_val_zero, Pi.zero_apply] at h0
    have hsq : Complex.invSqrtTwo * Complex.invSqrtTwo = 2⁻¹ := Complex.invSqrtTwo_mul_self
    rw [h0, zero_mul] at hsq; norm_num at hsq
  obtain ⟨hinit, U, U', Meas, V, hU, hU', hV, hact⟩ :=
    isOneRoundConversion_withZeroAncillas_ghzState (M := M) α hα
  obtain ⟨W, hW, c, hc⟩ :=
    exists_prod_eq_smul_piKronecker_mulVec (fun _ : Fin (M * 2) ↦ (0 : Fin 2)) hinit
  have hprod_eq : (fun σ : Fin (M * 2) → Fin 2 ↦
      ∏ s, (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) (σ s)) =
      Pi.single (fun _ ↦ (0 : Fin 2)) 1 :=
    (piSingle_eq_prod (Y := Qudits (Fin (M * 2)) 2) (fun _ ↦ 0)).symm
  let φ₀ : EuclideanSpace ℂ (Config (Qudits (Fin (M * 2)) 2)) :=
    WithLp.toLp 2 (Pi.single (fun _ : Fin (M * 2) ↦ (0 : Fin 2)) (1 : ℂ))
  let ψE : EuclideanSpace ℂ (Config (Qudits (Fin (M * 2)) 2)) := WithLp.toLp 2 ψ
  have hφ₀_norm : ‖φ₀‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (fun _ ↦ (0 : Fin 2))
        (fun _ _ hx ↦ by simp [φ₀, hx]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [φ₀])
  have hconv0 : IsOneRoundConversion (Geometry.ring (M * 2)) 2 0
      (WithLp.ofLp φ₀) (WithLp.ofLp ψE) := by
    refine ⟨fun h0 ↦ by simpa [φ₀] using congrFun h0 (fun _ ↦ 0), U * piKronecker W, U', Meas, V,
      by simpa only [add_zero] using hU.mul (IsUnitaryCircuit.piKronecker hW 0), hU', hV, ?_⟩
    intro m; obtain ⟨z, hz⟩ := hact m
    have hc_ne : c ≠ 0 := fun hc0 ↦ hinit (by rw [hc, hc0, zero_smul])
    refine ⟨c⁻¹ * z, ?_⟩
    calc (U' * piKronecker (V m) * place Meas (Matrix.single m m 1) * (U * piKronecker W)) *ᵥ
          WithLp.ofLp φ₀
        = (U' * piKronecker (V m) * place Meas (Matrix.single m m 1) * U) *ᵥ
            (piKronecker W *ᵥ Pi.single (fun _ ↦ (0 : Fin 2)) 1) := by
            rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = c⁻¹ • ((U' * piKronecker (V m) * place Meas (Matrix.single m m 1) * U) *ᵥ
            (fun σ ↦ ∏ s, ghzInitial α s (σ s))) := by
            rw [hc, hprod_eq, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      _ = (c⁻¹ * z) • WithLp.ofLp ψE := by rw [hz, smul_smul]
  obtain ⟨Φ, hΦ, hmap⟩ := hconv0.exists_isQCccBlock_of_depth_zero (D := ∅) (B := 2)
    Geometry.ring_cost_pos hφ₀_norm (norm_withZeroAncillas_ghzState (M := M))
    (fun _ _ ↦ by simp [Qudits])
  rw [show WithLp.ofLp φ₀ = Pi.single (fun _ : Fin (M * 2) ↦ (0 : Fin 2)) (1 : ℂ) from rfl,
    show WithLp.ofLp ψE = ψ from rfl] at hmap
  exact ⟨Φ, hΦ, by rw [piKronecker_single_zero, ← vecMulVec_piSingle_eq_single]; exact hmap⟩

/-- **Pure-state `k = 1, ℓ = 2` `QCcc` violation of light-cone correlation factorization.**
For every `M ≥ 3`, the `1`-block depth-`2` `QCcc` channel on `Geometry.ring (M * 2)` (`D = ∅`,
`B = 2`) prepares `withZeroAncillas (ghzState ![(√2)⁻¹, (√2)⁻¹])` from `|0…0⟩⟨0…0|`, whose
`|0⟩⟨0|` projectors `A, B` at antipodal sites `0` and `2 ⌊M / 2⌋` (separation `2 ⌊M / 2⌋ - 1 → ∞`)
have connected correlation `1 / 4`.

Source: Piroli–Styliaris–Cirac, arXiv:2103.13367, Proposition 2 & Example 1. -/
theorem exists_isQCccProtocol_ghzState_connectedCorrelation {M : ℕ} (hM : 3 ≤ M) :
    let α : Fin 2 → ℂ := ![Complex.invSqrtTwo, Complex.invSqrtTwo]
    let ψ := withZeroAncillas (ghzState (ι := Fin M) α)
    let i0 : Fin (M * 2) := finProdFinEquiv (⟨0, by omega⟩, 0)
    let i1 : Fin (M * 2) := finProdFinEquiv (⟨M / 2, by omega⟩, 0)
    let ρ₀ := piKronecker (fun _ : Fin (M * 2) ↦ Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
    ∃ (Φ : Matrix (Config (Qudits (Fin (M * 2)) 2)) (Config (Qudits (Fin (M * 2)) 2)) ℂ →ₗ[ℂ]
          Matrix (Config (Qudits (Fin (M * 2)) 2)) (Config (Qudits (Fin (M * 2)) 2)) ℂ)
      (A B : Matrix (Config (Qudits (Fin (M * 2)) 2)) (Config (Qudits (Fin (M * 2)) 2)) ℂ),
      IsQCccProtocol (Geometry.ring (M * 2)) ∅ 2 1 2 Φ ∧
      A ∈ supportedOperators (Qudits (Fin (M * 2)) 2) {i0} ∧
      B ∈ supportedOperators (Qudits (Fin (M * 2)) 2) {i1} ∧ ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      IsGraphSeparated (SimpleGraph.cycleGraph (M * 2)) {i0} {i1} (2 * (M / 2) - 1) ∧
      Φ ρ₀ = vecMulVec ψ (star ψ) ∧
      (Φ ρ₀ * (A * B)).trace - (Φ ρ₀ * A).trace * (Φ ρ₀ * B).trace = (1 : ℂ) / 4 := by
  have : NeZero M := ⟨by omega⟩; have : NeZero (M * 2) := ⟨by omega⟩
  intro α ψ i0 i1 ρ₀
  obtain ⟨Φ, hΦ, hmap⟩ := exists_isQCccBlock_withZeroAncillas_ghzState (M := M)
  let A := place (X := Qudits (Fin (M * 2)) 2) {i0}
    (Matrix.single (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 0) (1 : ℂ))
  let B := place (X := Qudits (Fin (M * 2)) 2) {i1}
    (Matrix.single (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 0) (1 : ℂ))
  let A₀ := place (X := Qudits (Fin M) 2) {⟨0, by omega⟩}
    (Matrix.single (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 0) (1 : ℂ))
  let B₀ := place (X := Qudits (Fin M) 2) {⟨M / 2, by omega⟩}
    (Matrix.single (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 0) (1 : ℂ))
  have htr_diag (f : (Fin M → Fin 2) → ℂ) :
      (vecMulVec ψ (star ψ) * Matrix.diagonal
        (fun x : Fin (M * 2) → Fin 2 ↦ f (fun n ↦ x (finProdFinEquiv (n, 0))))).trace =
      star (ghzState (ι := Fin M) α) ⬝ᵥ (Matrix.diagonal f *ᵥ ghzState (ι := Fin M) α) := by
    rw [Matrix.trace_vecMulVec_mul, dotProduct_comm]
    simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply]
    rw [← (ancillaSplitEquiv M).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single (0 : Fin M → Fin 2)
      (fun v _ hv ↦ by simp [ψ, withZeroAncillas_symm, hv])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [ψ, withZeroAncillas_symm, ite_true, ancillaSplitEquiv_symm_zero]; ring
  have hA_eq := place_singleton_single_zero_eq_diagonal (S := Fin (M * 2)) (d := 2) i0
  have hB_eq := place_singleton_single_zero_eq_diagonal (S := Fin (M * 2)) (d := 2) i1
  have hA₀_eq := place_singleton_single_zero_eq_diagonal (S := Fin M) (d := 2) ⟨0, by omega⟩
  have hB₀_eq := place_singleton_single_zero_eq_diagonal (S := Fin M) (d := 2) ⟨M / 2, by omega⟩
  have hcov :
      (vecMulVec ψ (star ψ) * (A * B)).trace -
          (vecMulVec ψ (star ψ) * A).trace * (vecMulVec ψ (star ψ) * B).trace = (1 : ℂ) / 4 := by
    rw [show (vecMulVec ψ (star ψ) * A).trace =
          star (ghzState (ι := Fin M) α) ⬝ᵥ (A₀ *ᵥ ghzState (ι := Fin M) α) from by
        dsimp only [A, A₀]; rw [hA_eq, hA₀_eq]
        exact htr_diag (fun u ↦ if u ⟨0, by omega⟩ = 0 then 1 else 0),
      show (vecMulVec ψ (star ψ) * B).trace =
          star (ghzState (ι := Fin M) α) ⬝ᵥ (B₀ *ᵥ ghzState (ι := Fin M) α) from by
        dsimp only [B, B₀]; rw [hB_eq, hB₀_eq]
        exact htr_diag (fun u ↦ if u ⟨M / 2, by omega⟩ = 0 then 1 else 0),
      show (vecMulVec ψ (star ψ) * (A * B)).trace =
          star (ghzState (ι := Fin M) α) ⬝ᵥ ((A₀ * B₀) *ᵥ ghzState (ι := Fin M) α) from by
        dsimp only [A, B, A₀, B₀]
        rw [hA_eq, hB_eq, Matrix.diagonal_mul_diagonal,
          hA₀_eq, hB₀_eq, Matrix.diagonal_mul_diagonal]
        exact htr_diag (fun u ↦ (if u ⟨0, by omega⟩ = 0 then (1 : ℂ) else 0) *
          (if u ⟨M / 2, by omega⟩ = 0 then 1 else 0))]
    have hdisj : Disjoint ({⟨0, by omega⟩} : Finset (Fin M)) {⟨M / 2, by omega⟩} := by
      simp [Fin.ext_iff]; omega
    have hcover : ∃ k : Fin M, k ∉ ({⟨0, by omega⟩} : Finset (Fin M)) ∪ {⟨M / 2, by omega⟩} :=
      ⟨⟨M - 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
    have hab : star Complex.invSqrtTwo * Complex.invSqrtTwo +
        star Complex.invSqrtTwo * Complex.invSqrtTwo = 1 := by
      rw [Complex.star_def, Complex.conj_invSqrtTwo, Complex.invSqrtTwo_mul_self]; norm_num
    rw [covariance_ghzState_two hdisj hcover hab
      (place_mem_supportedOperators _) (place_mem_supportedOperators _), hA₀_eq, hB₀_eq]
    simp only [Matrix.diagonal_apply_eq, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
      sub_zero, mul_one, Complex.star_def, Complex.conj_invSqrtTwo, Complex.invSqrtTwo_mul_self]
    norm_num
  have hsep : IsGraphSeparated (SimpleGraph.cycleGraph (M * 2)) {i0} {i1} (2 * (M / 2) - 1) := by
    have hi0v : i0.val = 0 := rfl
    have hi1v : i1.val = 2 * (M / 2) := by change (0 : Fin 2).val + 2 * (M / 2) = _; omega
    exact isGraphSeparated_cycleGraph_of_val_bounds (a := 0) (w := 1) (b := 2 * (M / 2)) (w' := 1)
      (fun _ hx ↦ by rcases Finset.mem_singleton.mp hx with rfl; exact ⟨by omega, by omega⟩)
      (fun _ hy ↦ by rcases Finset.mem_singleton.mp hy with rfl; exact ⟨by omega, by omega⟩)
      (by omega) (by omega)
  exact ⟨Φ, A, B, hΦ.isQCccProtocol, place_mem_supportedOperators _, place_mem_supportedOperators _,
    (isStarProjection_place_single i0).norm_le, (isStarProjection_place_single i1).norm_le, hsep,
    hmap, by rw [hmap]; exact hcov⟩

/-- **`|0…0⟩` and `|GHZ⟩` are `QCcc` phase equivalent on `Geometry.ring (M * 2)` (`D = ∅`,
`B = 2`).**
Forward: `1` depth-`2` block (`exists_isQCccBlock_withZeroAncillas_ghzState`); backward: `1`
depth-`0` measure-and-reset block (`exists_isQCccBlock_depth_zero_reset`).

Source: Piroli–Styliaris–Cirac, arXiv:2103.13367, Example 1 & paragraph "Phases of matter". -/
theorem isQCccPhaseEquivalent_zero_withZeroAncillas_ghzState :
    IsQCccPhaseEquivalent (fun M ↦ Geometry.ring (M * 2)) (fun _ ↦ ∅) 2
      (fun M ↦ piKronecker (fun _ : Fin (M * 2) ↦ Matrix.single (0 : Fin 2) 0 (1 : ℂ)))
      (fun M ↦ let ψ := withZeroAncillas (ghzState (ι := Fin M)
        ![Complex.invSqrtTwo, Complex.invSqrtTwo]); vecMulVec ψ (star ψ)) := by
  refine ⟨⟨1, 0, 2, fun _ ↦ 0, by norm_num, tendsto_const_nhds,
      (eventually_ge_atTop 1).mono fun M hM ↦ ?_⟩,
    ⟨1, 0, 0, fun _ ↦ 0, le_rfl, tendsto_const_nhds,
      (eventually_ge_atTop 1).mono fun M hM ↦ ?_⟩⟩
  · have : NeZero M := ⟨by omega⟩
    obtain ⟨Φ, hΦ, hmap⟩ := exists_isQCccBlock_withZeroAncillas_ghzState (M := M)
    exact ⟨2, by simp, Φ, hΦ.isQCccProtocol, by rw [hmap, sub_self, traceNorm_zero]⟩
  · have : NeZero M := ⟨by omega⟩
    obtain ⟨Φ, hΦ, hreset⟩ :=
      exists_isQCccBlock_depth_zero_reset (Geometry.ring (M * 2)) ∅ (B := 2) (d := 2) le_rfl
    refine ⟨0, by simp, Φ, hΦ.isQCccProtocol, ?_⟩
    let ψ := withZeroAncillas (ghzState (ι := Fin M) ![Complex.invSqrtTwo, Complex.invSqrtTwo])
    have htr : (vecMulVec ψ (star ψ)).trace = 1 := by
      rw [Matrix.trace_vecMulVec]
      let v : EuclideanSpace ℂ (Fin (M * 2) → Fin 2) := WithLp.toLp 2 ψ
      have hinner : @inner ℂ _ _ v v = 1 := by
        rw [inner_self_eq_norm_sq_to_K, norm_withZeroAncillas_ghzState]; norm_num
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm, v]
        using hinner
    rw [hreset, htr, one_smul, sub_self, traceNorm_zero]

/-- **Strict `QCcc` vs. non-adaptive phase separation: no non-adaptive asymptotic conversion from
`|0…0⟩` to `|GHZ⟩` on `Geometry.ring (M * 2)`.**

Source: Piroli–Styliaris–Cirac, arXiv:2103.13367, Proposition 2, Example 1 & paragraph
"Phases of matter". -/
theorem not_isAsymptoticConversion_zero_withZeroAncillas_ghzState :
    ¬ IsAsymptoticConversion (fun M ↦ Geometry.ring (M * 2))
      (fun M ↦ piKronecker (fun _ : Fin (M * 2) ↦ Matrix.single (0 : Fin 2) 0 (1 : ℂ)))
      (fun M ↦ let ψ := withZeroAncillas (ghzState (ι := Fin M)
        ![Complex.invSqrtTwo, Complex.invSqrtTwo]); vecMulVec ψ (star ψ)) := by
  intro ⟨k, C, ε, hC, hε, hev⟩
  refine Real.not_eventually_linear_sub_le_polylog (b := 3)
    (by norm_num : (0 : ℝ) < 1 / 2) hC k ?_
  filter_upwards [eventually_ge_atTop 3, hev,
    hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with M hM ⟨T, hT, hconv⟩ hεM
  have : NeZero (M * 2) := ⟨by omega⟩
  by_contra hlt; push Not at hlt
  obtain ⟨_, A, B, -, hA, hB, hAn, hBn, hsep, hmap, hcorr⟩ :=
    exists_isQCccProtocol_ghzState_connectedCorrelation hM
  rw [hmap] at hcorr
  have h2T : 2 * T + 6 < M := by
    exact_mod_cast (by push_cast; linarith : ((2 * T + 6 : ℕ) : ℝ) < (M : ℝ))
  have hbd := IsApproxConversion.norm_trace_mul_mul_sub_le_of_isGraphSeparated
    (fun _ ↦ Matrix.trace_single_eq_same _ _) hconv
    (fun x hx y hy ↦ lt_of_le_of_lt (Nat.cast_le.mpr (by omega : 2 * T ≤ 2 * (M / 2) - 1))
      (hsep x hx y hy)) hA hB
  rw [hcorr, piKronecker_single_zero, traceNorm_single_diag] at hbd
  have hε0 : 0 ≤ ε M := by
    obtain ⟨_, -, herr⟩ := hconv; exact (traceNorm_nonneg _).trans herr
  exact absurd_quarter_le_approx_bound hε0 hεM hAn (norm_nonneg _) hBn
    ((by norm_num : (1 : ℝ) / 4 = ‖(1 : ℂ) / 4‖).trans_le hbd)

/-- **No uniformly bounded non-adaptive asymptotic conversion from `|0…0⟩` to `|GHZ⟩` on
`Geometry.ring (M * 2)`.** -/
theorem not_isBoundedAsymptoticConversion_zero_withZeroAncillas_ghzState :
    ¬ IsBoundedAsymptoticConversion (fun M ↦ Geometry.ring (M * 2))
      (fun M ↦ piKronecker (fun _ : Fin (M * 2) ↦ Matrix.single (0 : Fin 2) 0 (1 : ℂ)))
      (fun M ↦ let ψ := withZeroAncillas (ghzState (ι := Fin M)
        ![Complex.invSqrtTwo, Complex.invSqrtTwo]); vecMulVec ψ (star ψ)) :=
  fun h ↦ not_isAsymptoticConversion_zero_withZeroAncillas_ghzState h.isAsymptoticConversion

/-- **`|0…0⟩` and `|GHZ⟩` are not non-adaptively phase equivalent on
`Geometry.ring (M * 2)`.** -/
theorem not_isPhaseEquivalent_zero_withZeroAncillas_ghzState :
    ¬ IsPhaseEquivalent (fun M ↦ Geometry.ring (M * 2))
      (fun M ↦ piKronecker (fun _ : Fin (M * 2) ↦ Matrix.single (0 : Fin 2) 0 (1 : ℂ)))
      (fun M ↦ let ψ := withZeroAncillas (ghzState (ι := Fin M)
        ![Complex.invSqrtTwo, Complex.invSqrtTwo]); vecMulVec ψ (star ψ)) :=
  fun h ↦ not_isAsymptoticConversion_zero_withZeroAncillas_ghzState h.1

/-- **`|0…0⟩` and `|GHZ⟩` are not bounded non-adaptively phase equivalent on
`Geometry.ring (M * 2)`.** -/
theorem not_isBoundedPhaseEquivalent_zero_withZeroAncillas_ghzState :
    ¬ IsBoundedPhaseEquivalent (fun M ↦ Geometry.ring (M * 2))
      (fun M ↦ piKronecker (fun _ : Fin (M * 2) ↦ Matrix.single (0 : Fin 2) 0 (1 : ℂ)))
      (fun M ↦ let ψ := withZeroAncillas (ghzState (ι := Fin M)
        ![Complex.invSqrtTwo, Complex.invSqrtTwo]); vecMulVec ψ (star ψ)) :=
  fun h ↦ not_isBoundedAsymptoticConversion_zero_withZeroAncillas_ghzState h.1

end PureStateGHZSeparation

end QuantumCircuit
