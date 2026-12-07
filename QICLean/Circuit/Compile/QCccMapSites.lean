/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Compile.QCccAdaptiveEquiv
import QICLean.Circuit.Core.Dimension
import QICLean.Circuit.Core.Map

/-!
# Zero-overhead site-morphism lifting for `QCcc` protocols

Lifts `QCcc` blocks, `QCcc` protocols, approximate/asymptotic conversions, and phase equivalence
along any site equivalence `e : S' ≃ S ⊕ R` and cost-nonincreasing geometry morphism
`h : Γ.Hom Γ' (siteEmb e)` with zero overhead: block count `k`, depth `ℓ`, and non-environment
dimension bound `B` are preserved verbatim, while the lifted channel acts as `Φ ⊗ id` on idle sites.
Specializing to `Geometry.ringToPortRingHom N W` lifts any environment-free `QCcc` conversion on
`Geometry.ring N` to `Geometry.portRing N W` (`W ≥ 1`, `d ≥ 1`) for every wire set `D'` (including
`nonPortWires N W` and `∅`), intertwining `portZeroEncode N W d` (which coincides with
`portWireEmbedding N k d` when `W = 2 * k + 1`).

## Main definitions

* `QuantumCircuit.Geometry.ringToPortRingEquiv`, `QuantumCircuit.Geometry.ringToPortRingHom`,
  `QuantumCircuit.portZeroEmbedding`, `QuantumCircuit.portZeroEncode`.

## Main results

* `QuantumCircuit.Circuit.IsDimBounded.mapSites`, `QuantumCircuit.Layer.depth_mapSites_le`,
  `QuantumCircuit.Circuit.depth_mapSites_le`, `QuantumCircuit.Circuit.forall_isUnitary_mapSites`,
  `QuantumCircuit.IsSequentialSiteLOCC.exists_relabel`,
  `QuantumCircuit.IsSequentialSiteLOCC.exists_mapSites`, `QuantumCircuit.IsQCccBlock.reindex`,
  `QuantumCircuit.IsQCccProtocol.reindex`, `QuantumCircuit.IsQCccBlock.exists_mapSites`,
  `QuantumCircuit.IsQCccProtocol.exists_mapSites`,
  `QuantumCircuit.portZeroEncode_eq_portWireEmbedding`, `QuantumCircuit.portZeroEncode_single_zero`,
  `QuantumCircuit.IsQCccBlock.exists_portRing_of_ring`,
  `QuantumCircuit.IsQCccProtocol.exists_portRing_of_ring`,
  `QuantumCircuit.IsQCccApproxConversion.portRing_of_ring`,
  `QuantumCircuit.IsQCccAsymptoticConversion.portRing_of_ring`,
  `QuantumCircuit.IsQCccPhaseEquivalent.portRing_of_ring`.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text ("State transformations with QC and
  LOCC", "Phases of matter") and Supplement, proof of Proposition 2, p. 8.
-/

open Matrix Filter Topology ManyBody
open scoped BigOperators Kronecker

namespace QuantumCircuit

/-! ### Dimension bounds, depth, and unitarity under `Circuit.mapSites` -/

private theorem not_mem_of_inl_of_map_subset {S S' R : Type} {e : S' ≃ S ⊕ R} {D : Finset S}
    {D' : Finset S'} (hD : D.map (siteEmb e) ⊆ D') {s' : S'} {s : S} (he : e s' = .inl s)
    (hs' : s' ∉ D') : s ∉ D := fun hsD ↦ hs' <| by
  have hmem : siteEmb e s ∈ D' := hD (Finset.mem_map_of_mem _ hsD)
  rwa [show siteEmb e s = s' by simp only [siteEmb_apply, ← he, Equiv.symm_apply_apply]] at hmem

section MapSitesInvariants

variable {S S' R : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
  {Γ : Geometry S} {Γ' : Geometry S'}
  {G : Finset S → (S → Type) → (S → Type) → Type 1} [GateFamily G]
  {G' : Finset S' → (S' → Type) → (S' → Type) → Type 1} [GateFamily G']

private theorem extendSystem_dim_bounds (e : S' ≃ S ⊕ R) (W_idle : R → Type)
    {D : Finset S} {D' : Finset S'} {B : ℕ} (hD : D.map (siteEmb e) ⊆ D')
    (hW : ∀ r, e.symm (.inr r) ∉ D' → 0 < Nat.card (W_idle r) ∧ Nat.card (W_idle r) ≤ B)
    {Y : S → Type} (hY : ∀ s ∈ Dᶜ, 0 < Nat.card (Y s) ∧ Nat.card (Y s) ≤ B) :
    ∀ s' ∈ D'ᶜ, 0 < Nat.card (extendSystem e W_idle Y s') ∧
      Nat.card (extendSystem e W_idle Y s') ≤ B := by
  intro s' hs'
  have hs'_not : s' ∉ D' := Finset.mem_compl.mp hs'
  dsimp only [extendSystem]
  cases he : e s' with
  | inl s => exact hY s (Finset.mem_compl.mpr (not_mem_of_inl_of_map_subset hD he hs'_not))
  | inr r => exact hW r fun hr ↦ hs'_not (by rwa [show e.symm (.inr r) = s' by
      rw [← he, Equiv.symm_apply_apply]] at hr)

/-- Transporting a circuit along `Circuit.mapSites` preserves `IsDimBounded` outside any larger
environment set `D'` containing `D.map (siteEmb e)`, provided idle sites outside `D'` have basis
cardinality in `[1, B]`. -/
theorem Circuit.IsDimBounded.mapSites (e : S' ≃ S ⊕ R) (W_idle : R → Type)
    [∀ r, Fintype (W_idle r)] [∀ r, DecidableEq (W_idle r)]
    (h : Γ.Hom Γ' (siteEmb e)) (φ : GateTransport e W_idle G G')
    {D : Finset S} {D' : Finset S'} {B : ℕ} (hD : D.map (siteEmb e) ⊆ D')
    (hW : ∀ r, e.symm (.inr r) ∉ D' → 0 < Nat.card (W_idle r) ∧ Nat.card (W_idle r) ≤ B) :
    {X Z : S → Type} → [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
      {c : Circuit Γ G X Z} → c.IsDimBounded Dᶜ B →
        (c.mapSites e W_idle h φ).IsDimBounded D'ᶜ B
  | _, _, _, _, Circuit.done _, hc => extendSystem_dim_bounds e W_idle hD hW hc
  | _, _, _, _, Circuit.step _ _, hc =>
    ⟨extendSystem_dim_bounds e W_idle hD hW hc.1,
      fun _ ↦ Circuit.IsDimBounded.mapSites e W_idle h φ hD hW (hc.2 _)⟩

omit [Fintype S] [Fintype S'] in
/-- Moving a layer along a cost-nonincreasing geometry morphism does not increase its depth. -/
theorem Layer.depth_mapSites_le (e : S' ≃ S ⊕ R) (W_idle : R → Type)
    [∀ r, DecidableEq (W_idle r)] (h : Γ.Hom Γ' (siteEmb e)) (φ : GateTransport e W_idle G G')
    (hcost : ∀ b, Γ'.cost (h.cellMap b) ≤ Γ.cost b) {X Y : S → Type} (L : Layer Γ G X Y) :
    (L.mapSites e W_idle h φ).depth ≤ L.depth := by
  unfold Layer.depth
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨b', hb'⟩ := h1; rw [Finset.mem_filter] at hb'
    obtain ⟨b, hbL, rfl⟩ := Finset.mem_map.mp hb'.1
    exact (h2 ⟨b, Finset.mem_filter.mpr ⟨hbL, lt_of_lt_of_le hb'.2 (hcost b)⟩⟩).elim
  · exact Nat.zero_le _
  · exact le_rfl

/-- Moving a circuit along a cost-nonincreasing geometry morphism does not increase its depth. -/
theorem Circuit.depth_mapSites_le (e : S' ≃ S ⊕ R) (W_idle : R → Type)
    [∀ r, Fintype (W_idle r)] [∀ r, DecidableEq (W_idle r)]
    (h : Γ.Hom Γ' (siteEmb e)) (φ : GateTransport e W_idle G G')
    (hcost : ∀ b, Γ'.cost (h.cellMap b) ≤ Γ.cost b) {X Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] (c : Circuit Γ G X Z) :
    (c.mapSites e W_idle h φ).depth ≤ c.depth :=
  Circuit.total_mapLayers_le (LayerMap.ofSites e W_idle h φ) _ _
    (fun _ _ _ _ _ _ L ↦ L.depth_mapSites_le e W_idle h φ hcost) c

omit [Fintype S] [Fintype S'] in
/-- Moving a unitary circuit along a compatible gate transport yields a unitary circuit. -/
theorem Circuit.forall_isUnitary_mapSites (e : S' ≃ S ⊕ R) (W_idle : R → Type)
    [∀ r, Fintype (W_idle r)] [∀ r, DecidableEq (W_idle r)]
    (h : Γ.Hom Γ' (siteEmb e)) (φ : GateTransport e W_idle G G')
    {ev : Interpretation G} {ev' : Interpretation G'} (hφ : φ.IsCompatible e W_idle ev ev')
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    {c : Circuit Γ G X Z} (hc : c.Forall ev KrausFamily.IsUnitary) :
    (c.mapSites e W_idle h φ).Forall ev' KrausFamily.IsUnitary :=
  Circuit.forall_mapSites e W_idle h φ hφ
    (fun _ u a b hK ↦ ⟨⟨@Equiv.unique _ _ hK.1.some u⟩, fun i ↦ (hK.reindex a b).2 (u i)⟩)
    (KrausFamily.isUnitary_single (one_mem _)) hc

end MapSitesInvariants

/-! ### Relabelling and idle-site lifting of sequential site LOCC -/

private theorem matrix_eq_of_equiv {α β : Type*} (e : α ≃ β) (A B : Matrix α α ℂ)
    (h : ∀ p q, A (e.symm p) (e.symm q) = B (e.symm p) (e.symm q)) : A = B := by
  ext a b; simpa only [Equiv.symm_apply_apply] using h (e a) (e b)

private theorem extendConfigEquiv_fst_apply {S S' R : Type} (e : S' ≃ S ⊕ R) (W_idle : R → Type)
    (X : S → Type) (z : Config (extendSystem e W_idle X)) (s : S) :
    (extendConfigEquiv e W_idle X z).1 s =
      cast (congrArg (Sum.elim X W_idle) (e.apply_symm_apply (.inl s))) (z (e.symm (.inl s))) := by
  change (Equiv.piCongrLeft (Sum.elim X W_idle) e z) (.inl s) = _
  rw [Equiv.piCongrLeft_apply_eq_cast]

private theorem extendConfigEquiv_symm_apply {S S' R : Type} (e : S' ≃ S ⊕ R) (W_idle : R → Type)
    (X : S → Type) (a : Config X) (b : (r : R) → W_idle r) (s' : S') :
    (extendConfigEquiv e W_idle X).symm (a, b) s' =
      Sum.rec (motive := fun t ↦ Sum.elim X W_idle t) a b (e s') := by
  change (Equiv.piCongrLeft (fun t ↦ Sum.elim X W_idle t) e).symm (Sum.rec a b) s' = _
  exact Equiv.piCongrLeft_symm_apply (fun t ↦ Sum.elim X W_idle t) e _ s'

section SequentialLOCCMapSites

variable {S S' R : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']

private theorem placeSingleSite_single_eq_diagonal {Y : S → Type} [∀ s, Fintype (Y s)]
    [∀ s, DecidableEq (Y s)] (s₀ : S) (y₀ : Y s₀) :
    placeSingleSite s₀ (Matrix.single y₀ y₀ (1 : ℂ)) =
      Matrix.diagonal fun z : Config Y ↦ if z s₀ = y₀ then (1 : ℂ) else 0 := by
  ext a b
  rw [placeSingleSite, piKronecker_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]; rw [Finset.prod_eq_single s₀]
    · simp only [↓reduceDIte, Matrix.single_apply, and_self, eq_comm]
    · intro t _ ht; simp [ht, one_apply]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hab, ↓reduceIte]; obtain ⟨t, ht⟩ := Function.ne_iff.mp hab
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    by_cases hts : t = s₀
    · subst hts; simp only [↓reduceDIte, Matrix.single_apply]
      exact ite_eq_right fun ⟨h1, h2⟩ ↦ ht (h1.symm.trans h2)
    · simp [hts, one_apply, ht]

/-- Transporting a sequential site LOCC circuit along sitewise basis equivalences `σ` preserves the
measured site list and conjugates the channel by `relabelCircuit Γ σ`. -/
theorem IsSequentialSiteLOCC.exists_relabel {Γ : Geometry S}
    {Y₁ Y₂ : S → Type} [∀ s, Fintype (Y₁ s)] [∀ s, DecidableEq (Y₁ s)]
    [∀ s, Fintype (Y₂ s)] [∀ s, DecidableEq (Y₂ s)]
    (σ : ∀ s, Y₁ s ≃ Y₂ s) {sites : List S} {c : Circuit Γ KrausGate Y₁ Y₁}
    (h : IsSequentialSiteLOCC Γ sites c) :
    ∃ c' : Circuit Γ KrausGate Y₂ Y₂,
      IsSequentialSiteLOCC Γ sites c' ∧
      c'.map KrausGate.ev ∘ₗ (relabelCircuit Γ σ).map KrausGate.ev =
        (relabelCircuit Γ σ).map KrausGate.ev ∘ₗ c.map KrausGate.ev := by
  have hons (V : ∀ s, Matrix (Y₁ s) (Y₁ s) ℂ) (hV : ∀ s, V s ∈ unitaryGroup (Y₁ s) ℂ) :
      let V' : ∀ s, Matrix (Y₂ s) (Y₂ s) ℂ := fun s ↦ Matrix.reindex (σ s) (σ s) (V s)
      (∀ s, V' s ∈ unitaryGroup (Y₂ s) ℂ) ∧
        (Circuit.ofLayer (onsiteUnitaryLayer Γ V')).map KrausGate.ev ∘ₗ
            (relabelCircuit Γ σ).map KrausGate.ev =
          (relabelCircuit Γ σ).map KrausGate.ev ∘ₗ
            (Circuit.ofLayer (onsiteUnitaryLayer Γ V)).map KrausGate.ev := by
    intro V'
    refine ⟨fun s ↦ submatrix_equiv_mem_unitary.mpr (hV s), LinearMap.ext fun M ↦ ?_⟩
    simp only [LinearMap.comp_apply, onsiteUnitaryLayer, Circuit.map_ofLayer_ofOnsite_single]
    have hR (A : Matrix (Config Y₁) (Config Y₁) ℂ) : (relabelCircuit Γ σ).map KrausGate.ev A =
        A.submatrix (Equiv.piCongrRight σ).symm (Equiv.piCongrRight σ).symm := by
      ext y y'; exact map_relabelCircuit_apply σ A y y'
    have hpk : piKronecker V' = (piKronecker V).submatrix (Equiv.piCongrRight σ).symm
        (Equiv.piCongrRight σ).symm := by ext y x; simp [piKronecker_apply, V', reindex_apply]
    rw [hR, hR, hpk, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  induction h with
  | nil V hV =>
    obtain ⟨hV', hcomm⟩ := hons V hV
    exact ⟨Circuit.ofLayer (onsiteUnitaryLayer Γ _), .nil _ hV', hcomm⟩
  | cons s rest hs hrest V hV next _ ih =>
    obtain ⟨hV', hcomm⟩ := hons V hV; choose next' hnext' hmap' using ih
    let e₁ := singleSiteMeasureLayerIndexEquiv (Γ := Γ) (Y := Y₁) s
    let e₂ := singleSiteMeasureLayerIndexEquiv (Γ := Γ) (Y := Y₂) s
    let idxEquiv := (e₂.trans (σ s).symm).trans e₁.symm
    refine ⟨Circuit.step (onsiteUnitaryLayer Γ _)
        (fun _ ↦ Circuit.step (singleSiteMeasureLayer (Y := Y₂) Γ s) fun j ↦ next' (idxEquiv j)),
      .cons s rest hs hrest _ hV' _ fun j ↦ hnext' (idxEquiv j), LinearMap.ext fun M ↦ ?_⟩
    rw [map_step_const, map_step_const]
    have hcm := LinearMap.congr_fun hcomm M; simp only [LinearMap.comp_apply] at hcm ⊢; rw [hcm]
    set M₁ := (Circuit.ofLayer (onsiteUnitaryLayer Γ V)).map KrausGate.ev M
    simp only [Circuit.map_step, map_sum]
    refine Fintype.sum_equiv idxEquiv _ _ fun j ↦ ?_
    have hproj : (singleSiteMeasureLayer (Y := Y₂) Γ s).kraus KrausGate.ev j *
          (relabelCircuit Γ σ).map KrausGate.ev M₁ *
          ((singleSiteMeasureLayer (Y := Y₂) Γ s).kraus KrausGate.ev j)ᴴ =
        (relabelCircuit Γ σ).map KrausGate.ev
          ((singleSiteMeasureLayer (Y := Y₁) Γ s).kraus KrausGate.ev (idxEquiv j) * M₁ *
            ((singleSiteMeasureLayer (Y := Y₁) Γ s).kraus KrausGate.ev (idxEquiv j))ᴴ) := by
      rw [singleSiteMeasureLayer_kraus, singleSiteMeasureLayer_kraus,
        placeSingleSite_single_eq_diagonal, placeSingleSite_single_eq_diagonal,
        diagonal_conjTranspose, diagonal_conjTranspose]
      ext a b; rw [map_relabelCircuit_apply, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul,
        map_relabelCircuit_apply]
      by_cases ha : a s = e₂ j <;> by_cases hb : b s = e₂ j <;> simp [idxEquiv, e₁, e₂, ha, hb]
    rw [hproj]; exact LinearMap.congr_fun (hmap' (idxEquiv j)) _

private def extendOnsiteMatrix (W_idle : R → Type) [∀ r, DecidableEq (W_idle r)]
    {Y : S → Type} (V : ∀ s, Matrix (Y s) (Y s) ℂ) :
    (t : S ⊕ R) → Matrix (Sum.elim Y W_idle t) (Sum.elim Y W_idle t) ℂ
  | .inl s => V s
  | .inr r => (1 : Matrix (W_idle r) (W_idle r) ℂ)

private theorem extendOnsiteMatrix_mem_unitaryGroup {S R : Type} (W_idle : R → Type)
    [∀ r, Fintype (W_idle r)] [∀ r, DecidableEq (W_idle r)]
    {Y : S → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    {V : ∀ s, Matrix (Y s) (Y s) ℂ} (hV : ∀ s, V s ∈ unitaryGroup (Y s) ℂ) :
    ∀ t : S ⊕ R, extendOnsiteMatrix W_idle V t ∈ unitaryGroup (Sum.elim Y W_idle t) ℂ
  | .inl s => hV s
  | .inr _ => one_mem _

private theorem piKronecker_extendOnsiteMatrix {S S' R : Type} [Fintype S] [Fintype S']
    [Fintype R] (e : S' ≃ S ⊕ R) (W_idle : R → Type) [∀ r, DecidableEq (W_idle r)]
    {Y : S → Type} (V : ∀ s, Matrix (Y s) (Y s) ℂ) :
    piKronecker (fun s' ↦ extendOnsiteMatrix W_idle V (e s')) =
      (piKronecker V ⊗ₖ (1 : Matrix ((r : R) → W_idle r) ((r : R) → W_idle r) ℂ)).submatrix
        (extendConfigEquiv e W_idle Y) (extendConfigEquiv e W_idle Y) := by
  refine matrix_eq_of_equiv (extendConfigEquiv e W_idle Y) _ _ fun ⟨a, b⟩ ⟨a', b'⟩ ↦ ?_
  rw [piKronecker_apply, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    kronecker_apply, piKronecker_apply]
  simp_rw [extendConfigEquiv_symm_apply]
  rw [Fintype.prod_equiv e _ (fun t ↦ extendOnsiteMatrix W_idle V t (Sum.rec a b t)
      (Sum.rec a' b' t)) (fun _ ↦ rfl), Fintype.prod_sum_type]
  congr 1; dsimp only [extendOnsiteMatrix]
  simp only [one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  exact if_congr funext_iff.symm rfl rfl

/-- Lifting a sequential site LOCC circuit along `e : S' ≃ S ⊕ R` produces a sequential site LOCC
circuit along `sites.map (siteEmb e)` on any geometry `Γ'` that acts as the identity on all idle
sites `R`. -/
theorem IsSequentialSiteLOCC.exists_mapSites [Finite R] {Γ : Geometry S} {Γ' : Geometry S'}
    (e : S' ≃ S ⊕ R) (W_idle : R → Type)
    [∀ r, Fintype (W_idle r)] [∀ r, DecidableEq (W_idle r)]
    {Y : S → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    {sites : List S} {c : Circuit Γ KrausGate Y Y} (h : IsSequentialSiteLOCC Γ sites c) :
    ∃ c' : Circuit Γ' KrausGate (extendSystem e W_idle Y) (extendSystem e W_idle Y),
      IsSequentialSiteLOCC Γ' (sites.map (siteEmb e)) c' ∧
      ∀ (ρ : Matrix (Config Y) (Config Y) ℂ)
        (ω : Matrix ((r : R) → W_idle r) ((r : R) → W_idle r) ℂ),
        c'.map KrausGate.ev
            ((ρ ⊗ₖ ω).submatrix (extendConfigEquiv e W_idle Y) (extendConfigEquiv e W_idle Y)) =
          (c.map KrausGate.ev ρ ⊗ₖ ω).submatrix
            (extendConfigEquiv e W_idle Y) (extendConfigEquiv e W_idle Y) := by
  classical
  have := Fintype.ofFinite R; let ext := extendConfigEquiv e W_idle Y
  have hons (V : ∀ s, Matrix (Y s) (Y s) ℂ) (ρ : Matrix (Config Y) (Config Y) ℂ)
      (ω : Matrix ((r : R) → W_idle r) ((r : R) → W_idle r) ℂ) :
      (Circuit.ofLayer (onsiteUnitaryLayer Γ' fun s' ↦ extendOnsiteMatrix W_idle V (e s'))).map
          KrausGate.ev ((ρ ⊗ₖ ω).submatrix ext ext) =
        ((Circuit.ofLayer (onsiteUnitaryLayer Γ V)).map KrausGate.ev ρ ⊗ₖ ω).submatrix ext ext := by
    simp only [onsiteUnitaryLayer, Circuit.map_ofLayer_ofOnsite_single]
    rw [piKronecker_extendOnsiteMatrix, conjTranspose_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  induction h with
  | nil V hV =>
    exact ⟨Circuit.ofLayer (onsiteUnitaryLayer Γ' fun s' ↦ extendOnsiteMatrix W_idle V (e s')),
      .nil _ (fun s' ↦ extendOnsiteMatrix_mem_unitaryGroup W_idle hV (e s')), hons V⟩
  | cons s rest hs hrest V hV next _ ih =>
    choose next' hnext' hmap' using ih
    let L := singleSiteMeasureLayer (Y := Y) Γ s
    let L' := singleSiteMeasureLayer (Y := extendSystem e W_idle Y) Γ' (siteEmb e s)
    let eSite : extendSystem e W_idle Y (siteEmb e s) ≃ Y s :=
      Equiv.cast (congrArg (Sum.elim Y W_idle) (e.apply_symm_apply (.inl s)))
    let eMeas := singleSiteMeasureLayerIndexEquiv (Γ := Γ) (Y := Y) s
    let eMeas' := singleSiteMeasureLayerIndexEquiv (Γ := Γ')
      (Y := extendSystem e W_idle Y) (siteEmb e s)
    let idxEquiv := (eMeas'.trans eSite).trans eMeas.symm
    have hs' : siteEmb e s ∉ rest.map (siteEmb e) := by
      rw [List.mem_map]; rintro ⟨t, ht, hteq⟩; exact hs (((siteEmb e).injective hteq) ▸ ht)
    refine ⟨Circuit.step (onsiteUnitaryLayer Γ' fun s' ↦ extendOnsiteMatrix W_idle V (e s'))
        (fun _ ↦ Circuit.step L' fun j ↦ next' (idxEquiv j)),
      .cons (siteEmb e s) (rest.map (siteEmb e)) hs' (hrest.map (siteEmb e).injective)
        _ (fun s' ↦ extendOnsiteMatrix_mem_unitaryGroup W_idle hV (e s'))
        _ (fun j ↦ hnext' (idxEquiv j)), fun ρ ω ↦ ?_⟩
    rw [map_step_const, map_step_const, LinearMap.comp_apply, LinearMap.comp_apply, hons V ρ ω]
    set ρ₁ := (Circuit.ofLayer (onsiteUnitaryLayer Γ V)).map KrausGate.ev ρ
    simp only [Circuit.map_step]
    have hkraus (j : L'.Index) : L'.kraus KrausGate.ev j = (L.kraus KrausGate.ev (idxEquiv j) ⊗ₖ
        (1 : Matrix ((r : R) → W_idle r) ((r : R) → W_idle r) ℂ)).submatrix ext ext := by
      rw [singleSiteMeasureLayer_kraus, singleSiteMeasureLayer_kraus,
        placeSingleSite_single_eq_diagonal, placeSingleSite_single_eq_diagonal]
      ext a b
      rw [Matrix.diagonal_apply, submatrix_apply, kronecker_apply, Matrix.diagonal_apply, one_apply]
      have hfst : (ext a).1 s = eSite (a (siteEmb e s)) :=
        extendConfigEquiv_fst_apply e W_idle Y a s
      have heq_ab : a = b ↔ (ext a).1 = (ext b).1 ∧ (ext a).2 = (ext b).2 := by
        rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
      have hsite_eq : a (siteEmb e s) = eMeas' j ↔ (ext a).1 s = eMeas (idxEquiv j) := by
        have hidx : eMeas (idxEquiv j) = eSite (eMeas' j) := eMeas.apply_symm_apply _
        rw [hfst, hidx, Equiv.apply_eq_iff_eq]
      dsimp only [eMeas, eMeas', siteEmb_apply] at hsite_eq
      by_cases h1 : (ext a).1 = (ext b).1 <;> by_cases h2 : (ext a).2 = (ext b).2 <;>
        by_cases h3 : (ext a).1 s = singleSiteMeasureLayerIndexEquiv s (idxEquiv j) <;>
        simp [heq_ab, hsite_eq, h1, h2, h3]
    have hbranch (j : L'.Index) : (next' (idxEquiv j)).map KrausGate.ev
        (L'.kraus KrausGate.ev j * (ρ₁ ⊗ₖ ω).submatrix ext ext * (L'.kraus KrausGate.ev j)ᴴ) =
        ((next (idxEquiv j)).map KrausGate.ev (L.kraus KrausGate.ev (idxEquiv j) * ρ₁ *
          (L.kraus KrausGate.ev (idxEquiv j))ᴴ) ⊗ₖ ω).submatrix ext ext := by
      rw [hkraus j, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
        conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]; exact hmap' (idxEquiv j) _ ω
    simp_rw [hbranch]
    refine (Fintype.sum_equiv idxEquiv _ (fun i ↦ ((next i).map KrausGate.ev
        (L.kraus KrausGate.ev i * ρ₁ * (L.kraus KrausGate.ev i)ᴴ) ⊗ₖ ω).submatrix ext ext)
      fun _ ↦ rfl).trans ?_
    ext a b; simp [ext, L, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

end SequentialLOCCMapSites

/-! ### Zero-overhead relabelling and `Geometry.Hom` lifting of `QCcc` blocks and protocols -/

section QCccLift

variable {S S' R : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']

/-- Relabelling the input and output bases of a `QCcc` block along sitewise equivalences preserves
the geometry, environment set, non-environment bound, and quantum depth verbatim. -/
theorem IsQCccBlock.reindex {Γ : Geometry S} {D : Finset S} {B ℓ : ℕ}
    {X₁ X₂ Z₁ Z₂ : S → Type} [∀ s, Fintype (X₁ s)] [∀ s, DecidableEq (X₁ s)]
    [∀ s, Fintype (X₂ s)] [∀ s, DecidableEq (X₂ s)] [∀ s, Fintype (Z₁ s)]
    [∀ s, DecidableEq (Z₁ s)] [∀ s, Fintype (Z₂ s)] [∀ s, DecidableEq (Z₂ s)]
    (σX : ∀ s, X₁ s ≃ X₂ s) (σZ : ∀ s, Z₁ s ≃ Z₂ s)
    {Φ : Matrix (Config X₁) (Config X₁) ℂ →ₗ[ℂ] Matrix (Config Z₁) (Config Z₁) ℂ}
    (hΦ : IsQCccBlock Γ D B ℓ Φ) :
    IsQCccBlock Γ D B ℓ
      ((reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σZ)).toLinearMap ∘ₗ Φ ∘ₗ
        (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σX).symm).toLinearMap) := by
  obtain ⟨E, F, i₁, i₂, i₃, i₄, e₀, u, sites, c, hD, hdim, hu, hub, hd, hnd, hlocc, rfl⟩ := hΦ
  let σXE : ∀ s, X₂ s × E s ≃ X₁ s × E s := fun s ↦ (σX s).symm.prodCongr (Equiv.refl (E s))
  let σZF : ∀ s, Z₁ s × F s ≃ Z₂ s × F s := fun s ↦ (σZ s).prodCongr (Equiv.refl (F s))
  obtain ⟨c', hlocc', hcmap⟩ := hlocc.exists_relabel σZF
  have p₀ := (Circuit.nonempty_unique_index KrausGate.ev (hu.mono fun _ h ↦ h.1)).some.default
  refine ⟨E, F, i₁, i₂, i₃, i₄, e₀, (relabelCircuit Γ σXE).comp (u.comp (relabelCircuit Γ σZF)),
    sites, c', hD, ?_, ?_, ?_, ?_, hnd, hlocc', ?_⟩
  · refine (isDimBounded_relabelCircuit σXE fun s hs ↦ ?_).comp
      (hdim.comp (isDimBounded_relabelCircuit σZF fun s hs ↦ hdim.output p₀ s hs))
    rw [Nat.card_congr (σXE s)]; exact hdim.input s hs
  · exact (forall_isUnitary_relabelCircuit σXE).comp _
      (hu.comp _ (forall_isUnitary_relabelCircuit σZF))
  · exact (isUnbranched_relabelCircuit σXE).comp (hub.comp (isUnbranched_relabelCircuit σZF))
  · refine (Circuit.depth_comp _ _).trans ?_; rw [depth_relabelCircuit, zero_add]
    refine (Circuit.depth_comp _ _).trans ?_; rw [depth_relabelCircuit, add_zero]; exact hd
  · refine LinearMap.ext fun ρ ↦ ?_
    simp only [LinearMap.comp_apply, Circuit.map_comp]
    have hprep : (relabelCircuit Γ σXE).map KrausGate.ev
        ((Circuit.ofLayer (qcccPrepareLayer Γ e₀)).map KrausGate.ev ρ) =
        (Circuit.ofLayer (qcccPrepareLayer Γ e₀)).map KrausGate.ev
          ((reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σX).symm) ρ) := by
      change (relabelCircuit Γ σXE).map KrausGate.ev ((prepareCircuit Γ e₀).map KrausGate.ev ρ) =
        (prepareCircuit Γ e₀).map KrausGate.ev _
      ext w w'; rw [map_relabelCircuit_apply, map_prepareCircuit_apply, map_prepareCircuit_apply]
      simp only [σXE, Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
        coe_reindexAlgEquiv, reindex_apply, submatrix_apply]; rfl
    have htr (M : Matrix (Config fun s ↦ Z₁ s × F s) (Config fun s ↦ Z₁ s × F s) ℂ) :
        (Circuit.ofLayer (qcccTraceLayer Γ Z₂ F)).map KrausGate.ev
            ((relabelCircuit Γ σZF).map KrausGate.ev M) =
          (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σZ))
            ((Circuit.ofLayer (qcccTraceLayer Γ Z₁ F)).map KrausGate.ev M) := by
      change (traceCircuit Γ Z₂ F).map KrausGate.ev ((relabelCircuit Γ σZF).map KrausGate.ev M) =
        (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σZ)) ((traceCircuit Γ Z₁ F).map KrausGate.ev M)
      ext y y'; rw [map_traceCircuit_apply, coe_reindexAlgEquiv, reindex_apply, submatrix_apply,
        map_traceCircuit_apply]
      exact Finset.sum_congr rfl fun f _ ↦ by rw [map_relabelCircuit_apply]; rfl
    have hc_eq := LinearMap.congr_fun hcmap (u.map KrausGate.ev
      ((Circuit.ofLayer (qcccPrepareLayer Γ e₀)).map KrausGate.ev
        ((reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σX).symm) ρ)))
    simp only [LinearMap.comp_apply] at hc_eq; rw [hprep, hc_eq, htr]; rfl

private theorem IsQCccProtocol.reindex_of_pos {Γ : Geometry S} {D : Finset S} {B k ℓ : ℕ}
    (hk : 1 ≤ k) {X₁ X₂ Z₁ Z₂ : S → Type} [∀ s, Fintype (X₁ s)] [∀ s, DecidableEq (X₁ s)]
    [∀ s, Fintype (X₂ s)] [∀ s, DecidableEq (X₂ s)] [∀ s, Fintype (Z₁ s)]
    [∀ s, DecidableEq (Z₁ s)] [∀ s, Fintype (Z₂ s)] [∀ s, DecidableEq (Z₂ s)]
    (σX : ∀ s, X₁ s ≃ X₂ s) (σZ : ∀ s, Z₁ s ≃ Z₂ s)
    {Φ : Matrix (Config X₁) (Config X₁) ℂ →ₗ[ℂ] Matrix (Config Z₁) (Config Z₁) ℂ}
    (hΦ : IsQCccProtocol Γ D B k ℓ Φ) :
    IsQCccProtocol Γ D B k ℓ
      ((reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σZ)).toLinearMap ∘ₗ Φ ∘ₗ
        (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σX).symm).toLinearMap) := by
  induction hΦ generalizing X₂ Z₂ with
  | zero _ => omega
  | @succ k' ℓ X₁ Y₁ Z₁ _ _ _ _ _ _ Φ₁ Φ₂ h₁ h₂ ih =>
    cases h₂ with
    | zero _ =>
      simpa only [LinearMap.id_comp] using IsQCccProtocol.succ (h₁.reindex σX σZ) (.zero ℓ)
    | @succ k'' _ _ Y₂ _ _ _ _ _ _ _ Φ₂a Φ₂b h₂a h₂b =>
      let rY := Equiv.piCongrRight fun s ↦ Equiv.refl (Y₁ s)
      have hcomp : (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σZ)).toLinearMap ∘ₗ
            ((Φ₂b ∘ₗ Φ₂a) ∘ₗ Φ₁) ∘ₗ (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σX).symm).toLinearMap =
          ((reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σZ)).toLinearMap ∘ₗ (Φ₂b ∘ₗ Φ₂a) ∘ₗ
              (reindexAlgEquiv ℂ ℂ rY.symm).toLinearMap) ∘ₗ
            ((reindexAlgEquiv ℂ ℂ rY).toLinearMap ∘ₗ Φ₁ ∘ₗ
              (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σX).symm).toLinearMap) := by
        ext1 ρ; simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, coe_reindexAlgEquiv,
          reindex_apply, Equiv.symm_symm]; congr 2
      rw [hcomp]
      exact IsQCccProtocol.succ (h₁.reindex σX fun s ↦ Equiv.refl (Y₁ s))
        (ih (Nat.succ_pos _) (fun s ↦ Equiv.refl (Y₁ s)) σZ)

/-- Conjugating an endomorphism `QCcc` protocol along a sitewise basis equivalence `σ` preserves the
block count `k`, per-block depth `ℓ`, and non-environment bound `B` verbatim (including `k = 0`). -/
theorem IsQCccProtocol.reindex {Γ : Geometry S} {D : Finset S} {B k ℓ : ℕ}
    {X₁ X₂ : S → Type} [∀ s, Fintype (X₁ s)] [∀ s, DecidableEq (X₁ s)]
    [∀ s, Fintype (X₂ s)] [∀ s, DecidableEq (X₂ s)] (σ : ∀ s, X₁ s ≃ X₂ s)
    {Φ : Matrix (Config X₁) (Config X₁) ℂ →ₗ[ℂ] Matrix (Config X₁) (Config X₁) ℂ}
    (hΦ : IsQCccProtocol Γ D B k ℓ Φ) :
    IsQCccProtocol Γ D B k ℓ
      ((reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σ)).toLinearMap ∘ₗ Φ ∘ₗ
        (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σ).symm).toLinearMap) := by
  cases hΦ with
  | zero ℓ =>
    have hid : (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σ)).toLinearMap ∘ₗ LinearMap.id ∘ₗ
        (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight σ).symm).toLinearMap = LinearMap.id := by
      ext1 ρ; simp only [LinearMap.comp_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply,
        coe_reindexAlgEquiv, reindex_apply, submatrix_submatrix]; ext a b; simp
    rw [hid]; exact IsQCccProtocol.zero ℓ
  | succ h₁ h₂ => exact (IsQCccProtocol.succ h₁ h₂).reindex_of_pos (Nat.succ_pos _) σ σ

private def extendUnitPi (E : S → Type) (e₀ : ∀ s, E s) :
    (t : S ⊕ R) → Sum.elim E (fun _ ↦ PUnit) t
  | .inl s => e₀ s
  | .inr _ => PUnit.unit

private def prodSumElimEquiv (X E : S → Type) (W_idle : R → Type) :
    (t : S ⊕ R) → Sum.elim X W_idle t × Sum.elim E (fun _ ↦ PUnit) t ≃
      Sum.elim (fun s ↦ X s × E s) W_idle t
  | .inl s => Equiv.refl (X s × E s)
  | .inr r => Equiv.prodPUnit (W_idle r)

/-- **Zero-overhead `Geometry.Hom` lifting of one `QCcc` block.** Along any site equivalence
`e : S' ≃ S ⊕ R` and cost-nonincreasing geometry morphism `h : Γ.Hom Γ' (siteEmb e)`, every `QCcc`
block `Φ` on `(Γ, D, B, ℓ)` lifts to a `QCcc` block `Φ'` on `(Γ', D', B, ℓ)` with the exact same
depth `ℓ` and bound `B`, acting as `Φ ⊗ id` on all idle sites `R`. -/
theorem IsQCccBlock.exists_mapSites [Finite R] {Γ : Geometry S} {Γ' : Geometry S'}
    (e : S' ≃ S ⊕ R) (W_idle : R → Type)
    [∀ r, Fintype (W_idle r)] [∀ r, DecidableEq (W_idle r)]
    (h : Γ.Hom Γ' (siteEmb e)) (hcost : ∀ b, Γ'.cost (h.cellMap b) ≤ Γ.cost b)
    {D : Finset S} {D' : Finset S'} {B ℓ : ℕ} (hD : D.map (siteEmb e) ⊆ D')
    (hW : ∀ r, e.symm (.inr r) ∉ D' → 0 < Nat.card (W_idle r) ∧ Nat.card (W_idle r) ≤ B)
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hΦ : IsQCccBlock Γ D B ℓ Φ) :
    ∃ Φ' : Matrix (Config (extendSystem e W_idle X)) (Config (extendSystem e W_idle X)) ℂ →ₗ[ℂ]
        Matrix (Config (extendSystem e W_idle Z)) (Config (extendSystem e W_idle Z)) ℂ,
      IsQCccBlock Γ' D' B ℓ Φ' ∧
      ∀ (ρ : Matrix (Config X) (Config X) ℂ)
        (ω : Matrix ((r : R) → W_idle r) ((r : R) → W_idle r) ℂ),
        Φ' ((ρ ⊗ₖ ω).submatrix (extendConfigEquiv e W_idle X) (extendConfigEquiv e W_idle X)) =
          (Φ ρ ⊗ₖ ω).submatrix (extendConfigEquiv e W_idle Z) (extendConfigEquiv e W_idle Z) := by
  classical
  have := Fintype.ofFinite R
  obtain ⟨E, F, _, _, _, _, e₀, u, sites, c, hDE, hdim, hu, hub, hd, hnd, hlocc, rfl⟩ := hΦ
  let E' : S' → Type := extendSystem e (fun _ ↦ PUnit) E
  let F' : S' → Type := extendSystem e (fun _ ↦ PUnit) F
  let e₀' : ∀ s', E' s' := fun s' ↦ extendUnitPi E e₀ (e s')
  let σXE : ∀ s', extendSystem e W_idle X s' × E' s' ≃
      extendSystem e W_idle (fun s ↦ X s × E s) s' := fun s' ↦ prodSumElimEquiv X E W_idle (e s')
  let σZF : ∀ s', extendSystem e W_idle (fun s ↦ Z s × F s) s' ≃
      extendSystem e W_idle Z s' × F' s' := fun s' ↦ (prodSumElimEquiv Z F W_idle (e s')).symm
  let u₀ := u.mapSites e W_idle h (KrausGate.transport e W_idle)
  let u' := (relabelCircuit Γ' σXE).comp (u₀.comp (relabelCircuit Γ' σZF))
  obtain ⟨c₀, hlocc₀, hcmap₀⟩ := hlocc.exists_mapSites (Γ' := Γ') e W_idle
  obtain ⟨c', hlocc', hcmap'⟩ := hlocc₀.exists_relabel σZF
  have hu₀_unit : u₀.Forall KrausGate.ev KrausFamily.IsUnitary := Circuit.forall_isUnitary_mapSites
    e W_idle h (KrausGate.transport e W_idle) (KrausGate.isCompatible_transport e W_idle) hu
  have hu₀_dim : u₀.IsDimBounded D'ᶜ B := hdim.mapSites e W_idle h (KrausGate.transport e W_idle)
    hD hW
  have p₀ := (Circuit.nonempty_unique_index KrausGate.ev (hu₀_unit.mono fun _ h ↦ h.1)).some.default
  let Φ' := (Circuit.ofLayer (qcccTraceLayer Γ' (extendSystem e W_idle Z) F')).map KrausGate.ev ∘ₗ
      c'.map KrausGate.ev ∘ₗ u'.map KrausGate.ev ∘ₗ
      (Circuit.ofLayer (qcccPrepareLayer Γ' e₀')).map KrausGate.ev
  refine ⟨Φ', ⟨E', F', inferInstance, inferInstance, inferInstance, inferInstance, e₀', u',
    sites.map (siteEmb e), c', ?_, ?_, ?_, ?_, ?_, hnd.map (siteEmb e).injective, hlocc', rfl⟩,
    fun ρ ω ↦ ?_⟩
  · intro s' hs'; dsimp only [E', F', extendSystem]
    cases he : e s' with
    | inl s => exact hDE s (not_mem_of_inl_of_map_subset hD he hs')
    | inr _ => simp only [Sum.elim_inr]; exact ⟨inferInstance, inferInstance⟩
  · refine (isDimBounded_relabelCircuit σXE fun s' hs' ↦ ?_).comp
      (hu₀_dim.comp (isDimBounded_relabelCircuit σZF fun s' hs' ↦ hu₀_dim.output p₀ s' hs'))
    rw [Nat.card_congr (σXE s')]; exact hu₀_dim.input s' hs'
  · exact (forall_isUnitary_relabelCircuit σXE).comp _
      (hu₀_unit.comp _ (forall_isUnitary_relabelCircuit σZF))
  · exact (isUnbranched_relabelCircuit σXE).comp
      ((Circuit.isUnbranched_mapLayers (LayerMap.ofSites e W_idle h (KrausGate.transport e W_idle))
        hub).comp (isUnbranched_relabelCircuit σZF))
  · refine (Circuit.depth_comp _ _).trans ?_; rw [depth_relabelCircuit, zero_add]
    refine (Circuit.depth_comp _ _).trans ?_; rw [depth_relabelCircuit, add_zero]
    exact (u.depth_mapSites_le e W_idle h (KrausGate.transport e W_idle) hcost).trans hd
  · have hprep : (relabelCircuit Γ' σXE).map KrausGate.ev ((prepareCircuit Γ' e₀').map KrausGate.ev
          ((ρ ⊗ₖ ω).submatrix (extendConfigEquiv e W_idle X) (extendConfigEquiv e W_idle X))) =
        (((prepareCircuit Γ e₀).map KrausGate.ev ρ) ⊗ₖ ω).submatrix
          (extendConfigEquiv e W_idle (fun s ↦ X s × E s))
          (extendConfigEquiv e W_idle (fun s ↦ X s × E s)) := by
      refine matrix_eq_of_equiv (extendConfigEquiv e W_idle (fun s ↦ X s × E s)) _ _
        fun ⟨a, b⟩ ⟨a', b'⟩ ↦ ?_
      rw [map_relabelCircuit_apply, map_prepareCircuit_apply, submatrix_apply, kronecker_apply,
        submatrix_apply, kronecker_apply, map_prepareCircuit_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      have h1 (x : Config fun s ↦ X s × E s) (y : (r : R) → W_idle r) :
          (fun s' ↦ ((σXE s').symm
              ((extendConfigEquiv e W_idle (fun s ↦ X s × E s)).symm (x, y) s')).1) =
            (extendConfigEquiv e W_idle X).symm (fun s ↦ (x s).1, y) := funext fun s' ↦ by
        simp only [σXE, extendConfigEquiv_symm_apply]
        exact (fun | .inl _ => rfl | .inr _ => rfl : ∀ t : S ⊕ R,
          ((prodSumElimEquiv X E W_idle t).symm (Sum.rec x y t)).1 =
            Sum.rec (fun s ↦ (x s).1) y t) (e s')
      have h2 (x : Config fun s ↦ X s × E s) (y : (r : R) → W_idle r) :
          (fun s' ↦ ((σXE s').symm
              ((extendConfigEquiv e W_idle (fun s ↦ X s × E s)).symm (x, y) s')).2) = e₀' ↔
            (fun s ↦ (x s).2) = e₀ := by
        rw [funext_iff, funext_iff]; simp only [σXE, e₀', extendConfigEquiv_symm_apply]
        refine ⟨fun hx s ↦ ?_, fun hx s' ↦ ?_⟩
        · have key (t : S ⊕ R) : ((prodSumElimEquiv X E W_idle t).symm (Sum.rec x y t)).2 =
              extendUnitPi E e₀ t := by obtain ⟨s', rfl⟩ := e.surjective t; exact hx s'
          exact key (.inl s)
        · exact (fun | .inl s => hx s | .inr _ => rfl : ∀ t : S ⊕ R,
            ((prodSumElimEquiv X E W_idle t).symm (Sum.rec x y t)).2 = extendUnitPi E e₀ t) (e s')
      simp only [h1, h2, Equiv.apply_symm_apply]
      by_cases hc : (fun s ↦ (a s).2) = e₀ ∧ (fun s ↦ (a' s).2) = e₀ <;> simp [hc]
    have htr (N : Matrix (Config fun s ↦ Z s × F s) (Config fun s ↦ Z s × F s) ℂ) :
        (traceCircuit Γ' (extendSystem e W_idle Z) F').map KrausGate.ev
            ((relabelCircuit Γ' σZF).map KrausGate.ev ((N ⊗ₖ ω).submatrix
              (extendConfigEquiv e W_idle (fun s ↦ Z s × F s))
              (extendConfigEquiv e W_idle (fun s ↦ Z s × F s)))) =
          (((traceCircuit Γ Z F).map KrausGate.ev N) ⊗ₖ ω).submatrix
            (extendConfigEquiv e W_idle Z) (extendConfigEquiv e W_idle Z) := by
      refine matrix_eq_of_equiv (extendConfigEquiv e W_idle Z) _ _ fun ⟨y, b⟩ ⟨y', b'⟩ ↦ ?_
      rw [map_traceCircuit_apply, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        kronecker_apply, map_traceCircuit_apply, Finset.sum_mul]
      let eF : Config F' ≃ Config F :=
        (extendConfigEquiv e (fun _ ↦ PUnit) F).trans (Equiv.prodUnique _ _)
      have heF (f : Config F) (s' : S') : eF.symm f s' =
          Sum.rec (motive := fun t ↦ Sum.elim F (fun _ ↦ PUnit) t) f (fun _ ↦ PUnit.unit) (e s') :=
        extendConfigEquiv_symm_apply e (fun _ ↦ PUnit) F f (fun _ ↦ PUnit.unit) s'
      refine Fintype.sum_equiv eF _ _ fun f' ↦ ?_
      rw [map_relabelCircuit_apply, submatrix_apply, kronecker_apply]
      have hpair (z : Config Z) (w : (r : R) → W_idle r) :
          (fun s' ↦ (σZF s').symm ((extendConfigEquiv e W_idle Z).symm (z, w) s', f' s')) =
            (extendConfigEquiv e W_idle (fun s ↦ Z s × F s)).symm (fun s ↦ (z s, eF f' s), w) := by
        obtain ⟨f, rfl⟩ : ∃ f, f' = eF.symm f := ⟨eF f', (eF.symm_apply_apply f').symm⟩
        rw [eF.apply_symm_apply]; funext s'; simp only [σZF, heF, extendConfigEquiv_symm_apply]
        exact (fun | .inl _ => rfl | .inr _ => rfl : ∀ t : S ⊕ R,
          (prodSumElimEquiv Z F W_idle t).symm.symm
              (Sum.rec z w t, Sum.rec f (fun _ ↦ PUnit.unit) t) =
            Sum.rec (fun s ↦ (z s, f s)) w t) (e s')
      rw [hpair y b, hpair y' b', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [Φ', u', LinearMap.comp_apply, Circuit.map_comp]
    change (traceCircuit Γ' (extendSystem e W_idle Z) F').map KrausGate.ev (c'.map KrausGate.ev
      ((relabelCircuit Γ' σZF).map KrausGate.ev (u₀.map KrausGate.ev ((relabelCircuit Γ' σXE).map
        KrausGate.ev ((prepareCircuit Γ' e₀').map KrausGate.ev _))))) =
      (((traceCircuit Γ Z F).map KrausGate.ev (c.map KrausGate.ev (u.map KrausGate.ev
        ((prepareCircuit Γ e₀).map KrausGate.ev ρ)))) ⊗ₖ ω).submatrix _ _
    rw [hprep, Circuit.map_mapSites e W_idle h (KrausGate.transport e W_idle)
      (KrausGate.isCompatible_transport e W_idle) u]
    have hcm := LinearMap.congr_fun hcmap' ((u.map KrausGate.ev
      ((prepareCircuit Γ e₀).map KrausGate.ev ρ) ⊗ₖ ω).submatrix
      (extendConfigEquiv e W_idle (fun s ↦ Z s × F s))
      (extendConfigEquiv e W_idle (fun s ↦ Z s × F s)))
    simp only [LinearMap.comp_apply] at hcm; rw [hcm, hcmap₀, htr]

/-- **Zero-overhead `Geometry.Hom` lifting of a `k`-block `QCcc` protocol.** Along any site
equivalence `e : S' ≃ S ⊕ R` and cost-nonincreasing geometry morphism `h : Γ.Hom Γ' (siteEmb e)`,
every `k`-block depth-`ℓ` `QCcc` protocol `Φ` on `(Γ, D, B)` lifts to a `k`-block depth-`ℓ` `QCcc`
protocol `Φ'` on `(Γ', D', B)` with the exact same `(k, ℓ, B)`, acting as `Φ ⊗ id` on idle sites. -/
theorem IsQCccProtocol.exists_mapSites [Finite R] {Γ : Geometry S} {Γ' : Geometry S'}
    (e : S' ≃ S ⊕ R) (W_idle : R → Type)
    [∀ r, Fintype (W_idle r)] [∀ r, DecidableEq (W_idle r)]
    (h : Γ.Hom Γ' (siteEmb e)) (hcost : ∀ b, Γ'.cost (h.cellMap b) ≤ Γ.cost b)
    {D : Finset S} {D' : Finset S'} {B k ℓ : ℕ} (hD : D.map (siteEmb e) ⊆ D')
    (hW : ∀ r, e.symm (.inr r) ∉ D' → 0 < Nat.card (W_idle r) ∧ Nat.card (W_idle r) ≤ B)
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hΦ : IsQCccProtocol Γ D B k ℓ Φ) :
    ∃ Φ' : Matrix (Config (extendSystem e W_idle X)) (Config (extendSystem e W_idle X)) ℂ →ₗ[ℂ]
        Matrix (Config (extendSystem e W_idle Z)) (Config (extendSystem e W_idle Z)) ℂ,
      IsQCccProtocol Γ' D' B k ℓ Φ' ∧
      ∀ (ρ : Matrix (Config X) (Config X) ℂ)
        (ω : Matrix ((r : R) → W_idle r) ((r : R) → W_idle r) ℂ),
        Φ' ((ρ ⊗ₖ ω).submatrix (extendConfigEquiv e W_idle X) (extendConfigEquiv e W_idle X)) =
          (Φ ρ ⊗ₖ ω).submatrix (extendConfigEquiv e W_idle Z) (extendConfigEquiv e W_idle Z) := by
  induction hΦ with
  | zero ℓ => exact ⟨LinearMap.id, IsQCccProtocol.zero ℓ, fun _ _ ↦ rfl⟩
  | succ h₁ _ ih =>
    obtain ⟨Φ₁', hΦ₁', hm₁⟩ := h₁.exists_mapSites e W_idle h hcost hD hW
    obtain ⟨Φ₂', hΦ₂', hm₂⟩ := ih
    refine ⟨Φ₂' ∘ₗ Φ₁', IsQCccProtocol.succ hΦ₁' hΦ₂', fun ρ ω ↦ ?_⟩
    rw [LinearMap.comp_apply, hm₁ ρ ω, hm₂ _ ω]; rfl

end QCccLift

/-! ### Physical-port ring specialization (`Geometry.ring N` to `Geometry.portRing N W`) -/

section PortRingSpecialization

namespace Geometry

/-- Site equivalence splitting `Fin N × Fin W` (`W ≥ 1`) into the physical port wires `(i, 0)`
(indexed by `Fin N`) and the remaining non-port wires `{p : Fin N × Fin W // p.2 ≠ 0}`. -/
def ringToPortRingEquiv (N W : ℕ) [NeZero W] :
    Fin N × Fin W ≃ Fin N ⊕ {p : Fin N × Fin W // p.2 ≠ 0} where
  toFun p := if h : p.2 = 0 then .inl p.1 else .inr ⟨p, h⟩
  invFun | .inl i => (i, 0) | .inr p => p.1
  left_inv p := by by_cases h : p.2 = 0 <;> simp only [h, ↓reduceDIte]; exact Prod.ext rfl h.symm
  right_inv | .inl _ => by simp | .inr ⟨_, hp⟩ => by simp [hp]

/-- Cost-preserving geometry morphism from `Geometry.ring N` into `Geometry.portRing N W` (`W ≥ 1`)
mapping each ring edge `{i, finRotate N i}` to `{(i, 0), (finRotate N i, 0)}` at cost `1 = 1`. -/
def ringToPortRingHom (N W : ℕ) [NeZero W] :
    (Geometry.ring N).Hom (Geometry.portRing N W) (siteEmb (ringToPortRingEquiv N W)) where
  cellMap := Function.Embedding.inr
  cell_cellMap i := by
    change ({(i, 0), (finRotate N i, 0)} : Finset (Fin N × Fin W)) =
      ({i, finRotate N i} : Finset (Fin N)).map (siteEmb (ringToPortRingEquiv N W))
    ext p; simp [siteEmb, ringToPortRingEquiv]

end Geometry

private def sumElimConstEquiv {S R : Type} (α : Type) :
    (t : S ⊕ R) → Sum.elim (fun _ ↦ α) (fun _ ↦ α) t ≃ α
  | .inl _ => Equiv.refl α
  | .inr _ => Equiv.refl α

private def portRingQuditsEquiv (N W d : ℕ) [NeZero W] (p : Fin N × Fin W) :
    extendSystem (Geometry.ringToPortRingEquiv N W) (fun _ ↦ Fin d) (Qudits (Fin N) d) p ≃
      Qudits (Fin N × Fin W) d p :=
  sumElimConstEquiv (Fin d) (Geometry.ringToPortRingEquiv N W p)

/-- Configuration embedding placing each `d`-level logical qudit of `Fin N` on port wire `0` of
`Fin N × Fin W` (`W ≥ 1`) and initializing every non-port wire to `0`. -/
def portZeroEmbedding (N W d : ℕ) [NeZero W] [NeZero d] :
    Config (Qudits (Fin N) d) ↪ Config (Qudits (Fin N × Fin W) d) where
  toFun x p := if p.2 = 0 then x p.1 else 0
  inj' x x' h := funext fun i ↦ by simpa using congrFun h (i, 0)

private theorem portZeroEmbedding_apply (N W d : ℕ) [NeZero W] [NeZero d]
    (x : Config (Qudits (Fin N) d)) (p : Fin N × Fin W) :
    portZeroEmbedding N W d x p = if p.2 = 0 then x p.1 else 0 := rfl

/-- Isometric encoding channel placing a matrix on `Fin N` `d`-level qudits onto port wires `0` of
`Fin N × Fin W` (`W ≥ 1`) with all non-port wires initialized in `|0⟩⟨0|`. -/
noncomputable def portZeroEncode (N W d : ℕ) [NeZero W] [NeZero d] :
    Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ →ₗ[ℂ]
      Matrix (Config (Qudits (Fin N × Fin W) d)) (Config (Qudits (Fin N × Fin W) d)) ℂ :=
  (KrausFamily.embed (portZeroEmbedding N W d)).map

private theorem portZeroEncode_eq_reindex_kronecker (N W d : ℕ) [NeZero W] [NeZero d]
    (ρ : Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ) :
    portZeroEncode N W d ρ =
      (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight (portRingQuditsEquiv N W d)))
        ((ρ ⊗ₖ Matrix.single (0 : {p : Fin N × Fin W // p.2 ≠ 0} → Fin d) 0 (1 : ℂ)).submatrix
          (extendConfigEquiv (Geometry.ringToPortRingEquiv N W) (fun _ ↦ Fin d) (Qudits (Fin N) d))
          (extendConfigEquiv (Geometry.ringToPortRingEquiv N W) (fun _ ↦ Fin d)
            (Qudits (Fin N) d))) := by
  let ext := (Equiv.piCongrRight (portRingQuditsEquiv N W d)).symm.trans
    (extendConfigEquiv (Geometry.ringToPortRingEquiv N W) (fun _ ↦ Fin d) (Qudits (Fin N) d))
  refine matrix_eq_of_equiv ext _ _ fun ⟨a, b⟩ ⟨a', b'⟩ ↦ ?_
  rw [portZeroEncode, KrausFamily.map_embed_apply, coe_reindexAlgEquiv, reindex_apply,
    submatrix_apply, submatrix_apply, kronecker_apply, Matrix.single_apply]
  have hext (x : Config (Qudits (Fin N) d)) (y : {p : Fin N × Fin W // p.2 ≠ 0} → Fin d) :
      ext.symm (x, y) = fun p ↦ if h : p.2 = 0 then x p.1 else y ⟨p, h⟩ := funext fun p ↦ by
    dsimp only [ext, Equiv.symm_trans_apply, Equiv.symm_symm]
    rw [Equiv.piCongrRight_apply, Pi.map_apply, extendConfigEquiv_symm_apply]
    have hsum (t : Fin N ⊕ {p : Fin N × Fin W // p.2 ≠ 0}) :
        sumElimConstEquiv (Fin d) t (Sum.rec (motive := fun t ↦ Sum.elim (Qudits (Fin N) d)
          (fun _ ↦ Fin d) t) x y t) = Sum.elim x y t := by cases t <;> rfl
    dsimp only [portRingQuditsEquiv]; rw [hsum]
    by_cases hp : p.2 = 0 <;> simp [Geometry.ringToPortRingEquiv, hp]
  have hbi (x : Config (Qudits (Fin N) d)) (y : {p : Fin N × Fin W // p.2 ≠ 0} → Fin d)
      (u : Config (Qudits (Fin N) d)) :
      ext.symm (x, y) = portZeroEmbedding N W d u ↔ y = 0 ∧ u = x := by
    rw [hext, funext_iff, funext_iff, funext_iff]
    refine ⟨fun h ↦ ⟨fun ⟨p, hp⟩ ↦ ?_, fun i ↦ ?_⟩, fun ⟨hy, hu⟩ ⟨i, w⟩ ↦ ?_⟩
    · simpa [portZeroEmbedding_apply, hp] using h p
    · simpa [portZeroEmbedding_apply] using (h (i, 0)).symm
    · rw [portZeroEmbedding_apply]; by_cases hw : w = 0
      · subst hw; simp [hu i]
      · simp [hw, hy ⟨(i, w), hw⟩]
  have happly (p : Config (Qudits (Fin N) d) × ({p : Fin N × Fin W // p.2 ≠ 0} → Fin d)) :
      extendConfigEquiv (Geometry.ringToPortRingEquiv N W) (fun _ ↦ Fin d) (Qudits (Fin N) d)
        ((Equiv.piCongrRight (portRingQuditsEquiv N W d)).symm (ext.symm p)) = p :=
    ext.apply_symm_apply p
  simp only [mul_apply, conjTranspose_apply, basisInclusion, submatrix_apply, id, one_apply,
    hbi, ite_and, happly]
  by_cases hb : b = 0 <;> by_cases hb' : b' = 0 <;> simp [hb, hb', eq_comm]

/-- For `W = 2 * k + 1`, `portZeroEncode N (2 * k + 1) d` coincides with the `portWireEmbedding`
encoding of `PortCode`. -/
theorem portZeroEncode_eq_portWireEmbedding (N k d : ℕ) [NeZero d]
    (ρ : Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ) :
    portZeroEncode N (2 * k + 1) d ρ =
      (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d)))
        ((encodeCircuit (Geometry.ring N) (portWireEmbedding N k d)).map KrausGate.ev ρ) := by
  rw [reindex_map_encodeCircuit, portZeroEncode, KrausFamily.map_embed_apply]
  rfl

/-- `portZeroEncode` sends `|0⋯0⟩⟨0⋯0|` on `Fin N` to `|0⋯0⟩⟨0⋯0|` on `Fin N × Fin W`. -/
theorem portZeroEncode_single_zero (N W d : ℕ) [NeZero W] [NeZero d] :
    portZeroEncode N W d
        (vecMulVec (Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ))
          (star (Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ)))) =
      vecMulVec (Pi.single (0 : Config (Qudits (Fin N × Fin W) d)) (1 : ℂ))
        (star (Pi.single (0 : Config (Qudits (Fin N × Fin W) d)) (1 : ℂ))) := by
  rw [portZeroEncode, KrausFamily.map_embed_apply, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  have hv : basisInclusion (portZeroEmbedding N W d) *ᵥ
      Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ) =
      Pi.single (0 : Config (Qudits (Fin N × Fin W) d)) (1 : ℂ) := by
    ext y
    have h0 : portZeroEmbedding N W d 0 = 0 := funext fun ⟨i, w⟩ ↦ by
      simp [portZeroEmbedding_apply]
    rw [mulVec_single_one, col_apply, basisInclusion, submatrix_apply, id, one_apply,
      Pi.single_apply, ← h0]
  rw [hv]

private theorem reindexAlgEquiv_symm_cancel {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℂ) :
    (reindexAlgEquiv ℂ ℂ e.symm) ((reindexAlgEquiv ℂ ℂ e) M) = M := by
  simp only [coe_reindexAlgEquiv, reindex_apply, submatrix_submatrix]; ext a b; simp

/-- **Zero-overhead `ring` to `portRing` lift for one `QCcc` block.** Preserves `(B, ℓ)`
identically for all `W ≥ 1`, `d ≥ 1`, and wire sets `D'` with `d ≤ B` on excluded non-port wires. -/
theorem IsQCccBlock.exists_portRing_of_ring {N W d B ℓ : ℕ} [NeZero W] [NeZero d]
    {D' : Finset (Fin N × Fin W)} (hW : ∀ p : Fin N × Fin W, p.2 ≠ 0 → p ∉ D' → d ≤ B)
    {Φ : Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ →ₗ[ℂ]
      Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ}
    (hΦ : IsQCccBlock (Geometry.ring N) ∅ B ℓ Φ) :
    ∃ Φ' : Matrix (Config (Qudits (Fin N × Fin W) d)) (Config (Qudits (Fin N × Fin W) d)) ℂ →ₗ[ℂ]
        Matrix (Config (Qudits (Fin N × Fin W) d)) (Config (Qudits (Fin N × Fin W) d)) ℂ,
      IsQCccBlock (Geometry.portRing N W) D' B ℓ Φ' ∧
      Φ' ∘ₗ portZeroEncode N W d = portZeroEncode N W d ∘ₗ Φ := by
  obtain ⟨Φ₀, hΦ₀, hm₀⟩ := hΦ.exists_mapSites (Geometry.ringToPortRingEquiv N W) (fun _ ↦ Fin d)
    (Geometry.ringToPortRingHom N W) (fun _ ↦ le_rfl) (Finset.empty_subset _)
    (fun r hr ↦ ⟨by simpa using NeZero.pos d, by simpa using hW r.1 r.2 hr⟩)
  refine ⟨(reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight (portRingQuditsEquiv N W d))).toLinearMap ∘ₗ
      Φ₀ ∘ₗ (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight (portRingQuditsEquiv N W d)).symm).toLinearMap,
    hΦ₀.reindex (portRingQuditsEquiv N W d) (portRingQuditsEquiv N W d), LinearMap.ext fun ρ ↦ ?_⟩
  simp only [LinearMap.comp_apply, portZeroEncode_eq_reindex_kronecker, AlgEquiv.toLinearMap_apply,
    reindexAlgEquiv_symm_cancel]; rw [hm₀ ρ (Matrix.single 0 0 (1 : ℂ))]

/-- **Zero-overhead `ring` to `portRing` lift for a `k`-block `QCcc` protocol.** Preserves
`(k, ℓ, B)` identically for all `W ≥ 1` and `d ≥ 1`. -/
theorem IsQCccProtocol.exists_portRing_of_ring {N W d B k ℓ : ℕ} [NeZero W] [NeZero d]
    {D' : Finset (Fin N × Fin W)} (hW : ∀ p : Fin N × Fin W, p.2 ≠ 0 → p ∉ D' → d ≤ B)
    {Φ : Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ →ₗ[ℂ]
      Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ}
    (hΦ : IsQCccProtocol (Geometry.ring N) ∅ B k ℓ Φ) :
    ∃ Φ' : Matrix (Config (Qudits (Fin N × Fin W) d)) (Config (Qudits (Fin N × Fin W) d)) ℂ →ₗ[ℂ]
        Matrix (Config (Qudits (Fin N × Fin W) d)) (Config (Qudits (Fin N × Fin W) d)) ℂ,
      IsQCccProtocol (Geometry.portRing N W) D' B k ℓ Φ' ∧
      Φ' ∘ₗ portZeroEncode N W d = portZeroEncode N W d ∘ₗ Φ := by
  obtain ⟨Φ₀, hΦ₀, hm₀⟩ := hΦ.exists_mapSites (Geometry.ringToPortRingEquiv N W) (fun _ ↦ Fin d)
    (Geometry.ringToPortRingHom N W) (fun _ ↦ le_rfl) (Finset.empty_subset _)
    (fun r hr ↦ ⟨by simpa using NeZero.pos d, by simpa using hW r.1 r.2 hr⟩)
  refine ⟨(reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight (portRingQuditsEquiv N W d))).toLinearMap ∘ₗ
      Φ₀ ∘ₗ (reindexAlgEquiv ℂ ℂ (Equiv.piCongrRight (portRingQuditsEquiv N W d)).symm).toLinearMap,
    hΦ₀.reindex (portRingQuditsEquiv N W d), LinearMap.ext fun ρ ↦ ?_⟩
  simp only [LinearMap.comp_apply, portZeroEncode_eq_reindex_kronecker, AlgEquiv.toLinearMap_apply,
    reindexAlgEquiv_symm_cancel]; rw [hm₀ ρ (Matrix.single 0 0 (1 : ℂ))]

/-- **Zero-overhead `ring` to `portRing` lift for approximate `QCcc` conversion.** Preserves
`(k, ℓ, B, ε)` identically for all `W ≥ 1` and `d ≥ 1`. -/
theorem IsQCccApproxConversion.portRing_of_ring {N W d B k ℓ : ℕ} [NeZero W] [NeZero d] {ε : ℝ}
    {D' : Finset (Fin N × Fin W)} (hW : ∀ p : Fin N × Fin W, p.2 ≠ 0 → p ∉ D' → d ≤ B)
    {ρ σ : Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ}
    (h : IsQCccApproxConversion (Geometry.ring N) ∅ B k ℓ ε ρ σ) :
    IsQCccApproxConversion (Geometry.portRing N W) D' B k ℓ ε
      (portZeroEncode N W d ρ) (portZeroEncode N W d σ) := by
  obtain ⟨Φ, hΦ, herr⟩ := h; obtain ⟨Φ', hΦ', hcomm⟩ := hΦ.exists_portRing_of_ring hW
  refine ⟨Φ', hΦ', ?_⟩
  rw [show Φ' (portZeroEncode N W d ρ) = portZeroEncode N W d (Φ ρ) from
      LinearMap.congr_fun hcomm ρ, ← map_sub, portZeroEncode]
  exact ((KrausFamily.isTP_embed (portZeroEmbedding N W d)).rectangularTraceNorm_map_le _).trans
    herr

/-- **Zero-overhead `ring` to `portRing` lift for asymptotic `QCcc` conversion.** Preserves
`(k, p, C, B, ε)` identically for all `W ≥ 1`, `d ≥ 1`, and wire sets `D' N` with `d ≤ B` on
excluded non-port wires (automatic for `nonPortWires N W`, and for `∅` when `d ≤ B`). -/
theorem IsQCccAsymptoticConversion.portRing_of_ring {W d B : ℕ} [NeZero W] [NeZero d]
    {D' : ∀ N, Finset (Fin N × Fin W)}
    (hW : ∀ N (p : Fin N × Fin W), p.2 ≠ 0 → p ∉ D' N → d ≤ B)
    {ρ σ : ∀ N, Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ}
    (h : IsQCccAsymptoticConversion (fun N ↦ Geometry.ring N) (fun _ ↦ ∅) B ρ σ) :
    IsQCccAsymptoticConversion (fun N ↦ Geometry.portRing N W) D' B
      (fun N ↦ portZeroEncode N W d (ρ N)) (fun N ↦ portZeroEncode N W d (σ N)) := by
  obtain ⟨k, p, C, ε, hC, hε, hev⟩ := h; refine ⟨k, p, C, ε, hC, hε, ?_⟩
  filter_upwards [hev] with N ⟨ℓ, hℓ, hconv⟩; exact ⟨ℓ, hℓ, hconv.portRing_of_ring (hW N)⟩

/-- **Zero-overhead `ring` to `portRing` lift for `QCcc` phase equivalence.** Lifts mutual
asymptotic `QCcc` conversion on `Geometry.ring N` (with `D = ∅`) to `Geometry.portRing N W` for
every `W ≥ 1`, `d ≥ 1`, and environment wire set `D' N`, preserving all parameters verbatim. -/
theorem IsQCccPhaseEquivalent.portRing_of_ring {W d B : ℕ} [NeZero W] [NeZero d]
    {D' : ∀ N, Finset (Fin N × Fin W)}
    (hW : ∀ N (p : Fin N × Fin W), p.2 ≠ 0 → p ∉ D' N → d ≤ B)
    {ρ σ : ∀ N, Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ}
    (h : IsQCccPhaseEquivalent (fun N ↦ Geometry.ring N) (fun _ ↦ ∅) B ρ σ) :
    IsQCccPhaseEquivalent (fun N ↦ Geometry.portRing N W) D' B
      (fun N ↦ portZeroEncode N W d (ρ N)) (fun N ↦ portZeroEncode N W d (σ N)) :=
  ⟨h.1.portRing_of_ring hW, h.2.portRing_of_ring hW⟩

end PortRingSpecialization

end QuantumCircuit
