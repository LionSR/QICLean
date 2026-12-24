/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Protocol.PowerSeriesWord
public import QICLean.Circuit.Model.UnitaryResources
public import QICLean.Circuit.Protocol.ZeroRegister.GateCount
public import QICLean.ManyBody.Sites.Twirl
import QICLean.Circuit.Model.UnitaryPlacement

/-!
# A circuit for a short time-dependent evolution

Let `x' = -i H(t) x` on `[0, h]`, where `-i H(t)` is close to a polynomial in `t` whose
coefficients are sums of operators on small regions. The truncated power series of the propagator is
a word of factors on these regions and a register; its unitary dilation with a second register and
one round of amplification give a circuit of one- and two-site gates. The number of gates is
explicit: a constant times the length of the word times the number of gates of one unitary on one
of the regions and the two registers.

This is the algorithm of Berry, Childs, Cleve, Kothari and Somma cited by Ge, Molnár and Cirac,
arXiv:1508.00570v2, for the gate counts (1) and (2), with every oracle replaced by gates.

## Main results

* `QuantumCircuit.exists_isMatrixUnits` — matrix units on a region.
* `QuantumCircuit.exists_segment_circuit` — the circuit, its gate count and its error.
-/

@[expose] public section

open Matrix ManyBody PowerSeriesPropagator
open Set (Icc)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QuantumCircuit

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- A region with at least `P + 1` configurations carries matrix units with the slots `0, …, P`, the
slot `0` being a given configuration. -/
theorem exists_isMatrixUnits {E : Finset S} (z : RegionConfig X E) {P : ℕ}
    (hP : P + 1 ≤ Fintype.card (RegionConfig X E)) :
    ∃ e : ℕ → ℕ → Matrix (Config X) (Config X) ℂ, IsMatrixUnits {n | n ≤ P} e ∧
      (∀ i j, e i j ∈ supportedOperators X E) ∧ e 0 0 = place E (Matrix.single z z 1) := by
  obtain ⟨ν⟩ : Nonempty (Fin (P + 1) ↪ RegionConfig X E) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hP)
  let σ : Equiv.Perm (RegionConfig X E) := Equiv.swap (ν 0) z
  let c : ℕ → RegionConfig X E := fun n ↦ if h : n < P + 1 then σ (ν ⟨n, h⟩) else z
  have hc : ∀ i j, i ≤ P → j ≤ P → i ≠ j → c i ≠ c j := by
    intro i j hi hj hij h
    simp only [c, Nat.lt_succ_of_le hi, Nat.lt_succ_of_le hj, dite_true] at h
    exact hij (Fin.mk.inj (ν.injective (σ.injective h)))
  have hc0 : c 0 = z := by simp [c, σ]
  let e : ℕ → ℕ → Matrix (Config X) (Config X) ℂ := fun i j ↦
    if i ≤ P ∧ j ≤ P then place E (Matrix.single (c i) (c j) 1) else 0
  refine ⟨e, ⟨fun a b d hb ↦ ?_, fun a b d g hbd ↦ ?_, fun a b ↦ ?_⟩, fun i j ↦ ?_, ?_⟩
  · have hb : b ≤ P := hb
    by_cases h1 : a ≤ P <;> by_cases h2 : d ≤ P <;> simp [e, h1, h2, hb, ← place_mul]
  · by_cases h1 : a ≤ P ∧ b ≤ P <;> by_cases h2 : d ≤ P ∧ g ≤ P
    · simp [e, h1, h2, ← place_mul, Matrix.single_mul_single_of_ne _ _ _ _
        (hc b d h1.2 h2.1 hbd)]
    all_goals simp [e, h1, h2]
  · by_cases h1 : a ≤ P ∧ b ≤ P
    · simp [e, h1, ← place_conjTranspose]
    · have h2 : ¬ (b ≤ P ∧ a ≤ P) := fun h ↦ h1 h.symm
      simp [e, h1, h2]
  · simp only [e]
    split_ifs
    · exact place_mem_supportedOperators _
    · exact zero_mem _
  · simp [e, hc0]

private theorem dilate_mem_supportedOperators {f : ℕ → ℕ → Matrix (Config X) (Config X) ℂ}
    {R : Finset S} (hf : ∀ i j, f i j ∈ supportedOperators X R) (i j : ℕ)
    {C : Matrix (Config X) (Config X) ℂ} (hC : C ∈ supportedOperators X R) :
    dilate f i j C ∈ supportedOperators X R := by
  have hC' : Cᴴ ∈ supportedOperators X R := star_mem hC
  have h1 : CFC.sqrt (1 - C * Cᴴ) ∈ supportedOperators X R := by
    exact sqrt_mem_supportedOperators (sub_mem (one_mem _) (mul_mem hC hC'))
  have h2 : CFC.sqrt (1 - Cᴴ * C) ∈ supportedOperators X R := by
    exact sqrt_mem_supportedOperators (sub_mem (one_mem _) (mul_mem hC' hC))
  exact sub_mem (add_mem (add_mem (add_mem (sub_mem (sub_mem (one_mem _) (hf _ _)) (hf _ _))
    (mul_mem (hf _ _) hC)) (mul_mem (hf _ _) h1)) (mul_mem (hf _ _) h2)) (mul_mem (hf _ _) hC')

/-- A unitary supported on `T ⊆ R` as a circuit inside `R` of sites and ordered pairs. -/
theorem IsUnitaryCircuitWithin.sitesAndPairs_of_mem_supportedOperators (c₁ c₂ : ℕ) {R T : Finset S}
    (hT : T.Nonempty) (hTR : T ⊆ R) {Z : Matrix (Config X) (Config X) ℂ}
    (hZu : Z ∈ unitaryGroup (Config X) ℂ) (hZ : Z ∈ supportedOperators X T) {K : ℕ}
    (hK : unitaryGateCount {s // s ∈ T} (fun s ↦ X s.val) ≤ K) :
    IsUnitaryCircuitWithin (Geometry.sitesAndPairs S c₁ c₂) R (K * c₂) (K * c₂) Z := by
  by_cases hne : ∀ s, Nonempty (X s)
  · obtain ⟨V, rfl⟩ := exists_eq_place_of_mem_supportedOperators hZ
    obtain ⟨c, hc, rfl⟩ := isGateProduct_restrict_sitesAndPairs c₁ c₂ hT
      (place_mem_unitaryGroup_iff.mp hZu)
    exact .of_gateCount (c := c.place T) (c.isIn_place.mono hTR)
      (c.gateCount_place.trans_le (hc.trans (Nat.mul_le_mul_right _ hK))) c.op_place
  · push Not at hne
    obtain ⟨s, hs⟩ := hne
    have : IsEmpty (Config X) := ⟨fun σ ↦ hs.false (σ s)⟩
    rw [Subsingleton.elim Z 1]
    exact .one _ X _ _ _

private theorem toEuclideanCLM_real_smul (r : ℝ) (A : Matrix (Config X) (Config X) ℂ) :
    toEuclideanCLM (𝕜 := ℂ) (r • A) = r • toEuclideanCLM (𝕜 := ℂ) A := by
  rw [show r • A = (r : ℂ) • A from (Complex.coe_smul r A).symm, map_smul]
  exact ContinuousLinearMap.ext fun x ↦ Complex.coe_smul r _

private theorem toEuclideanCLM_partialSum (A : ℕ → Matrix (Config X) (Config X) ℂ) (P : ℕ) (t : ℝ) :
    toEuclideanCLM (𝕜 := ℂ) (partialSum A P t) =
      partialSum (fun j ↦ toEuclideanCLM (𝕜 := ℂ) (A j)) P t :=
  map_partialSum (toEuclideanCLM (𝕜 := ℂ) (n := Config X)).toRingEquiv.toRingHom
    toEuclideanCLM_real_smul A P t

private theorem toEuclideanCLM_generator (A : ℕ → Matrix (Config X) (Config X) ℂ) (P : ℕ) (t : ℝ) :
    toEuclideanCLM (𝕜 := ℂ) (generator A P t) =
      generator (fun j ↦ toEuclideanCLM (𝕜 := ℂ) (A j)) P t :=
  map_generator (toEuclideanCLM (𝕜 := ℂ) (n := Config X)).toRingEquiv.toRingHom
    toEuclideanCLM_real_smul A P t

private theorem continuous_toEuclideanCLM :
    Continuous (toEuclideanCLM (𝕜 := ℂ) (n := Config X)) :=
  LinearMap.continuous_of_finiteDimensional
    (toEuclideanCLM (𝕜 := ℂ) (n := Config X)).toLinearEquiv.toLinearMap

/-- The propagator of a Hermitian matrix-valued generator is a unitary matrix. -/
theorem exists_unitary_propagator {h : ℝ} (hh : 0 ≤ h) {H : ℝ → Matrix (Config X) (Config X) ℂ}
    (hH : ∀ t ∈ Icc 0 h, (H t).IsHermitian) (hHc : ContinuousOn H (Icc 0 h)) :
    ∃ U ∈ unitaryGroup (Config X) ℂ, ∀ x : ℝ → EuclideanSpace ℂ (Config X),
      (∀ t ∈ Icc 0 h, HasDerivWithinAt x
        (-Complex.I • toEuclideanCLM (𝕜 := ℂ) (H t) (x t)) (Icc 0 h) t) →
      x h = toEuclideanCLM (𝕜 := ℂ) U (x 0) := by
  obtain ⟨V, hV⟩ := LinearEvolution.exists_propagator hh
    (fun t ht ↦ isSymmetric_toEuclideanLin_iff.mpr (hH t ht))
    (continuous_toEuclideanCLM.comp_continuousOn hHc)
  have hU : toEuclideanCLM (𝕜 := ℂ) ((toEuclideanCLM (𝕜 := ℂ) (n := Config X)).symm
      V.toContinuousLinearMap) = V.toContinuousLinearMap := StarAlgEquiv.apply_symm_apply _ _
  refine ⟨_, ?_, fun x hx ↦ (hV x hx).trans (congrArg (· (x 0)) hU).symm⟩
  rw [mem_unitaryGroup_iff']
  refine EquivLike.injective (toEuclideanCLM (𝕜 := ℂ) (n := Config X)) ?_
  rw [map_mul, map_star, hU, map_one]
  exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp V.norm_map

/-- **The circuit of a short evolution.** The generator `-i H(t)`, `0 ≤ t ≤ h`, is within `ρ` of
`∑_{j < P} t^j ∑_{ℓ ∈ L} a_{j,ℓ}`, with `a_{j,ℓ}` supported on the region `D ℓ` and
`‖a_{j,ℓ}‖ ≤ b_ℓ γ^j`, `∑_ℓ b_ℓ ≤ α`, and the time step is short: `4 γ h ≤ 1`, `16 P α h ≤ 1`. Two
registers `E`, `F` have at least `P + 1` and `P + P² |L| + 2` configurations. If one unitary on a
region `D ℓ` and the two registers takes at most `K` pair gates, there is a circuit of
`(3 (P + P² |L| + 1) + 2) K` pair gates that maps the initial value of every solution with the
registers in their reference configurations to its value at `h`, up to the error
`4 h (2 ρ + α P (P + 1) 2^{-P})`. -/
theorem exists_segment_circuit (c₁ c₂ : ℕ) {R E F : Finset S} (hEF : Disjoint E F) (hER : E ⊆ R)
    (hFR : F ⊆ R) (z : RegionConfig X E) (z' : RegionConfig X F) {Λ : Type*} {D : Λ → Finset S}
    {L : List Λ} (hDE : ∀ ℓ, Disjoint (D ℓ) E) (hDF : ∀ ℓ, Disjoint (D ℓ) F)
    (hDR : ∀ ℓ, D ℓ ⊆ R) {a : ℕ → Λ → Matrix (Config X) (Config X) ℂ}
    (ha : ∀ j ℓ, a j ℓ ∈ supportedOperators X (D ℓ)) {b : Λ → ℝ} {α γ h ρ : ℝ} {P K : ℕ}
    (hP : 1 ≤ P) (hb : ∀ ℓ, 0 ≤ b ℓ) (hα : (L.map b).sum ≤ α) (hγ : 0 ≤ γ) (hh : 0 ≤ h)
    (hγh : 4 * (γ * h) ≤ 1) (hαh : 16 * (P * (α * h)) ≤ 1) (hab : ∀ j ℓ, ‖a j ℓ‖ ≤ b ℓ * γ ^ j)
    (hE : P + 1 ≤ Fintype.card (RegionConfig X E))
    (hF : P + P * P * L.length + 2 ≤ Fintype.card (RegionConfig X F))
    (hK : ∀ ℓ, unitaryGateCount {s // s ∈ D ℓ ∪ (E ∪ F)} (fun s ↦ X s.val) ≤ K)
    (hK' : unitaryGateCount {s // s ∈ E ∪ F} (fun s ↦ X s.val) ≤ K)
    {H : ℝ → Matrix (Config X) (Config X) ℂ} (hH : ∀ t ∈ Icc 0 h, (H t).IsHermitian)
    (hHc : ContinuousOn H (Icc 0 h))
    (hgen : ∀ t ∈ Icc 0 h,
      ‖generator (fun j ↦ (L.map (a j)).sum) P t - (-Complex.I) • H t‖ ≤ ρ) :
    ∃ U, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S c₁ c₂) R
        ((3 * (P + P * P * L.length + 1) + 2) * (K * c₂))
        ((3 * (P + P * P * L.length + 1) + 2) * (K * c₂)) U ∧
      ∀ x : ℝ → EuclideanSpace ℂ (Config X),
        (∀ t ∈ Icc 0 h, HasDerivWithinAt x
          (-Complex.I • toEuclideanCLM (𝕜 := ℂ) (H t) (x t)) (Icc 0 h) t) →
        toEuclideanCLM (𝕜 := ℂ)
          (place E (Matrix.single z z 1) * place F (Matrix.single z' z' 1)) (x 0) = x 0 →
        ‖toEuclideanCLM (𝕜 := ℂ) U (x 0) - x h‖ ≤
          4 * ((2 * ρ + α * (P * (P + 1)) * (1 / 2) ^ P) * h) * ‖x 0‖ := by
  classical
  rcases isEmpty_or_nonempty (Config X) with hemp | hne
  · refine ⟨1, .one _ X _ _ _, fun x _ _ ↦ ?_⟩
    have : ∀ y : EuclideanSpace ℂ (Config X), y = 0 := fun y ↦ Subsingleton.elim _ _
    simp [this (x 0), this (x h)]
  set ι := toEuclideanCLM (𝕜 := ℂ) (n := Config X)
  have hα0 : 0 ≤ α := (List.sum_nonneg fun x hx ↦ by
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hx; exact hb ℓ).trans hα
  have hEne : E.Nonempty := by
    by_contra hE0
    have : IsEmpty {s // s ∈ E} := ⟨fun s ↦ hE0 ⟨s, s.property⟩⟩
    have : Subsingleton (RegionConfig X E) := ⟨fun f g ↦ funext fun s ↦ isEmptyElim s⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  set A : ℕ → Matrix (Config X) (Config X) ℂ := fun j ↦ (L.map (a j)).sum
  set l := seriesWord (1 / 4) h a L P
  have hlen : l.length ≤ P + P * P * L.length := length_seriesWord_le
  obtain ⟨e, he, heE, he0⟩ := exists_isMatrixUnits z hE
  obtain ⟨f, hf, hfF, hf0⟩ := exists_isMatrixUnits (P := P + P * P * L.length + 1) z' hF
  have hea : ∀ j ℓ, ∀ i i', Commute (e i i') (a j ℓ) := fun j ℓ i i' ↦
    (commute_of_mem_supportedOperators_of_disjoint (ha j ℓ) (heE i i') (hDE ℓ)).symm
  have hfa : ∀ j ℓ, ∀ i i', Commute (f i i') (a j ℓ) := fun j ℓ i i' ↦
    (commute_of_mem_supportedOperators_of_disjoint (ha j ℓ) (hfF i i') (hDF ℓ)).symm
  have hfe : ∀ i j i' j', Commute (f i j) (e i' j') := fun i j i' j' ↦
    (commute_of_mem_supportedOperators_of_disjoint (heE i' j') (hfF i j) hEF).symm
  have hfl : ∀ t ∈ l, ∀ i j, Commute (f i j) t.2.2 := by
    intro t ht i j
    obtain ⟨-, -, -, ⟨c, hc⟩ | ⟨c, j', -, ℓ, -, hc⟩⟩ := mem_seriesWord ht
    · rw [hc]; exact (Commute.one_right _).smul_right c
    · rw [hc]; exact (hfa j' ℓ i j).smul_right c
  have hslot : ∀ t ∈ l, t.1 ≤ P ∧ t.2.1 ≤ P := fun t ht ↦
    ⟨(mem_seriesWord ht).1, (mem_seriesWord ht).2.1⟩
  have hweight : weight l ≤ 7 / 12 := weight_seriesWord_le hb hα hγ hh hγh hαh hab
  set nl := normalizedWord e l
  have hnorm : ∀ p ∈ nl, ‖p.2‖ ≤ 1 := fun p hp ↦
    norm_le_one_of_mem_normalizedWord he hslot hweight hp
  have hcomm : ∀ p ∈ nl, ∀ i j, Commute (f i j) p.2 := fun p hp i j ↦
    commute_of_mem_normalizedWord (hfe i j) (fun t ht ↦ hfl t ht i j) hp
  have hIn : ∀ p ∈ nl, p.1 ≤ P + P * P * L.length + 1 ∧ p.1 ≠ 0 := fun p hp ↦
    ⟨(mem_normalizedWord hp).2.1.trans (by omega), (mem_normalizedWord hp).1⟩
  have h0F : (0 : ℕ) ∈ {n | n ≤ P + P * P * L.length + 1} := Nat.zero_le _
  set W := dilationWord f 0 nl
  have hWu : W ∈ unitaryGroup (Config X) ℂ :=
    dilationWord_mem_unitaryGroup hf h0F nl hIn hnorm hcomm
  set Q := e 0 0 * f 0 0
  have hQ' : Q = place E (Matrix.single z z 1) * place F (Matrix.single z' z' 1) := by
    rw [← he0, ← hf0]
  have hQ : IsStarProjection Q :=
    (he.isStarProjection (Nat.zero_le P)).mul (hf.isStarProjection h0F) (hfe 0 0 0 0).symm
  have hEFR : E ∪ F ⊆ R := Finset.union_subset hER hFR
  have hQs : Q ∈ supportedOperators X (E ∪ F) :=
    mul_mem (supportedOperators_mono Finset.subset_union_left (heE 0 0))
      (supportedOperators_mono Finset.subset_union_right (hfF 0 0))
  -- the circuit
  have hWc : IsUnitaryCircuitWithin (Geometry.sitesAndPairs S c₁ c₂) R
      ((P + P * P * L.length + 1) * (K * c₂)) ((P + P * P * L.length + 1) * (K * c₂)) W := by
    have h1 := IsUnitaryCircuitWithin.list_prod (Γ := Geometry.sitesAndPairs S c₁ c₂) (R := R)
      (T := K * c₂) (K := K * c₂) (nl.map fun p ↦ dilate f 0 p.1 p.2) (fun Z hZ ↦ ?_)
    · refine h1.mono subset_rfl ?_ ?_ <;>
      · rw [List.length_map, length_normalizedWord]; gcongr
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hZ
      have hu := dilate_mem_unitaryGroup hf h0F (hIn p hp).1 (hIn p hp).2.symm (hnorm p hp)
        (hcomm p hp)
      have hs : ∀ T : Finset S, E ∪ F ⊆ T → p.2 ∈ supportedOperators X T →
          dilate f 0 p.1 p.2 ∈ supportedOperators X T := fun T hT hp2 ↦
        dilate_mem_supportedOperators (fun i j ↦ supportedOperators_mono
          (Finset.subset_union_right.trans hT) (hfF i j)) _ _ hp2
      have hreal : ∀ (T : Finset S) (c : ℝ) (M : Matrix (Config X) (Config X) ℂ),
          M ∈ supportedOperators X T → c • M ∈ supportedOperators X T := fun T c M hM ↦ by
        rw [← Complex.coe_smul]; exact SMulMemClass.smul_mem _ hM
      obtain ⟨-, -, hc | ⟨t, ht, hc⟩⟩ := mem_normalizedWord hp
      · refine .sitesAndPairs_of_mem_supportedOperators c₁ c₂ (T := E ∪ F)
          (hEne.mono Finset.subset_union_left) hEFR hu (hs _ subset_rfl ?_) hK'
        rw [hc]; exact hreal _ _ _ (one_mem _)
      · have key : ∀ T : Finset S, E ⊆ T → t.2.2 ∈ supportedOperators X T →
            p.2 ∈ supportedOperators X T := fun T hT ht2 ↦ by
          rw [hc]
          exact hreal _ _ _ (add_mem (one_mem _)
            (mul_mem (supportedOperators_mono hT (heE _ _)) ht2))
        obtain ⟨-, -, -, ⟨c, hc⟩ | ⟨c, j', -, ℓ, -, hc⟩⟩ := mem_seriesWord ht
        · refine .sitesAndPairs_of_mem_supportedOperators c₁ c₂ (T := E ∪ F)
            (hEne.mono Finset.subset_union_left) hEFR hu (hs _ subset_rfl
              (key _ Finset.subset_union_left ?_)) hK'
          rw [hc]; exact hreal _ _ _ (one_mem _)
        · refine .sitesAndPairs_of_mem_supportedOperators c₁ c₂ (T := D ℓ ∪ (E ∪ F))
            ((hEne.mono Finset.subset_union_left).mono Finset.subset_union_right)
            (Finset.union_subset (hDR ℓ) hEFR) hu (hs _ Finset.subset_union_right
              (key _ (Finset.subset_union_left.trans Finset.subset_union_right) ?_)) (hK ℓ)
          rw [hc]
          exact hreal _ _ _ (supportedOperators_mono Finset.subset_union_left (ha j' ℓ))
  have hRc : IsUnitaryCircuitWithin (Geometry.sitesAndPairs S c₁ c₂) R (K * c₂) (K * c₂)
      (subspaceReflection Q) :=
    .sitesAndPairs_of_mem_supportedOperators c₁ c₂ (hEne.mono Finset.subset_union_left) hEFR
      (subspaceReflection_mem_unitaryGroup Q hQ)
      (sub_mem (one_mem _) (SMulMemClass.smul_mem _ hQs)) hK'
  have hUc : IsUnitaryCircuitWithin (Geometry.sitesAndPairs S c₁ c₂) R
      ((3 * (P + P * P * L.length + 1) + 2) * (K * c₂))
      ((3 * (P + P * P * L.length + 1) + 2) * (K * c₂)) (amplify Q W) := by
    refine ((((hWc.mul hRc).mul hWc.conjTranspose).mul hRc).mul hWc).neg.mono subset_rfl ?_ ?_ <;>
    exact (by ring : _ = _).le
  refine ⟨amplify Q W, hUc, fun x hx hx0 ↦ ?_⟩
  -- the error
  have hsymm : ∀ t ∈ Icc 0 h, (ι (H t) : EuclideanSpace ℂ (Config X) →ₗ[ℂ] _).IsSymmetric :=
    fun t ht ↦ isSymmetric_toEuclideanLin_iff.mpr (hH t ht)
  have hιc : Continuous ι := continuous_toEuclideanCLM
  obtain ⟨U, hUu, hV⟩ := exists_unitary_propagator hh hH hHc
  set Y := partialSum A P h
  have hsum : ∀ j, ‖ι (A j)‖ ≤ α * γ ^ j := by
    intro j
    rw [l2_opNorm_toEuclideanCLM]
    calc ‖A j‖ ≤ ((L.map (a j)).map norm).sum := by
          simpa using norm_multiset_sum_le (Multiset.ofList (L.map (a j)))
      _ ≤ (L.map fun ℓ ↦ b ℓ * γ ^ j).sum := by
          rw [List.map_map]; exact List.sum_le_sum fun ℓ _ ↦ hab j ℓ
      _ = (L.map b).sum * γ ^ j := List.sum_map_mul_right ..
      _ ≤ _ := by gcongr
  have hr : (α + γ) * h ≤ 1 / 2 := by
    have h1 : α * h ≤ P * (α * h) :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast hP)
    linarith
  have hιY : ι Y = partialSum (fun j ↦ ι (A j)) P h :=
    toEuclideanCLM_partialSum A P h
  have hY2 : ‖Y‖ ≤ 2 := by
    rw [← l2_opNorm_toEuclideanCLM]
    exact hιY ▸ norm_partialSum_le hα0 hγ hsum hh hr P
  have hYU : ‖Y - U‖ ≤ (2 * ρ + α * (P * (P + 1)) * (1 / 2) ^ P) * h := by
    rw [← l2_opNorm_toEuclideanCLM]
    have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hgen 0 ⟨le_rfl, hh⟩)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y₀ ↦ ?_
    have hc' : ContinuousOn (fun t ↦ ((-Complex.I) • ι (H t)).restrictScalars ℝ) (Icc 0 h) :=
      (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).continuous.comp_continuousOn
        ((hιc.comp_continuousOn hHc).fun_const_smul _)
    obtain ⟨y, hy0, hy⟩ := LinearEvolution.exists_solution hh hc' y₀
    have h1 := norm_partialSum_apply_sub_le hh hsymm hα0 hγ hsum hr le_rfl (P := P) (ρ := ρ)
      (fun t ht ↦ by
        have := hgen t ht
        rw [← l2_opNorm_toEuclideanCLM, map_sub, map_smul] at this
        rwa [← toEuclideanCLM_generator A P t]) hy
    rw [hV y hy, hy0] at h1
    calc _ = ‖partialSum (fun j ↦ ι (A j)) P h y₀ - ι U y₀‖ := by
          change ‖ι (Y - U) y₀‖ = _
          rw [map_sub, hιY]; rfl
      _ ≤ _ := h1
      _ = _ := by ring
  have hQA : Commute Q Y := commute_partialSum (fun j ↦ Commute.list_sum_right _ _ fun x hx ↦ by
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hx
    exact (hea j ℓ 0 0).mul_left (hfa j ℓ 0 0)) P h
  have hcorner : Q * W * Q = (1 / 2 : ℂ) • (Q * Y) := by
    have h1 := corner_dilationWord_normalizedWord hf h0F l hfe hfl
    have h2 := corner_seriesWord (h := h) (L := L) (w := 1 / 4) (by norm_num) he hea
    have hc := (hfe 0 0 0 0).eq
    calc Q * W * Q = Q * W * (f 0 0 * e 0 0) := congrArg (Q * W * ·) hc.symm
      _ = e 0 0 * (f 0 0 * W * f 0 0) * e 0 0 := by simp only [Q, Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • (f 0 0 * (e 0 0 * unipotentWord e l * e 0 0)) := by
          rw [h1, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          simp only [← Matrix.mul_assoc, hc]
      _ = (1 / 2 : ℝ) • (Q * Y) := by rw [h2, ← Matrix.mul_assoc, hc]
      _ = _ := by rw [← Complex.coe_smul]; norm_num
  have hfin := norm_amplify_mul_sub_le_four_mul hQ hWu hUu hQA hcorner hY2 hYU
  rw [← hQ'] at hx0
  calc ‖ι (amplify Q W) (x 0) - x h‖ = ‖ι (amplify Q W * Q - U * Q) (x 0)‖ := by
        rw [map_sub, map_mul ι (amplify Q W) Q, map_mul ι U Q, hV x hx]
        change _ = ‖ι (amplify Q W) (ι Q (x 0)) - ι U (ι Q (x 0))‖
        rw [hx0]
    _ ≤ ‖ι (amplify Q W * Q - U * Q)‖ * ‖x 0‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by rw [l2_opNorm_toEuclideanCLM]; gcongr

end QuantumCircuit
