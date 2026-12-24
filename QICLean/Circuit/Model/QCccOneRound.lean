/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.TensorRight
public import QICLean.Circuit.Model.QCcc

/-!
# Embedding unitary circuits and one-round conversions into `QCcc`

Every unitary circuit `IsUnitaryCircuit Γ T U` on a system bounded by `B` outside `D` embeds
directly as a `1`-block `QCcc` protocol of depth `T` with no intermediate measurements
(`IsUnitaryCircuit.isQCccBlock`). Every one-round measurement conversion
`IsOneRoundConversion Γ T₁ T₂ φ ψ` between normalized pure states embeds into a `2`-block `QCcc`
protocol of per-block depth `max T₁ T₂` (`IsOneRoundConversion.exists_isQCccProtocol`): its first
block runs the pre-measurement unitary circuit `U` and measures the selected region sequentially
along the duplicate-free list `M.toList` before applying outcome-conditioned onsite unitaries,
and its second block applies the trailing unitary circuit `U'`.

## Main results

* `QuantumCircuit.IsUnitaryCircuit.isQCccBlock` — unitary circuits embed as `1`-block
  `QCcc` protocols with no measurements.
* `QuantumCircuit.IsOneRoundConversion.exists_isQCccProtocol` — one-round measurement conversions
  embed into `2`-block `QCcc` protocols with sequential `Nodup` measurements.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text, paragraphs "State transformations with
  QC and LOCC" and "Phases of matter".
-/

@[expose] public section

open Matrix ManyBody

namespace QuantumCircuit

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
  {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- Build a sequential single-site LOCC circuit that measures each site in `sites` in order
(with identity pre-rotations) and applies the outcome-dependent onsite unitaries `corr` at the
leaves. -/
def seqMeasureCircuit (sites : List S)
    (corr : ((s : S) → s ∈ sites → X s) → (s : S) → Matrix (X s) (X s) ℂ) :
    Circuit Γ KrausGate X X :=
  match sites with
  | [] => Circuit.ofLayer (onsiteUnitaryLayer Γ (corr fun _ h ↦ absurd h List.not_mem_nil))
  | s₀ :: rest =>
    Circuit.step (onsiteUnitaryLayer Γ fun _ ↦ 1) fun _ ↦
      Circuit.step (singleSiteMeasureLayer (Y := X) Γ s₀) fun i ↦
        let m₀ : X s₀ := singleSiteMeasureLayerIndexEquiv (Γ := Γ) s₀ i
        seqMeasureCircuit rest fun f ↦
          corr fun t ht ↦
            if h : t = s₀ then h ▸ m₀
            else f t ((List.mem_cons.mp ht).resolve_left h)

omit [Fintype S] in
/-- `seqMeasureCircuit sites corr` is a sequential single-site LOCC circuit along `sites` whenever
`sites` has no duplicates. -/
theorem isSequentialSiteLOCC_seqMeasureCircuit (sites : List S) (hnodup : sites.Nodup)
    (corr : ((s : S) → s ∈ sites → X s) → (s : S) → Matrix (X s) (X s) ℂ)
    (hcorr : ∀ f s, corr f s ∈ unitaryGroup (X s) ℂ) :
    IsSequentialSiteLOCC Γ sites (seqMeasureCircuit (Γ := Γ) sites corr) := by
  induction sites with
  | nil =>
    exact IsSequentialSiteLOCC.nil _ (hcorr _)
  | cons s₀ rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hs₀, hrest⟩
    refine IsSequentialSiteLOCC.cons s₀ rest hs₀ hrest (fun _ ↦ 1) (fun _ ↦ one_mem _) _ fun i ↦ ?_
    exact ih hrest _ fun f s ↦ hcorr _ s

private theorem ite_measure_op_eq_single {α : Type} [Fintype α] [DecidableEq α]
    {p : Prop} [inst : Decidable p] (hp : p) (K : KrausFamily α α)
    (j : (if p then KrausFamily.measure α else K).Index) :
    (if p then KrausFamily.measure α else K).op j =
      Matrix.single (cast (by simp [hp, KrausFamily.measure]) j)
        (cast (by simp [hp, KrausFamily.measure]) j) (1 : ℂ) := by
  cases inst with
  | isFalse h => exact absurd hp h
  | isTrue h => rfl

private theorem ite_single_one_op_eq_one {α : Type} [DecidableEq α]
    {p : Prop} [inst : Decidable p] (hp : ¬ p) (K : KrausFamily α α)
    (j : (if p then K else KrausFamily.single (1 : Matrix α α ℂ)).Index) :
    (if p then K else KrausFamily.single (1 : Matrix α α ℂ)).op j = 1 := by
  cases inst with
  | isTrue h => exact absurd h hp
  | isFalse h => rfl

/-- On a single site `s₀`, the Kraus operator of `singleSiteMeasureLayer Γ s₀` at outcome `i`
projects site `s₀` onto the outcome `singleSiteMeasureLayerIndexEquiv s₀ i` and leaves all other
sites unchanged. -/
theorem kraus_singleSiteMeasureLayer (s₀ : S)
    (i : (singleSiteMeasureLayer (Y := X) Γ s₀).Index) (y x : Config X) :
    (singleSiteMeasureLayer (Y := X) Γ s₀).kraus KrausGate.ev i y x =
      if y = x ∧ x s₀ = singleSiteMeasureLayerIndexEquiv (Γ := Γ) s₀ i then 1 else 0 := by
  let m₀ : X s₀ := singleSiteMeasureLayerIndexEquiv (Γ := Γ) s₀ i
  change (singleSiteMeasureLayer (Y := X) Γ s₀).kraus KrausGate.ev i y x =
    if y = x ∧ x s₀ = m₀ then 1 else 0
  dsimp only [singleSiteMeasureLayer] at i ⊢
  rw [Layer.kraus_ofOnsite, piKronecker_apply]
  rcases i with ⟨_, i₂⟩
  dsimp only
  have hfactor : ∀ s : S,
      (if s = s₀ then KrausFamily.measure (X s) else KrausFamily.single 1).op
          (i₂ ⟨s, by simp [Layer.ofOnsite]⟩) (y s) (x s) =
        if s = s₀ then (if m₀ = y s₀ ∧ m₀ = x s₀ then 1 else 0)
        else if y s = x s then 1 else 0 := by
    intro s
    let j : (if s = s₀ then KrausFamily.measure (X s) else KrausFamily.single 1).Index :=
      i₂ ⟨s, by simp [Layer.ofOnsite]⟩
    change (if s = s₀ then KrausFamily.measure (X s) else KrausFamily.single 1).op j (y s) (x s) = _
    by_cases hs : s = s₀
    · subst hs
      have hj : cast (by simp [KrausFamily.measure]) j = m₀ := rfl
      rw [ite_measure_op_eq_single (p := s = s) rfl, hj, Matrix.single_apply, ite_eq_left rfl]
    · rw [ite_single_one_op_eq_one (p := s = s₀) hs, Matrix.one_apply, ite_eq_right hs]
  by_cases hcond : y = x ∧ x s₀ = m₀
  · rcases hcond with ⟨rfl, hxm⟩
    rw [ite_eq_left ⟨rfl, hxm⟩]
    refine Finset.prod_eq_one fun s _ ↦ ?_
    rw [hfactor s]
    by_cases hs : s = s₀
    · subst hs; simp [hxm]
    · simp [hs]
  · rw [ite_eq_right hcond]
    by_cases hxy : y = x
    · subst hxy
      have hne : y s₀ ≠ m₀ := fun hm ↦ hcond ⟨rfl, hm⟩
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      rw [hfactor s₀]
      simp [Ne.symm hne]
    · obtain ⟨s, hs⟩ := Function.ne_iff.mp hxy
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      rw [hfactor s]
      by_cases hss₀ : s = s₀
      · subst hss₀
        have hne : ¬ (m₀ = y s ∧ m₀ = x s) := fun h ↦ hs (h.1.symm.trans h.2)
        simp [hne]
      · simp [hss₀, hs]

/-- Every branch `p` of `seqMeasureCircuit sites corr` (with `sites.Nodup`) yields the
outcome-conditioned unitary `piKronecker (corr f)` composed with the computational-basis
projection onto `f` on `sites`. -/
theorem exists_outcome_kraus_seqMeasureCircuit (sites : List S) (hsites : sites.Nodup)
    (corr : ((s : S) → s ∈ sites → X s) → (s : S) → Matrix (X s) (X s) ℂ)
    (p : (seqMeasureCircuit (Γ := Γ) sites corr).Index) :
    ∃ f : (s : S) → s ∈ sites → X s,
      (seqMeasureCircuit (Γ := Γ) sites corr).kraus KrausGate.ev p =
        piKronecker (corr f) *
          Matrix.of fun y x : Config X ↦
            if y = x ∧ ∀ s (hs : s ∈ sites), x s = f s hs then 1 else 0 := by
  induction sites with
  | nil =>
    refine ⟨fun _ h ↦ absurd h List.not_mem_nil, ?_⟩
    have hkr : (seqMeasureCircuit (Γ := Γ) [] corr).kraus KrausGate.ev p =
        piKronecker (corr fun _ h ↦ absurd h List.not_mem_nil) := by
      dsimp only [seqMeasureCircuit] at p ⊢
      rw [Circuit.kraus_ofLayer]
      dsimp only [onsiteUnitaryLayer]
      rw [Layer.kraus_ofOnsite]
      rfl
    rw [hkr]
    ext y x
    simp only [Matrix.mul_apply, Matrix.of_apply, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  | cons s₀ rest ih =>
    obtain ⟨hnotmem, hrest⟩ := List.nodup_cons.mp hsites
    dsimp only [seqMeasureCircuit] at p ⊢
    rcases p with ⟨i₁, p₁⟩
    let next2 : (singleSiteMeasureLayer (Y := X) Γ s₀).Index → Circuit Γ KrausGate X X :=
      fun i ↦ seqMeasureCircuit rest fun f ↦
        corr fun t ht ↦
          if h : t = s₀ then h ▸ singleSiteMeasureLayerIndexEquiv (Γ := Γ) s₀ i
          else f t ((List.mem_cons.mp ht).resolve_left h)
    have hstep1 := Circuit.kraus_step KrausGate.ev (onsiteUnitaryLayer Γ fun _ ↦ 1)
      (fun _ ↦ Circuit.step (singleSiteMeasureLayer (Y := X) Γ s₀) next2) i₁ p₁
    rcases p₁ with ⟨i₂, p_rest⟩
    have hstep2 := Circuit.kraus_step KrausGate.ev (singleSiteMeasureLayer (Y := X) Γ s₀)
      next2 i₂ p_rest
    let m₀ : X s₀ := singleSiteMeasureLayerIndexEquiv (Γ := Γ) s₀ i₂
    let corr' : ((s : S) → s ∈ rest → X s) → (s : S) → Matrix (X s) (X s) ℂ := fun f ↦
      corr fun t ht ↦
        if h : t = s₀ then h ▸ m₀
        else f t ((List.mem_cons.mp ht).resolve_left h)
    obtain ⟨f_rest, hf_rest⟩ := ih hrest corr' p_rest
    let f : (s : S) → s ∈ s₀ :: rest → X s := fun t ht ↦
      if h : t = s₀ then h ▸ m₀ else f_rest t ((List.mem_cons.mp ht).resolve_left h)
    refine ⟨f, ?_⟩
    have hone : (onsiteUnitaryLayer Γ fun _ ↦ (1 : Matrix (X _) (X _) ℂ)).kraus KrausGate.ev i₁ =
        1 := by
      dsimp only [onsiteUnitaryLayer] at i₁ ⊢
      rw [Layer.kraus_ofOnsite]
      exact piKronecker_one
    rw [hstep1, hstep2, hone, Matrix.mul_one, hf_rest, Matrix.mul_assoc]
    congr 1
    ext y x
    simp only [Matrix.mul_apply, Matrix.of_apply, kraus_singleSiteMeasureLayer s₀ i₂]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : y = x
      · subst hxy
        have hiff : (∀ s (hs : s ∈ rest), y s = f_rest s hs) ∧ y s₀ = m₀ ↔
            ∀ s (hs : s ∈ s₀ :: rest), y s = f s hs := by
          constructor
          · rintro ⟨hr, h0⟩ t ht
            by_cases hts : t = s₀
            · subst hts; simpa [f] using h0
            · simpa [f, hts] using hr t ((List.mem_cons.mp ht).resolve_left hts)
          · intro hall
            refine ⟨fun t ht ↦ ?_, by simpa [f] using hall s₀ List.mem_cons_self⟩
            have hts : t ≠ s₀ := fun h ↦ hnotmem (h ▸ ht)
            simpa [f, hts] using hall t (List.mem_cons_of_mem s₀ ht)
        by_cases h1 : ∀ s (hs : s ∈ rest), y s = f_rest s hs <;>
          by_cases h2 : y s₀ = m₀
        · have h2' : y s₀ = singleSiteMeasureLayerIndexEquiv (Γ := Γ) s₀ i₂ := h2
          simp only [true_and, ite_eq_left h1, ite_eq_left h2', ite_eq_left (hiff.mp ⟨h1, h2⟩),
            mul_one]
        · have h2' : y s₀ ≠ singleSiteMeasureLayerIndexEquiv (Γ := Γ) s₀ i₂ := h2
          have hno : ¬ ∀ s (hs : s ∈ s₀ :: rest), y s = f s hs := fun hall ↦ h2 (hiff.mpr hall).2
          simp only [true_and, ite_eq_left h1, ite_eq_right h2', ite_eq_right hno, mul_zero]
        · have hno : ¬ ∀ s (hs : s ∈ s₀ :: rest), y s = f s hs := fun hall ↦ h1 (hiff.mpr hall).1
          simp only [true_and, ite_eq_right h1, ite_eq_right hno, zero_mul]
        · have hno : ¬ ∀ s (hs : s ∈ s₀ :: rest), y s = f s hs := fun hall ↦ h1 (hiff.mpr hall).1
          simp only [true_and, ite_eq_right h1, ite_eq_right hno, zero_mul]
      · simp [hxy]
    · intro z _ hzx
      simp [hzx]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### One-dimensional ancillas -/

/-- The attachment `|x⟩ ↦ |x, 0⟩` of a one-dimensional ancilla at every site. -/
private abbrev attachUnit (X : S → Type) [∀ s, DecidableEq (X s)] :
    Matrix (Config fun s ↦ X s × Unit) (Config X) ℂ :=
  basisInclusion (Equiv.piCongrRight fun s ↦ Equiv.prodPUnit (X s)).symm.toEmbedding

/-- The single Kraus operator of the attachment of one-dimensional ancillas. -/
private theorem kraus_qcccPrepareLayer_unit
    (q : (Circuit.ofLayer (qcccPrepareLayer (X := X) Γ fun _ ↦ ())).Index) :
    (Circuit.ofLayer (qcccPrepareLayer (X := X) Γ fun _ ↦ ())).kraus KrausGate.ev q =
      attachUnit X := by
  dsimp only [qcccPrepareLayer] at q ⊢
  rw [Circuit.kraus_ofLayer, Layer.kraus_ofOnsite]
  exact piKronecker_basisInclusion _

/-- The single Kraus operator of the partial trace over one-dimensional ancillas is the adjoint of
the attachment. -/
private theorem kraus_qcccTraceLayer_unit
    (q : (Circuit.ofLayer (qcccTraceLayer Γ X fun _ ↦ Unit)).Index) :
    (Circuit.ofLayer (qcccTraceLayer Γ X fun _ ↦ Unit)).kraus KrausGate.ev q =
      (attachUnit X)ᴴ := by
  dsimp only [qcccTraceLayer] at q ⊢
  rw [Circuit.kraus_ofLayer, Layer.kraus_ofOnsite]
  exact (conjTranspose_piKronecker _).symm.trans (congrArg _ (piKronecker_basisInclusion _))

/-- With one-dimensional ancillas, `K ⊗ 1` is `K` conjugated by the attachment. -/
private theorem kraus_tensorRight_unit {Z : S → Type} [∀ s, DecidableEq (Z s)]
    [∀ s, Fintype (Z s)] (c : Circuit Γ KrausGate X Z) (q : (c.tensorRight fun _ ↦ Unit).Index) :
    (c.tensorRight fun _ ↦ Unit).kraus KrausGate.ev q =
      attachUnit Z * c.kraus KrausGate.ev (c.mapIndexEquiv (LayerMap.tensorRight _) q) *
        (attachUnit X)ᴴ := by
  refine (Circuit.kraus_tensorRight _ c q).trans ?_
  ext a b
  obtain ⟨a, rfl⟩ := (Equiv.piCongrRight fun s ↦ Equiv.prodPUnit (Z s)).symm.surjective a
  obtain ⟨b, rfl⟩ := (Equiv.piCongrRight fun s ↦ Equiv.prodPUnit (X s)).symm.surjective b
  refine Eq.trans ?_ ((mul_conjTranspose_basisInclusion_apply_self _ _ _ _).trans
    (basisInclusion_mul_apply_self _ _ _ _)).symm
  exact (congrArg (_ * ·) (Matrix.one_apply_eq (fun _ : S ↦ ()))).trans (mul_one _)

omit [Fintype S] in
private theorem isUnbranched_tensorRight {W : S → Type} [∀ s, Fintype (W s)]
    [∀ s, DecidableEq (W s)] : {Y Z : S → Type} → [∀ s, Fintype (Y s)] →
    [∀ s, DecidableEq (Y s)] → {c : Circuit Γ KrausGate Y Z} → c.IsUnbranched →
      (c.tensorRight W).IsUnbranched
  | _, _, _, _, Circuit.done _, _ => trivial
  | _, _, _, _, Circuit.step _ next, h =>
    ⟨fun _ _ ↦ by dsimp only; rw [h.1],
      fun _ ↦ isUnbranched_tensorRight (c := next _) (h.2 _)⟩

/-- A circuit with one branch acts as conjugation by its Kraus operator. -/
private theorem map_eq_singleKrausMap {Z : S → Type} [∀ s, Fintype (Z s)]
    [∀ s, DecidableEq (Z s)] {c : Circuit Γ KrausGate X Z}
    (hc : c.Forall KrausGate.ev fun K ↦ Nonempty (Unique K.Index))
    {V : Matrix (Config Z) (Config X) ℂ} (hV : ∀ p, c.kraus KrausGate.ev p = V) :
    c.map KrausGate.ev = singleKrausMap V := by
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev hc
  let _ : Unique (c.krausFamily KrausGate.ev).Index := u
  refine LinearMap.ext fun ρ ↦ ?_
  rw [Circuit.map, KrausFamily.map_apply, Fintype.sum_unique, singleKrausMap_apply]
  exact congrArg (fun V ↦ V * ρ * Vᴴ) (hV _)

/-- **Unitary circuits embed as `1`-block `QCcc` protocols.** Any unitary circuit `U` of depth at
most `T` on a system `X` with `X s` bounded by `B` outside `D` induces a single `QCcc` block of
depth `T` with no measurements whose map is `ρ ↦ U ρ Uᴴ`. -/
theorem IsUnitaryCircuit.isQCccBlock {D : Finset S} {B T : ℕ}
    {U : Matrix (Config X) (Config X) ℂ} (hU : IsUnitaryCircuit Γ T U)
    (hX : ∀ s ∈ Dᶜ, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B) :
    IsQCccBlock Γ D B T (singleKrausMap U) := by
  obtain ⟨u, hud, rfl⟩ := hU
  obtain ⟨cid, hcid, hcid_map⟩ := isSequentialSiteLOCC_id (Γ := Γ) (Y := fun s ↦ X s × Unit)
  refine ⟨fun _ ↦ Unit, fun _ ↦ Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ ↦ (), u.toCircuit.tensorRight fun _ ↦ Unit, [], cid,
    fun _ _ ↦ ⟨inferInstance, inferInstance⟩,
    .tensorRight _ (fun _ _ ↦ Nat.card_unique) (Circuit.isDimBounded_seq hX u.layers),
    Circuit.forall_isUnitary_tensorRight _ u.forall_isUnitary,
    isUnbranched_tensorRight u.isUnbranched,
    (Circuit.depth_tensorRight _ _).le.trans hud, List.nodup_nil, hcid, ?_⟩
  have hu := map_eq_singleKrausMap
    ((Circuit.forall_isUnitary_tensorRight (fun _ ↦ Unit) u.forall_isUnitary).mono fun _ h ↦ h.1)
    fun q ↦ (kraus_tensorRight_unit u.toCircuit q).trans (by rw [u.kraus_eq_smul_op])
  have hp := map_eq_singleKrausMap (c := Circuit.ofLayer (qcccPrepareLayer (X := X) Γ fun _ ↦ ()))
    ⟨⟨fun b ↦ absurd b.property (Finset.notMem_empty _), fun _ ↦ ⟨inferInstanceAs (Unique Unit)⟩⟩,
      fun _ ↦ trivial⟩ kraus_qcccPrepareLayer_unit
  have ht := map_eq_singleKrausMap (c := Circuit.ofLayer (qcccTraceLayer Γ X fun _ ↦ Unit))
    ⟨⟨fun b ↦ absurd b.property (Finset.notMem_empty _), fun _ ↦ ⟨inferInstanceAs (Unique Unit)⟩⟩,
      fun _ ↦ trivial⟩ kraus_qcccTraceLayer_unit
  have hJ : (attachUnit X)ᴴ * attachUnit X = 1 := basisInclusion_isIsometry _
  rw [hcid_map, LinearMap.id_comp, hu, hp, ht]
  refine LinearMap.ext fun ρ ↦ Eq.symm ?_
  have hV (V : Matrix (Config X) (Config X) ℂ) :
      (attachUnit X)ᴴ * (attachUnit X * V * (attachUnit X)ᴴ) * attachUnit X = V := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ (attachUnit X), hJ, Matrix.mul_one,
      ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  calc _ = ((attachUnit X)ᴴ * (attachUnit X * (star u.phase • u.op) * (attachUnit X)ᴴ) *
          attachUnit X) * ρ * ((attachUnit X)ᴴ * (attachUnit X * (star u.phase • u.op) *
          (attachUnit X)ᴴ) * attachUnit X)ᴴ := by
        simp only [LinearMap.comp_apply, singleKrausMap_apply, conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [hV, singleKrausMap_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, star_star, Complex.star_mul_self_of_norm_eq_one u.norm_phase,
          one_smul]

/-- Let `f` list the values of the sites of `M`, each beside a one-dimensional ancilla, and let
`m` be the configuration of `M` they form. Without the ancillas, the projection onto `f` followed
by on-site matrices `K s` is `(⨂ₛ K s) (|m⟩⟨m| ⊗ 1)`. -/
private theorem conj_basisInclusion_piKronecker_mul_projection {M : Finset S}
    (K : ∀ s, Matrix (X s) (X s) ℂ) (f : (s : S) → s ∈ M.toList → X s × Unit) :
    let J := basisInclusion (Equiv.piCongrRight fun s ↦ Equiv.prodPUnit (X s)).symm.toEmbedding
    let m : RegionConfig X M := fun v ↦ (f v.val (Finset.mem_toList.mpr v.property)).1
    Jᴴ * (piKronecker (fun s ↦
          Matrix.reindex (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm (K s)) *
        Matrix.of fun y x : Config (fun s ↦ X s × Unit) ↦
          if y = x ∧ ∀ s (hs : s ∈ M.toList), x s = f s hs then (1 : ℂ) else 0) * J =
      piKronecker K * place M (Matrix.single m m 1) := by
  intro J m
  have hproj (z x : Config X) : place M (Matrix.single m m (1 : ℂ)) z x =
      if z = x ∧ (fun v : {v // v ∈ M} ↦ x v.val) = m then 1 else 0 := by
    rw [place_apply, Matrix.single_apply, ← ite_and]
    refine if_congr ⟨fun ⟨h, hz, hx⟩ ↦ ⟨funext fun v ↦ ?_, hx.symm⟩, ?_⟩ rfl rfl
    · by_cases hv : v ∈ M
      · exact (congrFun hz ⟨v, hv⟩).symm.trans (congrFun hx ⟨v, hv⟩)
      · exact h v hv
    · rintro ⟨rfl, hx⟩
      exact ⟨fun _ _ ↦ rfl, hx.symm, hx.symm⟩
  ext y x
  have hiff : (∀ s (hs : s ∈ M.toList), ((x s, ()) : X s × Unit) = f s hs) ↔
      (fun v : {v // v ∈ M} ↦ x v.val) = m :=
    ⟨fun h ↦ funext fun v ↦ congrArg Prod.fst (h v.val (Finset.mem_toList.mpr v.property)),
      fun h s hs ↦ Prod.ext (congrFun h ⟨s, Finset.mem_toList.mp hs⟩) rfl⟩
  rw [mul_basisInclusion_apply, conjTranspose_basisInclusion_mul_apply, Matrix.mul_apply,
    Matrix.mul_apply, Finset.sum_eq_single fun s ↦ (x s, ()), Finset.sum_eq_single x]
  · rw [hproj, Matrix.of_apply]
    exact congrArg₂ _ rfl (if_congr (and_congr (iff_of_true rfl rfl) hiff) rfl rfl)
  · intro z _ hz; simp [hproj, hz]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro z _ hz
    rw [Matrix.of_apply, ite_eq_right fun h ↦ hz h.1, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Let `|ψ⟩` be a unit vector. If every vector `Kₚ|φ⟩` is proportional to `|ψ⟩` and
`∑ₚ Kₚ|φ⟩⟨φ|Kₚᴴ` has trace `1`, then `∑ₚ Kₚ|φ⟩⟨φ|Kₚᴴ = |ψ⟩⟨ψ|`. -/
theorem sum_vecMulVec_mulVec_eq_of_proportional {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] (K : ι → Matrix m n ℂ) (φ : n → ℂ) {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1)
    (hK : ∀ p, ∃ z : ℂ, K p *ᵥ φ = z • WithLp.ofLp ψ)
    (htr : (∑ p, vecMulVec (K p *ᵥ φ) (star (K p *ᵥ φ))).trace = 1) :
    ∑ p, vecMulVec (K p *ᵥ φ) (star (K p *ᵥ φ)) =
      vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by
  choose z hz using hK
  have hsum : ∑ p, vecMulVec (K p *ᵥ φ) (star (K p *ᵥ φ)) =
      (∑ p, z p * star (z p)) • vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hz p, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]
  rw [hsum, Matrix.trace_smul, Matrix.trace_vecMulVec_self_star, hψ, smul_eq_mul] at htr
  rw [hsum, show ∑ p, z p * star (z p) = 1 by simpa using htr, one_smul]

/-- **One round of measurement and on-site corrections in one `QCcc` block.** Applying a unitary
circuit `U` of depth at most `T`, measuring the sites of `M` in the computational basis, and
applying the on-site unitaries `V m s` chosen from the outcome `m` is a `QCcc` block of depth `T`,
with Kraus operators proportional to `(⨂ₛ V m s) (|m⟩⟨m| ⊗ 1) U`. -/
theorem exists_isQCccBlock_measure_correct {D : Finset S} {B T : ℕ}
    (hX : ∀ s ∈ Dᶜ, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B)
    {U : Matrix (Config X) (Config X) ℂ} (hU : IsUnitaryCircuit Γ T U) (M : Finset S)
    {V : RegionConfig X M → (s : S) → Matrix (X s) (X s) ℂ}
    (hV : ∀ m s, V m s ∈ unitaryGroup (X s) ℂ) :
    ∃ Φ, IsQCccBlock Γ D B T Φ ∧
      ∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix (Config X) (Config X) ℂ),
        (∀ v, Φ (vecMulVec v (star v)) = ∑ p, vecMulVec (K p *ᵥ v) (star (K p *ᵥ v))) ∧
        ∀ p, ∃ (m : RegionConfig X M) (z : ℂ),
          K p = z • (piKronecker (V m) * place M (Matrix.single m m 1) * U) := by
  obtain ⟨u, hud, rfl⟩ := hU
  let corr : ((s : S) → s ∈ M.toList → X s × Unit) →
      (s : S) → Matrix (X s × Unit) (X s × Unit) ℂ := fun f s ↦
    Matrix.reindex (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm
      (V (fun v ↦ (f v.val (Finset.mem_toList.mpr v.property)).1) s)
  have hcorr : ∀ f s, corr f s ∈ unitaryGroup (X s × Unit) ℂ := fun f s ↦
    submatrix_equiv_mem_unitary.mpr (hV _ s)
  let cLocc := seqMeasureCircuit (Γ := Γ) M.toList corr
  let cTot := ((Circuit.ofLayer (qcccPrepareLayer Γ fun _ ↦ ())).comp
      (u.toCircuit.tensorRight fun _ ↦ Unit)).comp
    (cLocc.comp (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))))
  refine ⟨cTot.map KrausGate.ev,
    ⟨fun _ ↦ Unit, fun _ ↦ Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ ↦ (), u.toCircuit.tensorRight fun _ ↦ Unit, M.toList, cLocc,
      fun _ _ ↦ ⟨inferInstance, inferInstance⟩,
      .tensorRight _ (fun _ _ ↦ Nat.card_unique) (Circuit.isDimBounded_seq hX u.layers),
      Circuit.forall_isUnitary_tensorRight _ u.forall_isUnitary,
      isUnbranched_tensorRight u.isUnbranched,
      (Circuit.depth_tensorRight _ _).le.trans hud, M.nodup_toList,
      isSequentialSiteLOCC_seqMeasureCircuit M.toList M.nodup_toList corr hcorr, ?_⟩,
    cTot.Index, inferInstance, cTot.kraus KrausGate.ev, cTot.map_vecMulVec KrausGate.ev,
    fun p ↦ ?_⟩
  · simp only [cTot, Circuit.map_comp, LinearMap.comp_assoc]
  let J : Matrix (Config fun s ↦ X s × Unit) (Config X) ℂ :=
    attachUnit X
  have hassoc (A : Matrix (Config fun s ↦ X s × Unit) (Config fun s ↦ X s × Unit) ℂ)
      (K : Matrix (Config X) (Config X) ℂ) :
      Jᴴ * A * (J * K * Jᴴ * J) = Jᴴ * A * J * K := by
    rw [Matrix.mul_assoc (J * K), show Jᴴ * J = 1 from basisInclusion_isIsometry _,
      Matrix.mul_one, ← Matrix.mul_assoc]
  rw [Circuit.kraus_comp, Circuit.kraus_comp, Circuit.kraus_comp, kraus_qcccPrepareLayer_unit,
    kraus_qcccTraceLayer_unit, kraus_tensorRight_unit]
  obtain ⟨f, hf⟩ := exists_outcome_kraus_seqMeasureCircuit M.toList M.nodup_toList corr _
  refine ⟨fun v ↦ (f v.val (Finset.mem_toList.mpr v.property)).1, star u.phase, ?_⟩
  rw [hf, u.kraus_eq_smul_op, ← Matrix.mul_smul]
  exact (hassoc _ _).trans (congrArg (· * _) (conj_basisInclusion_piKronecker_mul_projection
    (V fun v ↦ (f v.val (Finset.mem_toList.mpr v.property)).1) f))

/-- **One-round measurement conversions embed into `2`-block `QCcc` protocols.** Every
`IsOneRoundConversion Γ T₁ T₂ φ ψ` between normalized pure states on a system bounded by `B`
outside `D` is realized on `|φ⟩⟨φ|` by a `2`-block `QCcc` protocol of per-block depth
`max T₁ T₂` whose first block measures the selected region sequentially along its duplicate-free
site list `M.toList` and whose second block applies the trailing unitary `U'`.

Source: arXiv:2103.13367, main text, paragraphs "State transformations with QC and LOCC" and
"Phases of matter" (`k = 2` blocks when a post-measurement unitary `U'` follows the round). -/
theorem IsOneRoundConversion.exists_isQCccProtocol {D : Finset S} {B T₁ T₂ : ℕ}
    {φ ψ : EuclideanSpace ℂ (Config X)} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hX : ∀ s ∈ Dᶜ, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B)
    (h : IsOneRoundConversion Γ T₁ T₂ (WithLp.ofLp φ) (WithLp.ofLp ψ)) :
    ∃ Φ, IsQCccProtocol Γ D B 2 (max T₁ T₂) Φ ∧
      Φ (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) =
        vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by
  obtain ⟨-, U, U', M, V, hU, hU', hV, hact⟩ := h
  obtain ⟨Φ₁, hΦ₁, ι, _, K, hK, hKm⟩ := exists_isQCccBlock_measure_correct hX hU M hV
  have hΦ : IsQCccProtocol Γ D B 2 (max T₁ T₂) (singleKrausMap U' ∘ₗ Φ₁) :=
    hΦ₁.isQCccProtocol.comp (hU'.isQCccBlock hX).isQCccProtocol
  refine ⟨_, hΦ, ?_⟩
  have hbranch (p : ι) : ∃ z : ℂ, (U' * K p) *ᵥ WithLp.ofLp φ = z • WithLp.ofLp ψ := by
    obtain ⟨m, z, hz⟩ := hKm p
    obtain ⟨w, hw⟩ := hact m
    refine ⟨z * w, ?_⟩
    rw [hz, Matrix.mul_smul, Matrix.smul_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hw,
      smul_smul]
  have hΦ_apply : (singleKrausMap U' ∘ₗ Φ₁) (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) =
      ∑ p, vecMulVec ((U' * K p) *ᵥ WithLp.ofLp φ) (star ((U' * K p) *ᵥ WithLp.ofLp φ)) := by
    rw [LinearMap.comp_apply, hK, singleKrausMap_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.mulVec_mulVec]
  rw [hΦ_apply]
  refine sum_vecMulVec_mulVec_eq_of_proportional _ _ hψ hbranch ?_
  rw [← hΦ_apply, hΦ.isChannel.tp, Matrix.trace_vecMulVec_self_star, hφ]
  norm_num

end QuantumCircuit
