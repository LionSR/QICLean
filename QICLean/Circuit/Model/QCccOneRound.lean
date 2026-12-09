/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Model.QCcc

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

open Matrix ManyBody

namespace QuantumCircuit

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
  {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- Extract the measurement outcome at site `s₀` from a branch index of
`singleSiteMeasureLayer Γ s₀`. -/
def singleSiteOutcome (s₀ : S) (i : (singleSiteMeasureLayer (Y := X) Γ s₀).Index) : X s₀ :=
  cast (by simp [singleSiteMeasureLayer, Layer.ofOnsite, KrausFamily.measure])
    (i.2 ⟨s₀, by simp [singleSiteMeasureLayer, Layer.ofOnsite]⟩)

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
        let m₀ : X s₀ := singleSiteOutcome (Γ := Γ) s₀ i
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
projects site `s₀` onto the outcome `singleSiteOutcome s₀ i` and leaves all other sites
unchanged. -/
theorem kraus_singleSiteMeasureLayer (s₀ : S)
    (i : (singleSiteMeasureLayer (Y := X) Γ s₀).Index) (y x : Config X) :
    (singleSiteMeasureLayer (Y := X) Γ s₀).kraus KrausGate.ev i y x =
      if y = x ∧ x s₀ = singleSiteOutcome (Γ := Γ) s₀ i then 1 else 0 := by
  let m₀ : X s₀ := singleSiteOutcome (Γ := Γ) s₀ i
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
          if h : t = s₀ then h ▸ singleSiteOutcome (Γ := Γ) s₀ i
          else f t ((List.mem_cons.mp ht).resolve_left h)
    have hstep1 := Circuit.kraus_step KrausGate.ev (onsiteUnitaryLayer Γ fun _ ↦ 1)
      (fun _ ↦ Circuit.step (singleSiteMeasureLayer (Y := X) Γ s₀) next2) i₁ p₁
    rcases p₁ with ⟨i₂, p_rest⟩
    have hstep2 := Circuit.kraus_step KrausGate.ev (singleSiteMeasureLayer (Y := X) Γ s₀)
      next2 i₂ p_rest
    let m₀ : X s₀ := singleSiteOutcome (Γ := Γ) s₀ i₂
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
        · have h2' : y s₀ = singleSiteOutcome (Γ := Γ) s₀ i₂ := h2
          simp only [true_and, ite_eq_left h1, ite_eq_left h2', ite_eq_left (hiff.mp ⟨h1, h2⟩),
            mul_one]
        · have h2' : y s₀ ≠ singleSiteOutcome (Γ := Γ) s₀ i₂ := h2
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

/-- Lifting a layer on `U → V` to `U × Unit → V × Unit` by trivial environments. -/
private abbrev liftUnitLayer {U V : S → Type} (L : Layer Γ KrausGate U V) :
    Layer Γ KrausGate (fun s ↦ U s × Unit) (fun s ↦ V s × Unit) where
  cells := L.cells
  pairwiseDisjoint := L.pairwiseDisjoint
  gate b := (L.gate b).reindex
    (Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _)
    (Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _)
  onsite s := (L.onsite s).reindex (Equiv.prodPUnit _) (Equiv.prodPUnit _)

private def liftUnitLayerIdx {U V : S → Type} (L : Layer Γ KrausGate U V)
    (i : (liftUnitLayer L).Index) : L.Index :=
  (i.1, i.2)

private def liftUnitCircuit :
    {U V : S → Type} → Circuit Γ KrausGate U V →
      Circuit Γ KrausGate (fun s ↦ U s × Unit) (fun s ↦ V s × Unit)
  | _, _, Circuit.done _ => Circuit.done _
  | _, _, Circuit.step L next =>
    Circuit.step (liftUnitLayer L) fun i ↦ liftUnitCircuit (next (liftUnitLayerIdx L i))

private theorem liftUnitCircuit_isDimBounded {D : Finset S} {B : ℕ} :
    {U V : S → Type} → (c : Circuit Γ KrausGate U V) →
    c.IsDimBounded Dᶜ B → (liftUnitCircuit c).IsDimBounded Dᶜ B
  | U, _, Circuit.done _, h => fun s hs ↦ by
    simpa [Nat.card_prod] using h s hs
  | U, _, Circuit.step L next, h =>
    ⟨fun s hs ↦ by simpa [Nat.card_prod] using h.1 s hs,
      fun i ↦ liftUnitCircuit_isDimBounded (next (liftUnitLayerIdx L i)) (h.2 _)⟩

private theorem map_qcccPrepareLayer_unit {U : S → Type} [∀ s, Fintype (U s)]
    [∀ s, DecidableEq (U s)] (ρ : Matrix (Config U) (Config U) ℂ)
    (w w' : Config fun s ↦ U s × Unit) :
    (Circuit.ofLayer (qcccPrepareLayer (X := U) Γ fun _ ↦ ())).map KrausGate.ev ρ w w' =
      ρ (fun s ↦ (w s).1) (fun s ↦ (w' s).1) := by
  let e : Config (fun s ↦ U s × Unit) ≃ Config U :=
    Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
  dsimp only [qcccPrepareLayer, KrausFamily.embed]
  rw [Circuit.map_ofLayer_ofOnsite_single]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, piKronecker_apply,
    basisInclusion, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
  have hpi (u : Config fun s ↦ U s × Unit) (x : Config U) :
      (∏ s : S, if u s = (x s, ()) then (1 : ℂ) else 0) = if e u = x then 1 else 0 := by
    by_cases h : e u = x
    · rw [ite_eq_left h]
      refine Finset.prod_eq_one fun s _ ↦ ?_
      have hEq : u s = (x s, ()) := Prod.ext (congrFun h s) rfl
      exact ite_eq_left hEq
    · rw [ite_eq_right h]
      obtain ⟨s, hs⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ s)
        (ite_eq_right fun heq ↦ hs (congrArg Prod.fst heq))
  simp_rw [hpi]
  simp [e]
  rfl

private theorem liftUnitCircuit_spec :
    {U V : S → Type} → [∀ s, Fintype (U s)] → [∀ s, DecidableEq (U s)] →
    [∀ s, Fintype (V s)] → [∀ s, DecidableEq (V s)] →
    (c : Circuit Γ KrausGate U V) →
    c.Forall KrausGate.ev KrausFamily.IsUnitary → c.IsUnbranched →
    (liftUnitCircuit c).Forall KrausGate.ev KrausFamily.IsUnitary ∧
    (liftUnitCircuit c).IsUnbranched ∧
    (liftUnitCircuit c).depth = c.depth ∧
    (Circuit.ofLayer (qcccTraceLayer Γ V (fun _ ↦ Unit))).map KrausGate.ev ∘ₗ
      (liftUnitCircuit c).map KrausGate.ev ∘ₗ
      (Circuit.ofLayer (qcccPrepareLayer Γ fun _ ↦ ())).map KrausGate.ev =
      c.map KrausGate.ev
  | U, _, i₁, i₂, i₃, i₄, Circuit.done _, _, _ => by
    obtain rfl : i₁ = i₃ := Subsingleton.elim _ _
    obtain rfl : i₂ = i₄ := Subsingleton.elim _ _
    refine ⟨trivial, trivial, rfl, LinearMap.ext fun ρ ↦ ?_⟩
    rw [liftUnitCircuit, Circuit.map_done, Circuit.map_done, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.id_apply, LinearMap.id_apply]
    ext y y'
    rw [qcccTraceLayer, Circuit.map_ofLayer, KrausFamily.map_apply]
    let hidx : Unique (Layer.ofOnsite (Γ := Γ) (G := KrausGate)
        fun s ↦ KrausFamily.traceRight (U s) Unit).Index :=
      ⟨⟨(fun b ↦ absurd b.property (Finset.notMem_empty _), fun _ ↦ ())⟩, fun i ↦
        Prod.ext (funext fun b ↦ absurd b.property (Finset.notMem_empty _)) (funext fun _ ↦ rfl)⟩
    let _ : Unique ((Layer.ofOnsite (Γ := Γ) (G := KrausGate)
        fun s ↦ KrausFamily.traceRight (U s) Unit).krausFamily KrausGate.ev).Index := hidx
    rw [Fintype.sum_unique]
    let e : Config (fun s ↦ U s × Unit) ≃ Config U :=
      Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
    have hprep (w w' : Config fun s ↦ U s × Unit) :
        (Circuit.ofLayer (qcccPrepareLayer (X := U) Γ fun _ ↦ ())).map KrausGate.ev ρ w w' =
          ρ (e w) (e w') :=
      map_qcccPrepareLayer_unit (Γ := Γ) ρ w w'
    have hkr (z : Config U) (w : Config fun s ↦ U s × Unit) :
        (Layer.ofOnsite (Γ := Γ) (G := KrausGate)
            fun s ↦ KrausFamily.traceRight (U s) Unit).kraus KrausGate.ev hidx.default z w =
          if z = e w then 1 else 0 := by
      rw [Layer.kraus_ofOnsite, piKronecker_apply]
      by_cases h : z = e w
      · rw [ite_eq_left h]
        refine Finset.prod_eq_one fun s _ ↦ ?_
        have hs : w s = (z s, ()) := Prod.ext (congrFun h s).symm rfl
        have hu : hidx.default.2 ⟨s, by simp [Layer.ofOnsite]⟩ = () := rfl
        simp [basisInclusion, Matrix.one_apply, hs, hu]
      · rw [ite_eq_right h]
        obtain ⟨s, hs⟩ := Function.ne_iff.mp h
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        have hne : w s ≠ (z s, ()) := fun hw ↦ hs (congrArg Prod.fst hw).symm
        have hu : hidx.default.2 ⟨s, by simp [Layer.ofOnsite]⟩ = () := rfl
        simp [basisInclusion, hne, hu]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    change ∑ w, (∑ w₁, (Layer.ofOnsite (Γ := Γ) (G := KrausGate)
          fun s ↦ KrausFamily.traceRight (U s) Unit).kraus KrausGate.ev hidx.default y w₁ *
        (Circuit.ofLayer (qcccPrepareLayer (X := U) Γ fun _ ↦ ())).map KrausGate.ev ρ w₁ w) *
      star ((Layer.ofOnsite (Γ := Γ) (G := KrausGate)
          fun s ↦ KrausFamily.traceRight (U s) Unit).kraus KrausGate.ev hidx.default y' w) = ρ y y'
    simp_rw [hkr, hprep]
    have hsum1 (w : Config fun s ↦ U s × Unit) :
        ∑ w₁, (if y = e w₁ then (1 : ℂ) else 0) * ρ (e w₁) (e w) = ρ y (e w) := by
      rw [Finset.sum_eq_single (e.symm y)]
      · simp
      · intro w₁ _ hw₁
        have hne : y ≠ e w₁ := fun h ↦ hw₁ (e.injective (by simpa using h.symm))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum1]
    rw [Finset.sum_eq_single (e.symm y')]
    · simp
    · intro w _ hw
      have hne : y' ≠ e w := fun h ↦ hw (e.injective (by simpa using h.symm))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | U, V, _, _, _, _, Circuit.step (Y := W) L next, hc, hu => by
    have hL : (liftUnitLayer L).Forall KrausGate.ev KrausFamily.IsUnitary :=
      ⟨fun b ↦ (hc.1.1 b).reindex _ _, fun s ↦ (hc.1.2 s).reindex _ _⟩
    have hnext := fun i ↦ liftUnitCircuit_spec (next i) (hc.2 i) (hu.2 i)
    refine ⟨⟨hL, fun i ↦ (hnext (liftUnitLayerIdx L i)).1⟩,
      ⟨fun i j ↦ congrArg liftUnitCircuit (hu.1 (liftUnitLayerIdx L i) (liftUnitLayerIdx L j)),
      fun i ↦ (hnext (liftUnitLayerIdx L i)).2.1⟩, ?_, ?_⟩
    · rw [liftUnitCircuit, Circuit.depth_step, Circuit.depth_step]
      congr 1
      have hsup : (Finset.univ.sup fun i : (liftUnitLayer L).Index ↦
          (liftUnitCircuit (next (liftUnitLayerIdx L i))).depth) =
          Finset.univ.sup fun i : L.Index ↦ (next i).depth := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup_le fun i _ ↦
            (hnext (liftUnitLayerIdx L i)).2.2.1.le.trans
              (Finset.le_sup (f := fun j : L.Index ↦ (next j).depth) (Finset.mem_univ _))
        · exact Finset.sup_le fun i _ ↦ by
            have hi : liftUnitLayerIdx L i = i := rfl
            rw [← (hnext i).2.2.1]
            exact Finset.le_sup
              (f := fun j : (liftUnitLayer L).Index ↦
                (liftUnitCircuit (next (liftUnitLayerIdx L j))).depth)
              (Finset.mem_univ (i : (liftUnitLayer L).Index))
      exact hsup
    · let eU : Config (fun s ↦ U s × Unit) ≃ Config U :=
        Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
      let eW : Config (fun s ↦ W s × Unit) ≃ Config W :=
        Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
      refine LinearMap.ext fun ρ ↦ ?_
      simp only [LinearMap.comp_apply, liftUnitCircuit, Circuit.map_step, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub := LinearMap.congr_fun (hnext (liftUnitLayerIdx L i)).2.2.2
        (singleKrausMap (L.kraus KrausGate.ev (liftUnitLayerIdx L i)) ρ)
      simp only [LinearMap.comp_apply] at hsub
      refine (congrArg _ (congrArg _ ?_)).trans hsub
      ext w w'
      have hprepU (u u' : Config fun s ↦ U s × Unit) :
          (Circuit.ofLayer (qcccPrepareLayer (X := U) Γ fun _ ↦ ())).map KrausGate.ev ρ u u' =
            ρ (eU u) (eU u') :=
        map_qcccPrepareLayer_unit (Γ := Γ) ρ u u'
      have hprepW (M : Matrix (Config W) (Config W) ℂ) (a b : Config fun s ↦ W s × Unit) :
          (Circuit.ofLayer (qcccPrepareLayer (X := W) Γ fun _ ↦ ())).map KrausGate.ev M a b =
            M (eW a) (eW b) :=
        map_qcccPrepareLayer_unit (Γ := Γ) M a b
      have hkr (a : Config fun s ↦ W s × Unit) (b : Config fun s ↦ U s × Unit) :
          (liftUnitLayer L).kraus KrausGate.ev i a b =
            L.kraus KrausGate.ev (liftUnitLayerIdx L i) (eW a) (eU b) := by
        rw [Layer.kraus_apply, Layer.kraus_apply]
        rfl
      rw [hprepW, singleKrausMap_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp_rw [hkr, hprepU]
      rw [← eU.symm.sum_comp]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      congr 1
      rw [← eU.symm.sum_comp]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      simp [eU]

private def liftUnitIndex :
    {U V : S → Type} → (c : Circuit Γ KrausGate U V) → (liftUnitCircuit c).Index → c.Index
  | _, _, Circuit.done _ => fun p ↦ p
  | _, _, Circuit.step L next => fun ⟨i, q⟩ ↦
      ⟨liftUnitLayerIdx L i, liftUnitIndex (next (liftUnitLayerIdx L i)) q⟩

private theorem liftUnitCircuit_kraus :
    {U V : S → Type} → [∀ s, Fintype (U s)] → [∀ s, DecidableEq (U s)] →
    [∀ s, Fintype (V s)] → [∀ s, DecidableEq (V s)] →
    (c : Circuit Γ KrausGate U V) → (q : (liftUnitCircuit c).Index) →
    (liftUnitCircuit c).kraus KrausGate.ev q =
      basisInclusion (Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _).symm.toEmbedding *
        c.kraus KrausGate.ev (liftUnitIndex c q) *
        (basisInclusion (Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _).symm.toEmbedding)ᴴ
  | U, _, i₁, i₂, i₃, i₄, Circuit.done _, q => by
    obtain rfl : i₁ = i₃ := Subsingleton.elim _ _
    obtain rfl : i₂ = i₄ := Subsingleton.elim _ _
    have h1 : (liftUnitCircuit (Circuit.done (Γ := Γ) (G := KrausGate) U)).kraus KrausGate.ev q =
        1 := Circuit.kraus_done KrausGate.ev _
    have h2 : (Circuit.done (Γ := Γ) (G := KrausGate) U).kraus KrausGate.ev
        (liftUnitIndex (Circuit.done U) q) = 1 := Circuit.kraus_done KrausGate.ev _
    rw [h1, h2, Matrix.mul_one]
    ext a b
    let e : Config (fun s ↦ U s × Unit) ≃ Config U :=
      Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
    simp only [Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, basisInclusion,
      Matrix.submatrix_apply, id_eq, Equiv.toEmbedding_apply]
    change (if a = b then (1 : ℂ) else 0) =
      ∑ x : Config U, (if a = e.symm x then (1 : ℂ) else 0) *
        star (if b = e.symm x then (1 : ℂ) else 0)
    rw [Finset.sum_eq_single (e b)]
    · by_cases hab : a = b
      · subst hab; simp [e]
      · simp [hab]
    · intro x _ hx
      have hne : b ≠ e.symm x := fun h ↦ hx (by simp [h])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | U, V, _, _, _, _, Circuit.step (Y := W) L next, q => by
    dsimp only [liftUnitCircuit] at q ⊢
    rcases q with ⟨i, q'⟩
    have hstepL :
        (Circuit.step (liftUnitLayer L) fun j ↦
            liftUnitCircuit (next (liftUnitLayerIdx L j))).kraus KrausGate.ev ⟨i, q'⟩ =
          (liftUnitCircuit (next (liftUnitLayerIdx L i))).kraus KrausGate.ev q' *
            (liftUnitLayer L).kraus KrausGate.ev i :=
      Circuit.kraus_step KrausGate.ev (liftUnitLayer L)
        (fun j ↦ liftUnitCircuit (next (liftUnitLayerIdx L j))) i q'
    have hstepR :
        (Circuit.step L next).kraus KrausGate.ev (liftUnitIndex (Circuit.step L next) ⟨i, q'⟩) =
          (next (liftUnitLayerIdx L i)).kraus KrausGate.ev
              (liftUnitIndex (next (liftUnitLayerIdx L i)) q') *
            L.kraus KrausGate.ev (liftUnitLayerIdx L i) :=
      Circuit.kraus_step KrausGate.ev L next (liftUnitLayerIdx L i)
        (liftUnitIndex (next (liftUnitLayerIdx L i)) q')
    rw [hstepL, hstepR, liftUnitCircuit_kraus (next (liftUnitLayerIdx L i)) q']
    let eU : Config (fun s ↦ U s × Unit) ≃ Config U :=
      Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
    let eW : Config (fun s ↦ W s × Unit) ≃ Config W :=
      Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
    have hLkr : (liftUnitLayer L).kraus KrausGate.ev i =
        basisInclusion eW.symm.toEmbedding * L.kraus KrausGate.ev (liftUnitLayerIdx L i) *
          (basisInclusion eU.symm.toEmbedding)ᴴ := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisInclusion,
        Matrix.submatrix_apply, Matrix.one_apply, id_eq]
      rw [Finset.sum_eq_single (eU b)]
      · rw [Finset.sum_eq_single (eW a)]
        · simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, ↓reduceIte, one_mul,
            star_one, mul_one]
          rw [Layer.kraus_apply, Layer.kraus_apply]
          rfl
        · intro x _ hx
          have hne : a ≠ eW.symm x := fun h ↦ hx (by simp [h])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        have hne : b ≠ eU.symm x := fun h ↦ hx (by simp [h])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hLkr]
    have hiso : (basisInclusion eW.symm.toEmbedding)ᴴ * basisInclusion eW.symm.toEmbedding = 1 :=
      basisInclusion_isIsometry _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (basisInclusion eW.symm.toEmbedding)ᴴ
        (basisInclusion eW.symm.toEmbedding), hiso, Matrix.one_mul]

/-- **Unitary circuits embed as `1`-block `QCcc` protocols.** Any unitary circuit `U` of depth at
most `T` on a system `X` with `X s` bounded by `B` outside `D` induces a single `QCcc` block of
depth `T` with no measurements whose map is `ρ ↦ U ρ Uᴴ`. -/
theorem IsUnitaryCircuit.isQCccBlock {D : Finset S} {B T : ℕ}
    {U : Matrix (Config X) (Config X) ℂ} (hU : IsUnitaryCircuit Γ T U)
    (hX : ∀ s ∈ Dᶜ, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B) :
    IsQCccBlock Γ D B T (singleKrausMap U) := by
  obtain ⟨u, hud, rfl⟩ := hU
  obtain ⟨h1, h2, h3, h4⟩ :=
    liftUnitCircuit_spec u.toCircuit u.forall_isUnitary u.isUnbranched
  obtain ⟨cid, hcid, hcid_map⟩ := isSequentialSiteLOCC_id (Γ := Γ) (Y := fun s ↦ X s × Unit)
  refine ⟨fun _ ↦ Unit, fun _ ↦ Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ ↦ (), liftUnitCircuit u.toCircuit, [], cid, fun _ _ ↦ ⟨inferInstance, inferInstance⟩,
    liftUnitCircuit_isDimBounded u.toCircuit (Circuit.isDimBounded_seq hX u.layers),
    h1, h2, h3.le.trans hud, List.nodup_nil, hcid, ?_⟩
  rw [hcid_map, LinearMap.id_comp, h4]
  let _ : Unique (u.toCircuit.krausFamily KrausGate.ev).Index := u.instUniqueIndex
  refine LinearMap.ext fun ρ ↦ ?_
  rw [Circuit.map, KrausFamily.map_apply, Fintype.sum_unique, singleKrausMap_apply]
  change u.op * ρ * u.opᴴ =
    u.toCircuit.kraus KrausGate.ev default * ρ * (u.toCircuit.kraus KrausGate.ev default)ᴴ
  rw [u.kraus_eq_smul_op default, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, star_star,
    Complex.mul_star_self_of_norm_eq_one u.norm_phase, one_smul]

/-- Every branch of the preparation layer with trivial environments `Unit` is the basis
inclusion of `Config X` into `Config (fun s ↦ X s × Unit)`. -/
private theorem kraus_ofLayer_qcccPrepareLayer_unit
    (q : (Circuit.ofLayer (qcccPrepareLayer (X := X) Γ fun _ ↦ ())).Index) :
    (Circuit.ofLayer (qcccPrepareLayer (X := X) Γ fun _ ↦ ())).kraus KrausGate.ev q =
      basisInclusion (Equiv.piCongrRight fun s ↦ Equiv.prodPUnit (X s)).symm.toEmbedding := by
  let e : Config (fun s ↦ X s × Unit) ≃ Config X :=
    Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
  ext w x
  dsimp only [qcccPrepareLayer] at q ⊢
  rw [Circuit.kraus_ofLayer, Layer.kraus_ofOnsite, piKronecker_apply]
  simp only [KrausFamily.embed, basisInclusion, Matrix.submatrix_apply,
    Matrix.one_apply, id_eq, Equiv.toEmbedding_apply]
  by_cases h : w = e.symm x
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun s _ ↦ ite_eq_left (congrFun h s)
  · rw [ite_eq_right h]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)

/-- Every branch of the trace layer over trivial environments `Unit` is the adjoint of the
basis inclusion of `Config X` into `Config (fun s ↦ X s × Unit)`. -/
private theorem kraus_ofLayer_qcccTraceLayer_unit
    (q : (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))).Index) :
    (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))).kraus KrausGate.ev q =
      (basisInclusion (Equiv.piCongrRight fun s ↦ Equiv.prodPUnit (X s)).symm.toEmbedding)ᴴ := by
  let e : Config (fun s ↦ X s × Unit) ≃ Config X :=
    Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
  ext x w
  dsimp only [qcccTraceLayer] at q ⊢
  rw [Circuit.kraus_ofLayer, Layer.kraus_ofOnsite, piKronecker_apply]
  simp only [Matrix.conjTranspose_apply, basisInclusion, Matrix.submatrix_apply,
    Matrix.one_apply, id_eq, Equiv.toEmbedding_apply]
  by_cases h : w = e.symm x
  · rw [ite_eq_left h, star_one]
    refine Finset.prod_eq_one fun s _ ↦ ?_
    have hs : w s = (x s, ()) := congrFun h s
    have hu : q.fst.2 ⟨s, by simp [Layer.ofOnsite]⟩ = () := Subsingleton.elim _ ()
    simp [Function.Embedding.sectL_apply, hs, hu]
  · rw [ite_eq_right h, star_zero]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    have hne : w s ≠ (x s, ()) := hs
    have hu : q.fst.2 ⟨s, by simp [Layer.ofOnsite]⟩ = () := Subsingleton.elim _ ()
    simp [Function.Embedding.sectL_apply, hne, hu]

omit [∀ s, DecidableEq (X s)] in
/-- The rank-one projector onto a unit vector has trace one. -/
private theorem trace_vecMulVec_ofLp_of_norm_eq_one {φ : EuclideanSpace ℂ (Config X)}
    (hφ : ‖φ‖ = 1) : (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))).trace = 1 := by
  rw [Matrix.trace_vecMulVec]
  have hinner : @inner ℂ _ _ φ φ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hφ]; norm_num
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm]
    using hinner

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
  obtain ⟨u, hud, rfl⟩ := hU
  obtain ⟨h1, h2, h3, _⟩ :=
    liftUnitCircuit_spec u.toCircuit u.forall_isUnitary u.isUnbranched
  let e : Config (fun s ↦ X s × Unit) ≃ Config X :=
    Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
  let corr : ((s : S) → s ∈ M.toList → X s × Unit) →
      (s : S) → Matrix (X s × Unit) (X s × Unit) ℂ := fun f s ↦
    Matrix.reindex (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm
      (V (fun v ↦ (f v.val (Finset.mem_toList.mpr v.property)).1) s)
  have hcorr : ∀ f s, corr f s ∈ unitaryGroup (X s × Unit) ℂ := fun f s ↦
    submatrix_equiv_mem_unitary.mpr (hV _ s)
  let cLocc := seqMeasureCircuit (Γ := Γ) M.toList corr
  have hcLocc : IsSequentialSiteLOCC Γ M.toList cLocc :=
    isSequentialSiteLOCC_seqMeasureCircuit M.toList M.nodup_toList corr hcorr
  let Φ₁ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ :=
    (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))).map KrausGate.ev ∘ₗ
      cLocc.map KrausGate.ev ∘ₗ (liftUnitCircuit u.toCircuit).map KrausGate.ev ∘ₗ
      (Circuit.ofLayer (qcccPrepareLayer Γ fun _ ↦ ())).map KrausGate.ev
  have hΦ₁ : IsQCccBlock Γ D B T₁ Φ₁ :=
    ⟨fun _ ↦ Unit, fun _ ↦ Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ ↦ (), liftUnitCircuit u.toCircuit, M.toList, cLocc,
      fun _ _ ↦ ⟨inferInstance, inferInstance⟩,
      liftUnitCircuit_isDimBounded u.toCircuit (Circuit.isDimBounded_seq hX u.layers),
      h1, h2, h3.le.trans hud, M.nodup_toList, hcLocc, rfl⟩
  have hΦ₂ : IsQCccBlock Γ D B T₂ (singleKrausMap U') := hU'.isQCccBlock hX
  let Φ := singleKrausMap U' ∘ₗ Φ₁
  have hΦ_prot : IsQCccProtocol Γ D B 2 (max T₁ T₂) Φ :=
    hΦ₁.isQCccProtocol.comp hΦ₂.isQCccProtocol
  refine ⟨Φ, hΦ_prot, ?_⟩
  let cTot := ((Circuit.ofLayer (qcccPrepareLayer Γ fun _ ↦ ())).comp
      (liftUnitCircuit u.toCircuit)).comp
    (cLocc.comp (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))))
  have hΦ₁_eq : Φ₁ = cTot.map KrausGate.ev := by
    simp only [Φ₁, cTot, Circuit.map_comp, LinearMap.comp_assoc]
  have hbranch : ∀ p : cTot.Index, ∃ z : ℂ,
      (U' * cTot.kraus KrausGate.ev p) *ᵥ WithLp.ofLp φ = z • WithLp.ofLp ψ := by
    intro p
    have hprep_kr : ∀ q : (Circuit.ofLayer (qcccPrepareLayer (X := X) Γ fun _ ↦ ())).Index,
        (Circuit.ofLayer (qcccPrepareLayer (X := X) Γ fun _ ↦ ())).kraus KrausGate.ev q =
          basisInclusion e.symm.toEmbedding :=
        kraus_ofLayer_qcccPrepareLayer_unit
    have htrace_kr : ∀ q : (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))).Index,
        (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))).kraus KrausGate.ev q =
          (basisInclusion e.symm.toEmbedding)ᴴ :=
        kraus_ofLayer_qcccTraceLayer_unit
    rw [Circuit.kraus_comp, Circuit.kraus_comp, Circuit.kraus_comp, hprep_kr, htrace_kr,
      liftUnitCircuit_kraus u.toCircuit]
    obtain ⟨f, hf⟩ := exists_outcome_kraus_seqMeasureCircuit M.toList M.nodup_toList corr _
    rw [hf]
    let m : RegionConfig X M := fun v ↦ (f v.val (Finset.mem_toList.mpr v.property)).1
    have hconj :
        (basisInclusion e.symm.toEmbedding)ᴴ *
          (piKronecker (corr f) *
            Matrix.of fun y x : Config (fun s ↦ X s × Unit) ↦
              if y = x ∧ ∀ s (hs : s ∈ M.toList), x s = f s hs then (1 : ℂ) else 0) *
          basisInclusion e.symm.toEmbedding =
        piKronecker (V m) * place M (Matrix.single m m 1) := by
      ext y x
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisInclusion,
        Matrix.submatrix_apply, Matrix.one_apply, id_eq, Matrix.of_apply, place_apply,
        Matrix.single_apply, piKronecker_apply]
      rw [Finset.sum_eq_single (e.symm x)]
      · rw [Finset.sum_eq_single (e.symm y)]
        · rw [Finset.sum_eq_single (e.symm x)]
          · have h1 : (∀ s (hs : s ∈ M.toList), (e.symm x) s = f s hs) ↔
                (fun v : {v // v ∈ M} ↦ x v.val) = m := by
              constructor
              · intro hall
                funext v
                exact congrArg Prod.fst (hall v.val (Finset.mem_toList.mpr v.property))
              · intro hm s hs
                exact Prod.ext (congrFun hm ⟨s, Finset.mem_toList.mp hs⟩) rfl
            have hcorr_eq : (∏ s : S, corr f s ((e.symm y) s) ((e.symm x) s)) =
                ∏ s : S, V m s (y s) (x s) := rfl
            by_cases hxm : (fun v : {v // v ∈ M} ↦ x v.val) = m
            · have hsum_rhs : ∑ z : Config X,
                  (∏ s : S, V m s (y s) (z s)) *
                    (if ∀ v ∉ M, z v = x v then
                      if m = (fun v : {v // v ∈ M} ↦ z v.val) ∧ m = (fun v : {v // v ∈ M} ↦ x v.val)
                      then (1 : ℂ) else 0 else 0) =
                  ∏ s : S, V m s (y s) (x s) := by
                rw [Finset.sum_eq_single x]
                · simp [hxm]
                · intro z _ hzx
                  by_cases h1' : ∀ v ∉ M, z v = x v
                  · by_cases h2' : m = (fun v : {v // v ∈ M} ↦ z v.val)
                    · exfalso
                      apply hzx
                      funext v
                      by_cases hv : v ∈ M
                      · exact (congrFun h2'.symm ⟨v, hv⟩).trans (congrFun hxm ⟨v, hv⟩).symm
                      · exact h1' v hv
                    · simp [h2']
                  · simp [h1']
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hsum_rhs, hcorr_eq]
              simp only [Equiv.toEmbedding_apply, ↓reduceIte, mul_one, one_mul, star_one,
                true_and, ite_eq_left (h1.mpr hxm)]
            · have hsum_rhs : ∑ z : Config X,
                  (∏ s : S, V m s (y s) (z s)) *
                    (if ∀ v ∉ M, z v = x v then
                      if m = (fun v : {v // v ∈ M} ↦ z v.val) ∧ m = (fun v : {v // v ∈ M} ↦ x v.val)
                      then (1 : ℂ) else 0 else 0) = 0 :=
                Finset.sum_eq_zero fun z _ ↦ by simp [Ne.symm hxm]
              rw [hsum_rhs]
              have hno : ¬ ∀ s (hs : s ∈ M.toList), (e.symm x) s = f s hs :=
                fun hall ↦ hxm (h1.mp hall)
              simp only [Equiv.toEmbedding_apply, ↓reduceIte, mul_one, star_one, hno,
                and_false, mul_zero]
          · intro w _ hw; simp [hw]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro w _ hw; simp [hw]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hiso : (basisInclusion e.symm.toEmbedding)ᴴ * basisInclusion e.symm.toEmbedding = 1 :=
      basisInclusion_isIsometry _
    have hsimp (qu : u.toCircuit.Index) :
        (basisInclusion e.symm.toEmbedding)ᴴ *
          (piKronecker (corr f) *
            Matrix.of fun y x : Config (fun s ↦ X s × Unit) ↦
              if y = x ∧ ∀ s (hs : s ∈ M.toList), x s = f s hs then (1 : ℂ) else 0) *
          (basisInclusion e.symm.toEmbedding * u.toCircuit.kraus KrausGate.ev qu *
            (basisInclusion e.symm.toEmbedding)ᴴ * basisInclusion e.symm.toEmbedding) =
        piKronecker (V m) * place M (Matrix.single m m 1) * u.toCircuit.kraus KrausGate.ev qu := by
      calc
        _ = ((basisInclusion e.symm.toEmbedding)ᴴ *
              (piKronecker (corr f) *
                Matrix.of fun y x : Config (fun s ↦ X s × Unit) ↦
                  if y = x ∧ ∀ s (hs : s ∈ M.toList), x s = f s hs then (1 : ℂ) else 0) *
              basisInclusion e.symm.toEmbedding) *
              u.toCircuit.kraus KrausGate.ev qu *
              ((basisInclusion e.symm.toEmbedding)ᴴ * basisInclusion e.symm.toEmbedding) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hconj, hiso, Matrix.mul_one]
    dsimp only [e] at hsimp ⊢
    rw [hsimp, u.kraus_eq_smul_op]
    obtain ⟨z, hz⟩ := hact m
    refine ⟨star u.phase * z, ?_⟩
    simp only [Matrix.mul_smul, Matrix.smul_mulVec, ← Matrix.mul_assoc]
    rw [hz, smul_smul]
  have hΦ_apply : Φ (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) =
      ∑ p : cTot.Index,
        vecMulVec ((U' * cTot.kraus KrausGate.ev p) *ᵥ WithLp.ofLp φ)
          (star ((U' * cTot.kraus KrausGate.ev p) *ᵥ WithLp.ofLp φ)) := by
    rw [LinearMap.comp_apply, hΦ₁_eq, Circuit.map, KrausFamily.map_apply, singleKrausMap_apply,
      Matrix.mul_sum, Matrix.sum_mul]
    change ∑ p : cTot.Index,
        U' * (cTot.kraus KrausGate.ev p * vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)) *
          (cTot.kraus KrausGate.ev p)ᴴ) * U'ᴴ = _
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hrew :
        U' * (cTot.kraus KrausGate.ev p * vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)) *
          (cTot.kraus KrausGate.ev p)ᴴ) * U'ᴴ =
        (U' * cTot.kraus KrausGate.ev p) * vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)) *
          (U' * cTot.kraus KrausGate.ev p)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hrew, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  choose z hz using hbranch
  have hsum_z : (∑ p : cTot.Index, z p * star (z p)) = 1 := by
    have htr_lhs : (Φ (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)))).trace = 1 := by
      have htp : IsKrausCPTP Φ := hΦ_prot.isKrausCPTP
      rw [htp.trace_map]
      exact trace_vecMulVec_ofLp_of_norm_eq_one hφ
    have htr_rhs : (Φ (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)))).trace =
        (∑ p : cTot.Index, z p * star (z p)) * 1 := by
      rw [hΦ_apply, Matrix.trace_sum]
      have hψ_dot : (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))).trace = 1 :=
        trace_vecMulVec_ofLp_of_norm_eq_one hψ
      calc
        ∑ p : cTot.Index, (vecMulVec ((U' * cTot.kraus KrausGate.ev p) *ᵥ WithLp.ofLp φ)
            (star ((U' * cTot.kraus KrausGate.ev p) *ᵥ WithLp.ofLp φ))).trace
          = ∑ p : cTot.Index, (z p * star (z p)) *
              (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))).trace := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [hz p, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul,
              Matrix.trace_smul, smul_eq_mul]
        _ = (∑ p : cTot.Index, z p * star (z p)) * 1 := by rw [← Finset.sum_mul, hψ_dot]
    simpa only [mul_one] using htr_rhs.symm.trans htr_lhs
  rw [hΦ_apply]
  calc
    ∑ p : cTot.Index,
        vecMulVec ((U' * cTot.kraus KrausGate.ev p) *ᵥ WithLp.ofLp φ)
          (star ((U' * cTot.kraus KrausGate.ev p) *ᵥ WithLp.ofLp φ))
      = ∑ p : cTot.Index, (z p * star (z p)) •
          vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hz p, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]
    _ = (∑ p : cTot.Index, z p * star (z p)) •
          vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := Finset.sum_smul.symm
    _ = vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by rw [hsum_z, one_smul]

end QuantumCircuit
