/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.QCccAdaptiveEquiv
import QICLean.ManyBody.Sites.Product.ProductOperatorTrace
import QICLean.Circuit.Model.Channel

/-!
# Uniform-rank normal form for fixed-order bounded sequential classical control

Provides the normal-form reduction used by `QICLean.Circuit.Compile.QCccAdaptiveCompilation` to
compile fixed-order bounded adaptive protocols on `Geometry.ring N` into constant-block `QCcc`
protocols on `Geometry.portRing N (2 * m + 1)`:

* **Uniform-rank normal form (`IsUniformNormalControl`):** every branch measures the same sites in
  the same order, with the same number of outcomes at each site in all branches.
* **Every fixed-order bounded control map has one**
  (`IsOrderedBoundedSequentialControl.exists_uniformNormalControl`): an instrument followed by maps
  in normal form is in normal form after padding the ranks of the branches with zero operators; an
  onsite channel is absorbed at each measured site into the instrument there, and at the end into
  the leaves; smaller local bases are carried into `Fin B` by `KrausFamily.encode`.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text ("Quantum circuits and LOCC",
  "State transformations with QC and LOCC").
-/

@[expose] public section

open Matrix ManyBody
open scoped BigOperators

namespace QuantumCircuit

section UniformNormalForm

/-- A sum over `Fin r'` whose terms vanish beyond `r ≤ r'` is the sum over `Fin r`. -/
private theorem sum_fin_of_eq_zero {A : Type*} [AddCommMonoid A] {r r' : ℕ} (hr : r ≤ r')
    (f : Fin r → A) (g : Fin r' → A) (hf : ∀ j, g (Fin.castLE hr j) = f j)
    (h0 : ∀ i : Fin r', ¬ i.val < r → g i = 0) : ∑ i, g i = ∑ j, f j := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.map (Fin.castLEEmb hr)) (Finset.subset_univ _),
    Finset.sum_map]
  · exact Finset.sum_congr rfl fun j _ ↦ hf j
  · exact fun i _ hi ↦ h0 i fun hlt ↦ hi (Finset.mem_map.mpr
      ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

/-- A list of operators continued by `0`. -/
private def padOp {α β : Type} {r r' : ℕ} (K : Fin r → Matrix β α ℂ) :
    Fin r' → Matrix β α ℂ :=
  fun i ↦ if h : i.val < r then K ⟨i.val, h⟩ else 0

private theorem sum_padOp_conjTranspose_mul {α β : Type} [Fintype β] {r r' : ℕ} (hr : r ≤ r')
    (K : Fin r → Matrix β α ℂ) :
    ∑ i : Fin r', (padOp K i)ᴴ * padOp K i = ∑ j : Fin r, (K j)ᴴ * K j :=
  sum_fin_of_eq_zero hr _ _ (fun j ↦ by simp [padOp]) fun i hi ↦ by simp [padOp, hi]

private theorem map_ofOnsite_comp_ofOnsite {S : Type} [Fintype S] [DecidableEq S]
    {Γ : Geometry S} {X Y Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (o₁ : ∀ s, KrausFamily (X s) (Y s)) (o₂ : ∀ s, KrausFamily (Y s) (Z s)) :
    (Circuit.ofLayer (Layer.ofOnsite (Γ := Γ) (G := KrausGate) o₂)).map KrausGate.ev ∘ₗ
        (Circuit.ofLayer (Layer.ofOnsite (Γ := Γ) (G := KrausGate) o₁)).map KrausGate.ev =
      (Circuit.ofLayer (Layer.ofOnsite (Γ := Γ) (G := KrausGate) fun s ↦
        ⟨(o₂ s).Index × (o₁ s).Index, fun p ↦ (o₂ s).op p.1 * (o₁ s).op p.2⟩)).map
        KrausGate.ev := by
  refine linearMap_ext_piKronecker _ _ fun M ↦ ?_
  simp only [LinearMap.comp_apply, Circuit.map_ofLayer_ofOnsite_piKronecker]
  congr 1; funext s
  simp only [KrausFamily.map_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [conjTranspose_mul, Matrix.mul_assoc]

private theorem krausComp_isTP {α β γ : Type} [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ]
    (K₁ : KrausFamily α β) (K₂ : KrausFamily β γ) (h₁ : K₁.IsTP) (h₂ : K₂.IsTP) :
    (⟨K₂.Index × K₁.Index, fun p ↦ K₂.op p.1 * K₁.op p.2⟩ : KrausFamily α γ).IsTP := by
  classical
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect, Fintype.sum_prod_type_right]
  calc ∑ j : K₁.Index, ∑ i : K₂.Index, (K₂.op i * K₁.op j)ᴴ * (K₂.op i * K₁.op j)
      = ∑ j : K₁.Index, (K₁.op j)ᴴ * (∑ i : K₂.Index, (K₂.op i)ᴴ * K₂.op i) * K₁.op j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = ∑ j : K₁.Index, (K₁.op j)ᴴ * K₁.op j := by
        rw [show (∑ i : K₂.Index, (K₂.op i)ᴴ * K₂.op i) = 1 from
          KrausFamily.isTP_iff_effect_eq_one.mp h₂]
        simp
    _ = 1 := KrausFamily.isTP_iff_effect_eq_one.mp h₁

private theorem map_ofOnsite_reindex_index {S : Type} [Fintype S] [DecidableEq S]
    {Γ : Geometry S} {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (o : ∀ s, KrausFamily (X s) (Y s)) (e : ∀ s, (o s).Index ≃ Fin (Fintype.card (o s).Index)) :
    (Circuit.ofLayer (Layer.ofOnsite (Γ := Γ) (G := KrausGate) o)).map KrausGate.ev =
      (Circuit.ofLayer (Layer.ofOnsite (Γ := Γ) (G := KrausGate) fun s ↦
        ⟨Fin (Fintype.card (o s).Index), fun i ↦ (o s).op ((e s).symm i)⟩)).map KrausGate.ev := by
  refine linearMap_ext_piKronecker _ _ fun M ↦ ?_
  simp only [Circuit.map_ofLayer_ofOnsite_piKronecker]
  congr 1; funext s
  simp only [KrausFamily.map_apply]
  exact Fintype.sum_equiv (e s) _ _ fun i ↦ by rw [(e s).symm_apply_apply]

/-- **Uniform-rank normal form for fixed-order sequential classical control on `Qudits (Fin N) B`.**
Every internal branch at site `s₀` has uniform Kraus rank `R_m s₀` and every leaf applies an onsite
trace-preserving layer of uniform Kraus rank `R_l s` at each site `s`. -/
inductive IsUniformNormalControl (N B : ℕ) (Z : Fin N → Type)
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] (R_m R_l : Fin N → ℕ) :
    List (Fin N) →
    (Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
      Matrix (Config Z) (Config Z) ℂ) → Prop
  | nil (o : ∀ s, Fin (R_l s) → Matrix (Z s) (Fin B) ℂ)
      (ho : ∀ s, ∑ r, (o s r)ᴴ * o s r = 1) :
      IsUniformNormalControl N B Z R_m R_l []
        ((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
          fun s ↦ ⟨Fin (R_l s), o s⟩)).map KrausGate.ev)
  | cons (s₀ : Fin N) (rest : List (Fin N)) (hs₀ : s₀ ∉ rest) (hrest : rest.Nodup)
      (M : Fin (R_m s₀) → Matrix (Fin B) (Fin B) ℂ) (hM : ∑ r, (M r)ᴴ * M r = 1)
      (Ψ : Fin (R_m s₀) →
        Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
        Matrix (Config Z) (Config Z) ℂ)
      (hΨ : ∀ r, IsUniformNormalControl N B Z R_m R_l rest (Ψ r)) :
      IsUniformNormalControl N B Z R_m R_l (s₀ :: rest)
        (∑ r, Ψ r ∘ₗ singleKrausMap (placeSingleSite s₀ (M r)))

/-- The ranks of a uniform normal form may be increased, at the sites still to be measured and at
the leaves, by adding zero operators. -/
private theorem IsUniformNormalControl.mono {N B : ℕ} [NeZero B] {Z : Fin N → Type}
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] {R_m R_m' R_l R_l' : Fin N → ℕ}
    {order : List (Fin N)}
    {Φ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
      Matrix (Config Z) (Config Z) ℂ}
    (h : IsUniformNormalControl N B Z R_m R_l order Φ)
    (hm : ∀ s ∈ order, R_m s ≤ R_m' s) (hl : ∀ s, R_l s ≤ R_l' s) :
    IsUniformNormalControl N B Z R_m' R_l' order Φ := by
  induction h with
  | nil o ho =>
    have hmap : (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
          fun s ↦ ⟨Fin (R_l s), o s⟩)).map KrausGate.ev =
        (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
          fun s ↦ ⟨Fin (R_l' s), padOp (o s)⟩)).map KrausGate.ev := by
      refine linearMap_ext_piKronecker _ _ fun M ↦ ?_
      simp only [Circuit.map_ofLayer_ofOnsite_piKronecker]; congr 1; funext s
      exact (sum_fin_of_eq_zero (hl s) _ _ (fun j ↦ by simp [padOp])
        fun i hi ↦ by simp [padOp, hi]).symm
    rw [hmap]
    exact .nil (fun s ↦ padOp (o s)) fun s ↦ (sum_padOp_conjTranspose_mul (hl s) _).trans (ho s)
  | cons s₀ rest hs₀ hrest M hM Ψ _ ih =>
    have hs := hm s₀ List.mem_cons_self
    replace ih := fun r ↦ ih r fun s h ↦ hm s (List.mem_cons_of_mem _ h)
    obtain ⟨r₀⟩ := (KrausFamily.isTP_iff_effect_eq_one.mpr hM :
      (⟨Fin (R_m s₀), M⟩ : KrausFamily (Fin B) (Fin B)).IsTP).nonempty_index
    let Ψ' : Fin (R_m' s₀) → _ := fun i ↦ if hlt : i.val < R_m s₀ then Ψ ⟨i.val, hlt⟩ else Ψ r₀
    have hsum : (∑ i : Fin (R_m' s₀), Ψ' i ∘ₗ
          singleKrausMap (placeSingleSite (X := Qudits (Fin N) B) s₀ (padOp M i))) =
        ∑ r : Fin (R_m s₀), Ψ r ∘ₗ singleKrausMap (placeSingleSite s₀ (M r)) := by
      refine sum_fin_of_eq_zero hs _ _ (fun j ↦ by simp [Ψ', padOp]) fun i hi ↦ ?_
      have hzero : placeSingleSite (X := Qudits (Fin N) B) s₀ (padOp M i) = 0 := by
        ext y x; rw [placeSingleSite, piKronecker_apply, Matrix.zero_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [padOp, hi])
      ext1 ρ; simp [hzero, singleKrausMap_apply]
    rw [← hsum]
    refine .cons s₀ rest hs₀ hrest (padOp M)
      ((sum_padOp_conjTranspose_mul hs _).trans hM) Ψ' fun i ↦ ?_
    dsimp only [Ψ']; split_ifs with hlt
    exacts [ih ⟨i.val, hlt⟩, ih r₀]

/-- `Φ` has a uniform normal form with some positive ranks. -/
private def HasUniformNormalControl (N B : ℕ) (Z : Fin N → Type)
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] (order : List (Fin N))
    (Φ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
      Matrix (Config Z) (Config Z) ℂ) : Prop :=
  ∃ R_m R_l : Fin N → ℕ, (∀ s, 0 < R_m s) ∧ (∀ s, 0 < R_l s) ∧
    IsUniformNormalControl N B Z R_m R_l order Φ

/-- An instrument at one site followed by maps with uniform normal forms has a uniform normal form:
its rank at the measured site is the number of outcomes, and the other ranks are the maxima over
the outcomes. -/
private theorem HasUniformNormalControl.instrument {N B : ℕ} [NeZero B] {Z : Fin N → Type}
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] {s₀ : Fin N} {rest : List (Fin N)}
    (hs₀ : s₀ ∉ rest) (hrest : rest.Nodup) {K : KrausFamily (Fin B) (Fin B)} (hK : K.IsTP)
    {Ψ : K.Index → Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
      Matrix (Config Z) (Config Z) ℂ}
    (hΨ : ∀ i, HasUniformNormalControl N B Z rest (Ψ i)) :
    HasUniformNormalControl N B Z (s₀ :: rest)
      (∑ i, Ψ i ∘ₗ singleKrausMap (placeSingleSite s₀ (K.op i))) := by
  choose R_m R_l hm hl h using hΨ
  have ⟨i₀⟩ := hK.nonempty_index
  have hle (R : K.Index → Fin N → ℕ) (i s) : R i s ≤ Finset.univ.sup fun i ↦ R i s :=
    Finset.le_sup (f := fun i ↦ R i s) (Finset.mem_univ i)
  let R' : Fin N → ℕ := fun s ↦
    if s = s₀ then Fintype.card K.Index else Finset.univ.sup fun i ↦ R_m i s
  let e : K.Index ≃ Fin (R' s₀) :=
    (Fintype.equivFin _).trans (finCongr (ite_eq_left rfl).symm)
  refine ⟨R', fun s ↦ Finset.univ.sup fun i ↦ R_l i s, fun s ↦ ?_,
    fun s ↦ (hl i₀ s).trans_le (hle R_l i₀ s), ?_⟩
  · dsimp only [R']; split_ifs
    exacts [Fintype.card_pos_iff.mpr ⟨i₀⟩, (hm i₀ s).trans_le (hle R_m i₀ s)]
  · rw [← e.symm.sum_comp]
    refine .cons s₀ rest hs₀ hrest (fun j ↦ K.op (e.symm j))
      ((e.symm.sum_comp fun i ↦ (K.op i)ᴴ * K.op i).trans hK) (fun j ↦ Ψ (e.symm j)) fun j ↦
      (h (e.symm j)).mono (fun s hs ↦ ?_) (hle R_l _)
    dsimp only [R']; rw [ite_eq_right fun h : s = s₀ ↦ hs₀ (h ▸ hs)]
    exact hle R_m _ s

/-- An onsite channel has a uniform normal form along every list of distinct sites: measure the
trivial instrument at each of them. -/
private theorem HasUniformNormalControl.of_onsite {N B : ℕ} [NeZero B] {Z : Fin N → Type}
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] {order : List (Fin N)} (hnd : order.Nodup)
    (o : ∀ s, KrausFamily (Fin B) (Z s)) (ho : ∀ s, (o s).IsTP) :
    HasUniformNormalControl N B Z order
      ((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
        KrausGate.ev) := by
  induction order with
  | nil =>
    refine ⟨fun _ ↦ 1, fun s ↦ Fintype.card (o s).Index, fun _ ↦ Nat.one_pos,
      fun s ↦ Fintype.card_pos_iff.mpr (ho s).nonempty_index, ?_⟩
    rw [map_ofOnsite_reindex_index o fun s ↦ Fintype.equivFin (o s).Index]
    exact .nil _ fun s ↦ ((Fintype.equivFin (o s).Index).symm.sum_comp
      fun i ↦ ((o s).op i)ᴴ * (o s).op i).trans (ho s)
  | cons s₀ rest ih =>
    rw [List.nodup_cons] at hnd
    have h := HasUniformNormalControl.instrument hnd.1 hnd.2
      (KrausFamily.isUnitary_single (one_mem (unitaryGroup (Fin B) ℂ))).isTP fun _ ↦ ih hnd.2
    have hps : placeSingleSite (X := Qudits (Fin N) B) s₀ (1 : Matrix (Fin B) (Fin B) ℂ) = 1 := by
      rw [placeSingleSite, ← piKronecker_one]
      congr 1; funext s; by_cases h : s = s₀ <;> simp [h]
    convert h using 1
    refine Eq.trans ?_ (Fintype.sum_unique (ι := Unit) _).symm
    ext1 ρ
    simp [KrausFamily.single, hps, singleKrausMap_apply]

/-- An onsite channel before an operator at `s₀`: its Kraus operators at `s₀` are absorbed into the
operator, and its factors at the other sites are applied afterwards. -/
private theorem singleKrausMap_placeSingleSite_comp_ofOnsite {N B : ℕ}
    (s₀ : Fin N) (M : Matrix (Fin B) (Fin B) ℂ) (o : Fin N → KrausFamily (Fin B) (Fin B)) :
    singleKrausMap (placeSingleSite s₀ M) ∘ₗ
        (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
          KrausGate.ev =
      ∑ k : (o s₀).Index, (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
          fun s ↦ if s = s₀ then KrausFamily.single 1 else o s)).map KrausGate.ev ∘ₗ
        singleKrausMap (placeSingleSite s₀ (M * (o s₀).op k)) := by
  have hps (X : Matrix (Fin B) (Fin B) ℂ) : placeSingleSite (X := Qudits (Fin N) B) s₀ X =
      piKronecker fun s ↦ if s = s₀ then X else 1 := by
    rw [placeSingleSite]; congr 1; funext s; by_cases h : s = s₀ <;> simp [h]
  refine linearMap_ext_piKronecker _ _ fun A ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, Circuit.map_ofLayer_ofOnsite_piKronecker,
    singleKrausMap_apply, hps, conjTranspose_piKronecker, piKronecker_mul]
  ext y x
  simp only [piKronecker_apply, Matrix.sum_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀)]
  simp only [↓reduceIte, KrausFamily.map_single]
  rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  · simp [Matrix.mul_assoc]
  · exact Finset.prod_congr rfl fun s hs ↦ by simp [(Finset.mem_erase.mp hs).1]

/-- Uniform normal forms are preserved by an onsite channel applied first. -/
private theorem HasUniformNormalControl.comp_onsite {N B : ℕ} [NeZero B] {Z : Fin N → Type}
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] {order : List (Fin N)}
    {Φ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
      Matrix (Config Z) (Config Z) ℂ}
    (h : HasUniformNormalControl N B Z order Φ)
    {o : Fin N → KrausFamily (Fin B) (Fin B)} (ho : ∀ s, (o s).IsTP) :
    HasUniformNormalControl N B Z order
      (Φ ∘ₗ (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
        KrausGate.ev) := by
  obtain ⟨R_m, R_l, -, -, h⟩ := h
  induction h generalizing o with
  | nil o_l ho_l =>
    rw [map_ofOnsite_comp_ofOnsite]
    exact .of_onsite List.nodup_nil _ fun s ↦ krausComp_isTP (o s) ⟨Fin (R_l s), o_l s⟩ (ho s)
      (KrausFamily.isTP_iff_effect_eq_one.mpr (ho_l s))
  | cons s₀ rest hs₀ hrest M hM Ψ _ ih =>
    have h := HasUniformNormalControl.instrument hs₀ hrest
      (krausComp_isTP (o s₀) ⟨Fin (R_m s₀), M⟩ (ho s₀) (KrausFamily.isTP_iff_effect_eq_one.mpr hM))
      fun p ↦ ih p.1 (o := fun s ↦ if s = s₀ then KrausFamily.single 1 else o s) fun s ↦ by
        split_ifs
        exacts [(KrausFamily.isUnitary_single (one_mem _)).isTP, ho s]
    convert h using 1
    ext1 ρ
    have hr r := LinearMap.congr_fun (singleKrausMap_placeSingleSite_comp_ofOnsite s₀ (M r) o) ρ
    simp only [LinearMap.comp_apply, LinearMap.sum_apply] at hr ⊢
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hr, map_sum]

/-- **Uniform normal form theorem:** every fixed-order bounded sequential classical-control map on
`Geometry.ring N` extends (along any sitewise embeddings `eX : ∀ s, X s ↪ Fin B`) to a uniform-rank
normal-form control map on `Qudits (Fin N) B`. -/
theorem IsOrderedBoundedSequentialControl.exists_uniformNormalControl
    {N B : ℕ} [NeZero B] {X Z : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {order : List (Fin N)}
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsOrderedBoundedSequentialControl N B order Φ)
    (eX : ∀ s, X s ↪ Fin B) :
    ∃ (R_m R_l : Fin N → ℕ) (Φ' : Matrix (Config (Qudits (Fin N) B))
        (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ),
      (∀ s, 0 < R_m s) ∧ (∀ s, 0 < R_l s) ∧
      IsUniformNormalControl N B Z R_m R_l order Φ' ∧
      Φ' ∘ₗ (encodeCircuit (Geometry.ring N) eX).map KrausGate.ev = Φ := by
  suffices h : ∃ Φ', HasUniformNormalControl N B Z order Φ' ∧
      Φ' ∘ₗ (encodeCircuit (Geometry.ring N) eX).map KrausGate.ev = Φ by
    obtain ⟨Φ', ⟨R_m, R_l, hm, hl, hΦ'⟩, h⟩ := h
    exact ⟨R_m, R_l, Φ', hm, hl, hΦ', h⟩
  induction h with
  | @done _ X' _ _ hnd hX =>
    have : ∀ s, Nonempty (X' s) := fun s ↦ (Nat.card_pos_iff.mp (hX s).1).1
    refine ⟨_, .of_onsite hnd (fun s ↦ KrausFamily.decode (eX s) (Classical.arbitrary _))
      fun s ↦ KrausFamily.isTP_decode _ _, linearMap_ext_piKronecker _ _ fun M ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, encodeCircuit,
      Circuit.map_ofLayer_ofOnsite_piKronecker, KrausFamily.map_decode_map_embed]
  | @onsite _ X' Y' _ _ _ _ _ _ _ o ho hX hY _ _ ih =>
    let eY : ∀ s, Y' s ↪ Fin B := fun s ↦ Classical.choice (Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact (hY s).2))
    obtain ⟨Ψ', hΨ', hΨ'eq⟩ := ih eY
    refine ⟨_, hΨ'.comp_onsite fun s ↦ (ho s).encode (eX s) (eY s) 0, ?_⟩
    rw [← hΨ'eq, LinearMap.comp_assoc, LinearMap.comp_assoc]
    refine congrArg (Ψ' ∘ₗ ·) (linearMap_ext_piKronecker _ _ fun A ↦ ?_)
    simp only [LinearMap.comp_apply, encodeCircuit, Circuit.map_ofLayer_ofOnsite_piKronecker,
      KrausFamily.map_encode_map_embed]
  | @measure X' _ _ _ _ _ s₀ rest hs₀ hrest M hM hX Ψ _ ih =>
    have : ∀ s, Nonempty (X' s) := fun s ↦ (Nat.card_pos_iff.mp (hX s).1).1
    have ⟨m₀⟩ := hM.nonempty_index
    choose Ψ' hΨ' heq using fun m ↦ ih m eX
    let K := M.encode (eX s₀) (eX s₀) 0
    let Ψe : K.Index → _ := Sum.elim Ψ' fun _ ↦ Ψ' m₀
    refine ⟨_, .instrument (K := K) (Ψ := Ψe) hs₀ hrest (hM.encode _ _ _) ?_, ?_⟩
    · rintro (m | _)
      exacts [hΨ' m, hΨ' m₀]
    exact (sum_comp_encode_comp_map_encodeCircuit eX s₀ M 0 Ψe).trans
      (Finset.sum_congr rfl fun m _ ↦ by rw [← heq m]; rfl)

end UniformNormalForm

end QuantumCircuit
