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

1. **Left-inverse decoding Kraus families (`decFamily`):** for any embedding `e : α ↪ β` with a
   basepoint `a₀ : α`, constructs a trace-preserving Kraus family `β → α` inverting
   `KrausFamily.embed e` (`decFamily_isTP`, `decFamily_map_embed`).
2. **Uniform-rank normal form (`IsUniformNormalControl`):** absorbs pre-measurement onsite channels
   into single-site instruments and commutes off-site onsite channels to the leaves, padding Kraus
   ranks uniformly per site across all branches
   (`IsOrderedBoundedSequentialControl.exists_uniformNormalControl`).

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text ("Quantum circuits and LOCC",
  "State transformations with QC and LOCC").
-/

@[expose] public section

open Matrix ManyBody
open scoped BigOperators

namespace QuantumCircuit

section UniformNormalForm

private theorem basisInclusion_proj_add_compl {α β : Type} [Fintype α] [DecidableEq β]
    (e : α ↪ β) :
    basisInclusion e * (basisInclusion e)ᴴ +
        Matrix.diagonal (fun b : β ↦ if b ∈ Set.range e then (0 : ℂ) else 1) = 1 := by
  ext b b'
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, basisInclusion,
    submatrix_apply, id_eq, Matrix.one_apply, Matrix.diagonal_apply]
  have h1 : (∑ x : α, (if b = e x then (1 : ℂ) else 0) * star (if b' = e x then (1 : ℂ) else 0)) =
      if b = b' ∧ b ∈ Set.range e then 1 else 0 := by
    by_cases hr : b ∈ Set.range e
    · obtain ⟨x₀, rfl⟩ := hr
      rw [Finset.sum_eq_single x₀]
      · by_cases hbb : e x₀ = b'
        · subst hbb; simp
        · simp [hbb, Ne.symm hbb]
      · intro x _ hx; simp [e.injective.ne hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right fun h ↦ hr h.2]
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [ite_eq_right fun h ↦ hr ⟨x, h.symm⟩, zero_mul]
  rw [h1]
  by_cases hbb : b = b'
  · subst hbb; by_cases hr : b ∈ Set.range e <;> simp [hr]
  · simp [hbb]

/-- Kraus operators of the left-inverse decoding family for an embedding `e : α ↪ β`. -/
noncomputable def decOp {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (a₀ : α) : Option β → Matrix α β ℂ
  | none => (basisInclusion e)ᴴ
  | some b => open scoped Classical in if b ∈ Set.range e then 0 else Matrix.single a₀ b 1

/-- Trace-preserving Kraus family `β → α` inverting `KrausFamily.embed e`. -/
noncomputable def decFamily {α β : Type} [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (a₀ : α) : KrausFamily β α :=
  ⟨Option β, decOp e a₀⟩

theorem decFamily_isTP {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (a₀ : α) : (decFamily e a₀).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ i : Option β, (decOp e a₀ i)ᴴ * decOp e a₀ i = 1
  rw [Fintype.sum_option]
  have hsum : (∑ c : β, (decOp e a₀ (some c))ᴴ * decOp e a₀ (some c)) =
      Matrix.diagonal (fun b : β ↦ if b ∈ Set.range e then (0 : ℂ) else 1) := by
    ext b b'
    simp only [decOp, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single b]
    · by_cases hr : b ∈ Set.range e
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        rw [Finset.sum_eq_single a₀]
        · by_cases hbb : b = b' <;> simp [hbb]
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hr : c ∈ Set.range e
      · simp [hr]
      · simp [hr, hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]; simpa only [decOp, conjTranspose_conjTranspose] using basisInclusion_proj_add_compl e

theorem decFamily_map_embed {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (a₀ : α) (ρ : Matrix α α ℂ) :
    (decFamily e a₀).map ((KrausFamily.embed e).map ρ) = ρ := by
  rw [KrausFamily.map_embed_apply, KrausFamily.map_apply]
  change ∑ i : Option β, decOp e a₀ i * (basisInclusion e * ρ * (basisInclusion e)ᴴ) *
      (decOp e a₀ i)ᴴ = ρ
  rw [Fintype.sum_option]
  have h0 : decOp e a₀ none * (basisInclusion e * ρ * (basisInclusion e)ᴴ) *
      (decOp e a₀ none)ᴴ = ρ := by
    simp only [decOp, conjTranspose_conjTranspose]
    calc (basisInclusion e)ᴴ * (basisInclusion e * ρ * (basisInclusion e)ᴴ) * basisInclusion e
        = ((basisInclusion e)ᴴ * basisInclusion e) * ρ *
            ((basisInclusion e)ᴴ * basisInclusion e) := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [basisInclusion_isIsometry, Matrix.one_mul, Matrix.mul_one]
  have hs : ∀ b : β, decOp e a₀ (some b) * basisInclusion e = 0 := fun b ↦ by
    by_cases hr : b ∈ Set.range e
    · simp [decOp, hr]
    · simp only [decOp, hr, ↓reduceIte]; ext a a'
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun c _ ↦ by
        by_cases hcb : c = b
        · subst hcb
          have hne : c ≠ e a' := fun h ↦ hr ⟨a', h.symm⟩
          simp [basisInclusion, hne]
        · simp [Ne.symm hcb]
  rw [h0, Finset.sum_eq_zero, add_zero]
  intro b _; simp only [← Matrix.mul_assoc, hs b, Matrix.zero_mul]

private def padOp {α β : Type} {r r' : ℕ} (K : Fin r → Matrix β α ℂ) :
    Fin r' → Matrix β α ℂ :=
  fun i ↦ if h : i.val < r then K ⟨i.val, h⟩ else 0

private theorem sum_padOp_conjTranspose_mul {α β : Type} [Fintype β] {r r' : ℕ} (hr : r ≤ r')
    (K : Fin r → Matrix β α ℂ) :
    ∑ i : Fin r', (padOp K i)ᴴ * padOp K i = ∑ j : Fin r, (K j)ᴴ * K j := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.map (Fin.castLEEmb hr)) (Finset.subset_univ _)]
  · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by simp [padOp, j.isLt]
  · intro i _ hi
    have hge : ¬ i.val < r := fun hlt ↦ hi (Finset.mem_map.mpr
      ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [padOp, hge]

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
inductive IsUniformNormalControl (N B : ℕ) [NeZero B] (Z : Fin N → Type)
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

private theorem IsUniformNormalControl.congr_ranks {N B : ℕ} [NeZero B] {Z : Fin N → Type}
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] {R_m R_m' R_l : Fin N → ℕ}
    {order : List (Fin N)}
    {Φ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
      Matrix (Config Z) (Config Z) ℂ}
    (h : IsUniformNormalControl N B Z R_m R_l order Φ)
    (heq : ∀ s ∈ order, R_m s = R_m' s) :
    IsUniformNormalControl N B Z R_m' R_l order Φ := by
  induction h with
  | nil o ho => exact .nil o ho
  | cons s₀ rest hs₀ hrest M hM Ψ _ ih =>
    have hs : R_m s₀ = R_m' s₀ := heq s₀ List.mem_cons_self
    have hih : ∀ r, IsUniformNormalControl N B Z R_m' R_l rest (Ψ r) :=
      fun r ↦ ih r fun s hs' ↦ heq s (List.mem_cons_of_mem _ hs')
    let e : Fin (R_m' s₀) ≃ Fin (R_m s₀) := finCongr hs.symm
    have hsum : (∑ r : Fin (R_m s₀), Ψ r ∘ₗ singleKrausMap (placeSingleSite s₀ (M r))) =
        ∑ r : Fin (R_m' s₀), Ψ (e r) ∘ₗ singleKrausMap (placeSingleSite s₀ (M (e r))) :=
      (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    rw [hsum]
    exact .cons s₀ rest hs₀ hrest (fun r ↦ M (e r))
      ((Fintype.sum_equiv e _ _ fun _ ↦ rfl).trans hM) _ fun r ↦ hih (e r)

private theorem IsUniformNormalControl.mono {N B : ℕ} [NeZero B] {Z : Fin N → Type}
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] {R_m R_m' R_l R_l' : Fin N → ℕ}
    {order : List (Fin N)}
    {Φ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
      Matrix (Config Z) (Config Z) ℂ}
    (h : IsUniformNormalControl N B Z R_m R_l order Φ)
    (hm : ∀ s, R_m s ≤ R_m' s) (hl : ∀ s, R_l s ≤ R_l' s) :
    IsUniformNormalControl N B Z R_m' R_l' order Φ := by
  induction h with
  | nil o ho =>
    have hmap : (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
          fun s ↦ ⟨Fin (R_l s), o s⟩)).map KrausGate.ev =
        (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
          fun s ↦ ⟨Fin (R_l' s), padOp (o s)⟩)).map KrausGate.ev := by
      refine linearMap_ext_piKronecker _ _ fun M ↦ ?_
      simp only [Circuit.map_ofLayer_ofOnsite_piKronecker]; congr 1; funext s
      simp only [KrausFamily.map_apply]
      rw [← Finset.sum_subset (s₁ := Finset.univ.map (Fin.castLEEmb (hl s))) (Finset.subset_univ _)]
      · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by simp [padOp, j.isLt]
      · intro i _ hi
        have hge : ¬ i.val < R_l s := fun hlt ↦ hi (Finset.mem_map.mpr
          ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [padOp, hge]
    rw [hmap]
    exact .nil (fun s ↦ padOp (o s)) fun s ↦ (sum_padOp_conjTranspose_mul (hl s) _).trans (ho s)
  | cons s₀ rest hs₀ hrest M hM Ψ _ ih =>
    have hpos : 0 < R_m s₀ := by
      by_contra h0; push Not at h0
      have hzero : R_m s₀ = 0 := Nat.eq_zero_of_le_zero h0
      have h10 : (1 : Matrix (Fin B) (Fin B) ℂ) 0 0 = 0 := by rw [← hM]; simp [hzero]
      simp at h10
    let r₀ : Fin (R_m s₀) := ⟨0, hpos⟩
    let Ψ' : Fin (R_m' s₀) → _ := fun i ↦ if hlt : i.val < R_m s₀ then Ψ ⟨i.val, hlt⟩ else Ψ r₀
    have hsum : (∑ r : Fin (R_m s₀), Ψ r ∘ₗ singleKrausMap (placeSingleSite s₀ (M r))) =
        ∑ i : Fin (R_m' s₀), Ψ' i ∘ₗ
          singleKrausMap (placeSingleSite (X := Qudits (Fin N) B) s₀ (padOp M i)) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.map (Fin.castLEEmb (hm s₀)))
        (Finset.subset_univ _)]
      · rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Ψ', padOp, j.isLt]
      · intro i _ hi
        have hge : ¬ i.val < R_m s₀ := fun hlt ↦ hi (Finset.mem_map.mpr
          ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hzero : placeSingleSite (X := Qudits (Fin N) B) s₀
            (padOp (r' := R_m' s₀) M i) = 0 := by
          ext y x; rw [placeSingleSite, piKronecker_apply, Matrix.zero_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [padOp, hge])
        ext1 ρ; simp [hzero, singleKrausMap_apply]
    rw [hsum]
    refine .cons s₀ rest hs₀ hrest (padOp M)
      ((sum_padOp_conjTranspose_mul (hm s₀) _).trans hM) Ψ' fun i ↦ ?_
    dsimp only [Ψ']; split_ifs with hlt
    · exact ih ⟨i.val, hlt⟩
    · exact ih r₀

private theorem IsUniformNormalControl.of_onsite {N B : ℕ} [NeZero B] {Z : Fin N → Type}
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] {order : List (Fin N)} (hnd : order.Nodup)
    (o : ∀ s, KrausFamily (Fin B) (Z s)) (ho : ∀ s, (o s).IsTP) :
    ∃ (R_m R_l : Fin N → ℕ), (∀ s, 0 < R_m s) ∧ (∀ s, 0 < R_l s) ∧
      IsUniformNormalControl N B Z R_m R_l order
        ((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
          KrausGate.ev) := by
  induction order with
  | nil =>
    refine ⟨fun _ ↦ 1, fun s ↦ Fintype.card (o s).Index, fun _ ↦ Nat.one_pos, fun s ↦ ?_, ?_⟩
    · obtain ⟨i₀⟩ := (ho s).nonempty_index; exact Fintype.card_pos_iff.mpr ⟨i₀⟩
    · let e := fun s ↦ Fintype.equivFin (o s).Index
      rw [map_ofOnsite_reindex_index o e]
      refine .nil _ fun s ↦ ?_
      exact (Fintype.sum_equiv (e s).symm _ _ fun _ ↦ rfl).trans
        (KrausFamily.isTP_iff_effect_eq_one.mp (ho s))
  | cons s₀ rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨R_m, R_l, hRm, hRl, hrest⟩ := ih hnd.2
    let Rm' : Fin N → ℕ := fun s ↦ if s = s₀ then 1 else R_m s
    refine ⟨Rm', R_l, fun s ↦ by dsimp only [Rm']; by_cases h : s = s₀ <;> simp [h, hRm s],
      hRl, ?_⟩
    have hcongr : IsUniformNormalControl N B Z Rm' R_l rest
        ((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
          KrausGate.ev) :=
      hrest.congr_ranks fun s hs ↦ by
        dsimp only [Rm']; rw [ite_eq_right fun h : s = s₀ ↦ hnd.1 (h ▸ hs)]
    have hcard : Rm' s₀ = 1 := ite_eq_left rfl
    have hcons := IsUniformNormalControl.cons s₀ rest hnd.1 hnd.2
      (R_m := Rm') (fun _ ↦ 1) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard, one_smul]
        simp)
      (fun _ ↦ (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
        KrausGate.ev) (fun _ ↦ hcongr)
    convert hcons using 1
    have hps1 : placeSingleSite (X := Qudits (Fin N) B) s₀ (1 : Matrix (Fin B) (Fin B) ℂ) = 1 := by
      rw [placeSingleSite, ← piKronecker_one]
      congr 1; funext s; by_cases h : s = s₀ <;> simp [h]
    ext1 ρ
    simp only [LinearMap.comp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard,
      one_smul, hps1, singleKrausMap_apply, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

private theorem singleKrausMap_placeSingleSite_comp_ofOnsite_off {N B : ℕ}
    (s₀ : Fin N) (M : Matrix (Fin B) (Fin B) ℂ) (o : Fin N → KrausFamily (Fin B) (Fin B))
    (ho : ∀ s, s = s₀ → o s = KrausFamily.single 1) :
    singleKrausMap (placeSingleSite s₀ M) ∘ₗ
        (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
          KrausGate.ev =
      (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
        KrausGate.ev ∘ₗ singleKrausMap (placeSingleSite s₀ M) := by
  have hps : placeSingleSite (X := Qudits (Fin N) B) s₀ M =
      piKronecker fun s ↦ if s = s₀ then M else 1 := by
    rw [placeSingleSite]; congr 1; funext s; by_cases h : s = s₀ <;> simp [h]
  refine linearMap_ext_piKronecker _ _ fun A ↦ ?_
  simp only [LinearMap.comp_apply, Circuit.map_ofLayer_ofOnsite_piKronecker, singleKrausMap_apply,
    hps, conjTranspose_piKronecker, piKronecker_mul]
  congr 1; funext s; by_cases h : s = s₀
  · subst h; rw [ho s rfl]; simp [KrausFamily.map_single]
  · simp [h]

private theorem singleKrausMap_placeSingleSite_comp_ofOnsite_at {N B : ℕ}
    (s₀ : Fin N) (M : Matrix (Fin B) (Fin B) ℂ) (K : KrausFamily (Fin B) (Fin B)) :
    singleKrausMap (placeSingleSite s₀ M) ∘ₗ
        (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
          fun s ↦ if s = s₀ then K else KrausFamily.single 1)).map KrausGate.ev =
      ∑ k : K.Index, singleKrausMap (placeSingleSite s₀ (M * K.op k)) := by
  have hps : ∀ X : Matrix (Fin B) (Fin B) ℂ,
      placeSingleSite (X := Qudits (Fin N) B) s₀ X =
        piKronecker fun s ↦ if s = s₀ then X else 1 := fun X ↦ by
    rw [placeSingleSite]; congr 1; funext s; by_cases h : s = s₀ <;> simp [h]
  refine linearMap_ext_piKronecker _ _ fun A ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, Circuit.map_ofLayer_ofOnsite_piKronecker,
    singleKrausMap_apply, hps, conjTranspose_piKronecker, piKronecker_mul]
  ext y x
  simp only [piKronecker_apply, Matrix.sum_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀)]
  simp only [↓reduceIte]
  rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀)]
  simp only [↓reduceIte, conjTranspose_mul, Matrix.mul_assoc]
  congr 1
  exact Finset.prod_congr rfl fun s hs ↦ by
    have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
    simp [hne, KrausFamily.map_single]

private theorem IsUniformNormalControl.comp_onsite {N B : ℕ} [NeZero B] {Z : Fin N → Type}
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] {R_m R_l : Fin N → ℕ} {order : List (Fin N)}
    {Φ : Matrix (Config (Qudits (Fin N) B)) (Config (Qudits (Fin N) B)) ℂ →ₗ[ℂ]
      Matrix (Config Z) (Config Z) ℂ}
    (h : IsUniformNormalControl N B Z R_m R_l order Φ)
    (o : Fin N → KrausFamily (Fin B) (Fin B)) (ho : ∀ s, (o s).IsTP) :
    ∃ (R_m' R_l' : Fin N → ℕ), (∀ s, 0 < R_m' s) ∧ (∀ s, 0 < R_l' s) ∧
      IsUniformNormalControl N B Z R_m' R_l' order
        (Φ ∘ₗ (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
          KrausGate.ev) := by
  induction h generalizing o with
  | nil o_l ho_l =>
    let compF : ∀ s, KrausFamily (Fin B) (Z s) :=
      fun s ↦ ⟨Fin (R_l s) × (o s).Index, fun p ↦ o_l s p.1 * (o s).op p.2⟩
    have htp : ∀ s, (compF s).IsTP := fun s ↦
      krausComp_isTP (o s) ⟨Fin (R_l s), o_l s⟩ (ho s)
        (KrausFamily.isTP_iff_effect_eq_one.mpr (ho_l s))
    rw [map_ofOnsite_comp_ofOnsite]
    exact IsUniformNormalControl.of_onsite List.nodup_nil compF htp
  | cons s₀ rest hs₀ hrest M hM Ψ _ ih =>
    let o_at : ∀ s, KrausFamily (Fin B) (Fin B) :=
      fun s ↦ if s = s₀ then o s₀ else KrausFamily.single 1
    let o_off : ∀ s, KrausFamily (Fin B) (Fin B) :=
      fun s ↦ if s = s₀ then KrausFamily.single 1 else o s
    have ho_off : ∀ s, (o_off s).IsTP := fun s ↦ by
      dsimp only [o_off]; split_ifs
      · exact (KrausFamily.isUnitary_single (one_mem _)).isTP
      · exact ho s
    have hsplit : (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
          KrausGate.ev =
        (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o_off)).map
          KrausGate.ev ∘ₗ
        (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o_at)).map
          KrausGate.ev := by
      refine linearMap_ext_piKronecker _ _ fun A ↦ ?_
      simp only [LinearMap.comp_apply, Circuit.map_ofLayer_ofOnsite_piKronecker]
      congr 1; funext s; by_cases h : s = s₀ <;> simp [o_off, o_at, h, KrausFamily.map_single]
    choose Rm_r Rl_r hRm_r hRl_r hΨ_r using fun r ↦ ih r o_off ho_off
    let Rm_sup : Fin N → ℕ := fun s ↦ max 1 (Finset.univ.sup fun r ↦ Rm_r r s)
    let Rl_sup : Fin N → ℕ := fun s ↦ max 1 (Finset.univ.sup fun r ↦ Rl_r r s)
    have hΨ_mono : ∀ r, IsUniformNormalControl N B Z Rm_sup Rl_sup rest
        (Ψ r ∘ₗ (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o_off)).map
          KrausGate.ev) := fun r ↦
      (hΨ_r r).mono (fun s ↦ (Finset.le_sup (f := fun r ↦ Rm_r r s) (Finset.mem_univ r)).trans
        (le_max_right _ _)) (fun s ↦ (Finset.le_sup (f := fun r ↦ Rl_r r s)
        (Finset.mem_univ r)).trans (le_max_right _ _))
    let R₀ := Fintype.card (Fin (R_m s₀) × (o s₀).Index)
    have hR₀ : 0 < R₀ := by
      obtain ⟨r₀⟩ := (KrausFamily.isTP_iff_effect_eq_one.mpr hM :
        (⟨Fin (R_m s₀), M⟩ : KrausFamily (Fin B) (Fin B)).IsTP).nonempty_index
      obtain ⟨k₀⟩ := (ho s₀).nonempty_index
      exact Fintype.card_pos_iff.mpr ⟨(r₀, k₀)⟩
    let Rm' : Fin N → ℕ := fun s ↦ if s = s₀ then R₀ else Rm_sup s
    let e : Fin (R_m s₀) × (o s₀).Index ≃ Fin (Rm' s₀) :=
      (Fintype.equivFin _).trans (finCongr (ite_eq_left rfl).symm)
    have hM' : ∑ i : Fin (Rm' s₀), (M (e.symm i).1 * (o s₀).op (e.symm i).2)ᴴ *
        (M (e.symm i).1 * (o s₀).op (e.symm i).2) = 1 :=
      (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).trans (KrausFamily.isTP_iff_effect_eq_one.mp
        (krausComp_isTP (o s₀) ⟨Fin (R_m s₀), M⟩ (ho s₀)
          (KrausFamily.isTP_iff_effect_eq_one.mpr hM)))
    have hcomp_eq : (∑ r, Ψ r ∘ₗ singleKrausMap (placeSingleSite s₀ (M r))) ∘ₗ
          (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
            KrausGate.ev =
        ∑ i : Fin (Rm' s₀),
          (Ψ (e.symm i).1 ∘ₗ (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N)
            (G := KrausGate) o_off)).map KrausGate.ev) ∘ₗ
          singleKrausMap (placeSingleSite s₀ (M (e.symm i).1 * (o s₀).op (e.symm i).2)) := by
      rw [hsplit]
      have hsc : (∑ r, Ψ r ∘ₗ singleKrausMap (placeSingleSite s₀ (M r))) ∘ₗ
            ((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o_off)).map
                KrausGate.ev ∘ₗ
              (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o_at)).map
                KrausGate.ev) =
          ∑ r, (Ψ r ∘ₗ singleKrausMap (placeSingleSite s₀ (M r))) ∘ₗ
            ((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o_off)).map
                KrausGate.ev ∘ₗ
              (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o_at)).map
                KrausGate.ev) := by
        ext1 ρ; simp [LinearMap.sum_apply]
      rw [hsc]
      calc ∑ r : Fin (R_m s₀),
            (Ψ r ∘ₗ singleKrausMap (placeSingleSite s₀ (M r))) ∘ₗ
              ((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o_off)).map
                  KrausGate.ev ∘ₗ
                (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o_at)).map
                  KrausGate.ev)
          = ∑ r : Fin (R_m s₀),
              (Ψ r ∘ₗ (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
                  o_off)).map KrausGate.ev) ∘ₗ
                (singleKrausMap (placeSingleSite s₀ (M r)) ∘ₗ
                  (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
                    o_at)).map KrausGate.ev) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hcomm := singleKrausMap_placeSingleSite_comp_ofOnsite_off s₀ (M r) o_off
              (fun s hs ↦ by simp [o_off, hs])
            ext1 ρ
            have hc := LinearMap.congr_fun hcomm
              ((Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o_at)).map
                KrausGate.ev ρ)
            simp only [LinearMap.comp_apply] at hc ⊢
            rw [hc]
        _ = ∑ r : Fin (R_m s₀), ∑ k : (o s₀).Index,
              (Ψ r ∘ₗ (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
                  o_off)).map KrausGate.ev) ∘ₗ
                singleKrausMap (placeSingleSite s₀ (M r * (o s₀).op k)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [singleKrausMap_placeSingleSite_comp_ofOnsite_at]
            ext1 ρ; simp [LinearMap.sum_apply, map_sum]
        _ = ∑ p : Fin (R_m s₀) × (o s₀).Index,
              (Ψ p.1 ∘ₗ (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
                  o_off)).map KrausGate.ev) ∘ₗ
                singleKrausMap (placeSingleSite s₀ (M p.1 * (o s₀).op p.2)) :=
            (Fintype.sum_prod_type (fun p : Fin (R_m s₀) × (o s₀).Index ↦
              (Ψ p.1 ∘ₗ (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
                  o_off)).map KrausGate.ev) ∘ₗ
                singleKrausMap (placeSingleSite s₀ (M p.1 * (o s₀).op p.2)))).symm
        _ = _ := Fintype.sum_equiv e _ _ fun p ↦ by rw [e.symm_apply_apply]
    refine ⟨Rm', Rl_sup, fun s ↦ by
        dsimp only [Rm']; by_cases h : s = s₀
        · rw [ite_eq_left h]; exact hR₀
        · rw [ite_eq_right h]; exact lt_of_lt_of_le Nat.one_pos (le_max_left _ _),
      fun s ↦ lt_of_lt_of_le Nat.one_pos (le_max_left _ _), ?_⟩
    rw [hcomp_eq]
    exact .cons s₀ rest hs₀ hrest _ hM' _ fun i ↦
      (hΨ_mono (e.symm i).1).congr_ranks fun s hs ↦ by
        dsimp only [Rm']; rw [ite_eq_right fun h : s = s₀ ↦ hs₀ (h ▸ hs)]

private noncomputable def measurementExtensionOp {B : ℕ} {α : Type} [Fintype α]
    (emb : α ↪ Fin B) (M : KrausFamily α α) : M.Index ⊕ Fin B → Matrix (Fin B) (Fin B) ℂ
  | Sum.inl m => basisInclusion emb * M.op m * (basisInclusion emb)ᴴ
  | Sum.inr b => if b ∈ Set.range emb then 0 else Matrix.single b b 1

private theorem measurement_extension_isTP {B : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (emb : α ↪ Fin B) (M : KrausFamily α α) (hM : M.IsTP) :
    ∑ idx, (measurementExtensionOp emb M idx)ᴴ * measurementExtensionOp emb M idx = 1 := by
  let Mext := measurementExtensionOp emb M
  have hMext_tp : ∑ idx, (Mext idx)ᴴ * Mext idx = 1 := by
    rw [Fintype.sum_sum_type]
    have h1 : (∑ m : M.Index, (Mext (Sum.inl m))ᴴ * Mext (Sum.inl m)) =
        basisInclusion emb * (basisInclusion emb)ᴴ := by
      calc ∑ m : M.Index, (Mext (Sum.inl m))ᴴ * Mext (Sum.inl m)
          = basisInclusion emb * (∑ m : M.Index, (M.op m)ᴴ * M.op m) *
              (basisInclusion emb)ᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp only [Mext, measurementExtensionOp, conjTranspose_mul,
              conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((basisInclusion emb)ᴴ), basisInclusion_isIsometry,
              Matrix.one_mul]
        _ = basisInclusion emb * (basisInclusion emb)ᴴ := by
            rw [show (∑ m : M.Index, (M.op m)ᴴ * M.op m) = 1 from
              KrausFamily.isTP_iff_effect_eq_one.mp hM, Matrix.mul_one]
    have h2 : (∑ c : Fin B, (Mext (Sum.inr c))ᴴ * Mext (Sum.inr c)) =
        Matrix.diagonal (fun b : Fin B ↦ if b ∈ Set.range emb then (0 : ℂ) else 1) := by
      ext b b'
      simp only [Mext, measurementExtensionOp, Matrix.sum_apply, Matrix.mul_apply,
        conjTranspose_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single b]
      · by_cases hr : b ∈ Set.range emb
        · simp [hr]
        · simp only [hr, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · by_cases hbb : b = b' <;> simp [hbb]
          · intro d _ hd; simp [hd.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc; refine Finset.sum_eq_zero fun d _ ↦ ?_
        by_cases hr : c ∈ Set.range emb
        · simp [hr]
        · simp only [hr, ↓reduceIte, Matrix.single_apply]
          by_cases hcd : c = d
          · subst hcd; simp [hc]
          · simp [hcd]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]; exact basisInclusion_proj_add_compl emb
  exact hMext_tp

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
  induction h with
  | @done order' X' _ _ hnd hX =>
    have : ∀ s, Nonempty (X' s) := fun s ↦ (Nat.card_pos_iff.mp (hX s).1).1
    let o : ∀ s, KrausFamily (Fin B) (X' s) := fun s ↦ decFamily (eX s) (Classical.arbitrary _)
    obtain ⟨R_m, R_l, hRm, hRl, hnorm⟩ :=
      IsUniformNormalControl.of_onsite hnd o fun s ↦ decFamily_isTP _ _
    refine ⟨R_m, R_l, _, hRm, hRl, hnorm, linearMap_ext_piKronecker _ _ fun M ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, encodeCircuit,
      Circuit.map_ofLayer_ofOnsite_piKronecker]
    congr 1; funext s; exact decFamily_map_embed _ _ _
  | @onsite order' X' Y' Z' _ _ _ _ _ _ o ho hX hY Ψ _ ih =>
    have : ∀ s, Nonempty (X' s) := fun s ↦ (Nat.card_pos_iff.mp (hX s).1).1
    let eY : ∀ s, Y' s ↪ Fin B := fun s ↦ Classical.choice (Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact (hY s).2))
    obtain ⟨R_m, R_l, Ψ', -, -, hΨ', hΨ'eq⟩ := ih eY
    let o' : ∀ s, KrausFamily (Fin B) (Fin B) := fun s ↦
      ⟨(o s).Index × Option (Fin B), fun p ↦
        basisInclusion (eY s) * (o s).op p.1 * decOp (eX s) (Classical.arbitrary _) p.2⟩
    have ho' : ∀ s, (o' s).IsTP := fun s ↦ by
      have h1 := krausComp_isTP (decFamily (eX s) (Classical.arbitrary _)) (o s)
        (decFamily_isTP _ _) (ho s)
      rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect] at h1 ⊢
      calc ∑ p : (o s).Index × Option (Fin B), ((o' s).op p)ᴴ * (o' s).op p
          = ∑ p : (o s).Index × Option (Fin B),
              ((o s).op p.1 * decOp (eX s) (Classical.arbitrary _) p.2)ᴴ *
                ((o s).op p.1 * decOp (eX s) (Classical.arbitrary _) p.2) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [o', conjTranspose_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((basisInclusion (eY s))ᴴ), basisInclusion_isIsometry,
              Matrix.one_mul]
        _ = 1 := h1
    obtain ⟨R_m', R_l', hRm', hRl', hcomp⟩ := hΨ'.comp_onsite o' ho'
    have hinter : (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o')).map
          KrausGate.ev ∘ₗ (encodeCircuit (Geometry.ring N) eX).map KrausGate.ev =
        (encodeCircuit (Geometry.ring N) eY).map KrausGate.ev ∘ₗ
          (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o)).map
            KrausGate.ev := by
      refine linearMap_ext_piKronecker _ _ fun A ↦ ?_
      simp only [LinearMap.comp_apply, encodeCircuit, Circuit.map_ofLayer_ofOnsite_piKronecker]
      congr 1; funext s
      have hdec := decFamily_map_embed (eX s) (Classical.arbitrary _) (A s)
      rw [KrausFamily.map_embed_apply] at hdec
      rw [KrausFamily.map_embed_apply, KrausFamily.map_embed_apply]
      simp only [KrausFamily.map_apply] at hdec ⊢
      change ∑ b : Option (Fin B), decOp (eX s) (Classical.arbitrary _) b *
          (basisInclusion (eX s) * A s * (basisInclusion (eX s))ᴴ) *
          (decOp (eX s) (Classical.arbitrary _) b)ᴴ = A s at hdec
      dsimp only [o']; rw [Fintype.sum_prod_type]
      calc ∑ r : (o s).Index, ∑ b : Option (Fin B),
            (basisInclusion (eY s) * (o s).op r * decOp (eX s) (Classical.arbitrary _) b) *
              (basisInclusion (eX s) * A s * (basisInclusion (eX s))ᴴ) *
              (basisInclusion (eY s) * (o s).op r * decOp (eX s) (Classical.arbitrary _) b)ᴴ
          = ∑ r : (o s).Index, basisInclusion (eY s) * ((o s).op r *
              (∑ b : Option (Fin B), decOp (eX s) (Classical.arbitrary _) b *
                (basisInclusion (eX s) * A s * (basisInclusion (eX s))ᴴ) *
                (decOp (eX s) (Classical.arbitrary _) b)ᴴ) * ((o s).op r)ᴴ) *
              (basisInclusion (eY s))ᴴ := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
            exact Finset.sum_congr rfl fun b _ ↦ by simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = basisInclusion (eY s) * (∑ r : (o s).Index, (o s).op r * A s * ((o s).op r)ᴴ) *
              (basisInclusion (eY s))ᴴ := by
            rw [hdec, Matrix.mul_sum, Matrix.sum_mul]
    refine ⟨R_m', R_l', _, hRm', hRl', hcomp, ?_⟩
    rw [LinearMap.comp_assoc, hinter, ← LinearMap.comp_assoc, hΨ'eq]
  | @measure X' Z' _ _ _ _ s₀ rest hs₀ hrest M hM hX Ψ _ ih =>
    have : ∀ s, Nonempty (X' s) := fun s ↦ (Nat.card_pos_iff.mp (hX s).1).1
    obtain ⟨m₀⟩ := hM.nonempty_index
    choose Rm_m Rl_m Ψ_m hRm_m hRl_m hnorm_m heq_m using fun m ↦ ih m eX
    let Rm_sup : Fin N → ℕ := fun s ↦ max 1 (Finset.univ.sup fun m ↦ Rm_m m s)
    let Rl_sup : Fin N → ℕ := fun s ↦ max 1 (Finset.univ.sup fun m ↦ Rl_m m s)
    have hmono : ∀ m, IsUniformNormalControl N B Z' Rm_sup Rl_sup rest (Ψ_m m) := fun m ↦
      (hnorm_m m).mono (fun s ↦ (Finset.le_sup (f := fun m ↦ Rm_m m s) (Finset.mem_univ m)).trans
        (le_max_right _ _)) (fun s ↦ (Finset.le_sup (f := fun m ↦ Rl_m m s)
        (Finset.mem_univ m)).trans (le_max_right _ _))
    let Mext := measurementExtensionOp (eX s₀) M
    have hMext_tp : ∑ idx, (Mext idx)ᴴ * Mext idx = 1 :=
      measurement_extension_isTP (eX s₀) M hM
    let R₀ := Fintype.card (M.Index ⊕ Fin B)
    have hR₀ : 0 < R₀ := Fintype.card_pos_iff.mpr ⟨Sum.inl m₀⟩
    let Rm' : Fin N → ℕ := fun s ↦ if s = s₀ then R₀ else Rm_sup s
    let e : M.Index ⊕ Fin B ≃ Fin (Rm' s₀) :=
      (Fintype.equivFin _).trans (finCongr (ite_eq_left rfl).symm)
    let Ψext : M.Index ⊕ Fin B → _ := Sum.elim Ψ_m fun _ ↦ Ψ_m m₀
    refine ⟨Rm', Rl_sup, ∑ i : Fin (Rm' s₀),
      Ψext (e.symm i) ∘ₗ singleKrausMap (placeSingleSite s₀ (Mext (e.symm i))),
      fun s ↦ by
        dsimp only [Rm']; by_cases h : s = s₀
        · rw [ite_eq_left h]; exact hR₀
        · rw [ite_eq_right h]; exact lt_of_lt_of_le Nat.one_pos (le_max_left _ _),
      fun s ↦ lt_of_lt_of_le Nat.one_pos (le_max_left _ _),
      .cons s₀ rest hs₀ hrest _ ((Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).trans hMext_tp) _
        fun i ↦ by
          have hi : IsUniformNormalControl N B Z' Rm_sup Rl_sup rest (Ψext (e.symm i)) := by
            cases e.symm i with | inl m => exact hmono m | inr _ => exact hmono m₀
          exact hi.congr_ranks fun s hs ↦ by
            dsimp only [Rm']; rw [ite_eq_right fun h : s = s₀ ↦ hs₀ (h ▸ hs)], ?_⟩
    ext1 ρ
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, singleKrausMap_apply, map_encodeCircuit]
    let term (idx : M.Index ⊕ Fin B) := Ψext idx (placeSingleSite (X := Qudits (Fin N) B) s₀
      (Mext idx) * (basisInclusion (Function.Embedding.piCongrRight eX) * ρ *
        (basisInclusion (Function.Embedding.piCongrRight eX))ᴴ) *
      (placeSingleSite (X := Qudits (Fin N) B) s₀ (Mext idx))ᴴ)
    rw [show (∑ d, Ψext (e.symm d) (placeSingleSite s₀ (Mext (e.symm d)) *
        (basisInclusion (Function.Embedding.piCongrRight eX) * ρ *
          (basisInclusion (Function.Embedding.piCongrRight eX))ᴴ) *
        (placeSingleSite s₀ (Mext (e.symm d)))ᴴ)) = ∑ d, term (e.symm d) from rfl,
      e.symm.sum_comp term, Fintype.sum_sum_type]
    have hzero : ∀ b : Fin B, placeSingleSite (X := Qudits (Fin N) B) s₀ (Mext (Sum.inr b)) *
        basisInclusion (Function.Embedding.piCongrRight eX) = 0 := fun b ↦ by
      rw [placeSingleSite, ← Matrix.piKronecker_basisInclusion eX, piKronecker_mul]
      ext y x; rw [piKronecker_apply, Matrix.zero_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      simp only [↓reduceDIte, Mext, measurementExtensionOp]
      by_cases hr : b ∈ Set.range (eX s₀)
      · simp [hr]
      · simp only [hr, ↓reduceIte, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun c _ ↦ by
          by_cases hcb : c = b
          · subst hcb
            have hne : c ≠ eX s₀ (x s₀) := fun h ↦ hr ⟨_, h.symm⟩
            simp [basisInclusion, hne]
          · simp [Ne.symm hcb]
    have hsum_inr : ∑ b : Fin B, term (Sum.inr b) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        dsimp only [term]; simp only [← Matrix.mul_assoc, hzero b, Matrix.zero_mul, map_zero]
    rw [hsum_inr, add_zero]
    dsimp only [term]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hinter : placeSingleSite (X := Qudits (Fin N) B) s₀ (Mext (Sum.inl m)) *
        basisInclusion (Function.Embedding.piCongrRight eX) =
        basisInclusion (Function.Embedding.piCongrRight eX) * placeSingleSite s₀ (M.op m) := by
      rw [placeSingleSite, placeSingleSite, ← Matrix.piKronecker_basisInclusion eX,
        piKronecker_mul, piKronecker_mul]
      congr 1; funext s; by_cases h : s = s₀
      · subst h
        simp only [↓reduceDIte, Mext, measurementExtensionOp, Matrix.mul_assoc]
        rw [basisInclusion_isIsometry, Matrix.mul_one]
      · simp [h]
    have hsand : placeSingleSite (X := Qudits (Fin N) B) s₀ (Mext (Sum.inl m)) *
          (basisInclusion (Function.Embedding.piCongrRight eX) * ρ *
            (basisInclusion (Function.Embedding.piCongrRight eX))ᴴ) *
          (placeSingleSite (X := Qudits (Fin N) B) s₀ (Mext (Sum.inl m)))ᴴ =
        (encodeCircuit (Geometry.ring N) eX).map KrausGate.ev
          (placeSingleSite s₀ (M.op m) * ρ * (placeSingleSite s₀ (M.op m))ᴴ) := by
      rw [map_encodeCircuit]
      calc _ = (placeSingleSite (X := Qudits (Fin N) B) s₀ (Mext (Sum.inl m)) *
              basisInclusion (Function.Embedding.piCongrRight eX)) * ρ *
            (placeSingleSite (X := Qudits (Fin N) B) s₀ (Mext (Sum.inl m)) *
              basisInclusion (Function.Embedding.piCongrRight eX))ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = (basisInclusion (Function.Embedding.piCongrRight eX) * placeSingleSite s₀ (M.op m)) *
              ρ * (basisInclusion (Function.Embedding.piCongrRight eX) *
                placeSingleSite s₀ (M.op m))ᴴ := by rw [hinter]
        _ = _ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hsand]; exact LinearMap.congr_fun (heq_m m) _

end UniformNormalForm

end QuantumCircuit
