/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Compile.QCccAdaptiveLOCCBase

/-!
# Fixed-order sitewise LOCC obstruction theorem

Proves `IsSiteProductLOCC.not_realizesChain_of_not_sublist`: no fixed-order sitewise product-LOCC
channel along `seq : List (Fin N)` can realize a `Z`/`X` measurement-basis chain along a
duplicate-free list `sHead :: tail` (with output site `out ∉ sHead :: tail`) unless
`List.Sublist (sHead :: tail) seq`.

## Main results

* `QuantumCircuit.IsSiteProductLOCC.not_realizesChain_of_not_sublist`

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text ("Quantum circuits and LOCC",
  "State transformations with QC and LOCC").
-/

open Matrix ManyBody Complex
open scoped BigOperators Kronecker

namespace QuantumCircuit

section Obstruction

/-- Base case: `LinearMap.id` cannot satisfy `RealizesChain`. -/
theorem not_realizesChain_id {N : ℕ} {Y : Fin N → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    {out : Fin N} {zbit : ∀ s, Fin 2 → Y s} {sHead : Fin N} {tail : List (Fin N)}
    (hR : RealizesChain (LinearMap.id : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] _)
      out zbit sHead tail) : False := by
  have hmarg : ∀ (v : ∀ s : Fin N, Y s → ℂ) (hv : ∀ s, star (v s) ⬝ᵥ v s = 1)
      (b : Fin 2), OutputsAt LinearMap.id (ketProd v) out (zbit out b) →
      Complex.normSq (v out (zbit out b)) = 1 := fun v hv b hout ↦ by
    have htot : ∑ z : Config Y, (vecMulVec (ketProd v) (star (ketProd v))) z z = 1 := by
      have h : ∑ z : Config Y, (vecMulVec (ketProd v) (star (ketProd v))) z z =
          star (ketProd v) ⬝ᵥ ketProd v :=
        Finset.sum_congr rfl fun z _ ↦ by simp [vecMulVec_apply, mul_comm]
      rw [h, star_ketProd_dotProduct]
      exact Finset.prod_eq_one fun s _ ↦ hv s
    have hsplit : ∑ z : Config Y, (vecMulVec (ketProd v) (star (ketProd v))) z z =
        (v out (zbit out b) * star (v out (zbit out b))) *
          ∏ s ∈ Finset.univ.erase out, (star (v s) ⬝ᵥ v s) := by
      rw [← Finset.sum_filter_add_sum_filter_not (p := fun z : Config Y ↦ z out = zbit out b)]
      have hflt0 : ∑ z ∈ Finset.univ.filter (fun z : Config Y ↦ ¬ z out = zbit out b),
          vecMulVec (ketProd v) (star (ketProd v)) z z = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by
          simpa only [LinearMap.id_apply] using hout z (Finset.mem_filter.mp hz).2
      rw [hflt0, add_zero]
      let e := Equiv.piSplitAt out Y
      let eSub : {x // x ∈ Finset.univ.erase out} ≃ {j // j ≠ out} :=
        { toFun := fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.property).1⟩
          invFun := fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      let emb : ((s : {j // j ≠ out}) → Y s.val) ↪ Config Y :=
        ⟨fun rest ↦ e.symm (zbit out b, rest),
          fun r₁ r₂ h ↦ (Prod.mk.inj (e.symm.injective h)).2⟩
      have hemb_eq : ∀ rest, emb rest = e.symm (zbit out b, rest) := fun _ ↦ rfl
      have hflt : (Finset.univ.filter fun z : Config Y ↦ z out = zbit out b) =
          Finset.univ.map emb := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        refine ⟨fun hz ↦ ⟨fun s ↦ z s.val, by
          rw [hemb_eq]; funext s; by_cases hs : s = out
          · subst hs; simpa [e] using hz.symm
          · simp [e, hs]⟩, fun ⟨r, hr⟩ ↦ by rw [← hr, hemb_eq]; simp [e]⟩
      rw [hflt, Finset.sum_map]
      have hterm : ∀ r : (s : {j // j ≠ out}) → Y s.val,
          vecMulVec (ketProd v) (star (ketProd v)) (emb r) (emb r) =
          (v out (zbit out b) * star (v out (zbit out b))) *
            ∏ s : {j // j ≠ out}, (star (v s.val (r s)) * v s.val (r s)) := fun r ↦ by
        rw [hemb_eq, vecMulVec_ketProd, piKronecker_apply,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ out)]
        simp only [e, Equiv.piSplitAt_symm_apply, ↓reduceDIte, vecMulVec_apply, Pi.star_apply]
        congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase out)]
        exact Fintype.prod_equiv eSub _ _ fun x ↦ by
          simp [eSub, (Finset.mem_erase.mp x.property).1, mul_comm]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← Fintype.prod_sum
        (fun (s : {j // j ≠ out}) (y : Y s.val) ↦ star (v s.val y) * v s.val y)]
      congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase out)]
      exact (Fintype.prod_equiv eSub _ _ fun _ ↦ rfl).symm
    rw [hsplit, Finset.prod_eq_one (fun s _ ↦ hv s), mul_one, Complex.star_def,
      Complex.mul_conj] at htot
    exact Complex.ofReal_eq_one.mp htot
  have hbit : ∀ b : Fin 2, Complex.normSq (hR.φ_bg out (zbit out b)) = 1 := fun b ↦ by
    have hout_ne : out ≠ sHead := fun h ↦ hR.hout (h ▸ List.mem_cons_self)
    have hout_tail : out ∉ tail := fun h ↦ hR.hout (List.mem_cons_of_mem _ h)
    have h := hR.out_last b
    by_cases ht : tail = []
    · rw [dite_eq_left ht] at h
      have h1 := hmarg _ (fun s ↦ by
        by_cases hs : s = sHead
        · subst hs; fin_cases b
          · simpa using hR.hv0
          · simpa using hR.hv1
        · simpa [hs, ht] using hR.hbg s (by simp [ht, hs])) b h
      simpa [hout_ne, ht] using h1
    · rw [dite_eq_right ht] at h
      have h1 := hmarg _ (fun s ↦ by
        by_cases hs : s = sHead
        · subst hs; simpa using hR.hv0
        · by_cases hst : s ∈ tail
          · simp only [hs, ↓reduceDIte, hst, ↓reduceIte]
            refine isometry_mulVec_norm (hR.hV s hst) ?_
            split_ifs <;> simp
          · simpa [hs, hst] using hR.hbg s (by simp [hs, hst])) b h
      simpa [hout_ne, hout_tail] using h1
  have hsum_le : Complex.normSq (hR.φ_bg out (zbit out 0)) +
      Complex.normSq (hR.φ_bg out (zbit out 1)) ≤ 1 := by
    have htot : ∑ y : Y out, Complex.normSq (hR.φ_bg out y) = 1 := by
      have hC : ((∑ y : Y out, Complex.normSq (hR.φ_bg out y) : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum, ← hR.hbg out hR.hout]
        exact Finset.sum_congr rfl fun y _ ↦ by
          simp only [Pi.star_apply]; rw [mul_comm, Complex.star_def, Complex.mul_conj]
      exact Complex.ofReal_eq_one.mp hC
    have hpair : Complex.normSq (hR.φ_bg out (zbit out 0)) +
        Complex.normSq (hR.φ_bg out (zbit out 1)) =
        ∑ y ∈ ({zbit out 0, zbit out 1} : Finset (Y out)), Complex.normSq (hR.φ_bg out y) :=
      (Finset.sum_pair (f := fun y ↦ Complex.normSq (hR.φ_bg out y)) (hR.hzbit out)).symm
    rw [← htot, hpair]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ Complex.normSq_nonneg _
  linarith [hbit 0, hbit 1]

/-- Lift `RealizesChain` along a map preserving `OutputsAt` on every `chainKet`. -/
def RealizesChain.of_chainKet_outputs {N : ℕ} {Y Y' Z : Fin N → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    [∀ s, Fintype (Y' s)] [∀ s, DecidableEq (Y' s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    {Ψ : Matrix (Config Y') (Config Y') ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    {out : Fin N} {zbit : ∀ s, Fin 2 → Z s} {sHead : Fin N} {tail : List (Fin N)}
    (hR : RealizesChain Φ out zbit sHead tail)
    (φ_bg' : ∀ s, Y' s → ℂ) (hbg' : ∀ s, s ∉ sHead :: tail → star (φ_bg' s) ⬝ᵥ φ_bg' s = 1)
    (v0' v1' : Y' sHead → ℂ) (hv0' : star v0' ⬝ᵥ v0' = 1) (hv1' : star v1' ⬝ᵥ v1' = 1)
    (V' : ∀ s, Matrix (Y' s) (Fin 2) ℂ) (hV' : ∀ s ∈ tail, (V' s)ᴴ * V' s = 1)
    (hlift : ∀ (hbit : Fin 2) (ψ : Fin N → Fin 2 → ℂ) (s : Fin N) (target : Z s),
      OutputsAt Φ (chainKet sHead tail hR.φ_bg hR.v0 hR.v1 hR.V hbit ψ) s target →
      OutputsAt Ψ (chainKet sHead tail φ_bg' v0' v1' V' hbit ψ) s target) :
    RealizesChain Ψ out zbit sHead tail where
  hzbit := hR.hzbit
  hnodup := hR.hnodup
  hout := hR.hout
  φ_bg := φ_bg'
  hbg := hbg'
  v0 := v0'
  v1 := v1'
  hv0 := hv0'
  hv1 := hv1'
  V := V'
  hV := hV'
  out_last b := by
    have h := hR.out_last b
    by_cases ht : tail = []
    · rw [dite_eq_left ht] at h ⊢; exact hlift b _ out _ h
    · rw [dite_eq_right ht] at h ⊢; exact hlift 0 _ out _ h
  site_Z j x := hlift 0 _ tail[j] _ (hR.site_Z j x)
  site_X j x := by
    have h := hR.site_X j x
    by_cases hj : j.val = 0
    · rw [dite_eq_left hj] at h ⊢; exact hlift 1 _ tail[j] _ h
    · rw [dite_eq_right hj] at h ⊢; exact hlift 0 _ tail[j] _ h

private theorem ketProd_tail_Z_eq {N : ℕ} {Y : Fin N → Type}
    {sHead : Fin N} {tail : List (Fin N)} (hnd : (sHead :: tail).Nodup)
    (φ_bg : ∀ s, Y s → ℂ) (v0 v1 : Y sHead → ℂ) (V : ∀ s, Matrix (Y s) (Fin 2) ℂ)
    (j : Fin tail.length) (x : Fin 2) :
    (ketProd fun t ↦ if h : t = tail[j] then h ▸ (V tail[j] *ᵥ Pi.single x 1)
      else if h' : t = sHead then h' ▸ v0
      else if t ∈ tail then V t *ᵥ Pi.single 0 1 else φ_bg t) =
    chainKet sHead tail φ_bg v0 v1 V 0
      (fun s ↦ if s = tail[j] then Pi.single x 1 else Pi.single 0 1) := by
  have hmem : tail[j] ∈ tail := List.getElem_mem j.isLt
  have hne : tail[j] ≠ sHead := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hmem)
  dsimp only [chainKet]; congr 1; funext t
  by_cases ht : t = tail[j]
  · subst ht; rw [dite_eq_left rfl, dite_eq_right hne, ite_eq_left hmem, ite_eq_left rfl]
  · rw [dite_eq_right ht]
    by_cases hs : t = sHead
    · rw [dite_eq_left hs, dite_eq_left hs, ite_eq_left rfl]
    · rw [dite_eq_right hs, dite_eq_right hs]
      by_cases htm : t ∈ tail
      · rw [ite_eq_left htm, ite_eq_left htm, ite_eq_right ht]
      · rw [ite_eq_right htm, ite_eq_right htm]

private theorem ketProd_tail_X_eq {N : ℕ} {Y : Fin N → Type}
    {sHead : Fin N} {tail : List (Fin N)} (hnd : (sHead :: tail).Nodup)
    (φ_bg : ∀ s, Y s → ℂ) (v0 v1 : Y sHead → ℂ) (V : ∀ s, Matrix (Y s) (Fin 2) ℂ)
    (j : Fin tail.length) (x : Fin 2) :
    (ketProd fun t ↦ if h : t = tail[j] then h ▸ (V tail[j] *ᵥ (hadamard2 *ᵥ Pi.single x 1))
      else if _hj : j.val = 0 then
        (if h' : t = sHead then h' ▸ v1 else if t ∈ tail then V t *ᵥ Pi.single 0 1 else φ_bg t)
      else
        (if h' : t = sHead then h' ▸ v0
          else if t ∈ tail then
            V t *ᵥ (if t = tail[j.val - 1]'(by omega) then Pi.single 1 1 else Pi.single 0 1)
          else φ_bg t)) =
    (if hj : j.val = 0 then
      chainKet sHead tail φ_bg v0 v1 V 1
        (fun s ↦ if s = tail[j] then hadamard2 *ᵥ Pi.single x 1 else Pi.single 0 1)
    else
      chainKet sHead tail φ_bg v0 v1 V 0
        (fun s ↦ if s = tail[j] then hadamard2 *ᵥ Pi.single x 1
          else if s = tail[j.val - 1]'(by omega) then Pi.single 1 1
          else Pi.single 0 1)) := by
  have hmem : tail[j] ∈ tail := List.getElem_mem j.isLt
  have hne : tail[j] ≠ sHead := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hmem)
  by_cases hj : j.val = 0
  · rw [dite_eq_left hj]; dsimp only [chainKet]; congr 1; funext t
    by_cases ht : t = tail[j]
    · subst ht; rw [dite_eq_left rfl, dite_eq_right hne, ite_eq_left hmem, ite_eq_left rfl]
    · rw [dite_eq_right ht, dite_eq_left hj]
      by_cases hs : t = sHead
      · rw [dite_eq_left hs, dite_eq_left hs]; simp
      · rw [dite_eq_right hs, dite_eq_right hs]
        by_cases htm : t ∈ tail
        · rw [ite_eq_left htm, ite_eq_left htm, ite_eq_right ht]
        · rw [ite_eq_right htm, ite_eq_right htm]
  · rw [dite_eq_right hj]; dsimp only [chainKet]; congr 1; funext t
    by_cases ht : t = tail[j]
    · subst ht; rw [dite_eq_left rfl, dite_eq_right hne, ite_eq_left hmem, ite_eq_left rfl]
    · rw [dite_eq_right ht, dite_eq_right hj]
      by_cases hs : t = sHead
      · rw [dite_eq_left hs, dite_eq_left hs, ite_eq_left rfl]
      · rw [dite_eq_right hs, dite_eq_right hs]
        by_cases htm : t ∈ tail
        · rw [ite_eq_left htm, ite_eq_left htm, ite_eq_right ht]
        · rw [ite_eq_right htm, ite_eq_right htm]

/-- Onsite step of the obstruction: a chain realized by `Ψ ∘ prodChannel K` is realized by `Ψ`
after rescaling the chosen Kraus branches. -/
private theorem RealizesChain.nonempty_of_comp_prodChannel {N : ℕ} {Y Y' Z : Fin N → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    [∀ s, Fintype (Y' s)] [∀ s, DecidableEq (Y' s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (K : ∀ s : Fin N, KrausFamily (Y s) (Y' s)) (hK : ∀ s, (K s).IsTP)
    {Ψ : Matrix (Config Y') (Config Y') ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hΨ_cptp : IsKrausCPTP Ψ)
    {out : Fin N} {zbit : ∀ s, Fin 2 → Z s} {sHead : Fin N} {tail : List (Fin N)}
    (hR : RealizesChain (Ψ ∘ₗ prodChannel K) out zbit sHead tail) :
    Nonempty (RealizesChain Ψ out zbit sHead tail) := by
  have hterm_out : ∀ (u : Config Y → ℂ) (s : Fin N) (target : Z s) (f : ∀ t, (K t).Index),
      OutputsAt (Ψ ∘ₗ prodChannel K) u s target →
      OutputsAt Ψ (piKronecker (fun t ↦ (K t).op (f t)) *ᵥ u) s target :=
    fun u s target f hu z hz ↦ by
      have hsum : (∑ f' : ∀ t, (K t).Index,
          Ψ (vecMulVec (piKronecker (fun t ↦ (K t).op (f' t)) *ᵥ u)
            (star (piKronecker (fun t ↦ (K t).op (f' t)) *ᵥ u)))) z z = 0 := by
        have h0 := hu z hz
        simp only [LinearMap.comp_apply, prodChannel, KrausFamily.map_apply, map_sum,
          singleKrausMap_vecMulVec] at h0
        exact h0
      exact eq_zero_of_sum_isKrausCPTP_vecMulVec_diag (fun _ ↦ hΨ_cptp) _ z hsum f
  have hbg_ex : ∀ s : Fin N, ∃ (k : (K s).Index) (c : ℝ),
      (s ∉ sHead :: tail → 0 < c ∧
        star ((K s).op k *ᵥ hR.φ_bg s) ⬝ᵥ ((K s).op k *ᵥ hR.φ_bg s) = (c : ℂ)) := fun s ↦ by
    by_cases hs : s ∈ sHead :: tail
    · have hne_idx : Nonempty (K s).Index := by
        by_contra h
        have h0 : (∑ idx : (K s).Index, ((K s).op idx)ᴴ * (K s).op idx) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ (h ⟨i⟩).elim
        rw [hK s] at h0
        have hneY : Nonempty (Y s) := by
          rcases List.mem_cons.mp hs with rfl | hst
          · by_contra he; have := hR.hv0
            simp only [dotProduct, Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp he),
              Finset.sum_empty] at this; exact zero_ne_one this
          · by_contra he
            have h1 := congrFun (congrFun (hR.hV s hst) 0) 0
            simp only [Matrix.mul_apply, Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp he),
              Finset.sum_empty, one_apply_eq] at h1; exact zero_ne_one h1
        obtain ⟨y⟩ := hneY
        have h1 := congrFun (congrFun h0 y) y; simp at h1
      exact ⟨Classical.arbitrary _, 1, fun h ↦ absurd hs h⟩
    · obtain ⟨k, c, hc, hn⟩ := exists_kraus_apply_pos (K s) (hK s) (hR.φ_bg s) (hR.hbg s hs)
      exact ⟨k, c, fun _ ↦ ⟨hc, hn⟩⟩
  choose k_bg c_bg hc_bg using hbg_ex
  obtain ⟨k0, c0, hc0, hv0_norm⟩ := exists_kraus_apply_pos (K sHead) (hK sHead) hR.v0 hR.hv0
  obtain ⟨k1, c1, hc1, hv1_norm⟩ := exists_kraus_apply_pos (K sHead) (hK sHead) hR.v1 hR.hv1
  have htail_ex : ∀ s : Fin N, ∃ (k : (K s).Index) (c : ℝ),
      (s ∈ tail → 0 < c ∧ ((K s).op k * hR.V s)ᴴ * ((K s).op k * hR.V s) = (c : ℂ) • 1) :=
    fun s ↦ by
      by_cases hs : s ∈ tail
      · obtain ⟨jn, hjlt, rfl⟩ := List.mem_iff_getElem.mp hs
        let j : Fin tail.length := ⟨jn, hjlt⟩
        have hiso := exists_pos_scaled_isometry_of_tp (K tail[j]) (hK tail[j])
          (hR.V tail[j]) (hR.hV _ (List.getElem_mem j.isLt)) fun k ↦ by
            let wZ : ∀ t, Y t → ℂ := fun t ↦
              if h : t = sHead then h ▸ hR.v0
              else if t ∈ tail then hR.V t *ᵥ Pi.single 0 1 else hR.φ_bg t
            let wX : ∀ t, Y t → ℂ := fun t ↦
              if _hj : j.val = 0 then
                if h : t = sHead then h ▸ hR.v1
                else if t ∈ tail then hR.V t *ᵥ Pi.single 0 1 else hR.φ_bg t
              else
                if h : t = sHead then h ▸ hR.v0
                else if t ∈ tail then
                  hR.V t *ᵥ
                    (if t = tail[j.val - 1]'(by omega) then Pi.single 1 1 else Pi.single 0 1)
                else hR.φ_bg t
            have hpick : ∀ (w : ∀ t, Y t → ℂ), (∀ t, star (w t) ⬝ᵥ w t = 1) →
                ∃ f : ∀ t, (K t).Index, f tail[j] = k ∧
                  ∀ t, t ≠ tail[j] →
                    star ((K t).op (f t) *ᵥ w t) ⬝ᵥ ((K t).op (f t) *ᵥ w t) ≠ 0 :=
              fun w hw ↦ by
                choose idx c hc hn using fun t ↦ exists_kraus_apply_pos (K t) (hK t) (w t) (hw t)
                refine ⟨Function.update idx tail[j] k, Function.update_self _ _ _, fun t ht ↦ ?_⟩
                rw [Function.update_of_ne ht, hn t]
                exact Complex.ofReal_ne_zero.mpr (hc t).ne'
            obtain ⟨fZ, hfZ_j, hfZ_pos⟩ := hpick wZ fun t ↦ by
              dsimp only [wZ]; by_cases h1 : t = sHead
              · subst h1; simpa using hR.hv0
              · by_cases h2 : t ∈ tail
                · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
                  exact isometry_mulVec_norm (hR.hV t h2) (by simp)
                · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
                  exact hR.hbg t (by simp [h1, h2])
            obtain ⟨fX, hfX_j, hfX_pos⟩ := hpick wX fun t ↦ by
              dsimp only [wX]; by_cases hj : j.val = 0
              · simp only [hj, ↓reduceDIte]; by_cases h1 : t = sHead
                · subst h1; simpa using hR.hv1
                · by_cases h2 : t ∈ tail
                  · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
                    exact isometry_mulVec_norm (hR.hV t h2) (by simp)
                  · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
                    exact hR.hbg t (by simp [h1, h2])
              · simp only [hj, ↓reduceDIte]; by_cases h1 : t = sHead
                · subst h1; simpa using hR.hv0
                · by_cases h2 : t ∈ tail
                  · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
                    refine isometry_mulVec_norm (hR.hV t h2) ?_; split_ifs <;> simp
                  · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
                    exact hR.hbg t (by simp [h1, h2])
            exact tail_kraus_is_scaled_isometry hΨ_cptp hR.hzbit ((K tail[j]).op k)
              (fun t ↦ (K t).op (fZ t)) (fun t ↦ (K t).op (fX t))
              (by rw [hfZ_j]) (by rw [hfX_j]) (hR.V tail[j]) wZ wX hfZ_pos hfX_pos
              (fun x ↦ by
                rw [ketProd_tail_Z_eq hR.hnodup]; exact hterm_out _ _ _ fZ (hR.site_Z j x))
              (fun x ↦ by
                rw [ketProd_tail_X_eq hR.hnodup]; exact hterm_out _ _ _ fX (hR.site_X j x))
        obtain ⟨k, c, hc, heq⟩ := hiso; exact ⟨k, c, fun _ ↦ ⟨hc, heq⟩⟩
      · exact ⟨k_bg s, 1, fun h ↦ absurd h hs⟩
  choose k_tl c_tl hc_tl using htail_ex
  let φ_bg' : ∀ s, Y' s → ℂ := fun s ↦
    ((Real.sqrt (c_bg s) : ℂ)⁻¹) • ((K s).op (k_bg s) *ᵥ hR.φ_bg s)
  let v0' : Y' sHead → ℂ := ((Real.sqrt c0 : ℂ)⁻¹) • ((K sHead).op k0 *ᵥ hR.v0)
  let v1' : Y' sHead → ℂ := ((Real.sqrt c1 : ℂ)⁻¹) • ((K sHead).op k1 *ᵥ hR.v1)
  let V' : ∀ s, Matrix (Y' s) (Fin 2) ℂ := fun s ↦
    ((Real.sqrt (c_tl s) : ℂ)⁻¹) • ((K s).op (k_tl s) * hR.V s)
  refine ⟨hR.of_chainKet_outputs φ_bg'
    (fun s hs ↦ star_invSqrt_smul_dotProduct (hc_bg s hs).1 (hc_bg s hs).2)
    v0' v1' (star_invSqrt_smul_dotProduct hc0 hv0_norm)
    (star_invSqrt_smul_dotProduct hc1 hv1_norm)
    V' (fun s hs ↦ invSqrt_scaled_isometry (hc_tl s hs).1 (hc_tl s hs).2)
    fun hbit ψ s target hu ↦ ?_⟩
  let f : ∀ t, (K t).Index := fun t ↦
    if h : t = sHead then h ▸ (if hbit = 0 then k0 else k1)
    else if t ∈ tail then k_tl t else k_bg t
  let α : ∀ t, ℂ := fun t ↦
    if t = sHead then (if hbit = 0 then Real.sqrt c0 else Real.sqrt c1)
    else if t ∈ tail then Real.sqrt (c_tl t) else Real.sqrt (c_bg t)
  have hα_ne : ∏ t : Fin N, α t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦ by
    dsimp only [α]; by_cases h1 : t = sHead
    · simp only [h1, ↓reduceIte]; split_ifs
      · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc0)
      · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc1)
    · by_cases h2 : t ∈ tail
      · simp only [h1, h2, ↓reduceIte]
        exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hc_tl t h2).1)
      · simp only [h1, h2, ↓reduceIte]
        exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hc_bg t (by simp [h1, h2])).1)
  have hvec : piKronecker (fun t ↦ (K t).op (f t)) *ᵥ
        chainKet sHead tail hR.φ_bg hR.v0 hR.v1 hR.V hbit ψ =
      (∏ t : Fin N, α t) • chainKet sHead tail φ_bg' v0' v1' V' hbit ψ := by
    rw [chainKet, piKronecker_mulVec_ketProd, chainKet]
    ext y; simp only [ketProd, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    dsimp only [f, α, φ_bg', v0', v1', V']
    by_cases h1 : t = sHead
    · subst h1; simp only [↓reduceIte, ↓reduceDIte]; by_cases hb : hbit = 0
      · have hne : (Real.sqrt c0 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc0)
        simp [hb, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne]
      · have hne : (Real.sqrt c1 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc1)
        simp [hb, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne]
    · by_cases h2 : t ∈ tail
      · have hne : (Real.sqrt (c_tl t) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hc_tl t h2).1)
        simp [h1, h2, Matrix.smul_mulVec, ← mulVec_mulVec, Pi.smul_apply, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hne]
      · have hne : (Real.sqrt (c_bg t) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hc_bg t (by simp [h1, h2])).1)
        simp [h1, h2, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne]
  exact OutputsAt.of_smul hα_ne (hvec ▸ hterm_out _ s target f hu)

/-- A zero output of a measurement step forces a zero output on each measurement branch. -/
private theorem outputsAt_of_sum_singleKrausMap {N : ℕ} {Y Z : Fin N → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (s₀ : Fin N) (M : KrausFamily (Y s₀) (Y s₀))
    {Ψ : M.Index → Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hΨ_cptp : ∀ i, IsKrausCPTP (Ψ i))
    (u : Config Y → ℂ) (s : Fin N) (target : Z s) (idx : M.Index)
    (hu : OutputsAt (∑ i : M.Index, Ψ i ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op i)))
      u s target) :
    OutputsAt (Ψ idx) (placeSingleSite s₀ (M.op idx) *ᵥ u) s target := fun z hz ↦ by
  have hsum : (∑ i : M.Index,
      Ψ i (vecMulVec (placeSingleSite s₀ (M.op i) *ᵥ u)
        (star (placeSingleSite s₀ (M.op i) *ᵥ u)))) z z = 0 := by
    have h0 := hu z hz
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, singleKrausMap_apply,
      singleKrausMap_vecMulVec] at h0
    exact h0
  exact eq_zero_of_sum_isKrausCPTP_vecMulVec_diag hΨ_cptp _ z hsum idx

/-- Measurement step at the chain head: some branch realizes the chain with the head removed. -/
private theorem exists_realizesChain_of_measure_head {N : ℕ} {Y Z : Fin N → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (s₀ : Fin N) (M : KrausFamily (Y s₀) (Y s₀)) (hM : M.IsTP)
    {Ψ : M.Index → Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hΨ_cptp : ∀ i, IsKrausCPTP (Ψ i))
    {out : Fin N} {zbit : ∀ s, Fin 2 → Z s}
    {tHead : Fin N} {tTail : List (Fin N)}
    (hR : RealizesChain (∑ i : M.Index, Ψ i ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op i)))
      out zbit s₀ (tHead :: tTail)) :
    ∃ idx, Nonempty (RealizesChain (Ψ idx) out zbit tHead tTail) := by
  have hterm_out := outputsAt_of_sum_singleKrausMap s₀ M hΨ_cptp
  obtain ⟨idx, c, hc, hv0_norm⟩ := exists_kraus_apply_pos M hM hR.v0 hR.hv0
  have hne_head : s₀ ≠ tHead := fun h ↦ (List.nodup_cons.mp hR.hnodup).1 (by simp [h])
  have hs0_not_tt : s₀ ∉ tTail := fun h ↦ (List.nodup_cons.mp hR.hnodup).1 (by simp [h])
  have hne_c : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc)
  let φ_bg' : ∀ s, Y s → ℂ := fun s ↦
    if h : s = s₀ then h ▸ (((Real.sqrt c : ℂ)⁻¹) • (M.op idx *ᵥ hR.v0)) else hR.φ_bg s
  have hscale : ∀ (ψ : Fin N → Fin 2 → ℂ) (s : Fin N) (target : Z s),
      OutputsAt (∑ i : M.Index, Ψ i ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op i)))
        (chainKet s₀ (tHead :: tTail) hR.φ_bg hR.v0 hR.v1 hR.V 0 ψ) s target →
      ∀ b : Fin 2, ψ tHead = Pi.single b 1 →
        OutputsAt (Ψ idx) (chainKet tHead tTail φ_bg' (hR.V tHead *ᵥ Pi.single 0 1)
          (hR.V tHead *ᵥ Pi.single 1 1) hR.V b ψ) s target :=
    fun ψ s target hu b hψt ↦ by
      have hvec : placeSingleSite s₀ (M.op idx) *ᵥ
            chainKet s₀ (tHead :: tTail) hR.φ_bg hR.v0 hR.v1 hR.V 0 ψ =
          (Real.sqrt c : ℂ) • chainKet tHead tTail φ_bg' (hR.V tHead *ᵥ Pi.single 0 1)
            (hR.V tHead *ᵥ Pi.single 1 1) hR.V b ψ := by
        rw [chainKet, placeSingleSite_mulVec_ketProd, chainKet]
        ext y; simp only [ketProd, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀), ← mul_assoc]
        congr 1
        · simp [φ_bg', hne_head, hs0_not_tt, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hne_c]
        · refine Finset.prod_congr rfl fun t ht ↦ ?_
          have hne := (Finset.mem_erase.mp ht).1
          by_cases htt : t = tHead
          · subst htt; simp only [hne, ↓reduceDIte, List.mem_cons_self, ↓reduceIte, hψt]
            fin_cases b <;> simp
          · simp [hne, htt, φ_bg']
      exact OutputsAt.of_smul hne_c (hvec ▸ hterm_out _ s target idx hu)
  refine ⟨idx, ⟨⟨hR.hzbit, (List.nodup_cons.mp hR.hnodup).2,
    fun h ↦ hR.hout (List.mem_cons_of_mem _ h), φ_bg', fun s hs ↦ by
      by_cases h1 : s = s₀
      · subst h1; simpa [φ_bg'] using star_invSqrt_smul_dotProduct hc hv0_norm
      · simpa [φ_bg', h1] using hR.hbg s (by simp [h1, hs]),
    hR.V tHead *ᵥ Pi.single 0 1, hR.V tHead *ᵥ Pi.single 1 1,
    isometry_mulVec_norm (hR.hV tHead List.mem_cons_self) (by simp),
    isometry_mulVec_norm (hR.hV tHead List.mem_cons_self) (by simp),
    hR.V, fun s hs ↦ hR.hV s (List.mem_cons_of_mem _ hs),
    fun b ↦ by
      have h := hR.out_last b
      simp only [List.cons_ne_nil, ↓reduceDIte] at h
      by_cases htt : tTail = []
      · subst htt
        simp only [List.getLast_singleton, ↓reduceDIte] at h ⊢
        exact hscale _ out _ h b (by simp)
      · simp only [htt, ↓reduceDIte]
        have hne_last : tHead ≠ tTail.getLast htt := fun he ↦
          (List.nodup_cons.mp (List.nodup_cons.mp hR.hnodup).2).1
            (he ▸ List.getLast_mem htt)
        have hgl : (tHead :: tTail).getLast (List.cons_ne_nil _ _) = tTail.getLast htt :=
          List.getLast_cons htt
        rw [hgl] at h
        exact hscale _ out _ h 0 (by simp [hne_last]),
    fun j x ↦ by
      have h := hR.site_Z ⟨j.val + 1, by simp⟩ x
      simp only [Fin.getElem_fin, List.getElem_cons_succ] at h ⊢
      have hne_tj : tHead ≠ tTail[j.val] := fun he ↦
        (List.nodup_cons.mp (List.nodup_cons.mp hR.hnodup).2).1 (he ▸ List.getElem_mem j.isLt)
      exact hscale _ tTail[j.val] _ h 0 (by simp [hne_tj]),
    fun j x ↦ by
      have h := hR.site_X ⟨j.val + 1, by simp⟩ x
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.getElem_fin, List.getElem_cons_succ] at h ⊢
      have hne_tj : tHead ≠ tTail[j.val] := fun he ↦
        (List.nodup_cons.mp (List.nodup_cons.mp hR.hnodup).2).1 (he ▸ List.getElem_mem j.isLt)
      by_cases hj0 : j.val = 0
      · rw [dite_eq_left hj0]
        have h0eq : (tHead :: tTail)[j.val]'(by simp only [List.length_cons]; omega) =
            tHead := by simp [hj0]
        rw [h0eq] at h
        have h1 := hscale _ tTail[j.val] _ h 1 (by simp [hne_tj])
        have hket_eq : chainKet tHead tTail φ_bg' (hR.V tHead *ᵥ Pi.single 0 1)
              (hR.V tHead *ᵥ Pi.single 1 1) hR.V 1
              (fun s ↦ if s = tTail[j.val] then hadamard2 *ᵥ Pi.single x 1
                else if s = tHead then Pi.single 1 1 else Pi.single 0 1) =
            chainKet tHead tTail φ_bg' (hR.V tHead *ᵥ Pi.single 0 1)
              (hR.V tHead *ᵥ Pi.single 1 1) hR.V 1
              (fun s ↦ if s = tTail[j.val] then hadamard2 *ᵥ Pi.single x 1
                else Pi.single 0 1) := by
          dsimp only [chainKet]; congr 1; funext s
          by_cases hs : s = tHead
          · subst hs; simp
          · simp [hs]
        rwa [hket_eq] at h1
      · rw [dite_eq_right hj0]
        have hne_prev : tHead ≠ tTail[j.val - 1]'(by omega) := fun he ↦
          (List.nodup_cons.mp (List.nodup_cons.mp hR.hnodup).2).1
            (he ▸ List.getElem_mem (by omega))
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hidx : (tHead :: tTail)[j.val]'(by simp only [List.length_cons]; omega) =
            tTail[j.val - 1]'(by omega) := by simp [hk]
        rw [hidx] at h
        exact hscale _ tTail[j.val] _ h 0 (by simp [hne_tj, hne_prev])⟩⟩⟩

/-- Measurement step at a tail site: some branch realizes the same chain with a rescaled
isometry. -/
private theorem exists_realizesChain_of_measure_tail {N : ℕ} {Y Z : Fin N → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (s₀ : Fin N) (M : KrausFamily (Y s₀) (Y s₀)) (hM : M.IsTP)
    {Ψ : M.Index → Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hΨ_cptp : ∀ i, IsKrausCPTP (Ψ i))
    {out : Fin N} {zbit : ∀ s, Fin 2 → Z s}
    {sHead : Fin N} {tail : List (Fin N)} (hs0_head : ¬ s₀ = sHead) (hs0_tail : s₀ ∈ tail)
    (hR : RealizesChain (∑ i : M.Index, Ψ i ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op i)))
      out zbit sHead tail) :
    ∃ idx, Nonempty (RealizesChain (Ψ idx) out zbit sHead tail) := by
  have hterm_out := outputsAt_of_sum_singleKrausMap s₀ M hΨ_cptp
  obtain ⟨jn, hjlt, hjeq⟩ := List.mem_iff_getElem.mp hs0_tail
  let j : Fin tail.length := ⟨jn, hjlt⟩
  have hs0_eq : s₀ = tail[j] := hjeq.symm
  subst hs0_eq
  obtain ⟨idx, c, hc, hceq⟩ := exists_pos_scaled_isometry_of_tp M hM (hR.V tail[j])
    (hR.hV _ (List.getElem_mem j.isLt)) fun idx ↦ by
      let L : ∀ t, Matrix (Y t) (Y t) ℂ := fun t ↦ if h : t = tail[j] then h ▸ M.op idx else 1
      let wZ : ∀ t, Y t → ℂ := fun t ↦
        if h : t = sHead then h ▸ hR.v0
        else if t ∈ tail then hR.V t *ᵥ Pi.single 0 1 else hR.φ_bg t
      let wX : ∀ t, Y t → ℂ := fun t ↦
        if _hj : j.val = 0 then
          if h : t = sHead then h ▸ hR.v1
          else if t ∈ tail then hR.V t *ᵥ Pi.single 0 1 else hR.φ_bg t
        else
          if h : t = sHead then h ▸ hR.v0
          else if t ∈ tail then
            hR.V t *ᵥ (if t = tail[j.val - 1]'(by omega) then Pi.single 1 1 else Pi.single 0 1)
          else hR.φ_bg t
      exact tail_kraus_is_scaled_isometry (hΨ_cptp idx) hR.hzbit (M.op idx) L L
        (by simp [L]) (by simp [L]) (hR.V tail[j]) wZ wX
        (fun t ht ↦ by
          have hLt : L t = 1 := dite_eq_right ht
          rw [hLt, one_mulVec]; dsimp only [wZ]; by_cases h1 : t = sHead
          · subst h1; rw [dite_eq_left rfl, hR.hv0]; exact one_ne_zero
          · by_cases h2 : t ∈ tail
            · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
              rw [isometry_mulVec_norm (hR.hV t h2) (by simp)]; exact one_ne_zero
            · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
              rw [hR.hbg t (by simp [h1, h2])]; exact one_ne_zero)
        (fun t ht ↦ by
          have hLt : L t = 1 := dite_eq_right ht
          rw [hLt, one_mulVec]; dsimp only [wX]; by_cases hj : j.val = 0
          · simp only [hj, ↓reduceDIte]; by_cases h1 : t = sHead
            · subst h1; rw [dite_eq_left rfl, hR.hv1]; exact one_ne_zero
            · by_cases h2 : t ∈ tail
              · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
                rw [isometry_mulVec_norm (hR.hV t h2) (by simp)]; exact one_ne_zero
              · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
                rw [hR.hbg t (by simp [h1, h2])]; exact one_ne_zero
          · simp only [hj, ↓reduceDIte]; by_cases h1 : t = sHead
            · subst h1; rw [dite_eq_left rfl, hR.hv0]; exact one_ne_zero
            · by_cases h2 : t ∈ tail
              · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
                rw [isometry_mulVec_norm (hR.hV t h2) (by split_ifs <;> simp)]
                exact one_ne_zero
              · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
                rw [hR.hbg t (by simp [h1, h2])]; exact one_ne_zero)
        (fun x ↦ by
          rw [ketProd_tail_Z_eq hR.hnodup]; exact hterm_out _ _ _ idx (hR.site_Z j x))
        (fun x ↦ by
          rw [ketProd_tail_X_eq hR.hnodup]; exact hterm_out _ _ _ idx (hR.site_X j x))
  have hne_c : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc)
  let V' : ∀ s, Matrix (Y s) (Fin 2) ℂ := fun s ↦
    if h : s = tail[j] then h ▸ (((Real.sqrt c : ℂ)⁻¹) • (M.op idx * hR.V tail[j]))
    else hR.V s
  refine ⟨idx, ⟨hR.of_chainKet_outputs hR.φ_bg hR.hbg hR.v0 hR.v1 hR.hv0 hR.hv1 V'
    (fun s hs ↦ by
      by_cases h1 : s = tail[j]
      · subst h1; simpa [V'] using invSqrt_scaled_isometry hc hceq
      · dsimp only [V']; rw [dite_eq_right h1]; exact hR.hV s hs)
    fun hbit ψ s target hu ↦ ?_⟩⟩
  have hvec : placeSingleSite tail[j] (M.op idx) *ᵥ
        chainKet sHead tail hR.φ_bg hR.v0 hR.v1 hR.V hbit ψ =
      (Real.sqrt c : ℂ) • chainKet sHead tail hR.φ_bg hR.v0 hR.v1 V' hbit ψ := by
    rw [chainKet, placeSingleSite_mulVec_ketProd, chainKet]
    ext y; simp only [ketProd, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ tail[j]),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ tail[j]), ← mul_assoc]
    congr 1
    · rw [dite_eq_left rfl, dite_eq_right hs0_head, dite_eq_right hs0_head,
        ite_eq_left hs0_tail, ite_eq_left hs0_tail]
      dsimp only [V']; rw [dite_eq_left rfl]
      simp [Matrix.smul_mulVec, ← mulVec_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hne_c]
    · exact Finset.prod_congr rfl fun t ht ↦ by
        have hnt := (Finset.mem_erase.mp ht).1
        dsimp only [V']; rw [dite_eq_right hnt, dite_eq_right hnt]
  exact OutputsAt.of_smul hne_c (hvec ▸ hterm_out _ s target idx hu)

/-- Measurement step off the chain: some branch realizes the same chain with a rescaled
background. -/
private theorem exists_realizesChain_of_measure_off {N : ℕ} {Y Z : Fin N → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (s₀ : Fin N) (M : KrausFamily (Y s₀) (Y s₀)) (hM : M.IsTP)
    {Ψ : M.Index → Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hΨ_cptp : ∀ i, IsKrausCPTP (Ψ i))
    {out : Fin N} {zbit : ∀ s, Fin 2 → Z s}
    {sHead : Fin N} {tail : List (Fin N)} (hs0_head : ¬ s₀ = sHead) (hs0_tail : s₀ ∉ tail)
    (hR : RealizesChain (∑ i : M.Index, Ψ i ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op i)))
      out zbit sHead tail) :
    ∃ idx, Nonempty (RealizesChain (Ψ idx) out zbit sHead tail) := by
  have hterm_out := outputsAt_of_sum_singleKrausMap s₀ M hΨ_cptp
  have hs0_out : s₀ ∉ sHead :: tail := by simp [hs0_head, hs0_tail]
  obtain ⟨idx, c, hc, hnorm⟩ := exists_kraus_apply_pos M hM (hR.φ_bg s₀) (hR.hbg s₀ hs0_out)
  have hne_c : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc)
  let φ_bg' : ∀ s, Y s → ℂ := fun s ↦
    if h : s = s₀ then h ▸ (((Real.sqrt c : ℂ)⁻¹) • (M.op idx *ᵥ hR.φ_bg s₀)) else hR.φ_bg s
  refine ⟨idx, ⟨hR.of_chainKet_outputs φ_bg'
    (fun s hs ↦ by
      by_cases h1 : s = s₀
      · subst h1; simpa [φ_bg'] using star_invSqrt_smul_dotProduct hc hnorm
      · simpa [φ_bg', h1] using hR.hbg s hs)
    hR.v0 hR.v1 hR.hv0 hR.hv1 hR.V hR.hV fun hbit ψ s target hu ↦ ?_⟩⟩
  have hvec : placeSingleSite s₀ (M.op idx) *ᵥ
        chainKet sHead tail hR.φ_bg hR.v0 hR.v1 hR.V hbit ψ =
      (Real.sqrt c : ℂ) • chainKet sHead tail φ_bg' hR.v0 hR.v1 hR.V hbit ψ := by
    rw [chainKet, placeSingleSite_mulVec_ketProd, chainKet]
    ext y; simp only [ketProd, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀), ← mul_assoc]
    congr 1
    · simp [φ_bg', hs0_head, hs0_tail, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hne_c]
    · exact Finset.prod_congr rfl fun t ht ↦ by simp [φ_bg', (Finset.mem_erase.mp ht).1]
  exact OutputsAt.of_smul hne_c (hvec ▸ hterm_out _ s target idx hu)

/-- **Main fixed-order LOCC obstruction:** no `IsSiteProductLOCC N seq Φ` can realize a `Z`/`X`
measurement chain `sHead :: tail` unless `List.Sublist (sHead :: tail) seq`. -/
theorem IsSiteProductLOCC.not_realizesChain_of_not_sublist {N : ℕ}
    {seq : List (Fin N)} {Y Z : Fin N → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hΦ : IsSiteProductLOCC N seq Φ)
    {out : Fin N} {zbit : ∀ s, Fin 2 → Z s} {sHead : Fin N} {tail : List (Fin N)}
    (hsub : ¬ List.Sublist (sHead :: tail) seq) (hR : RealizesChain Φ out zbit sHead tail) :
    False := by
  induction hΦ generalizing sHead tail with
  | id => exact not_realizesChain_id hR
  | @onsite Y Y' Z _ _ _ _ _ _ seq K hK Ψ hΨ ih =>
    obtain ⟨hR'⟩ := RealizesChain.nonempty_of_comp_prodChannel K hK hΨ.isKrausCPTP hR
    exact ih hsub hR'
  | @measure Y Z _ _ _ _ rest s₀ M hM Ψ hΨ ih =>
    have hΨ_cptp : ∀ i, IsKrausCPTP (Ψ i) := fun i ↦ (hΨ i).isKrausCPTP
    by_cases hs0_head : s₀ = sHead
    · subst hs0_head
      have hnot_tail : ¬ List.Sublist tail rest := fun h ↦ hsub (List.Sublist.cons_cons s₀ h)
      rcases tail with _ | ⟨tHead, tTail⟩
      · exact hnot_tail (List.nil_sublist _)
      · obtain ⟨idx, ⟨hR'⟩⟩ := exists_realizesChain_of_measure_head s₀ M hM hΨ_cptp hR
        exact ih idx hnot_tail hR'
    · have hnot_rest : ¬ List.Sublist (sHead :: tail) rest := fun h ↦ hsub (List.Sublist.cons s₀ h)
      obtain ⟨idx, ⟨hR'⟩⟩ : ∃ idx, Nonempty (RealizesChain (Ψ idx) out zbit sHead tail) := by
        by_cases hs0_tail : s₀ ∈ tail
        · exact exists_realizesChain_of_measure_tail s₀ M hM hΨ_cptp hs0_head hs0_tail hR
        · exact exists_realizesChain_of_measure_off s₀ M hM hΨ_cptp hs0_head hs0_tail hR
      exact ih idx hnot_rest hR'

end Obstruction

end QuantumCircuit
