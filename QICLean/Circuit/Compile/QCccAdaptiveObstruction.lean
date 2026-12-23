/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.QCccAdaptiveLOCCBase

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

@[expose] public section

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
      (b : Fin 2), OutputsAt LinearMap.id (productVector v) out (zbit out b) →
      Complex.normSq (v out (zbit out b)) = 1 := fun v hv b hout ↦ by
    have htot : ∑ z : Config Y, (vecMulVec (productVector v) (star (productVector v))) z z = 1 := by
      have h : ∑ z : Config Y, (vecMulVec (productVector v) (star (productVector v))) z z =
          star (productVector v) ⬝ᵥ productVector v :=
        Finset.sum_congr rfl fun z _ ↦ by simp [vecMulVec_apply, mul_comm]
      rw [h, star_productVector_dotProduct]
      exact Finset.prod_eq_one fun s _ ↦ hv s
    have hsplit : ∑ z : Config Y, (vecMulVec (productVector v) (star (productVector v))) z z =
        (v out (zbit out b) * star (v out (zbit out b))) *
          ∏ s ∈ Finset.univ.erase out, (star (v s) ⬝ᵥ v s) := by
      rw [← Finset.sum_filter_add_sum_filter_not (p := fun z : Config Y ↦ z out = zbit out b)]
      have hflt0 : ∑ z ∈ Finset.univ.filter (fun z : Config Y ↦ ¬ z out = zbit out b),
          vecMulVec (productVector v) (star (productVector v)) z z = 0 :=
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
          vecMulVec (productVector v) (star (productVector v)) (emb r) (emb r) =
          (v out (zbit out b) * star (v out (zbit out b))) *
            ∏ s : {j // j ≠ out}, (star (v s.val (r s)) * v s.val (r s)) := fun r ↦ by
        rw [hemb_eq, vecMulVec_productVector, piKronecker_apply,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ out)]
        simp only [e, Equiv.piSplitAt_symm_apply, ↓reduceDIte, vecMulVec_apply, Pi.star_apply]
        congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase out)]
        exact Fintype.prod_equiv eSub _ _ fun x ↦ by
          simp [eSub, (Finset.mem_erase.mp x.property).1, mul_comm]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun (s : {j // j ≠ out}) (y : Y s.val) ↦
          star (v s.val y) * v s.val y)]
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

private theorem productVector_tail_Z_eq {N : ℕ} {Y : Fin N → Type}
    {sHead : Fin N} {tail : List (Fin N)} (hnd : (sHead :: tail).Nodup)
    (φ_bg : ∀ s, Y s → ℂ) (v0 v1 : Y sHead → ℂ) (V : ∀ s, Matrix (Y s) (Fin 2) ℂ)
    (j : Fin tail.length) (x : Fin 2) :
    (productVector fun t ↦ if h : t = tail[j] then h ▸ (V tail[j] *ᵥ Pi.single x 1)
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

private theorem productVector_tail_X_eq {N : ℕ} {Y : Fin N → Type}
    {sHead : Fin N} {tail : List (Fin N)} (hnd : (sHead :: tail).Nodup)
    (φ_bg : ∀ s, Y s → ℂ) (v0 v1 : Y sHead → ℂ) (V : ∀ s, Matrix (Y s) (Fin 2) ℂ)
    (j : Fin tail.length) (x : Fin 2) :
    (productVector fun t ↦
      if h : t = tail[j] then h ▸ (V tail[j] *ᵥ (Qubit.hadamard *ᵥ Pi.single x 1))
      else if _hj : j.val = 0 then
        (if h' : t = sHead then h' ▸ v1 else if t ∈ tail then V t *ᵥ Pi.single 0 1 else φ_bg t)
      else
        (if h' : t = sHead then h' ▸ v0
          else if t ∈ tail then
            V t *ᵥ (if t = tail[j.val - 1]'(by omega) then Pi.single 1 1 else Pi.single 0 1)
          else φ_bg t)) =
    (if hj : j.val = 0 then
      chainKet sHead tail φ_bg v0 v1 V 1
        (fun s ↦ if s = tail[j] then Qubit.hadamard *ᵥ Pi.single x 1 else Pi.single 0 1)
    else
      chainKet sHead tail φ_bg v0 v1 V 0
        (fun s ↦ if s = tail[j] then Qubit.hadamard *ᵥ Pi.single x 1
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

section ChainSteps
variable {N : ℕ} {Y Y' Z : Fin N → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
  [∀ s, Fintype (Y' s)] [∀ s, DecidableEq (Y' s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]

/-- If `Ψ` after a sitewise product channel outputs `target` at the site `s` on the input `u`, then
so does `Ψ` on the image of `u` under every product of Kraus operators of the sites. -/
private theorem OutputsAt.of_comp_prodChannel
    {Ψ : Matrix (Config Y') (Config Y') ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ} (hΨ : IsChannel Ψ)
    {K : ∀ s, KrausFamily (Y s) (Y' s)} {u : Config Y → ℂ} {s : Fin N} {target : Z s}
    (hu : OutputsAt (Ψ ∘ₗ prodChannel K) u s target) (f : ∀ t, (K t).Index) :
    OutputsAt Ψ (piKronecker (fun t ↦ (K t).op (f t)) *ᵥ u) s target := fun z hz ↦ by
  have h0 := hu z hz
  simp only [LinearMap.comp_apply, prodChannel, KrausFamily.map_apply, map_sum,
    singleKrausMap_vecMulVec] at h0
  exact eq_zero_of_sum_isChannel_vecMulVec_diag (fun _ ↦ hΨ) _ z h0 f

/-- If a measurement at the site `s₀` followed by the channels `Ψ i` outputs `target` at the site
`s` on the input `u`, then so does every `Ψ i` on the image of `u` under the `i`-th Kraus operator
of the measurement. -/
private theorem OutputsAt.of_sum_comp_singleKrausMap {s₀ : Fin N} {M : KrausFamily (Y s₀) (Y s₀)}
    {Ψ : M.Index → Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hΨ : ∀ i, IsChannel (Ψ i)) {u : Config Y → ℂ} {s : Fin N} {target : Z s}
    (hu : OutputsAt (∑ i, Ψ i ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op i))) u s target)
    (i : M.Index) : OutputsAt (Ψ i) (placeSingleSite s₀ (M.op i) *ᵥ u) s target := fun z hz ↦ by
  have h0 := hu z hz
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, singleKrausMap_apply,
    singleKrausMap_vecMulVec] at h0
  exact eq_zero_of_sum_isChannel_vecMulVec_diag hΨ _ z h0 i

omit [∀ s, DecidableEq (Y s)] in
/-- If the operators `L t` send the factors `w t` of a product vector to nonzero multiples of the
factors `w' t`, then an output on the image of `⨂ₜ w t` is an output on `⨂ₜ w' t`. -/
private theorem OutputsAt.of_forall_mulVec_eq_smul
    {Ψ : Matrix (Config Y') (Config Y') ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    {L : ∀ t, Matrix (Y' t) (Y t) ℂ} {w : ∀ t, Y t → ℂ} {w' : ∀ t, Y' t → ℂ}
    (h : ∀ t, ∃ a : ℂ, a ≠ 0 ∧ L t *ᵥ w t = a • w' t) {s : Fin N} {target : Z s}
    (hu : OutputsAt Ψ (piKronecker L *ᵥ productVector w) s target) :
    OutputsAt Ψ (productVector w') s target := by
  choose a ha hw using h
  refine OutputsAt.of_smul (Finset.prod_ne_zero_iff.mpr fun t _ ↦ ha t) (?_ : OutputsAt Ψ
    ((∏ t, a t) • productVector w') s target)
  convert hu using 1
  rw [piKronecker_mulVec_productVector]
  ext y
  simp only [productVector, hw, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- A vector `v` is a nonzero multiple of its rescaling by `c^{-1/2}`, for `c > 0`. -/
private theorem exists_eq_smul_invSqrt_smul {E : Type*} [AddCommMonoid E] [Module ℂ E] {c : ℝ}
    (hc : 0 < c) (v : E) : ∃ a : ℂ, a ≠ 0 ∧ v = a • ((Real.sqrt c : ℂ)⁻¹ • v) :=
  have hne : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc)
  ⟨_, hne, (smul_inv_smul₀ hne v).symm⟩

namespace RealizesChain
variable {out : Fin N} {zbit : ∀ s, Fin 2 → Z s} {sHead : Fin N} {tail : List (Fin N)}
  {Φ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}

/-- The factors of the chain inputs are unit vectors. -/
private theorem star_factor_dotProduct (hR : RealizesChain Φ out zbit sHead tail)
    {v : Y sHead → ℂ} (hv : star v ⬝ᵥ v = 1) {ψ : Fin N → Fin 2 → ℂ}
    (hψ : ∀ s, star (ψ s) ⬝ᵥ ψ s = 1) (t : Fin N) :
    star (if h : t = sHead then h ▸ v else if t ∈ tail then hR.V t *ᵥ ψ t else hR.φ_bg t) ⬝ᵥ
      (if h : t = sHead then h ▸ v else if t ∈ tail then hR.V t *ᵥ ψ t else hR.φ_bg t) = 1 := by
  by_cases h1 : t = sHead
  · subst h1; simpa using hv
  · by_cases h2 : t ∈ tail
    · simpa [h1, h2] using isometry_mulVec_norm (hR.hV t h2) (hψ t)
    · simpa [h1, h2] using hR.hbg t (by simp [h1, h2])

/-- **No information gain at a tail site.** Let `Φ` realize a chain and let `K₀` be an operator at
a tail site `s₀` which, for every choice of unit vectors at the sites, extends to a product operator
annihilating none of the vectors at the other sites and carrying the outputs of `Φ` to outputs of
the channel `Ψ`. Then `K₀` is a multiple of an isometry on the code space of `s₀`. -/
private theorem exists_scaled_isometry
    {Ψ : Matrix (Config Y') (Config Y') ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ} (hΨ : IsChannel Ψ)
    (hR : RealizesChain Φ out zbit sHead tail) {s₀ : Fin N} (hs₀ : s₀ ∈ tail)
    (K₀ : Matrix (Y' s₀) (Y s₀) ℂ)
    (hL : ∀ w : ∀ t, Y t → ℂ, (∀ t, star (w t) ⬝ᵥ w t = 1) →
      ∃ L : ∀ t, Matrix (Y' t) (Y t) ℂ, L s₀ = K₀ ∧
        (∀ t, t ≠ s₀ → star (L t *ᵥ w t) ⬝ᵥ (L t *ᵥ w t) ≠ 0) ∧
        ∀ u s target, OutputsAt Φ u s target → OutputsAt Ψ (piKronecker L *ᵥ u) s target) :
    ∃ c : ℝ, 0 ≤ c ∧ (K₀ * hR.V s₀)ᴴ * (K₀ * hR.V s₀) = (c : ℂ) • 1 := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin tail.length, s₀ = tail[j] := by
    obtain ⟨j, hj, h⟩ := List.mem_iff_getElem.mp hs₀
    exact ⟨⟨j, hj⟩, h.symm⟩
  obtain ⟨LZ, hZ₀, hZ, hZout⟩ := hL _ (hR.star_factor_dotProduct (ψ := fun _ ↦ Pi.single 0 1)
    hR.hv0 fun _ ↦ by simp)
  obtain ⟨LX, hX₀, hX, hXout⟩ := hL (fun t ↦
      if _hj : j.val = 0 then
        (if h : t = sHead then h ▸ hR.v1
          else if t ∈ tail then hR.V t *ᵥ Pi.single 0 1 else hR.φ_bg t)
      else
        (if h : t = sHead then h ▸ hR.v0
          else if t ∈ tail then
            hR.V t *ᵥ (if t = tail[j.val - 1]'(by omega) then Pi.single 1 1 else Pi.single 0 1)
          else hR.φ_bg t)) fun t ↦ by
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte]
      exact hR.star_factor_dotProduct (ψ := fun _ ↦ Pi.single 0 1) hR.hv1 (fun _ ↦ by simp) t
    · simp only [hj, ↓reduceDIte]
      exact hR.star_factor_dotProduct
        (ψ := fun t ↦ if t = tail[j.val - 1]'(by omega) then Pi.single 1 1 else Pi.single 0 1)
        hR.hv0 (fun _ ↦ by split_ifs <;> simp) t
  exact tail_kraus_is_scaled_isometry hΨ hR.hzbit K₀ LZ LX hZ₀ hX₀ (hR.V tail[j]) _ _ hZ hX
    (fun x ↦ by rw [productVector_tail_Z_eq hR.hnodup]; exact hZout _ _ _ (hR.site_Z j x))
    (fun x ↦ by rw [productVector_tail_X_eq hR.hnodup]; exact hXout _ _ _ (hR.site_X j x))

/-- A channel that realizes a chain after a sitewise product channel realizes the same chain. -/
private theorem nonempty_of_comp_prodChannel
    {Ψ : Matrix (Config Y') (Config Y') ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ} (hΨ : IsChannel Ψ)
    {K : ∀ s, KrausFamily (Y s) (Y' s)} (hK : ∀ s, (K s).IsTP)
    (hR : RealizesChain (Ψ ∘ₗ prodChannel K) out zbit sHead tail) :
    Nonempty (RealizesChain Ψ out zbit sHead tail) := by
  choose kb cb hcb hnb using fun s hs ↦
    exists_kraus_apply_pos (K s) (hK s) (hR.φ_bg s) (hR.hbg s hs)
  obtain ⟨k0, c0, hc0, hn0⟩ := exists_kraus_apply_pos (K sHead) (hK sHead) hR.v0 hR.hv0
  obtain ⟨k1, c1, hc1, hn1⟩ := exists_kraus_apply_pos (K sHead) (hK sHead) hR.v1 hR.hv1
  choose kt ct hct hnt using fun s hs ↦ exists_pos_scaled_isometry_of_tp (K s) (hK s) (hR.V s)
    (hR.hV s hs) fun k ↦ hR.exists_scaled_isometry hΨ hs ((K s).op k) fun w hw ↦ by
      choose idx c hc hn using fun t ↦ exists_kraus_apply_pos (K t) (hK t) (w t) (hw t)
      refine ⟨fun t ↦ (K t).op (Function.update idx s k t), by simp, fun t ht ↦ ?_,
        fun u s target hu ↦ hu.of_comp_prodChannel hΨ _⟩
      simp only [Function.update_of_ne ht, hn t]
      exact Complex.ofReal_ne_zero.mpr (hc t).ne'
  refine ⟨hR.of_chainKet_outputs
    (fun s ↦ if hs : s ∉ sHead :: tail then
      (Real.sqrt (cb s hs) : ℂ)⁻¹ • ((K s).op (kb s hs) *ᵥ hR.φ_bg s) else 0)
    (fun s hs ↦ by
      rw [dite_eq_left hs]; exact star_invSqrt_smul_dotProduct (hcb s hs) (hnb s hs))
    _ _ (star_invSqrt_smul_dotProduct hc0 hn0) (star_invSqrt_smul_dotProduct hc1 hn1)
    (fun s ↦ if hs : s ∈ tail then
      (Real.sqrt (ct s hs) : ℂ)⁻¹ • ((K s).op (kt s hs) * hR.V s) else 0)
    (fun s hs ↦ by rw [dite_eq_left hs]; exact invSqrt_scaled_isometry (hct s hs) (hnt s hs))
    fun hbit ψ s target hu ↦ ?_⟩
  refine OutputsAt.of_forall_mulVec_eq_smul (fun t ↦ ?_) (hu.of_comp_prodChannel hΨ fun t ↦
    if h : t = sHead then h ▸ (if hbit = 0 then k0 else k1)
    else if ht : t ∈ tail then kt t ht else kb t (by simp [h, ht]))
  by_cases h1 : t = sHead
  · subst h1
    by_cases hb : hbit = 0
    · simpa [hb] using exists_eq_smul_invSqrt_smul hc0 ((K t).op k0 *ᵥ hR.v0)
    · simpa [hb] using exists_eq_smul_invSqrt_smul hc1 ((K t).op k1 *ᵥ hR.v1)
  · by_cases h2 : t ∈ tail
    · simpa [h1, h2, Matrix.smul_mulVec, ← mulVec_mulVec] using
        exists_eq_smul_invSqrt_smul (hct t h2) ((K t).op (kt t h2) *ᵥ (hR.V t *ᵥ ψ t))
    · simpa [h1, h2] using exists_eq_smul_invSqrt_smul (hcb t (by simp [h1, h2]))
        ((K t).op (kb t (by simp [h1, h2])) *ᵥ hR.φ_bg t)

/-- If a measurement at a site `s₀` outside the chain, followed by the channels `Ψ i`, realizes a
chain, then some `Ψ i` realizes the same chain, with the normalized post-measurement vector as
background vector at `s₀`. -/
private theorem exists_nonempty_of_measure_notMem {s₀ : Fin N} {M : KrausFamily (Y s₀) (Y s₀)}
    (hM : M.IsTP)
    {Ψ : M.Index → Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hΨ : ∀ i, IsChannel (Ψ i)) (hs₀ : s₀ ∉ sHead :: tail)
    (hR : RealizesChain (∑ i, Ψ i ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op i)))
      out zbit sHead tail) : ∃ i, Nonempty (RealizesChain (Ψ i) out zbit sHead tail) := by
  obtain ⟨i, c, hc, hn⟩ := exists_kraus_apply_pos M hM (hR.φ_bg s₀) (hR.hbg s₀ hs₀)
  refine ⟨i, ⟨hR.of_chainKet_outputs
    (Function.update hR.φ_bg s₀ ((Real.sqrt c : ℂ)⁻¹ • (M.op i *ᵥ hR.φ_bg s₀))) (fun s hs ↦ ?_)
    hR.v0 hR.v1 hR.hv0 hR.hv1 hR.V hR.hV fun hbit ψ s target hu ↦ ?_⟩⟩
  · by_cases h : s = s₀
    · subst h; rw [Function.update_self]; exact star_invSqrt_smul_dotProduct hc hn
    · rw [Function.update_of_ne h]; exact hR.hbg s hs
  · refine OutputsAt.of_forall_mulVec_eq_smul (fun t ↦ ?_) (hu.of_sum_comp_singleKrausMap hΨ i)
    by_cases h : t = s₀
    · subst h
      obtain ⟨h1, h2⟩ := not_or.mp (mt List.mem_cons.mpr hs₀)
      simpa [h1, h2] using exists_eq_smul_invSqrt_smul hc (M.op i *ᵥ hR.φ_bg t)
    · exact ⟨1, one_ne_zero, by simp [h]⟩

/-- If a measurement at a tail site `s₀` of the chain, followed by the channels `Ψ i`, realizes the
chain, then some `Ψ i` realizes it, with the code isometry at `s₀` replaced by its normalized
post-measurement image. -/
private theorem exists_nonempty_of_measure_mem_tail {s₀ : Fin N} {M : KrausFamily (Y s₀) (Y s₀)}
    (hM : M.IsTP)
    {Ψ : M.Index → Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hΨ : ∀ i, IsChannel (Ψ i)) (hs₀ : s₀ ∈ tail)
    (hR : RealizesChain (∑ i, Ψ i ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op i)))
      out zbit sHead tail) : ∃ i, Nonempty (RealizesChain (Ψ i) out zbit sHead tail) := by
  have hne : s₀ ≠ sHead := fun h ↦ (List.nodup_cons.mp hR.hnodup).1 (h ▸ hs₀)
  obtain ⟨i, c, hc, hn⟩ := exists_pos_scaled_isometry_of_tp M hM (hR.V s₀) (hR.hV s₀ hs₀) fun i ↦
    hR.exists_scaled_isometry (hΨ i) hs₀ (M.op i) fun w hw ↦
      ⟨fun t ↦ if h : t = s₀ then h ▸ M.op i else 1, by simp, fun t ht ↦ by simp [ht, hw t],
        fun u s target hu ↦ hu.of_sum_comp_singleKrausMap hΨ i⟩
  refine ⟨i, ⟨hR.of_chainKet_outputs hR.φ_bg hR.hbg hR.v0 hR.v1 hR.hv0 hR.hv1
    (Function.update hR.V s₀ ((Real.sqrt c : ℂ)⁻¹ • (M.op i * hR.V s₀))) (fun s hs ↦ ?_)
    fun hbit ψ s target hu ↦ ?_⟩⟩
  · by_cases h : s = s₀
    · subst h; rw [Function.update_self]; exact invSqrt_scaled_isometry hc hn
    · rw [Function.update_of_ne h]; exact hR.hV s hs
  · refine OutputsAt.of_forall_mulVec_eq_smul (fun t ↦ ?_) (hu.of_sum_comp_singleKrausMap hΨ i)
    by_cases h : t = s₀
    · subst h
      simpa [hne, hs₀, Matrix.smul_mulVec, ← mulVec_mulVec] using
        exists_eq_smul_invSqrt_smul hc (M.op i *ᵥ (hR.V t *ᵥ ψ t))
    · exact ⟨1, one_ne_zero, by simp [h]⟩

/-- Removing the head of a chain: if `Ψ` has, on the chain inputs headed by the second site
`tHead` with the head vectors `V |0⟩` and `V |1⟩` of `tHead`, the outputs of `Φ` on the chain inputs
with first head vector at `s₀`, then `Ψ` realizes the chain without `s₀`. -/
private def of_cons {s₀ tHead : Fin N} {tTail : List (Fin N)}
    {Ψ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hR : RealizesChain Φ out zbit s₀ (tHead :: tTail)) (φ_bg' : ∀ s, Y s → ℂ)
    (hbg' : ∀ s, s ∉ tHead :: tTail → star (φ_bg' s) ⬝ᵥ φ_bg' s = 1)
    (hlift : ∀ (b : Fin 2) (ψ : Fin N → Fin 2 → ℂ) (s : Fin N) (target : Z s),
      ψ tHead = Pi.single b 1 →
      OutputsAt Φ (chainKet s₀ (tHead :: tTail) hR.φ_bg hR.v0 hR.v1 hR.V 0 ψ) s target →
      OutputsAt Ψ (chainKet tHead tTail φ_bg' (hR.V tHead *ᵥ Pi.single 0 1)
        (hR.V tHead *ᵥ Pi.single 1 1) hR.V b ψ) s target) :
    RealizesChain Ψ out zbit tHead tTail where
  hzbit := hR.hzbit
  hnodup := (List.nodup_cons.mp hR.hnodup).2
  hout h := hR.hout (List.mem_cons_of_mem _ h)
  φ_bg := φ_bg'
  hbg := hbg'
  v0 := hR.V tHead *ᵥ Pi.single 0 1
  v1 := hR.V tHead *ᵥ Pi.single 1 1
  hv0 := isometry_mulVec_norm (hR.hV tHead List.mem_cons_self) (by simp)
  hv1 := isometry_mulVec_norm (hR.hV tHead List.mem_cons_self) (by simp)
  V := hR.V
  hV s hs := hR.hV s (List.mem_cons_of_mem _ hs)
  out_last b := by
    have h := hR.out_last b
    simp only [List.cons_ne_nil, ↓reduceDIte] at h
    by_cases htt : tTail = []
    · subst htt
      simp only [List.getLast_singleton, ↓reduceDIte] at h ⊢
      exact hlift b (fun s ↦ if s = tHead then Pi.single b 1 else Pi.single 0 1) out _ (by simp) h
    · simp only [htt, ↓reduceDIte]
      have hne_last : tHead ≠ tTail.getLast htt := fun he ↦
        (List.nodup_cons.mp (List.nodup_cons.mp hR.hnodup).2).1 (he ▸ List.getLast_mem htt)
      rw [List.getLast_cons htt] at h
      exact hlift 0 _ out _ (by simp [hne_last]) h
  site_Z j x := by
    have h := hR.site_Z ⟨j.val + 1, by simp⟩ x
    simp only [Fin.getElem_fin, List.getElem_cons_succ] at h ⊢
    have hne_tj : tHead ≠ tTail[j.val] := fun he ↦
      (List.nodup_cons.mp (List.nodup_cons.mp hR.hnodup).2).1 (he ▸ List.getElem_mem j.isLt)
    exact hlift 0 _ tTail[j.val] _ (by simp [hne_tj]) h
  site_X j x := by
    have h := hR.site_X ⟨j.val + 1, by simp⟩ x
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.getElem_fin, List.getElem_cons_succ] at h ⊢
    have hne_tj : tHead ≠ tTail[j.val] := fun he ↦
      (List.nodup_cons.mp (List.nodup_cons.mp hR.hnodup).2).1 (he ▸ List.getElem_mem j.isLt)
    by_cases hj0 : j.val = 0
    · rw [dite_eq_left hj0]
      have h0eq : (tHead :: tTail)[j.val]'(by simp only [List.length_cons]; omega) = tHead := by
        simp [hj0]
      rw [h0eq] at h
      have h1 := hlift 1 _ tTail[j.val] _ (by simp [hne_tj]) h
      convert h1 using 1
      dsimp only [chainKet]; congr 1; funext s
      by_cases hs : s = tHead
      · subst hs; simp
      · simp [hs]
    · rw [dite_eq_right hj0]
      have hne_prev : tHead ≠ tTail[j.val - 1]'(by omega) := fun he ↦
        (List.nodup_cons.mp (List.nodup_cons.mp hR.hnodup).2).1 (he ▸ List.getElem_mem (by omega))
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hidx : (tHead :: tTail)[j.val]'(by simp only [List.length_cons]; omega) =
          tTail[j.val - 1]'(by omega) := by simp [hk]
      rw [hidx] at h
      exact hlift 0 _ tTail[j.val] _ (by simp [hne_tj, hne_prev]) h

/-- If a measurement at the head `s₀` of a chain, followed by the channels `Ψ i`, realizes the
chain, then some `Ψ i` realizes the chain without its head. -/
private theorem exists_nonempty_of_measure_head {s₀ tHead : Fin N} {tTail : List (Fin N)}
    {M : KrausFamily (Y s₀) (Y s₀)} (hM : M.IsTP)
    {Ψ : M.Index → Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (hΨ : ∀ i, IsChannel (Ψ i))
    (hR : RealizesChain (∑ i, Ψ i ∘ₗ singleKrausMap (placeSingleSite s₀ (M.op i)))
      out zbit s₀ (tHead :: tTail)) : ∃ i, Nonempty (RealizesChain (Ψ i) out zbit tHead tTail) := by
  obtain ⟨i, c, hc, hn⟩ := exists_kraus_apply_pos M hM hR.v0 hR.hv0
  obtain ⟨hne_head, hne_tail⟩ := not_or.mp
    (mt List.mem_cons.mpr (List.nodup_cons.mp hR.hnodup).1)
  refine ⟨i, ⟨hR.of_cons
    (Function.update hR.φ_bg s₀ ((Real.sqrt c : ℂ)⁻¹ • (M.op i *ᵥ hR.v0))) (fun s hs ↦ ?_)
    fun b ψ s target hψ hu ↦ ?_⟩⟩
  · by_cases h : s = s₀
    · subst h; rw [Function.update_self]; exact star_invSqrt_smul_dotProduct hc hn
    · rw [Function.update_of_ne h]; exact hR.hbg s (by simpa [h] using hs)
  · refine OutputsAt.of_forall_mulVec_eq_smul (fun t ↦ ?_) (hu.of_sum_comp_singleKrausMap hΨ i)
    by_cases h : t = s₀
    · subst h
      simpa [hne_head, hne_tail] using exists_eq_smul_invSqrt_smul hc (M.op i *ᵥ hR.v0)
    · refine ⟨1, one_ne_zero, ?_⟩
      by_cases ht : t = tHead
      · subst ht
        simp only [h, ↓reduceDIte, List.mem_cons_self, ↓reduceIte, hψ, one_mulVec, one_smul]
        fin_cases b <;> simp
      · simp [h, ht]

end RealizesChain

end ChainSteps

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
  | onsite K hK hΨ ih =>
    obtain ⟨hR'⟩ := hR.nonempty_of_comp_prodChannel hΨ.isChannel hK
    exact ih hsub hR'
  | @measure Y Z _ _ _ _ rest s₀ M hM Ψ hΨ ih =>
    have hchan i := (hΨ i).isChannel
    by_cases hhead : s₀ = sHead
    · subst hhead
      match tail with
      | [] => exact hsub (List.Sublist.cons_cons s₀ (List.nil_sublist _))
      | tHead :: tTail =>
        obtain ⟨i, ⟨hR'⟩⟩ := hR.exists_nonempty_of_measure_head hM hchan
        exact ih i (fun h ↦ hsub (List.Sublist.cons_cons s₀ h)) hR'
    · obtain ⟨i, ⟨hR'⟩⟩ : ∃ i, Nonempty (RealizesChain (Ψ i) out zbit sHead tail) := by
        by_cases htail : s₀ ∈ tail
        · exact hR.exists_nonempty_of_measure_mem_tail hM hchan htail
        · exact hR.exists_nonempty_of_measure_notMem hM hchan (by simp [hhead, htail])
      exact ih i (fun h ↦ hsub (List.Sublist.cons s₀ h)) hR'

end Obstruction

end QuantumCircuit
