/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityTypeIIPencilCoords
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound

/-!
# Type II pencil slice obstruction in \(M_{3 \times 6}(\mathbb{C})\)

Proves the pure \(M_{3 \times 6}(\mathbb{C})\) linear-algebraic obstruction ruling out large
families of Type II pencil slices inside a rank-\(1\)-avoiding subspace
\(V_{P'} \le M_{3 \times 6}(\mathbb{C})\):

1. **Rank-\(1\)-avoiding three-column ceiling (`Kraus.finrank_le_four_of_typeII_cols234_zero`):**
   any subspace \(H \le M_{3 \times 6}(\mathbb{C})\) avoiding rank \(1\) whose columns \(2, 3, 4\)
   vanish embeds rank-preservingly into \(M_3(\mathbb{C})\) and therefore satisfies
   \(\dim_{\mathbb{C}} H \le 4\).
2. **Plane pencil eigenvector (`Kraus.exists_rank_le_one_of_two_maps_from_plane`):** for any
   \(2\)-dimensional subspace \(U \le \mathbb{C}^3\) and linear maps
   \(T_1, T_2 : U \to \mathbb{C}^3\), there exist \(u \in U \setminus \{0\}\) and scalars
   \(\alpha, \beta, \gamma \in \mathbb{C}\) with \((\alpha, \beta) \neq (0, 0)\) such that
   \(\alpha T_1(u) + \beta T_2(u) = \gamma u\).
3. **Type II slice-sum obstruction (`Kraus.not_typeII_slices_of_finrank_sum_ge`):** if
   \(V_{P'} \le M_{3 \times 6}(\mathbb{C})\) avoids rank \(1\), then
   \(\dim_{\mathbb{C}} V_{P'} + 2 \le \dim_{\mathbb{C}} W(s, 1) + \dim_{\mathbb{C}} W(1, 0) +
   \dim_{\mathbb{C}} W(0, 1)\) cannot hold simultaneously for \(s \in \{1, 2, 3\}\), where
   \(W(u, v) = V_{P'} \cap \operatorname{ran}(\mathrm{typeIISliceLin}\, u\, v)\).

This obstruction drives both the unconditional \(D = 6\) codimension-\(13\) ceiling and the
\(D = 6, r = 12\) Type II \(S_0\)-dimension exclusion; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.finrank_le_four_of_typeII_cols234_zero`
* `Kraus.exists_rank_le_one_of_two_maps_from_plane`
* `Kraus.not_typeII_slices_of_finrank_sum_ge`

## References

* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Mat36" => Matrix (Fin 3) (Fin 6) ℂ

/-! ### Three-column compression ceiling -/

/-- **Three-column compression ceiling.** Any subspace \(H \le M_{3 \times 6}(\mathbb{C})\)
avoiding rank \(1\) whose columns \(2, 3, 4\) vanish has dimension at most \(4\). -/
theorem finrank_le_four_of_typeII_cols234_zero {H : Submodule ℂ Mat36}
    (hno1 : ∀ Y ∈ H, Y ≠ 0 → 2 ≤ Y.rank)
    (hcols : ∀ Y ∈ H, ∀ i : Fin 3, Y i 2 = 0 ∧ Y i 3 = 0 ∧ Y i 4 = 0) :
    Module.finrank ℂ H ≤ 4 := by
  let colMap : Fin 3 → Fin 6 := ![0, 1, 5]
  let π : Mat36 →ₗ[ℂ] Mat3 :=
    { toFun := fun Y i j ↦ Y i (colMap j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ_apply : ∀ (Y : Mat36) (i j : Fin 3), π Y i j = Y i (colMap j) := fun _ _ _ ↦ rfl
  have hπ_rank : ∀ Y ∈ H, (π Y).rank = Y.rank := fun Y hY ↦ by
    have hran : LinearMap.range (π Y).mulVecLin = LinearMap.range Y.mulVecLin := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        refine ⟨fun j : Fin 6 ↦ if j.1 = 0 then v 0 else if j.1 = 1 then v 1
          else if j.1 = 5 then v 2 else 0, ?_⟩
        ext i
        simp only [mulVecLin_apply, mulVec, dotProduct, hπ_apply, colMap, Fin.sum_univ_six,
          Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      · rintro _ ⟨w, rfl⟩
        refine ⟨![w 0, w 1, w 5], ?_⟩
        ext i
        have hc := hcols Y hY i
        simp only [mulVecLin_apply, mulVec, dotProduct, hπ_apply, colMap, Fin.sum_univ_six,
          Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hc.1, hc.2.1, hc.2.2]
        ring
    change Module.finrank ℂ (LinearMap.range (π Y).mulVecLin) =
      Module.finrank ℂ (LinearMap.range Y.mulVecLin)
    rw [hran]
  have hπ_inj : Function.Injective (π.domRestrict H) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨Y, hY⟩ h0 ↦ Subtype.ext <| by
      ext i j; have hc := hcols Y hY i
      fin_cases j
      · exact congrFun (congrFun h0 i) 0
      · exact congrFun (congrFun h0 i) 1
      · exact hc.1
      · exact hc.2.1
      · exact hc.2.2
      · exact congrFun (congrFun h0 i) 2
  have hdim_eq : Module.finrank ℂ (H.map π) = Module.finrank ℂ H := by
    rw [show H.map π = LinearMap.range (π.domRestrict H) by ext M; simp,
      LinearMap.finrank_range_of_inj hπ_inj]
  have hle := finrank_le_mul_sub_of_forall_rank_gt (m := 3) (n := 3) (r := 1) (H.map π) <| by
    rintro _ ⟨Y, hY, rfl⟩ hne
    have hYne : Y ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
    have := hno1 Y hY hYne; rw [hπ_rank Y hY]; omega
  omega

/-! ### Plane pencil eigenvector lemma -/

/-- **Two maps from a complex \(2\)-plane admit a pencil eigenvector.** For any \(2\)-dimensional
subspace \(U \le \mathbb{C}^3\) and linear maps \(T_1, T_2 : U \to \mathbb{C}^3\), there exist
\(u \in U \setminus \{0\}\) and \(\alpha, \beta, \gamma \in \mathbb{C}\) with
\((\alpha, \beta) \neq (0, 0)\) such that \(\alpha T_1(u) + \beta T_2(u) = \gamma u\). -/
theorem exists_rank_le_one_of_two_maps_from_plane
    {U : Submodule ℂ (Fin 3 → ℂ)} (hU2 : Module.finrank ℂ U = 2)
    (T₁ T₂ : U →ₗ[ℂ] (Fin 3 → ℂ)) :
    ∃ u : U, u ≠ 0 ∧ ∃ α β γ : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
      α • T₁ u + β • T₂ u = γ • u.1 := by
  let eLp : EuclideanSpace ℂ (Fin 3) ≃ₗ[ℂ] (Fin 3 → ℂ) := WithLp.linearEquiv 2 ℂ (Fin 3 → ℂ)
  let U' : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := U.map eLp.symm.toLinearMap
  have hU'2 : Module.finrank ℂ U' = 2 := by
    rw [show U' = LinearMap.range (eLp.symm.toLinearMap.domRestrict U) by ext x; simp [U'],
      LinearMap.finrank_range_of_inj (fun _ _ h ↦ Subtype.ext (eLp.symm.injective h))]; exact hU2
  have hU'orth_ne : U'ᗮ ≠ ⊥ := fun h0 ↦ by
    have hsum := Submodule.finrank_add_finrank_orthogonal U'
    rw [h0, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hsum; omega
  obtain ⟨v₀, hv₀, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'orth_ne
  let ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := (innerSL ℂ v₀).toLinearMap.comp eLp.symm.toLinearMap
  have hU_le_ker : U ≤ LinearMap.ker ℓ := fun w hw ↦ by
    change inner ℂ v₀ (eLp.symm w) = 0
    have h0 := (Submodule.mem_orthogonal U' v₀).mp hv₀ (eLp.symm w) ⟨w, hw, rfl⟩
    rw [← inner_conj_symm, h0, map_zero]
  have hℓ_ne : ℓ (eLp v₀) ≠ 0 := by
    change inner ℂ v₀ (eLp.symm (eLp v₀)) ≠ 0
    rw [eLp.symm_apply_apply]; exact fun h0 ↦ hv₀ne (inner_self_eq_zero.mp h0)
  have hker_eq : LinearMap.ker ℓ = U := by
    have htop : LinearMap.range ℓ = ⊤ := eq_top_iff.mpr fun c _ ↦
      ⟨(c * (ℓ (eLp v₀))⁻¹) • eLp v₀, by
        rw [LinearMap.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hℓ_ne, mul_one]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [htop, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrn
    exact (Submodule.eq_of_le_of_finrank_eq hU_le_ker (by omega)).symm
  let ℓ₁ : U →ₗ[ℂ] ℂ := ℓ.comp T₁
  let ℓ₂ : U →ₗ[ℂ] ℂ := ℓ.comp T₂
  have : Nontrivial U := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
  by_cases hdep : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α • ℓ₁ + β • ℓ₂ = 0
  · obtain ⟨α, β, hab, h0⟩ := hdep
    let F : U →ₗ[ℂ] U :=
      { toFun := fun x ↦ ⟨α • T₁ x + β • T₂ x, hker_eq ▸ by
          change ℓ (α • T₁ x + β • T₂ x) = 0
          have hx := LinearMap.congr_fun h0 x
          simpa [ℓ₁, ℓ₂, LinearMap.add_apply, LinearMap.smul_apply] using hx⟩
        map_add' := fun x y ↦ Subtype.ext (by simp [map_add, smul_add]; abel)
        map_smul' := fun c x ↦ Subtype.ext (by
          simp only [LinearMap.map_smul, smul_add, smul_smul, mul_comm, RingHom.id_apply,
            Submodule.coe_smul_of_tower]) }
    obtain ⟨γ, hγ⟩ := Module.End.exists_eigenvalue F
    obtain ⟨u, hueig⟩ := hγ.exists_hasEigenvector
    exact ⟨u, hueig.2, α, β, γ, hab, congrArg Subtype.val hueig.apply_eq_smul⟩
  · push Not at hdep
    let φ : U →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun x ↦ ![ℓ₁ x, ℓ₂ x]
        map_add' := fun x y ↦ by ext j; fin_cases j <;> simp
        map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp }
    have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      by_contra hxne
      have hx1 : ℓ₁ x = 0 := by simpa [φ] using congrFun hx 0
      have hx2 : ℓ₂ x = 0 := by simpa [φ] using congrFun hx 1
      have hspan_lt : Submodule.span ℂ ({x} : Set U) ≠ ⊤ := fun htop ↦ by
        have h1 : Module.finrank ℂ (Submodule.span ℂ ({x} : Set U)) = 1 :=
          finrank_span_singleton hxne
        rw [htop, finrank_top] at h1; omega
      obtain ⟨y, hynot⟩ : ∃ y : U, y ∉ Submodule.span ℂ ({x} : Set U) := by
        by_contra hall; push Not at hall
        exact hspan_lt (eq_top_iff.mpr fun z _ ↦ hall z)
      have hspan_xy : Submodule.span ℂ ({x} : Set U) ⊔ Submodule.span ℂ ({y} : Set U) = ⊤ := by
        have hdisj : Submodule.span ℂ ({x} : Set U) ⊓ Submodule.span ℂ ({y} : Set U) = ⊥ := by
          rw [eq_bot_iff]; rintro z ⟨hzx, hzy⟩; rw [Submodule.mem_bot]
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzy
          by_cases hc : c = 0
          · simp [hc]
          · exact absurd (by simpa [inv_smul_smul₀ hc] using
              (Submodule.span ℂ ({x} : Set U)).smul_mem c⁻¹ hzx) hynot
        have hgr := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span ℂ ({x} : Set U)) (Submodule.span ℂ ({y} : Set U))
        have hyne : y ≠ 0 := fun h0 ↦ hynot (h0 ▸ Submodule.zero_mem _)
        rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hxne,
          finrank_span_singleton hyne] at hgr
        exact Submodule.eq_top_of_finrank_eq (by omega)
      have hkill_xy : ∀ (α β : ℂ), α * ℓ₁ y + β * ℓ₂ y = 0 → α • ℓ₁ + β • ℓ₂ = 0 :=
        fun α β hxy ↦ LinearMap.ext fun z ↦ by
          have hz : z ∈ Submodule.span ℂ ({x} : Set U) ⊔ Submodule.span ℂ ({y} : Set U) :=
            hspan_xy ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hz with ⟨zx, hzx, zy, hzy, rfl⟩
          obtain ⟨cx, rfl⟩ := Submodule.mem_span_singleton.mp hzx
          obtain ⟨cy, rfl⟩ := Submodule.mem_span_singleton.mp hzy
          simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, LinearMap.map_smul,
            smul_eq_mul, hx1, hx2, mul_zero, zero_add, LinearMap.zero_apply]
          linear_combination cy * hxy
      by_cases hy1 : ℓ₁ y = 0
      · exact hdep 1 0 (Or.inl one_ne_zero) (hkill_xy 1 0 (by simp [hy1]))
      · exact hdep (ℓ₂ y) (-ℓ₁ y) (Or.inr (neg_ne_zero.mpr hy1)) (hkill_xy _ _ (by ring))
    let eφ : U ≃ₗ[ℂ] (Fin 2 → ℂ) := LinearEquiv.ofBijective φ
      ⟨hφ_inj, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj hφ_inj).trans (by
          rw [Module.finrank_pi, Fintype.card_fin]; exact hU2)))⟩
    let e₁ : U := eφ.symm ![1, 0]
    let e₂ : U := eφ.symm ![0, 1]
    have hφ_e₁ : φ e₁ = ![1, 0] := eφ.apply_symm_apply ![1, 0]
    have hφ_e₂ : φ e₂ = ![0, 1] := eφ.apply_symm_apply ![0, 1]
    have h11 : ℓ₁ e₁ = 1 := by simpa [φ] using congrFun hφ_e₁ 0
    have h21 : ℓ₂ e₁ = 0 := by simpa [φ] using congrFun hφ_e₁ 1
    have h12 : ℓ₁ e₂ = 0 := by simpa [φ] using congrFun hφ_e₂ 0
    have h22 : ℓ₂ e₂ = 1 := by simpa [φ] using congrFun hφ_e₂ 1
    have hdecomp : ∀ x : U, x = ℓ₁ x • e₁ + ℓ₂ x • e₂ := fun x ↦ eφ.injective <| by
      change φ x = φ (ℓ₁ x • e₁ + ℓ₂ x • e₂)
      rw [map_add, LinearMap.map_smul, LinearMap.map_smul, hφ_e₁, hφ_e₂]
      ext j; fin_cases j <;> simp [φ]
    have hmemU : ∀ w : Fin 3 → ℂ, ℓ w = 0 → w ∈ U := fun w hw ↦ hker_eq ▸ hw
    let w₀ : U := ⟨T₂ e₁, hmemU _ h21⟩
    let w₁ : U := ⟨T₂ e₂ - T₁ e₁, hmemU _ (by
      rw [map_sub]; change ℓ₂ e₂ - ℓ₁ e₁ = 0; rw [h22, h11, sub_self])⟩
    let w₂ : U := ⟨-T₁ e₂, hmemU _ (by rw [map_neg]; change -(ℓ₁ e₂) = 0; rw [h12, neg_zero])⟩
    let a₀ : ℂ := ℓ₁ w₀; let b₀ : ℂ := ℓ₂ w₀
    let a₁ : ℂ := ℓ₁ w₁; let b₁ : ℂ := ℓ₂ w₁
    let a₂ : ℂ := ℓ₁ w₂; let b₂ : ℂ := ℓ₂ w₂
    by_cases ha₂ : a₂ = 0
    · have he₂_ne : e₂ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← h22, h0, map_zero])
      have hw₂_eq : w₂ = b₂ • e₂ := by
        have h := hdecomp w₂; rwa [show ℓ₁ w₂ = 0 from ha₂, zero_smul, zero_add] at h
      have hT₁e₂ : T₁ e₂ = (-b₂) • e₂.1 := by
        have h1 : -T₁ e₂ = b₂ • e₂.1 := congrArg Subtype.val hw₂_eq
        calc T₁ e₂ = -(-T₁ e₂) := (neg_neg _).symm
          _ = -(b₂ • e₂.1) := by rw [h1]
          _ = (-b₂) • e₂.1 := (neg_smul _ _).symm
      exact ⟨e₂, he₂_ne, 1, 0, -b₂, Or.inl one_ne_zero, by simp [hT₁e₂]⟩
    · let P : Polynomial ℂ :=
        Polynomial.C (-a₂) * Polynomial.X ^ 3 + Polynomial.C (b₂ - a₁) * Polynomial.X ^ 2 +
        Polynomial.C (b₁ - a₀) * Polynomial.X + Polynomial.C b₀
      have hP3 : P.coeff 3 = -a₂ := by
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      have hPpos : 0 < P.degree := by
        have hne : P ≠ 0 := fun h0 ↦ neg_ne_zero.mpr ha₂ (by rw [← hP3, h0, Polynomial.coeff_zero])
        have hle : 3 ≤ P.natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by rw [hP3]; exact neg_ne_zero.mpr ha₂)
        rw [Polynomial.degree_eq_natDegree hne]; exact_mod_cast (by omega : 0 < P.natDegree)
      obtain ⟨lam, hlam⟩ := Complex.exists_root hPpos
      have hPeval : b₀ + b₁ * lam + b₂ * lam ^ 2 = lam * (a₀ + a₁ * lam + a₂ * lam ^ 2) := by
        have h := hlam
        simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h
        linear_combination h
      let u : U := e₁ + lam • e₂
      have hune : u ≠ 0 := fun h0 ↦ one_ne_zero <| by
        have h := congrArg ℓ₁ h0
        simp only [u, map_add, LinearMap.map_smul, h11, h12, smul_eq_mul, mul_zero, add_zero,
          map_zero] at h
        exact h
      refine ⟨u, hune, -lam, 1, a₀ + a₁ * lam + a₂ * lam ^ 2, Or.inr one_ne_zero, ?_⟩
      have hcomb : (-lam) • T₁ u + (1 : ℂ) • T₂ u =
          w₀.1 + lam • w₁.1 + (lam ^ 2) • w₂.1 := by
        simp only [u, w₀, w₁, w₂, map_add, LinearMap.map_smul, one_smul]
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hcomb, congrArg Subtype.val (hdecomp w₀), congrArg Subtype.val (hdecomp w₁),
        congrArg Subtype.val (hdecomp w₂)]
      ext i
      simp only [u, a₀, a₁, a₂, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hPeval * e₂.1 i

/-! ### Pure \(M_{3 \times 6}(\mathbb{C})\) Type II slice obstruction -/

/-- **Type II pencil slice-sum obstruction in \(M_{3 \times 6}(\mathbb{C})\).** If
\(V_{P'} \le M_{3 \times 6}(\mathbb{C})\) avoids rank \(1\), then
\(\dim_{\mathbb{C}} V_{P'} + 2 \le \dim_{\mathbb{C}} W(s, 1) + \dim_{\mathbb{C}} W(1, 0) +
\dim_{\mathbb{C}} W(0, 1)\) cannot hold for all \(s \in \{1, 2, 3\}\), where
\(W(u, v) = V_{P'} \cap \operatorname{ran}(\mathrm{typeIISliceLin}\, u\, v)\). -/
theorem not_typeII_slices_of_finrank_sum_ge {VP : Submodule ℂ Mat36}
    (hno1 : ∀ Y ∈ VP, Y ≠ 0 → 2 ≤ Y.rank)
    (hsum : ∀ s : ℂ, s = 1 ∨ s = 2 ∨ s = 3 →
      Module.finrank ℂ VP + 2 ≤
        Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin s 1) : Submodule ℂ Mat36) +
        Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin 1 0) : Submodule ℂ Mat36) +
        Module.finrank ℂ (VP ⊓ LinearMap.range (typeIISliceLin 0 1) : Submodule ℂ Mat36)) :
    False := by
  let W : ℂ → ℂ → Submodule ℂ Mat36 :=
    fun u v ↦ VP ⊓ LinearMap.range (typeIISliceLin u v)
  have hspan_le1 : ∀ v : Fin 3 → ℂ,
      Module.finrank ℂ (Submodule.span ℂ ({v} : Set (Fin 3 → ℂ))) ≤ 1 := fun v ↦ by
      by_cases hv : v = 0
      · subst hv; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton hv]
  have hcol5_zero : ∀ Y ∈ VP, (∀ i : Fin 3, Y i 0 = 0 ∧ Y i 1 = 0 ∧ Y i 2 = 0 ∧
      Y i 3 = 0 ∧ Y i 4 = 0) → Y = 0 := fun Y hY hz ↦ by
    by_contra hYne
    have hle1 : Y.rank ≤ 1 := by
      have hran : LinearMap.range Y.mulVecLin ≤ Submodule.span ℂ {Y.col 5} := by
        rintro _ ⟨v, rfl⟩
        have hvec : Y *ᵥ v = v 5 • Y.col 5 := by
          ext i; have hi := hz i
          simp only [mulVec, dotProduct, Fin.sum_univ_six, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1,
            hi.2.2.2.2, zero_mul, zero_add, Pi.smul_apply, smul_eq_mul, col_apply]; ring
        rw [mulVecLin_apply, hvec]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      exact (Submodule.finrank_mono hran).trans (hspan_le1 _)
    have := hno1 Y hY hYne; omega
  have hW10_01 : (W 1 0 ⊓ W 0 1 : Submodule ℂ Mat36) = ⊥ := by
    rw [eq_bot_iff]; rintro Y ⟨⟨hY, ⟨M₁, hM₁⟩⟩, ⟨_, ⟨M₂, hM₂⟩⟩⟩; rw [Submodule.mem_bot]
    refine hcol5_zero Y hY fun i ↦ ?_
    have h1 := fun j ↦ congrFun (congrFun hM₁ i) j
    have h2 := fun j ↦ congrFun (congrFun hM₂ i) j
    simp only [typeIISliceLin_apply] at h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using (h2 0).symm
    · simpa using (h1 1).symm
    · simpa using (h2 2).symm
    · simpa using (h1 3).symm
    · simpa using (h1 4).symm
  let col3 : Mat36 →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun Y i ↦ Y i 3
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hW10_ker : W 1 0 ≤ VP ⊓ LinearMap.ker col3 := fun Y ⟨hY, ⟨M, hM⟩⟩ ↦ ⟨hY, by
    ext i; have h := congrFun (congrFun hM i) 3
    simp only [typeIISliceLin_apply] at h
    norm_num at h; exact h.symm⟩
  have hW01_ker : W 0 1 ≤ VP ⊓ LinearMap.ker col3 := fun Y ⟨hY, ⟨M, hM⟩⟩ ↦ ⟨hY, by
    ext i; have h := congrFun (congrFun hM i) 3
    simp only [typeIISliceLin_apply] at h
    norm_num at h; exact h.symm⟩
  have hker_ge : Module.finrank ℂ (W 1 0) + Module.finrank ℂ (W 0 1) ≤
      Module.finrank ℂ (VP ⊓ LinearMap.ker col3 : Submodule ℂ Mat36) := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq (W 1 0) (W 0 1)
    rw [hW10_01, finrank_bot, add_zero] at hgr
    exact hgr ▸ Submodule.finrank_mono (sup_le hW10_ker hW01_ker)
  have hrn_VP : Module.finrank ℂ (VP.map col3) +
      Module.finrank ℂ (VP ⊓ LinearMap.ker col3 : Submodule ℂ Mat36) = Module.finrank ℂ VP := by
    have h := LinearMap.finrank_range_add_finrank_ker (col3.domRestrict VP)
    rwa [show LinearMap.range (col3.domRestrict VP) = VP.map col3 by ext v; simp,
      ← Submodule.finrank_map_subtype_eq VP,
      show (LinearMap.ker (col3.domRestrict VP)).map VP.subtype =
        (VP ⊓ LinearMap.ker col3 : Submodule ℂ Mat36) by ext Y; simp [and_comm]] at h
  let K : ℂ → Submodule ℂ Mat36 := fun s ↦ W s 1 ⊓ LinearMap.ker col3
  let H : Submodule ℂ Mat36 :=
    { carrier := {Y ∈ VP | ∀ i : Fin 3, Y i 2 = 0 ∧ Y i 3 = 0 ∧ Y i 4 = 0}
      zero_mem' := ⟨VP.zero_mem, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
      add_mem' := fun h1 h2 ↦ ⟨VP.add_mem h1.1 h2.1, fun i ↦ by
        simp [(h1.2 i).1, (h1.2 i).2.1, (h1.2 i).2.2, (h2.2 i).1, (h2.2 i).2.1, (h2.2 i).2.2]⟩
      smul_mem' := fun c _ h ↦ ⟨VP.smul_mem c h.1, fun i ↦ by
        simp [(h.2 i).1, (h.2 i).2.1, (h.2 i).2.2]⟩ }
  have hH_le4 : Module.finrank ℂ H ≤ 4 :=
    finrank_le_four_of_typeII_cols234_zero (fun Y hY ↦ hno1 Y hY.1) (fun Y hY ↦ hY.2)
  have hK_form : ∀ s : ℂ, s ≠ 0 → ∀ Y ∈ K s,
      (∀ i : Fin 3, Y i 0 = s * Y i 1 ∧ Y i 2 = 0 ∧ Y i 3 = 0 ∧ Y i 4 = 0) := by
    intro s hs Y ⟨⟨_, ⟨M, hM⟩⟩, hY3⟩ i
    have hj := fun j ↦ congrFun (congrFun hM i) j
    simp only [typeIISliceLin_apply] at hj
    have h0 : Y i 0 = s * M i 0 := by simpa using (hj 0).symm
    have h1 : Y i 1 = M i 0 := by simpa using (hj 1).symm
    have h2 : Y i 2 = s ^ 2 * M i 1 := by simpa using (hj 2).symm
    have h3 : Y i 3 = s * M i 1 := by simpa using (hj 3).symm
    have h4 : Y i 4 = M i 1 := by simpa using (hj 4).symm
    have hY3i : Y i 3 = 0 := congrFun hY3 i
    have hM1 : M i 1 = 0 := (mul_eq_zero.mp (h3.symm.trans hY3i)).resolve_left hs
    exact ⟨by rw [h0, h1], by rw [h2, hM1, mul_zero], hY3i, by rw [h4, hM1]⟩
  have hK_le_H : ∀ s : ℂ, s ≠ 0 → K s ≤ H := fun s hs Y hY ↦
    ⟨hY.1.1, fun i ↦ (hK_form s hs Y hY i).2⟩
  let col1 : Mat36 →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun Y i ↦ Y i 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcol1_inj : ∀ s : ℂ, s ≠ 0 → Function.Injective (col1.domRestrict (K s)) :=
    fun s hs ↦ (injective_iff_map_eq_zero _).mpr fun ⟨Y, hY⟩ h0 ↦ Subtype.ext <| by
      refine hcol5_zero Y hY.1.1 fun i ↦ ?_
      have hf := hK_form s hs Y hY i
      have h1 : Y i 1 = 0 := congrFun h0 i
      exact ⟨by rw [hf.1, h1, mul_zero], h1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
  have hK_dim2 : ∀ s : ℂ, s = 1 ∨ s = 2 ∨ s = 3 → Module.finrank ℂ (K s) = 2 := by
    intro s hs
    have hsne : s ≠ 0 := by rcases hs with rfl | rfl | rfl <;> norm_num
    have hge2 : 2 ≤ Module.finrank ℂ (K s) := by
      have hrn_W : Module.finrank ℂ ((W s 1).map col3) + Module.finrank ℂ (K s) =
          Module.finrank ℂ (W s 1) := by
        have h := LinearMap.finrank_range_add_finrank_ker (col3.domRestrict (W s 1))
        rwa [show LinearMap.range (col3.domRestrict (W s 1)) = (W s 1).map col3 by ext v; simp,
          ← Submodule.finrank_map_subtype_eq (W s 1),
          show (LinearMap.ker (col3.domRestrict (W s 1))).map (W s 1).subtype = K s by
            ext Y; simp [K, and_comm]] at h
      have hmono : Module.finrank ℂ ((W s 1).map col3) ≤ Module.finrank ℂ (VP.map col3) :=
        Submodule.finrank_mono (Submodule.map_mono inf_le_left)
      have hS := hsum s hs
      change Module.finrank ℂ VP + 2 ≤ Module.finrank ℂ (W s 1) + Module.finrank ℂ (W 1 0) +
        Module.finrank ℂ (W 0 1) at hS
      omega
    have hle3 : Module.finrank ℂ (K s) ≤ 3 := by
      rw [← LinearMap.finrank_range_of_inj (hcol1_inj s hsne)]
      exact (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_fin])
    have hne3 : Module.finrank ℂ (K s) ≠ 3 := fun h3 ↦ by
      let e := LinearEquiv.ofBijective (col1.domRestrict (K s))
        ⟨hcol1_inj s hsne, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
          ((LinearMap.finrank_range_of_inj (hcol1_inj s hsne)).trans
            (by rw [Module.finrank_pi, Fintype.card_fin]; exact h3)))⟩
      let T : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
        { toFun := fun a i ↦ (e.symm a).1 i 5
          map_add' := fun a b ↦ by ext i; simp [map_add]
          map_smul' := fun c a ↦ by ext i; simp }
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
      obtain ⟨a, haeig⟩ := hμ.exists_hasEigenvector
      set Y : Mat36 := (e.symm a).1
      have hYK : Y ∈ K s := (e.symm a).2
      have hY1 : ∀ i, Y i 1 = a i := fun i ↦ congrFun (e.apply_symm_apply a) i
      have hY5 : ∀ i, Y i 5 = μ * a i := fun i ↦ congrFun haeig.apply_eq_smul i
      have hYne : Y ≠ 0 := fun h0 ↦ haeig.2 (funext fun i ↦ by rw [← hY1 i, h0]; rfl)
      have hYrk : Y.rank ≤ 1 := by
        have hran : LinearMap.range Y.mulVecLin ≤ Submodule.span ℂ {a} := by
          rintro _ ⟨v, rfl⟩
          have hvec : Y *ᵥ v = (s * v 0 + v 1 + μ * v 5) • a := by
            ext i; have hf := hK_form s hsne Y hYK i
            simp only [mulVec, dotProduct, Fin.sum_univ_six, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2,
              hY1 i, hY5 i, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul]; ring
          rw [mulVecLin_apply, hvec]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        exact (Submodule.finrank_mono hran).trans (hspan_le1 _)
      have := hno1 Y hYK.1.1 hYne; omega
    omega
  have hK1_dim : Module.finrank ℂ (K 1) = 2 := hK_dim2 1 (Or.inl rfl)
  have hK2_dim : Module.finrank ℂ (K 2) = 2 := hK_dim2 2 (Or.inr (Or.inl rfl))
  have hK3_dim : Module.finrank ℂ (K 3) = 2 := hK_dim2 3 (Or.inr (Or.inr rfl))
  have hK12_disj : (K 1 ⊓ K 2 : Submodule ℂ Mat36) = ⊥ := by
    rw [eq_bot_iff]; rintro Y ⟨h1, h2⟩; rw [Submodule.mem_bot]
    refine hcol5_zero Y h1.1.1 fun i ↦ ?_
    have hf1 := hK_form 1 one_ne_zero Y h1 i
    have hf2 := hK_form 2 (by norm_num) Y h2 i
    have hY1 : Y i 1 = 0 := by linear_combination hf1.1 - hf2.1
    exact ⟨by rw [hf1.1, hY1, mul_zero], hY1, hf1.2.1, hf1.2.2.1, hf1.2.2.2⟩
  have hH_eq : K 1 ⊔ K 2 = H := by
    have hle : K 1 ⊔ K 2 ≤ H := sup_le (hK_le_H 1 one_ne_zero) (hK_le_H 2 (by norm_num))
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq (K 1) (K 2)
    rw [hK12_disj, finrank_bot, add_zero, hK1_dim, hK2_dim] at hgr
    have hmono := Submodule.finrank_mono hle
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  let U : ℂ → Submodule ℂ (Fin 3 → ℂ) := fun s ↦ (K s).map col1
  have hU_dim : ∀ s : ℂ, s = 1 ∨ s = 2 ∨ s = 3 → Module.finrank ℂ (U s) = 2 := fun s hs ↦ by
    have hsne : s ≠ 0 := by rcases hs with rfl | rfl | rfl <;> norm_num
    rw [show U s = LinearMap.range (col1.domRestrict (K s)) by ext v; simp [U],
      LinearMap.finrank_range_of_inj (hcol1_inj s hsne), hK_dim2 s hs]
  have hU3_le1 : U 3 ≤ U 1 := by
    rintro a ⟨Y₃, hY₃, rfl⟩
    have hY₃_sup : Y₃ ∈ K 1 ⊔ K 2 := hH_eq.symm ▸ hK_le_H 3 (by norm_num) hY₃
    rcases Submodule.mem_sup.mp hY₃_sup with ⟨Y₁, hY₁, Y₂, hY₂, hEq⟩
    refine ⟨-Y₁, (K 1).neg_mem hY₁, funext fun i ↦ ?_⟩
    have hf1 := hK_form 1 one_ne_zero Y₁ hY₁ i
    have hf2 := hK_form 2 (by norm_num) Y₂ hY₂ i
    have hf3 := hK_form 3 (by norm_num) Y₃ hY₃ i
    have h0 := congrFun (congrFun hEq i) 0
    have h1 := congrFun (congrFun hEq i) 1
    simp only [Matrix.add_apply, hf1.1, hf2.1, hf3.1] at h0 h1
    change -Y₁ i 1 = Y₃ i 1; linear_combination h0 - 2 * h1
  have hU3_le2 : U 3 ≤ U 2 := by
    rintro a ⟨Y₃, hY₃, rfl⟩
    have hY₃_sup : Y₃ ∈ K 1 ⊔ K 2 := hH_eq.symm ▸ hK_le_H 3 (by norm_num) hY₃
    rcases Submodule.mem_sup.mp hY₃_sup with ⟨Y₁, hY₁, Y₂, hY₂, hEq⟩
    refine ⟨(2 : ℂ)⁻¹ • Y₂, (K 2).smul_mem _ hY₂, funext fun i ↦ ?_⟩
    have hf1 := hK_form 1 one_ne_zero Y₁ hY₁ i
    have hf2 := hK_form 2 (by norm_num) Y₂ hY₂ i
    have hf3 := hK_form 3 (by norm_num) Y₃ hY₃ i
    have h0 := congrFun (congrFun hEq i) 0
    have h1 := congrFun (congrFun hEq i) 1
    simp only [Matrix.add_apply, hf1.1, hf2.1, hf3.1] at h0 h1
    change (2 : ℂ)⁻¹ * Y₂ i 1 = Y₃ i 1; linear_combination (2 : ℂ)⁻¹ * (h0 - h1)
  have hU1_eq3 : U 1 = U 3 :=
    (Submodule.eq_of_le_of_finrank_eq hU3_le1
      ((hU_dim 3 (Or.inr (Or.inr rfl))).trans (hU_dim 1 (Or.inl rfl)).symm)).symm
  have hU2_eq3 : U 2 = U 3 :=
    (Submodule.eq_of_le_of_finrank_eq hU3_le2
      ((hU_dim 3 (Or.inr (Or.inr rfl))).trans (hU_dim 2 (Or.inr (Or.inl rfl))).symm)).symm
  let e₁ : K 1 ≃ₗ[ℂ] U 3 := LinearEquiv.ofBijective
    ((col1.domRestrict (K 1)).codRestrict (U 3) fun Y ↦ hU1_eq3 ▸ ⟨Y.1, Y.2, rfl⟩)
    ⟨fun _ _ h ↦ hcol1_inj 1 one_ne_zero (congrArg Subtype.val h),
     fun ⟨a, ha⟩ ↦ by
       obtain ⟨Y, hY, hEq⟩ : a ∈ U 1 := hU1_eq3.symm ▸ ha
       exact ⟨⟨Y, hY⟩, Subtype.ext hEq⟩⟩
  let e₂ : K 2 ≃ₗ[ℂ] U 3 := LinearEquiv.ofBijective
    ((col1.domRestrict (K 2)).codRestrict (U 3) fun Y ↦ hU2_eq3 ▸ ⟨Y.1, Y.2, rfl⟩)
    ⟨fun _ _ h ↦ hcol1_inj 2 (by norm_num) (congrArg Subtype.val h),
     fun ⟨a, ha⟩ ↦ by
       obtain ⟨Y, hY, hEq⟩ : a ∈ U 2 := hU2_eq3.symm ▸ ha
       exact ⟨⟨Y, hY⟩, Subtype.ext hEq⟩⟩
  let T₁ : U 3 →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun a i ↦ (e₁.symm a).1 i 5
      map_add' := fun a b ↦ by ext i; simp [map_add]
      map_smul' := fun c a ↦ by ext i; simp }
  let T₂ : U 3 →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun a i ↦ (e₂.symm a).1 i 5
      map_add' := fun a b ↦ by ext i; simp [map_add]
      map_smul' := fun c a ↦ by ext i; simp }
  obtain ⟨u, hune, α, β, γ, hab, hcomb⟩ :=
    exists_rank_le_one_of_two_maps_from_plane (hU_dim 3 (Or.inr (Or.inr rfl))) T₁ T₂
  set Y₁ : Mat36 := (e₁.symm u).1
  set Y₂ : Mat36 := (e₂.symm u).1
  have hY₁K : Y₁ ∈ K 1 := (e₁.symm u).2
  have hY₂K : Y₂ ∈ K 2 := (e₂.symm u).2
  have hY₁1 : ∀ i, Y₁ i 1 = u.1 i := fun i ↦
    congrFun (congrArg Subtype.val (e₁.apply_symm_apply u)) i
  have hY₂1 : ∀ i, Y₂ i 1 = u.1 i := fun i ↦
    congrFun (congrArg Subtype.val (e₂.apply_symm_apply u)) i
  set Y : Mat36 := α • Y₁ + β • Y₂
  have hYVP : Y ∈ VP := VP.add_mem (VP.smul_mem α hY₁K.1.1) (VP.smul_mem β hY₂K.1.1)
  have hY_cols : ∀ i : Fin 3, Y i 0 = (α + 2 * β) * u.1 i ∧ Y i 1 = (α + β) * u.1 i ∧
      Y i 2 = 0 ∧ Y i 3 = 0 ∧ Y i 4 = 0 ∧ Y i 5 = γ * u.1 i := fun i ↦ by
    have hf1 := hK_form 1 one_ne_zero Y₁ hY₁K i
    have hf2 := hK_form 2 (by norm_num) Y₂ hY₂K i
    have h5 := congrFun hcomb i
    simp only [Y, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hf1.1, hf1.2.1, hf1.2.2.1,
      hf1.2.2.2, hf2.1, hf2.2.1, hf2.2.2.1, hf2.2.2.2, hY₁1 i, hY₂1 i]
    refine ⟨by ring, by ring, by ring, by ring, by ring, ?_⟩
    simpa [T₁, T₂, Y₁, Y₂] using h5
  have hYne : Y ≠ 0 := fun h0 ↦ hune <| Subtype.ext <| funext fun i ↦ by
    have hc := hY_cols i
    have h00 : (α + 2 * β) * u.1 i = 0 := by rw [← hc.1, h0]; rfl
    have h01 : (α + β) * u.1 i = 0 := by rw [← hc.2.1, h0]; rfl
    have hβu : β * u.1 i = 0 := by linear_combination h00 - h01
    have hαu : α * u.1 i = 0 := by linear_combination h01 - hβu
    rcases hab with hα | hβ
    · exact (mul_eq_zero.mp hαu).resolve_left hα
    · exact (mul_eq_zero.mp hβu).resolve_left hβ
  have hYrk : Y.rank ≤ 1 := by
    have hran : LinearMap.range Y.mulVecLin ≤ Submodule.span ℂ {u.1} := by
      rintro _ ⟨v, rfl⟩
      have hvec : Y *ᵥ v = ((α + 2 * β) * v 0 + (α + β) * v 1 + γ * v 5) • u.1 := by
        ext i; have hc := hY_cols i
        simp only [mulVec, dotProduct, Fin.sum_univ_six, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
          hc.2.2.2.2.1, hc.2.2.2.2.2, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul]; ring
      rw [mulVecLin_apply, hvec]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact (Submodule.finrank_mono hran).trans (hspan_le1 _)
  have := hno1 Y hYVP hYne; omega

end Kraus

end
