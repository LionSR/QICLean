/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Torus
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Sites.Relabel
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Norm.ContractionChain
import QICLean.ManyBody.ChargeTransport.Fluctuations
import QICLean.ManyBody.ChargeTransport.TorusGapped
import QICLean.ManyBody.Dynamics.RapidDecay

/-!
# The Lieb–Schultz–Mattis theorem in every dimension

A translation on the torus moves through one boundary of the half torus the charge of one hyperplane
slice. For a translation-invariant charge-conserving Hamiltonian with a unique gapped ground state
the index theorem makes the expected charge of a slice close to an integer. Since the total charge
is an integer and is shared equally by the slices, the charge of a slice is exactly an integer when
the torus is large. A noninteger filling per slice therefore excludes a uniform gap above a unique
ground state, and so does a half-odd-integer spin at each of an odd number of sites per slice.

## Main definitions

* `ManyBody.torusShift` — the translation by one site in a direction of the torus.
* `ManyBody.torusSlice` — the hyperplane slice with a given coordinate.

## Main results

* `ManyBody.exists_hasRapidDecay_sliceCharge` — the Lieb–Schultz–Mattis theorem of Bachmann, Bols,
  De Roeck and Fraas.
* `ManyBody.exists_forall_charge_eq_mul` — for large tori the ground state charge is an integer
  multiple of the number of slices, and the charge of a slice is that integer.
* `ManyBody.exists_forall_not_isGapped_of_not_dvd` — no uniform gap at noninteger filling.
* `ManyBody.exists_forall_not_isGapped_of_halfOddInteger` — no uniform gap for half-odd-integer
  spins.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: example two`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

variable {d L : ℕ}

/-- The translation `x ↦ x + e_j` of the torus. -/
def torusShift (L : ℕ) (j : Fin d) : Equiv.Perm (Fin d → ZMod L) :=
  Equiv.addRight (Pi.single j 1)

theorem torusShift_apply (j : Fin d) (x : Fin d → ZMod L) :
    torusShift L j x = x + Pi.single j 1 := rfl

/-- The hyperplane slice `{x | x_j = a}` of the torus. Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, Section `sec: example two`, where it is denoted `[a]`. -/
def torusSlice [NeZero L] (j : Fin d) (a : ZMod L) : Finset (Fin d → ZMod L) := {x | x j = a}

section Shift

variable [NeZero L]

theorem mem_torusSlice {j : Fin d} {a : ZMod L} {x : Fin d → ZMod L} :
    x ∈ torusSlice j a ↔ x j = a := by simp [torusSlice]

theorem torusSlice_subset_torusStrip (j : Fin d) (a : ZMod L) (w : ℕ) :
    torusSlice j a ⊆ torusStrip j a w := fun x hx ↦ by
  rw [mem_torusSlice] at hx
  simp [mem_torusStrip, hx]

/-- The translate of a region is contained in its neighbourhood of radius `1`. -/
theorem image_torusShift_subset (j : Fin d) (S : Finset (Fin d → ZMod L)) :
    S.image (torusShift L j) ⊆ graphNeighborhood (torusGraph d L) S 1 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  refine mem_graphNeighborhood.mpr ⟨x, hx, ?_⟩
  rcases eq_or_ne x (torusShift L j x) with h | h
  · rw [← h, SimpleGraph.edist_self]
    exact zero_le
  · refine (SimpleGraph.edist_eq_one_iff_adj.mpr ?_).le
    rw [torusGraph, SimpleGraph.circulantGraph_adj]
    exact ⟨h, Or.inr ⟨j, by rw [torusShift_apply, add_sub_cancel_left]⟩⟩

/-- The charge of the translated half torus: a translation removes the slice at `0` and adds the
slice at `L / 2`. -/
theorem sum_halfTorus_torusShift {M : Type*} [AddCommGroup M] (q : (Fin d → ZMod L) → M)
    (j : Fin d) : ∑ x ∈ halfTorus j, q (torusShift L j x) =
      ∑ x ∈ halfTorus j, q x - ∑ x ∈ torusSlice j 0, q x +
        ∑ x ∈ torusSlice j ((L / 2 : ℕ) : ZMod L), q x := by
  have hL := NeZero.pos L
  have hhalf : ((L / 2 : ℕ) : ZMod L).val = L / 2 := ZMod.val_natCast_of_lt (by omega)
  have h1 : ∑ x ∈ halfTorus j, q (torusShift L j x) =
      ∑ x, if (x j - 1).val < L / 2 then q x else 0 := by
    rw [halfTorus, Finset.sum_filter,
      ← Equiv.sum_comp (torusShift L j) fun x ↦ if (x j - 1).val < L / 2 then q x else 0]
    simp [torusShift_apply]
  rw [h1, sub_add_eq_add_sub, eq_sub_iff_add_eq, halfTorus, torusSlice, torusSlice,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := (x j).val_lt
  have h2 : x j = ((L / 2 : ℕ) : ZMod L) ↔ (x j).val = L / 2 := by
    conv_rhs => rw [← hhalf, (ZMod.val_injective L).eq_iff]
  by_cases h0 : x j = 0
  · have h3 : ¬ ((0 : ZMod L) - 1).val < L / 2 := by
      rcases Nat.lt_or_ge L 2 with hL2 | hL2
      · omega
      · obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
        rw [zero_sub, ZMod.val_neg_one]
        omega
    simp only [h2]
    rw [h0, ite_eq_right h3, ite_eq_left rfl, ZMod.val_zero]
    rcases Nat.eq_zero_or_pos (L / 2) with h | h
    · simp [h]
    · simp [h, h.ne]
  · have hpos : 0 < (x j).val := Nat.pos_of_ne_zero fun h ↦ h0 ((ZMod.val_eq_zero _).mp h)
    have h3 : (x j - 1).val = (x j).val - 1 := by
      have h1L : (1 : ZMod L).val = 1 := by
        rw [ZMod.val_one'' (by omega)]
      rw [ZMod.val_sub (by omega), h1L]
    simp only [h2]
    rw [h3, ite_eq_right h0, add_zero]
    split_ifs <;> first | omega | simp

end Shift

/-! ### The theorem -/

section Covariance

variable [NeZero L] {α : Type*} [Fintype α] [DecidableEq α]
  {q : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
    (Config fun _ : Fin d → ZMod L ↦ α) ℂ} {j : Fin d}

/-- Conjugation by the translation shifts the charge of a sum of sites. -/
private theorem conj_sum (hcov : ∀ v, sitePermOp (torusShift L j) * q v *
    (sitePermOp (torusShift L j))ᴴ = q (torusShift L j v)) (D : Finset (Fin d → ZMod L)) :
    sitePermOp (torusShift L j) * regionCharge q D * (sitePermOp (torusShift L j))ᴴ =
      ∑ v ∈ D, q (torusShift L j v) := by
  rw [regionCharge, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ ↦ hcov v

end Covariance

/-- **The Lieb–Schultz–Mattis theorem in every dimension.** Fix the dimension of the torus, a gap
`δ`, the constants of a uniformly local interaction and a bound `m` on the on-site charges. There is
a function `g` of rapid decay such that the following holds for every side length `L`, every
direction `j` and every system of identical spins on the torus `ℤ_L^d`. Let the Hamiltonian of such
an interaction with Hermitian terms, each conserving the total charge, and the on-site charges be
invariant under the translation by one site in the direction `j`, and let the Hamiltonian have a
unique ground state `Ω` with a gap at least `δ`. Then the expected charge `⟨Ω, Q_{[0]} Ω⟩` of the
slice `{x_j = 0}` is within `g(L)` of an integer. Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, Section `sec: example two`. -/
theorem exists_hasRapidDecay_sliceCharge (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ) (b₀ m : ℝ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {E : ℝ} {Ω : EuclideanSpace ℂ (Config fun _ : Fin d → ZMod L ↦ α)},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * q v * (sitePermOp (torusShift L j))ᴴ =
        q (torusShift L j v)) →
      ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∃ k : ℤ, ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (regionCharge q (torusSlice j 0)) Ω⟫_ℂ - k‖ ≤ g L := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_transportedCharge_of_isGapped d hδ R vR b₀ m
    (hasRapidDecay_ite 1) |m|
  refine ⟨g, hg, ?_⟩
  intro L _ j α _ _ ι _ T Φ q E Ω hΦ hHerm hq hm hcons hinv hcov hΩ hgap hline
  have hf : (if L < 1 then (1 : ℝ) else 0) = 0 := ite_eq_right (by have := NeZero.pos L; omega)
  set W := sitePermOp (α := α) (torusShift L j) with hW
  have hWu : W ∈ unitaryGroup _ ℂ := sitePermOp_mem_unitary _
  have hWU : Wᴴ ∈ unitaryGroup _ ℂ := Unitary.star_mem hWu
  have hcomm : Commute Wᴴ Φ.hamiltonian := by
    have h1 := hinv.star_star
    rwa [star_eq_conjTranspose, star_eq_conjTranspose,
      (Φ.isHermitian_hamiltonian hHerm).eq] at h1
  obtain ⟨a, ha⟩ := exists_apply_eq_smul_of_commute hcomm hline
  have hslice := hq.isHermitian_regionCharge (torusSlice j 0)
  obtain ⟨k, hk⟩ := h L j (U := Wᴴ) (Tm := -regionCharge q (torusSlice j 0))
    (Tp := regionCharge q (torusSlice j ((L / 2 : ℕ) : ZMod L))) hΦ hHerm hq hm hcons hΩ hgap
    hline hWU
    (fun S A hA n ↦ by
      rw [conjTranspose_conjTranspose]
      have h1 := sitePermOp_mul_mul_conjTranspose_mem_supportedOperators (torusShift L j) hA
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases S.eq_empty_or_nonempty with rfl | hS
        · exact ⟨_, by simpa using h1, by simp [hW]⟩
        · refine ⟨0, zero_mem _, ?_⟩
          rw [sub_zero, hW, norm_sitePermOp_mul_mul_conjTranspose, ite_eq_left one_pos, one_mul]
          exact le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast hS.card_pos)
      · refine ⟨_, supportedOperators_mono ((image_torusShift_subset j S).trans
          (graphNeighborhood_mono _ _ hn)) h1, ?_⟩
        rw [hW, sub_self, norm_zero, ite_eq_right (by omega)]
        simp)
    hslice.neg (hq.isHermitian_regionCharge _)
    (neg_mem (supportedOperators_mono (torusSlice_subset_torusStrip j 0 _)
      (hq.regionCharge_mem _)))
    (supportedOperators_mono (torusSlice_subset_torusStrip j _ _) (hq.regionCharge_mem _))
    (by
      rw [conjTranspose_conjTranspose, conj_sum hcov, sum_halfTorus_torusShift, hf]
      refine le_of_eq (norm_eq_zero.mpr ?_)
      simp only [regionCharge]
      abel)
    (by
      rw [hf]
      refine le_of_eq (norm_eq_zero.mpr (sub_eq_zero.mpr ?_))
      have h1 := hermitianUnitaryPath_add_of_commute _ _
        ((hq.commute_regionCharge (halfTorus j) (torusSlice j 0)).neg_right) (2 * Real.pi)
      have h2 : hermitianUnitaryPath (-regionCharge q (torusSlice j 0)) (2 * Real.pi) = 1 := by
        have h3 := SpectralFilter.hermitianUnitaryPath_mul_neg
          (regionCharge q (torusSlice j 0)) (2 * Real.pi)
        rw [hq.hermitianUnitaryPath_two_pi, one_mul] at h3
        rw [← h3]
        simp [hermitianUnitaryPath]
      rw [h1, h2, hq.hermitianUnitaryPath_two_pi, one_mul])
    (by
      rw [norm_neg]
      refine (norm_regionCharge_le (fun v ↦ (hm v).trans (le_abs_self m)) _).trans ?_
      rw [mul_comm]
      gcongr
      exact Finset.card_le_univ _)
    (by
      rw [hf]
      refine (vectorVariance_le hΩ _ a).trans ?_
      rw [ha, sub_self, norm_zero]
      norm_num)
  refine ⟨-k, ?_⟩
  rw [map_neg, _root_.neg_apply, inner_neg_right] at hk
  rw [← norm_neg]
  convert hk using 2
  push_cast
  ring

/-! ### Exact filling -/

section Filling

variable [NeZero L]

/-- The expectation of `A` in a joint eigenvector of a unitary matrix does not change when `A` is
conjugated by it. -/
private theorem inner_conj_apply {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ}
    (hW : Wᴴ ∈ unitaryGroup n ℂ) {Ω : EuclideanSpace ℂ n} (hΩ : ‖Ω‖ = 1) {a : ℂ}
    (ha : toEuclideanCLM (𝕜 := ℂ) Wᴴ Ω = a • Ω) (A : Matrix n n ℂ) :
    ⟪Ω, toEuclideanCLM (𝕜 := ℂ) (W * A * Wᴴ) Ω⟫_ℂ = ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ := by
  have h1 : ‖a‖ = 1 := by
    have h := norm_apply_of_mem_unitaryGroup hW Ω
    rwa [ha, norm_smul, hΩ, mul_one] at h
  have h2 : (toEuclideanCLM (𝕜 := ℂ) W) = (toEuclideanCLM (𝕜 := ℂ) Wᴴ).adjoint := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose,
      conjTranspose_conjTranspose]
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h2,
    ContinuousLinearMap.adjoint_inner_right, ha, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]
  simp

/-- The translate of a slice is the next slice. -/
private theorem sum_torusSlice_torusShift {M : Type*} [AddCommMonoid M]
    (q : (Fin d → ZMod L) → M) (j : Fin d) (a : ZMod L) :
    ∑ x ∈ torusSlice j a, q (torusShift L j x) = ∑ x ∈ torusSlice j (a + 1), q x :=
  Finset.sum_equiv (torusShift L j) (fun x ↦ by simp [mem_torusSlice, torusShift_apply])
    fun _ _ ↦ rfl

/-- The total charge is the sum of the charges of the slices. -/
private theorem sum_regionCharge_torusSlice {n : Type*} (q : (Fin d → ZMod L) → Matrix n n ℂ)
    (j : Fin d) : ∑ a, regionCharge q (torusSlice j a) = regionCharge q Finset.univ :=
  Finset.sum_fiberwise Finset.univ (fun x : Fin d → ZMod L ↦ x j) q

end Filling

/-- **Integer filling.** In the situation of `exists_hasRapidDecay_sliceCharge` there is a side
length `L₀`, depending on the constants only, such that for `L ≥ L₀` the total charge of the ground
state is an integer multiple `L k` of the number of slices, and the expected charge of every slice
`{x_j = 0}` is exactly `k`. The total charge is an integer that is shared equally by the `L` slices,
so that the charge of a slice is a multiple of `1 / L`, while the error in the theorem decays faster
than `1 / L`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: example two`. -/
theorem exists_forall_charge_eq_mul (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ) (b₀ m : ℝ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {E : ℝ} {Ω : EuclideanSpace ℂ (Config fun _ : Fin d → ZMod L ↦ α)},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * q v * (sitePermOp (torusShift L j))ᴴ =
        q (torusShift L j v)) →
      ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∃ k : ℤ, toEuclideanCLM (𝕜 := ℂ) (regionCharge q Finset.univ) Ω = ((L * k : ℤ) : ℂ) • Ω ∧
        ⟪Ω, toEuclideanCLM (𝕜 := ℂ) (regionCharge q (torusSlice j 0)) Ω⟫_ℂ = k := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_sliceCharge d hδ R vR b₀ m
  obtain ⟨C, hC⟩ := hg 2
  refine ⟨⌈C⌉₊, ?_⟩
  intro L _ hL j α _ _ ι _ T Φ q E Ω hΦ hHerm hq hm hcons hinv hcov hΩ hgap hline
  obtain ⟨k, hk⟩ := h L j hΦ hHerm hq hm hcons hinv hcov hΩ hgap hline
  set W := sitePermOp (α := α) (torusShift L j) with hW
  have hWU : Wᴴ ∈ unitaryGroup _ ℂ := Unitary.star_mem (sitePermOp_mem_unitary _)
  have hcomm : Commute Wᴴ Φ.hamiltonian := by
    have h1 := hinv.star_star
    rwa [star_eq_conjTranspose, star_eq_conjTranspose,
      (Φ.isHermitian_hamiltonian hHerm).eq] at h1
  obtain ⟨a, ha⟩ := exists_apply_eq_smul_of_commute hcomm hline
  -- every slice has the same expected charge
  set e : ZMod L → ℂ := fun a ↦
    ⟪Ω, toEuclideanCLM (𝕜 := ℂ) (regionCharge q (torusSlice j a)) Ω⟫_ℂ with he
  have hstep (a : ZMod L) : e (a + 1) = e a := by
    rw [he]
    beta_reduce
    rw [← inner_conj_apply hWU hΩ ha (regionCharge q (torusSlice j a)), conj_sum hcov,
      sum_torusSlice_torusShift]
    rfl
  have hall (a : ZMod L) : e a = e 0 := by
    rw [← ZMod.natCast_zmod_val a]
    induction a.val with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  have htotal : ⟪Ω, toEuclideanCLM (𝕜 := ℂ) (regionCharge q Finset.univ) Ω⟫_ℂ = L * e 0 := by
    rw [← sum_regionCharge_torusSlice q j, map_sum, _root_.sum_apply, inner_sum]
    change ∑ a, e a = _
    simp [hall]
  -- the total charge is an integer
  have hcommQ : Commute (regionCharge q Finset.univ) Φ.hamiltonian :=
    Commute.sum_right _ _ _ fun i _ ↦ (hcons i).symm
  obtain ⟨b, hb⟩ := exists_apply_eq_smul_of_commute hcommQ hline
  have hbe : ⟪Ω, toEuclideanCLM (𝕜 := ℂ) (regionCharge q Finset.univ) Ω⟫_ℂ = b := by
    rw [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hbr : ((b.re : ℝ) : ℂ) = b := by
    rw [← hbe]
    exact (isSymmetric_toEuclideanLin_iff.mpr
      (hq.isHermitian_regionCharge Finset.univ)).coe_re_inner_self_apply Ω
  obtain ⟨N, hN⟩ : ∃ N : ℤ, b = N := by
    have h1 := SpectralFilter.hermitianUnitaryPath_mulVec (H := regionCharge q Finset.univ)
      (w := WithLp.ofLp Ω) (E := b.re) (by rw [hbr]; exact congrArg WithLp.ofLp hb) (2 * Real.pi)
    rw [hq.hermitianUnitaryPath_two_pi, one_mulVec] at h1
    have hΩ0 : WithLp.ofLp Ω ≠ 0 := fun h0 ↦ by
      have : Ω = 0 := WithLp.ofLp_injective 2 h0
      simp [this] at hΩ
    have h2 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * b.re * Complex.I) = 1 := by
      refine smul_left_injective ℂ hΩ0 ?_
      beta_reduce
      rw [← h1, one_smul]
    obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.mp h2
    refine ⟨N, ?_⟩
    rw [hbr] at hN
    have h3 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    refine mul_right_cancel₀ h3 ?_
    rw [← hN]
    push_cast
    ring
  -- the error is smaller than the spacing `1 / L` of the possible values
  have hNL : (N : ℂ) = L * e 0 := by rw [← hN, ← hbe, htotal]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hgL : L * g L < 1 := by
    have h1 : g L ≤ C / ((L : ℝ) + 1) ^ 2 := (le_abs_self _).trans (hC L)
    have h2 : C ≤ L := (Nat.le_ceil C).trans (by exact_mod_cast hL)
    calc L * g L ≤ L * (C / ((L : ℝ) + 1) ^ 2) := by gcongr
      _ ≤ L * (L / ((L : ℝ) + 1) ^ 2) := by gcongr
      _ < 1 := by
        rw [← mul_div_assoc, div_lt_one (by positivity)]
        nlinarith
  have hNk : N = L * k := by
    have h1 : ‖((N - L * k : ℤ) : ℂ)‖ < 1 := by
      have h2 : ((N - L * k : ℤ) : ℂ) = L * (e 0 - k) := by
        push_cast
        rw [hNL]
        ring
      rw [h2, norm_mul, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hk hL0.le).trans_lt hgL
    rw [Complex.norm_intCast] at h1
    have h3 : |N - L * k| < 1 := by exact_mod_cast h1
    linarith [Int.abs_lt_one_iff.mp h3]
  refine ⟨k, by rw [hb, hN, hNk], ?_⟩
  have h1 : (L : ℂ) * e 0 = L * k := by
    rw [← hNL, hNk]
    push_cast
    ring
  exact mul_left_cancel₀ (by exact_mod_cast hL0.ne') h1

/-- **No uniform gap at noninteger filling.** In the situation of
`exists_hasRapidDecay_sliceCharge` there is a side length `L₀`, depending on the gap `δ` and the
other constants only, such that for `L ≥ L₀` the following holds. If a ground state of the
translation-invariant charge-conserving Hamiltonian has total charge `N`, and the filling `N / L`
per slice is not an integer, then the Hamiltonian does not have a unique ground state with a gap
`δ`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: example two`. -/
theorem exists_forall_not_isGapped_of_not_dvd (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ m : ℝ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {E : ℝ} {Ω : EuclideanSpace ℂ (Config fun _ : Fin d → ZMod L ↦ α)} {N : ℤ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * q v * (sitePermOp (torusShift L j))ᴴ =
        q (torusShift L j v)) →
      ‖Ω‖ = 1 → Ω ∈ groundSpace Φ.hamiltonian E →
      toEuclideanCLM (𝕜 := ℂ) (regionCharge q Finset.univ) Ω = (N : ℂ) • Ω → ¬ (L : ℤ) ∣ N →
      ¬ (IsGapped Φ.hamiltonian E δ ∧ Module.finrank ℂ (groundSpace Φ.hamiltonian E) = 1) := by
  obtain ⟨L₀, h⟩ := exists_forall_charge_eq_mul d hδ R vR b₀ m
  refine ⟨L₀, ?_⟩
  rintro L _ hL j α _ _ ι _ T Φ q E Ω N hΦ hHerm hq hm hcons hinv hcov hΩ hmem hN hdvd
    ⟨hgap, hone⟩
  have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp [h0] at hΩ
  have hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hΩ0, hone]
  obtain ⟨k, hk, -⟩ := h L hL j hΦ hHerm hq hm hcons hinv hcov hΩ hgap hline
  rw [hN] at hk
  refine hdvd ⟨k, ?_⟩
  exact_mod_cast smul_left_injective ℂ hΩ0 hk

/-- **No uniform gap for half-odd-integer spins.** Let `S_v` be a component of the spin at the site
`v`: a Hermitian operator on the site whose eigenvalues are half-odd integers, of norm at most `m`,
covariant under the translation in the direction `j`. Let the terms of a uniformly local interaction
commute with the total spin component `∑_v S_v`, let the Hamiltonian be invariant under the
translation and commute with an invertible operator `W` that reverses `∑_v S_v`, such as the
rotation of all spins by `π` about a perpendicular axis. If the number `L^{d-1}` of sites in a slice
is odd, then for large `L` the Hamiltonian does not have a unique ground state with a gap `δ`, for
any fixed `δ > 0`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section
`sec: example two`, last paragraph. -/
theorem exists_forall_not_isGapped_of_halfOddInteger (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ m : ℝ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Odd (L ^ (d - 1)) → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {s : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {W : Matrix (Config fun _ : Fin d → ZMod L ↦ α) (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {E : ℝ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      (∀ v, s v ∈ supportedOperators _ {v}) → (∀ v, (s v).IsHermitian) →
      (∀ v, spectrum ℂ (s v) ⊆ Set.range fun n : ℤ ↦ (n : ℂ) + 1 / 2) → (∀ v, ‖s v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (∑ v, s v)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * s v * (sitePermOp (torusShift L j))ᴴ =
        s (torusShift L j v)) →
      IsUnit W → Commute W Φ.hamiltonian → W * ∑ v, s v = -((∑ v, s v) * W) →
      ¬ (IsGapped Φ.hamiltonian E δ ∧ Module.finrank ℂ (groundSpace Φ.hamiltonian E) = 1) := by
  obtain ⟨L₀, h⟩ := exists_forall_charge_eq_mul d hδ R vR b₀ (m + 1 / 2)
  refine ⟨L₀, ?_⟩
  rintro L _ hL hodd j α _ _ ι _ T Φ s W E hΦ hHerm hs hsH hspec hm hcons hinv hcov hW hWH hWs
    ⟨hgap, hone⟩
  obtain ⟨Ω, hmem, hΩ⟩ : ∃ Ω ∈ groundSpace Φ.hamiltonian E, ‖Ω‖ = 1 := by
    obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hgap.1
    exact ⟨((‖ψ‖ : ℂ)⁻¹) • ψ, Submodule.smul_mem _ _ hψ, norm_smul_inv_norm hψ0⟩
  have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp [h0] at hΩ
  have hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hΩ0, hone]
  -- the charge `S_v + 1 / 2`
  set q := fun v ↦ s v + algebraMap ℂ _ (1 / 2) with hq
  have hhalf : (algebraMap ℂ (Matrix (Config fun _ : Fin d → ZMod L ↦ α)
      (Config fun _ : Fin d → ZMod L ↦ α) ℂ) (1 / 2)).IsHermitian := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact isHermitian_one.smul (by simp [IsSelfAdjoint])
  have hsum : regionCharge q Finset.univ = ∑ v, s v +
      ((L ^ d : ℕ) : ℂ) • algebraMap ℂ _ (1 / 2) := by
    rw [regionCharge, hq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hqs : IsOnSiteCharge q := by
    refine ⟨fun v ↦ add_mem (hs v) (algebraMap_mem _ _), fun v ↦ (hsH v).add hhalf, fun v ↦ ?_⟩
    intro z hz
    rw [hq, ← spectrum.add_singleton_eq] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Set.mem_add.mp hz
    obtain ⟨n, rfl⟩ := hspec v hy
    rw [Set.mem_singleton_iff.mp hw]
    exact ⟨n + 1, by push_cast; ring⟩
  have hqm (v) : ‖q v‖ ≤ m + 1 / 2 := by
    refine (norm_add_le _ _).trans (add_le_add (hm v) ?_)
    rw [Algebra.algebraMap_eq_smul_one, norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (by norm_num)
    exact l2_opNorm_one_le
  obtain ⟨k, hk, -⟩ := h L hL j hΦ hHerm hqs hqm
    (fun i ↦ by
      rw [hsum]
      exact (hcons i).add_right (Commute.smul_right (Algebra.commutes _ _).symm _)) hinv
    (fun v ↦ by
      rw [hq, mul_add, add_mul, hcov, ← Algebra.commutes, mul_assoc,
        ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp (sitePermOp_mem_unitary _), mul_one]) hΩ
    hgap hline
  -- the spin component of the ground state vanishes
  have hcommS : Commute (∑ v, s v) Φ.hamiltonian :=
    Commute.sum_right _ _ _ fun i _ ↦ (hcons i).symm
  obtain ⟨a, ha⟩ := exists_apply_eq_smul_of_commute hcommS hline
  obtain ⟨w, hw⟩ := exists_apply_eq_smul_of_commute hWH hline
  have hw0 : w ≠ 0 := by
    rintro rfl
    obtain ⟨W', hW'⟩ := hW.exists_left_inv
    refine hΩ0 ?_
    have h1 : toEuclideanCLM (𝕜 := ℂ) (W' * W) Ω = 0 := by
      rw [map_mul, mul_apply_eq_comp, hw, zero_smul, map_zero]
    rwa [hW', map_one, one_apply_eq_self] at h1
  have ha0 : a = 0 := by
    have h1 := congrArg (fun A ↦ toEuclideanCLM (𝕜 := ℂ) A Ω) hWs
    simp only [map_mul, map_neg, mul_apply_eq_comp, _root_.neg_apply, ha, hw, map_smul,
      smul_smul] at h1
    rw [← neg_smul] at h1
    have h2 := smul_left_injective ℂ hΩ0 h1
    beta_reduce at h2
    have h3 : (2 * w) * a = 0 := by linear_combination h2
    simpa [hw0] using h3
  rw [hsum, map_add, _root_.add_apply, ha, ha0, zero_smul, zero_add, map_smul,
    Algebra.algebraMap_eq_smul_one, map_smul, map_one, _root_.smul_apply, _root_.smul_apply,
    one_apply_eq_self, smul_smul] at hk
  have h1 := smul_left_injective ℂ hΩ0 hk
  beta_reduce at h1
  have hd : d - 1 + 1 = d := by have := j.pos; omega
  have h2 : ((L ^ (d - 1) : ℕ) : ℤ) = 2 * k := by
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
    rw [← hd, pow_succ] at h1
    have h3 : (((L ^ (d - 1) : ℕ) : ℤ) : ℂ) = ((2 * k : ℤ) : ℂ) := by
      refine mul_left_cancel₀ hL0 ?_
      push_cast at h1 ⊢
      linear_combination 2 * h1
    exact_mod_cast h3
  have h3 : Odd ((L ^ (d - 1) : ℕ) : ℤ) := by exact_mod_cast hodd
  exact Int.not_even_iff_odd.mpr h3 ⟨k, by rw [h2]; ring⟩

end ManyBody
