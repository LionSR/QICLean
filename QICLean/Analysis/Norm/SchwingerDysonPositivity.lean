/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.SchwingerDysonLimit
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Order

/-!
# Hermitian-conjugation positivity bounds the monomials

Let `ρ` be a unitary representation and `ω` a linear functional on its polynomial functions
with `ω 1 = 1` and `ω (p̄ p) ≥ 0` for every polynomial function `p` of degree at most `k`
(Hermitian-conjugation positivity at level `k`). Then `|ω m| ≤ 1` for every monomial `m` of
degree at most `2k` (`MatrixCoefficient.norm_apply_le_one_of_nonneg`): the rows of a unitary
matrix are unit vectors, so `ω (|p|²)` does not grow when a factor of `p` is removed, and the
Cauchy–Schwarz inequality bounds `ω (p q)`.

With `SchwingerDyson.tendsto_gibbs` this gives the convergence of the bootstrap with
Hermitian-conjugation positivity on a finite lattice
(`SchwingerDyson.tendsto_gibbs_of_nonneg`), the statement "merely imposing Hermitian
conjugation positivity ensures the convergence of the bootstrap procedure" of arXiv:2404.16925
(Sec. 2, after eq. 2.11), for the full set of polynomial functions.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Pointwise ComplexOrder

namespace MatrixCoefficient

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {ρ : G →* Matrix n n ℂ}

theorem star_mem_generators {f : G → ℂ} (hf : f ∈ generators ρ) : star f ∈ generators ρ := by
  rcases hf with rfl | ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
  · rw [star_one]; exact Set.mem_insert _ _
  · exact Or.inr (Or.inr ⟨(i, j), rfl⟩)
  · exact Or.inr (Or.inl ⟨(i, j), by funext x; simp⟩)

theorem star_mem_generators_pow {k : ℕ} {f : G → ℂ} (hf : f ∈ generators ρ ^ k) :
    star f ∈ generators ρ ^ k := by
  induction k generalizing f with
  | zero => rw [pow_zero, Set.mem_one] at hf ⊢; rw [hf, star_one]
  | succ k ih =>
    rw [pow_succ] at hf ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hf
    exact ⟨star a, ih ha, star b, star_mem_generators hb, (star_mul' a b).symm⟩

theorem star_mem_degreeLE {d : ℕ} {f : G → ℂ} (hf : f ∈ degreeLE ρ d) :
    star f ∈ degreeLE ρ d := by
  rw [degreeLE, Submodule.span_pow] at hf ⊢
  induction hf using Submodule.span_induction with
  | mem f hf => exact Submodule.subset_span (star_mem_generators_pow hf)
  | zero => simp
  | add f g _ _ hf hg => rw [star_add]; exact add_mem hf hg
  | smul c f _ hf => rw [star_smul]; exact Submodule.smul_mem _ _ hf

/-- The complex conjugate of a polynomial function. -/
def conj (f : polynomialFunctions ρ) : polynomialFunctions ρ :=
  ⟨star (f : G → ℂ), by obtain ⟨d, hd⟩ := f.property; exact ⟨d, star_mem_degreeLE hd⟩⟩

@[simp] theorem coe_conj (f : polynomialFunctions ρ) : ((conj f : polynomialFunctions ρ) : G → ℂ) =
    star (f : G → ℂ) := rfl

/-- A function of `generators ρ ^ k` as a polynomial function. -/
def ofPow {k : ℕ} {f : G → ℂ} (hf : f ∈ generators ρ ^ k) : polynomialFunctions ρ :=
  ⟨f, k, by rw [degreeLE, Submodule.span_pow]; exact Submodule.subset_span hf⟩

theorem ofPow_mem_degreeLE {k : ℕ} {f : G → ℂ} (hf : f ∈ generators ρ ^ k) :
    ((ofPow hf : polynomialFunctions ρ) : G → ℂ) ∈ degreeLE ρ k := by
  rw [degreeLE, Submodule.span_pow]; exact Submodule.subset_span hf

variable (hU : ∀ x, ρ x ∈ Matrix.unitaryGroup n ℂ) (ω : polynomialFunctions ρ →ₗ[ℂ] ℂ)
  (k : ℕ) (hpos : ∀ p : polynomialFunctions ρ, (p : G → ℂ) ∈ degreeLE ρ k → 0 ≤ ω (conj p * p))
include hU hpos

omit hpos in
theorem row_sum (x : G) (i : n) : ∑ l, star (ρ x i l) * ρ x i l = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (hU x)) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  rw [← h]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- **`ω (|p|²) ≤ 1` for a monomial `p` of degree at most `k`.** -/
theorem apply_conj_mul_self_le_one (hω1 : ω 1 = 1) {j : ℕ} (hj : j ≤ k) {f : G → ℂ}
    (hf : f ∈ generators ρ ^ j) : ω (conj (ofPow hf) * ofPow hf) ≤ 1 := by
  induction j generalizing f with
  | zero =>
    have : f = 1 := by rwa [pow_zero, Set.mem_one] at hf
    subst this
    have : conj (ofPow hf) * ofPow hf = 1 := Subtype.ext (by simp [ofPow])
    rw [this, hω1]
  | succ j ih =>
    have hf' := hf
    rw [pow_succ] at hf'
    obtain ⟨a, ha, b, hb, rfl⟩ := hf'
    refine le_trans ?_ (ih (Nat.le_of_succ_le hj) ha)
    -- removing a factor `b` with `|b|² = |ρᵢₗ|²` does not increase `ω (|p|²)`
    have main (i l : n) (b : G → ℂ) (hbρ : ∀ x, star (b x) * b x = star (ρ x i l) * ρ x i l)
        (hf : a * b ∈ generators ρ ^ (j + 1)) :
        ω (conj (ofPow hf) * ofPow hf) ≤ ω (conj (ofPow ha) * ofPow ha) := by
      have hmem (l' : n) : a * (fun x ↦ ρ x i l') ∈ generators ρ ^ (j + 1) := by
        rw [pow_succ]; exact Set.mul_mem_mul ha (Or.inr (Or.inl ⟨(i, l'), rfl⟩))
      have hsum : conj (ofPow ha) * ofPow ha =
          ∑ l', conj (ofPow (hmem l')) * ofPow (hmem l') := by
        apply Subtype.ext
        rw [show ((∑ l', conj (ofPow (hmem l')) * ofPow (hmem l') : polynomialFunctions ρ) :
            G → ℂ) = ∑ l', ((conj (ofPow (hmem l')) * ofPow (hmem l') : polynomialFunctions ρ) :
              G → ℂ) from map_sum (polynomialFunctions ρ).val _ _]
        funext x
        rw [Finset.sum_apply]
        simp only [ofPow, Subalgebra.coe_mul, coe_conj, Pi.mul_apply, Pi.star_apply, star_mul']
        calc star (a x) * a x = star (a x) * a x * ∑ l', star (ρ x i l') * ρ x i l' := by
              rw [row_sum hU x i, mul_one]
          _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l' _ ↦ by ring
      rw [hsum, map_sum]
      have hterm : ω (conj (ofPow hf) * ofPow hf) =
          ω (conj (ofPow (hmem l)) * ofPow (hmem l)) := by
        refine congrArg ω (Subtype.ext ?_)
        funext x
        simp only [ofPow, Subalgebra.coe_mul, coe_conj, Pi.mul_apply, Pi.star_apply, star_mul']
        calc star (a x) * star (b x) * (a x * b x) = star (a x) * a x * (star (b x) * b x) := by
              ring
          _ = _ := by rw [hbρ]; ring
      rw [hterm]
      exact Finset.single_le_sum (f := fun l' ↦ ω (conj (ofPow (hmem l')) * ofPow (hmem l')))
        (fun l' _ ↦ hpos _ (ofPow_mem_degreeLE (hmem l') |> degreeLE_mono ρ hj))
        (Finset.mem_univ l)
    rcases hb with rfl | ⟨⟨i, l⟩, rfl⟩ | ⟨⟨i, l⟩, rfl⟩
    · exact le_of_eq (congrArg ω (Subtype.ext (by simp [ofPow])))
    · exact main i l _ (fun _ ↦ rfl) hf
    · exact main i l _ (fun _ ↦ by simp [mul_comm]) hf

omit hU in
/-- **Cauchy–Schwarz** for the positive form `(p, q) ↦ ω (p̄ q)` on the polynomial functions of
degree at most `k`, in the form `2 |ω (p̄ q)| ≤ ω (p̄ p) + ω (q̄ q)`. -/
theorem two_mul_norm_le {p q : polynomialFunctions ρ} (hp : (p : G → ℂ) ∈ degreeLE ρ k)
    (hq : (q : G → ℂ) ∈ degreeLE ρ k) :
    2 * ‖ω (conj p * q)‖ ≤ (ω (conj p * p)).re + (ω (conj q * q)).re := by
  set c := ω (conj p * q)
  set c' := ω (conj q * p)
  -- the form at `p + y q`
  have hQ (y : ℂ) : 0 ≤ ω (conj p * p) + y * c + star y * c' + star y * y * ω (conj q * q) := by
    have hmem : ((p + y • q : polynomialFunctions ρ) : G → ℂ) ∈ degreeLE ρ k := by
      simpa using add_mem hp (Submodule.smul_mem _ y hq)
    have h := hpos _ hmem
    have hexp : conj (p + y • q) * (p + y • q) = conj p * p + y • (conj p * q) +
        star y • (conj q * p) + (star y * y) • (conj q * q) := by
      apply Subtype.ext; funext x
      simp only [Subalgebra.coe_mul, coe_conj, Subalgebra.coe_add, Subalgebra.coe_smul,
        Pi.mul_apply, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add,
        star_mul']
      ring
    rwa [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul] at h
  -- hermiticity: `c' = conj c`
  have h1 := Complex.nonneg_iff.mp (hQ 1)
  have hI := Complex.nonneg_iff.mp (hQ Complex.I)
  have ha := Complex.nonneg_iff.mp (hpos p hp)
  have hb := Complex.nonneg_iff.mp (hpos q hq)
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.one_re,
    Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, map_one] at h1 hI
  have hre : c'.re = c.re := by nlinarith
  have him : c'.im = -c.im := by nlinarith
  -- choose `y` with `y c = -|c|`
  by_cases hc : c = 0
  · rw [hc, norm_zero, mul_zero]; linarith
  set y : ℂ := -(star c) / (‖c‖ : ℂ)
  have hnc : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
  have hyc : y * c = -(‖c‖ : ℂ) := by
    rw [show y * c = -(star c * c) / (‖c‖ : ℂ) by ring, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    field_simp
    push_cast; ring
  have hyy : star y * y = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp [y, norm_neg, hc]
  have hyc' : (star y * c').re = -‖c‖ := by
    have : c' = star c := Complex.ext (by simp [hre]) (by simp [him])
    rw [this, ← star_mul', hyc]
    simp
  have hQy := Complex.nonneg_iff.mp (hQ y)
  rw [hyy, one_mul] at hQy
  simp only [Complex.add_re, hyc, hyc'] at hQy
  simp only [Complex.neg_re, Complex.ofReal_re] at hQy
  linarith [hQy.1]

/-- **Hermitian-conjugation positivity bounds the monomials:** `|ω m| ≤ 1` for every monomial of
degree at most `2k`. -/
theorem norm_apply_le_one_of_nonneg (hω1 : ω 1 = 1) {m : polynomialFunctions ρ}
    (hm : (m : G → ℂ) ∈ generators ρ ^ (2 * k)) : ‖ω m‖ ≤ 1 := by
  rw [two_mul, pow_add] at hm
  obtain ⟨a, ha, b, hb, hab⟩ := hm
  have ha' := star_mem_generators_pow ha
  have hm : m = conj (ofPow ha') * ofPow hb := Subtype.ext (by simp [ofPow, hab])
  have hcs := two_mul_norm_le ω k hpos (ofPow_mem_degreeLE ha') (ofPow_mem_degreeLE hb)
  have h1 := apply_conj_mul_self_le_one hU ω k hpos hω1 le_rfl ha'
  have h2 := apply_conj_mul_self_le_one hU ω k hpos hω1 le_rfl hb
  rw [hm]
  have := (Complex.le_def.mp h1).1
  have := (Complex.le_def.mp h2).1
  simp only [Complex.one_re] at *
  linarith

end MatrixCoefficient

namespace SchwingerDyson

open MatrixCoefficient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {n : Type*} [Fintype n] [DecidableEq n] {ρ : G →* Matrix n n ℂ}
  {ι : Type*} (γ : ι → ℝ → G) (hγ : ∀ i s t, γ i (s + t) = γ i s * γ i t)
  (X : ι → Matrix n n ℂ)
  (hX : ∀ i a b t, HasDerivAt (fun s ↦ ρ (γ i s) a b) ((ρ (γ i t) * X i) a b) t)

/-- **The bootstrap with Hermitian-conjugation positivity converges to the Gibbs state**
(arXiv:2404.16925, Sec. 2: "merely imposing Hermitian conjugation positivity ensures the
convergence of the bootstrap procedure", for the full set of polynomial functions). Let `ρ` be a
continuous unitary representation of a compact group, and let `ω_k` satisfy, at every level
`k`, `ω_k 1 = 1`, the Schwinger–Dyson equations for `g` of degree at most `k`, and
`ω_k (p̄ p) ≥ 0` for `p` of degree at most `k`. Then `ω_k f → ∫ f e^S / ∫ e^S`. -/
theorem tendsto_gibbs_of_nonneg (hρ : Continuous ρ) (hU : ∀ x, ρ x ∈ Matrix.unitaryGroup n ℂ)
    (hgen : Subgroup.closure (⋃ i, Set.range (γ i)) = ⊤)
    (S : polynomialFunctions ρ) (ω : ℕ → polynomialFunctions ρ →ₗ[ℂ] ℂ) (hω1 : ∀ k, ω k 1 = 1)
    (hpos : ∀ k (p : polynomialFunctions ρ), (p : G → ℂ) ∈ degreeLE ρ k →
      0 ≤ ω k (conj p * p))
    (hSD : ∀ k i (g : polynomialFunctions ρ), (g : G → ℂ) ∈ degreeLE ρ k →
      ω k (derivation (hX i) (map_zero_of_map_add (hγ i)) g +
        g * derivation (hX i) (map_zero_of_map_add (hγ i)) S) = 0) :
    ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ ≠ 0 ∧ ∀ f : polynomialFunctions ρ,
      Tendsto (fun k ↦ ω k f) atTop (𝓝 ((∫ x, (f : G → ℂ) x * Complex.exp ((S : G → ℂ) x) ∂μ) /
        ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ)) := by
  refine tendsto_gibbs μ γ hγ X hX hρ hgen S ω hω1 (fun m hm ↦ ?_) hSD
  obtain ⟨j, hj⟩ := hm
  filter_upwards [eventually_ge_atTop j] with k hk
  exact norm_apply_le_one_of_nonneg hU (ω k) k (hpos k) (hω1 k)
    (Set.pow_subset_pow_right (Set.mem_insert _ _) (by omega) hj)

/-- **The gauge-averaged bootstrap with Hermitian-conjugation positivity converges.** Let `B` be
a subalgebra of the polynomial functions (the gauge-invariant ones) and `P` a linear map onto it
that fixes `B` (the gauge average). Let `ω_k` be linear functionals on `B` alone with
`ω_k 1 = 1`, `ω_k (P (p̄ p)) ≥ 0` for `p` of degree at most `k`, and the averaged
Schwinger–Dyson equations `ω_k (P (D g + g D S)) = 0` for `g` of degree at most `k`. Then
`ω_k f → ∫ f e^S / ∫ e^S` for every `f ∈ B`. -/
theorem tendsto_gibbs_of_nonneg_of_projection (hρ : Continuous ρ)
    (hU : ∀ x, ρ x ∈ Matrix.unitaryGroup n ℂ)
    (hgen : Subgroup.closure (⋃ i, Set.range (γ i)) = ⊤)
    (B : Subalgebra ℂ (polynomialFunctions ρ)) (P : polynomialFunctions ρ →ₗ[ℂ] B)
    (hP : ∀ b : B, P b = b) (S : polynomialFunctions ρ) (ω : ℕ → B →ₗ[ℂ] ℂ)
    (hω1 : ∀ k, ω k 1 = 1)
    (hpos : ∀ k (p : polynomialFunctions ρ), (p : G → ℂ) ∈ degreeLE ρ k →
      0 ≤ ω k (P (conj p * p)))
    (hSD : ∀ k i (g : polynomialFunctions ρ), (g : G → ℂ) ∈ degreeLE ρ k →
      ω k (P (derivation (hX i) (map_zero_of_map_add (hγ i)) g +
        g * derivation (hX i) (map_zero_of_map_add (hγ i)) S)) = 0) :
    ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ ≠ 0 ∧ ∀ f : B,
      Tendsto (fun k ↦ ω k f) atTop
        (𝓝 ((∫ x, ((f : polynomialFunctions ρ) : G → ℂ) x * Complex.exp ((S : G → ℂ) x) ∂μ) /
          ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ)) := by
  have h1 (k : ℕ) : (ω k ∘ₗ P) 1 = 1 := by
    rw [LinearMap.comp_apply,
      show (1 : polynomialFunctions ρ) = ((1 : B) : polynomialFunctions ρ) from rfl, hP, hω1]
  obtain ⟨hZ, hlim⟩ := tendsto_gibbs_of_nonneg μ γ hγ X hX hρ hU hgen S (fun k ↦ ω k ∘ₗ P) h1
    hpos hSD
  refine ⟨hZ, fun f ↦ ?_⟩
  simpa [hP] using hlim f

end SchwingerDyson
