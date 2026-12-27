/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.ReflectionTorus
public import QICLean.Analysis.Norm.SchwingerDysonLimit
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Matrix.Block

/-!
# Site-reflection positivity on the torus bounds the monomials of the links

Let `ρ : G →* Matrix (n × Link) (n × Link) ℂ` be the block-diagonal matrix of the unitary links
`link x l` of a field configuration `x` on the torus `(ℤ_{2h})^D`, and let `refl r` be the site
reflection of configurations: `(θx)_l = x_{θl}` for a link of direction `μ ≠ ν`, and
`(θx)_l = (x_{θl})^†` for a link of direction `ν`, which is reversed. The antilinear reflection
of functions is `ΘF (x) = conj (F (θ x))`.

Assume, for every site reflection, `ω (Θ F · F) ≥ 0` for every combination `F` of monomials in
the entries of the links of the closed half `Λ₊` with degree at most `d` on every link
(arXiv:2404.16925, lines 622–655: site-reflection positivity). Then `|ω m| ≤ 1` for every
monomial of degree at most `d` on every link (`ReflectionTorus.norm_monomial_le_one`), by
`ReflectionBound.norm_le_one`, for `D ≥ 2`. Hence the levels of a bootstrap with site-reflection
positivity alone satisfy the monomial bound of `SchwingerDyson.tendsto_gibbs`
(`ReflectionTorus.eventually_norm_le_one`).
-/

@[expose] public section

open MatrixCoefficient
open scoped ComplexOrder

namespace ReflectionTorus

variable {D h : ℕ} [NeZero h] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Type*} [Group G] {ρ : G →* Matrix (n × Link D h) (n × Link D h) ℂ}
  (link : G → Link D h → Matrix n n ℂ) (hρ : ∀ x, ρ x = Matrix.blockDiagonal (link x))

/-- The value of a matrix entry of a link, conjugated if the flag is set. -/
def entry (v : Var D h n) (x : G) : ℂ :=
  if v.2.2.2 then star (link x v.1 v.2.1 v.2.2.1) else link x v.1 v.2.1 v.2.2.1

/-- The monomial with exponents `a` in the entries of the links. -/
def monomialFun (a : Var D h n → ℕ) (x : G) : ℂ := ∏ v, entry link v x ^ a v

include hρ in
theorem entry_mem (v : Var D h n) : entry link v ∈ polynomialFunctions ρ := by
  refine ⟨1, ?_⟩
  rw [degreeLE, pow_one]
  apply Submodule.subset_span
  obtain ⟨l, i, j, b⟩ := v
  cases b
  · refine Or.inr (Or.inl ⟨((i, l), (j, l)), ?_⟩)
    funext x; simp [entry, hρ]
  · refine Or.inr (Or.inr ⟨((i, l), (j, l)), ?_⟩)
    funext x; simp [entry, hρ]

/-- The monomial with exponents `a`, as a polynomial function. -/
def monomial (a : Var D h n → ℕ) : polynomialFunctions ρ :=
  ⟨monomialFun link a, by
    have : monomialFun link a = ∏ v, entry link v ^ a v := by
      funext x; simp [monomialFun, Finset.prod_apply]
    rw [this]
    exact Subalgebra.prod_mem _ fun v _ ↦ Subalgebra.pow_mem _ (entry_mem link hρ v) _⟩

theorem coe_monomial (a : Var D h n → ℕ) :
    ((monomial link hρ a : polynomialFunctions ρ) : G → ℂ) = monomialFun link a := rfl

omit [DecidableEq n] [Group G] in
theorem monomialFun_add (a b : Var D h n → ℕ) :
    monomialFun link (a + b) = monomialFun link a * monomialFun link b := by
  funext x; simp [monomialFun, pow_add, Finset.prod_mul_distrib]

theorem monomial_add (a b : Var D h n → ℕ) :
    monomial link hρ (a + b) = monomial link hρ a * monomial link hρ b :=
  Subtype.ext (monomialFun_add link a b)

omit [DecidableEq n] [Group G] in
theorem monomialFun_zero : monomialFun link (0 : Var D h n → ℕ) = 1 := by
  funext x; simp [monomialFun]

omit [Group G] in
theorem monomialFun_single (v : Var D h n) :
    monomialFun link (Pi.single v 1) = entry link v := by
  funext x
  simp only [monomialFun]
  rw [Finset.prod_eq_single v (fun w _ hw ↦ by simp [hw])
    (fun hv ↦ absurd (Finset.mem_univ v) hv)]
  simp

/-! ### The reflection of configurations -/

variable (refl : Fin D × ZMod (2 * h) → G → G)
  (hrefl : ∀ r x l, link (refl r x) l =
    if l.2 = r.1 then star (link x (reflectLink r l)) else link x (reflectLink r l))

/-- The antilinear site reflection of functions, `ΘF (x) = conj (F (θ x))`. -/
def Θ (r : Fin D × ZMod (2 * h)) (F : G → ℂ) : G → ℂ := fun x ↦ star (F (refl r x))

omit [Group G] [NeZero h] [Fintype n] [DecidableEq n] in
include hrefl in
theorem star_entry_refl (r : Fin D × ZMod (2 * h)) (v : Var D h n) (x : G) :
    star (entry link v (refl r x)) = entry link (σ n r v) x := by
  obtain ⟨l, i, j, b⟩ := v
  by_cases hl : l.2 = r.1
  · cases b <;> simp [entry, σ, hl, hrefl, Matrix.star_apply]
  · cases b <;> simp [entry, σ, hl, hrefl]

/-- The variable reflection as an equivalence. -/
def σEquiv (r : Fin D × ZMod (2 * h)) : Var D h n ≃ Var D h n :=
  ⟨σ n r, σ n r, σ_σ n r, σ_σ n r⟩

omit [Group G] [DecidableEq n] in
include hrefl in
/-- **`Θ` maps monomials to monomials:** `Θ X^a = X^{a ∘ σ}`. -/
theorem Θ_monomialFun (r : Fin D × ZMod (2 * h)) (a : Var D h n → ℕ) :
    Θ refl r (monomialFun link a) = monomialFun link (a ∘ σ n r) := by
  funext x
  simp only [Θ, monomialFun, star_prod, star_pow, star_entry_refl link refl hrefl,
    Function.comp_apply]
  exact Fintype.prod_equiv (σEquiv r) _ _ fun v ↦ by simp [σEquiv, σ_σ]

/-! ### Reflection positivity at level `d` -/

theorem reflectLink_of_side_zero {r : Fin D × ZMod (2 * h)} {l : Link D h}
    (hl : linkSide r l = 0) : l.2 ≠ r.1 ∧ reflectLink r l = l := by
  obtain ⟨x, μ⟩ := l
  by_cases hμ : μ = r.1
  · simp only [linkSide, hμ, ite_true] at hl; split_ifs at hl
  · refine ⟨hμ, ?_⟩
    simp only [linkSide, hμ, ite_false, planeSide] at hl
    have hfix : 2 * r.2 - x r.1 = x r.1 := by
      split_ifs at hl with h0
      · rcases h0 with h0 | h0
        · have : x r.1 - r.2 = 0 := (ZMod.val_eq_zero _).mp h0
          linear_combination (-2 : ZMod (2 * h)) * this
        · have hz : x r.1 - r.2 = ((x r.1 - r.2).val : ZMod (2 * h)) :=
            (ZMod.natCast_zmod_val _).symm
          rw [h0] at hz
          have h2 : (2 * h : ZMod (2 * h)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * h)
          linear_combination (-2 : ZMod (2 * h)) * hz - h2
    simp [reflectLink, hμ, reflectSite, hfix]

variable (D h n) in
/-- The monomials of the closed half `Λ₊` of the reflection `r` with degree at most `d` on every
link. -/
def halfMonomials (hD : 2 ≤ D) (r : Fin D × ZMod (2 * h)) (d : ℕ) : Set (Var D h n → ℕ) :=
  {a | ReflectionBound.NonnegSupp (geometry n hD) r a ∧ ReflectionBound.Bounded Prod.fst d a}

include hρ hrefl in
/-- **Site-reflection positivity bounds the monomials of the links.** Let `ω 1 = 1` and
`ω (Θ F · F) ≥ 0` for every site reflection `r` and every combination `F` of monomials of the
closed half with degree at most `d` on every link. Then `|ω X^a| ≤ 1` for every monomial of
degree at most `d` on every link (arXiv:2404.16925, lines 622–655, site reflection positivity;
the chessboard argument of `ReflectionBound.norm_le_one`). -/
theorem norm_monomial_le_one (hD : 2 ≤ D) (hU : ∀ x l, link x l ∈ Matrix.unitaryGroup n ℂ)
    (ω : polynomialFunctions ρ →ₗ[ℂ] ℂ) (hω1 : ω 1 = 1) (d : ℕ)
    (hRP : ∀ r (F Q : polynomialFunctions ρ),
      F ∈ Submodule.span ℂ (monomial link hρ '' halfMonomials D h n hD r d) →
      (Q : G → ℂ) = Θ refl r F * F → 0 ≤ ω Q)
    {a : Var D h n → ℕ} (ha : ReflectionBound.Bounded Prod.fst d a) :
    ‖ω (monomial link hρ a)‖ ≤ 1 := by
  refine ReflectionBound.norm_le_one (geometry n hD) (fun a ↦ ω (monomial link hρ a)) d
    ?_ ?_ ?_ ha
  · -- reflection positivity on two monomials
    intro r a b ha hb haB hbB y
    have hF : monomial link hρ a + y • monomial link hρ b ∈
        Submodule.span ℂ (monomial link hρ '' halfMonomials D h n hD r d) :=
      add_mem (Submodule.subset_span ⟨a, ⟨ha, haB⟩, rfl⟩)
        (Submodule.smul_mem _ y (Submodule.subset_span ⟨b, ⟨hb, hbB⟩, rfl⟩))
    have := hRP r _ (monomial link hρ (a ∘ σ n r + a) + y • monomial link hρ (a ∘ σ n r + b) +
      star y • monomial link hρ (b ∘ σ n r + a) +
        (star y * y) • monomial link hρ (b ∘ σ n r + b)) hF (by
      funext x
      have haΘ := congrFun (Θ_monomialFun link refl hrefl r a) x
      have hbΘ := congrFun (Θ_monomialFun link refl hrefl r b) x
      simp only [Θ] at haΘ hbΘ
      simp only [Subalgebra.coe_add, Subalgebra.coe_smul, coe_monomial, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.mul_apply, monomialFun_add, Θ, star_add, star_mul', haΘ,
        hbΘ]
      ring)
    simp only [map_add, map_smul, smul_eq_mul] at this
    exact this
  · -- the row identity for the links in the fixed planes
    intro r v hv
    obtain ⟨l, i, j, b⟩ := v
    obtain ⟨hl2, hlfix⟩ := reflectLink_of_side_zero hv
    refine ⟨Finset.univ.image fun j' : n ↦ ((l, i, j', b) : Var D h n),
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_, fun c ↦ ?_⟩
    · intro w hw
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hw
      rfl
    have hσ (j' : n) : (geometry n hD).σ r ((l, i, j', b) : Var D h n) = (l, i, j', !b) := by
      change σ n r _ = _
      simp [σ, hl2, hlfix]
    rw [Finset.sum_image fun j₁ _ j₂ _ hj ↦ by simpa using hj]
    simp only [hσ]
    rw [← map_sum]
    congr 1
    apply Subtype.ext
    rw [show ((∑ j' : n, monomial link hρ (c + Pi.single ((l, i, j', b) : Var D h n) 1 +
        Pi.single ((l, i, j', !b) : Var D h n) 1) : polynomialFunctions ρ) : G → ℂ) =
        ∑ j' : n, ((monomial link hρ (c + Pi.single ((l, i, j', b) : Var D h n) 1 +
        Pi.single ((l, i, j', !b) : Var D h n) 1) : polynomialFunctions ρ) : G → ℂ)
      from map_sum (polynomialFunctions ρ).val _ _]
    funext x
    have hrow : ∑ j', link x l i j' * star (link x l i j') = 1 := by
      have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (hU x l)) i) i
      simpa [Matrix.mul_apply, Matrix.star_apply] using this
    simp only [Finset.sum_apply, coe_monomial, monomialFun_add, monomialFun_single,
      Pi.mul_apply]
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    convert mul_one (monomialFun link c x) using 2
    rw [← hrow]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    cases b <;> simp [entry, mul_comm]
  · change ω (monomial link hρ 0) = 1
    rw [show monomial link hρ 0 = 1 from Subtype.ext (monomialFun_zero link), hω1]

/-! ### Monomials of the block-diagonal representation -/

omit [Group G] in
theorem bounded_add_single {K : ℕ} {a : Var D h n → ℕ}
    (ha : ReflectionBound.Bounded Prod.fst K a) (v : Var D h n) :
    ReflectionBound.Bounded Prod.fst (K + 1) (a + Pi.single v 1) := by
  intro e
  rw [ReflectionBound.deg_add]
  have : ReflectionBound.deg Prod.fst (Pi.single v 1 : Var D h n → ℕ) e ≤ 1 := by
    simp only [ReflectionBound.deg, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and]
    split_ifs <;> omega
  have := ha e
  omega

open scoped Pointwise in
include hρ in
/-- A product of `K` generators is `0` or a monomial of degree at most `K` on every link. -/
theorem generators_pow_cases (K : ℕ) {f : G → ℂ} (hf : f ∈ generators ρ ^ K) :
    f = 0 ∨ ∃ a, f = monomialFun link a ∧ ReflectionBound.Bounded Prod.fst K a := by
  induction K generalizing f with
  | zero =>
    rw [pow_zero, Set.mem_one] at hf
    exact Or.inr ⟨0, by rw [hf, monomialFun_zero], fun e ↦ by simp [ReflectionBound.deg]⟩
  | succ K ih =>
    rw [pow_succ] at hf
    obtain ⟨f', hf', g, hg, rfl⟩ := hf
    -- a generator is `1`, `0` or an entry
    have hgen : g = 0 ∨ g = 1 ∨ ∃ v : Var D h n, g = entry link v := by
      rcases hg with rfl | ⟨⟨⟨i, l⟩, ⟨j, l'⟩⟩, rfl⟩ | ⟨⟨⟨i, l⟩, ⟨j, l'⟩⟩, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · by_cases hl : l = l'
        · subst hl
          exact Or.inr (Or.inr ⟨(l, i, j, false), by funext x; simp [entry, hρ]⟩)
        · exact Or.inl (by funext x; simp [hρ, Matrix.blockDiagonal_apply, hl])
      · by_cases hl : l = l'
        · subst hl
          exact Or.inr (Or.inr ⟨(l, i, j, true), by funext x; simp [entry, hρ]⟩)
        · exact Or.inl (by funext x; simp [hρ, Matrix.blockDiagonal_apply, hl])
    rcases ih hf' with rfl | ⟨a, rfl, ha⟩
    · exact Or.inl (zero_mul _)
    · rcases hgen with rfl | rfl | ⟨v, rfl⟩
      · exact Or.inl (mul_zero _)
      · refine Or.inr ⟨a, (mul_one _), fun e ↦ (ha e).trans (Nat.le_succ K)⟩
      · refine Or.inr ⟨a + Pi.single v 1, ?_, bounded_add_single ha v⟩
        rw [monomialFun_add, monomialFun_single]

include hρ hrefl in
/-- **The levels of a bootstrap with site-reflection positivity satisfy the monomial bound:** if
`ω_k` satisfies `ω_k 1 = 1` and site-reflection positivity at level `k` (degree at most `k` on
every link), every monomial `m` has `|ω_k m| ≤ 1` for all large `k`. -/
theorem eventually_norm_le_one (hD : 2 ≤ D) (hU : ∀ x l, link x l ∈ Matrix.unitaryGroup n ℂ)
    (ω : ℕ → polynomialFunctions ρ →ₗ[ℂ] ℂ) (hω1 : ∀ k, ω k 1 = 1)
    (hRP : ∀ k r (F Q : polynomialFunctions ρ),
      F ∈ Submodule.span ℂ (monomial link hρ '' halfMonomials D h n hD r k) →
      (Q : G → ℂ) = Θ refl r F * F → 0 ≤ ω k Q) :
    ∀ m ∈ monomials ρ, ∀ᶠ k in Filter.atTop, ‖ω k m‖ ≤ 1 := by
  rintro m ⟨K, hK⟩
  rcases generators_pow_cases link hρ K hK with h0 | ⟨a, ha, haB⟩
  · have : m = 0 := Subtype.ext h0
    exact Filter.Eventually.of_forall fun k ↦ by simp [this]
  · have : m = monomial link hρ a := Subtype.ext ha
    filter_upwards [Filter.eventually_ge_atTop K] with k hk
    rw [this]
    exact norm_monomial_le_one link hρ refl hrefl hD hU (ω k) (hω1 k) k (hRP k)
      fun e ↦ (haB e).trans hk

end ReflectionTorus
