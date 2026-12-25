/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Reflection positivity bounds the monomials: the combinatorial core

Monomials in the link variables are exponent vectors `a : V → ℕ`, each variable `v` belonging to
a link `lk v`; `ω a` is the value of a functional on the monomial with exponents `a`. A family of
reflections `r` acts on the variables by involutions `σ r`, sending a monomial `a` to `a ∘ σ r`
(the reflected and complex conjugated monomial), and assigns each link a side `side r e` in
`{-1, 0, 1}`. Links also lie in planes `π δ e` of several directions `δ`.

Assume the reflection positivity of `(a, b) ↦ ω (a ∘ σ r + b)` on monomials supported on the
nonnegative side, the row identity `∑ⱼ |U_{e,ij}|² = 1` for the links in the fixed planes, and
the geometry of reflections of a torus in the planes of every direction (see the hypotheses of
`ReflectionBound.norm_le_one`). Then `|ω a| ≤ 1` for every monomial of degree at most `d` on every
link (`ReflectionBound.norm_le_one`).

The proof is the chessboard-estimate argument (Fröhlich–Israel–Lieb–Simon 1978; for gauge fields
Osterwalder–Seiler 1978): among the monomials of maximal `|ω|`, choose one with the largest number
of empty planes. Cauchy–Schwarz for a reflection and the row identity show that the two reflected
halves are again maximizers; counting empty planes shows that the fixed planes of every reflection
are empty, so the monomial is `1`. It uses positivity only on finitely many monomials, so it
applies to every level of the lattice bootstrap (`docs/conjectures/lattice_bootstrap.md`).
-/

@[expose] public section

open scoped ComplexOrder

namespace ReflectionBound

/-- **Cauchy–Schwarz from positivity of a Hermitian form on two vectors**, in the form
`2 |c| ≤ A + B`. -/
theorem two_mul_norm_le {A B c c' : ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ y : ℂ, 0 ≤ A + y * c + star y * c' + star y * y * B) :
    2 * ‖c‖ ≤ A.re + B.re := by
  have hA' := Complex.nonneg_iff.mp hA
  have hB' := Complex.nonneg_iff.mp hB
  have h1 := Complex.nonneg_iff.mp (h 1)
  have hI := Complex.nonneg_iff.mp (h Complex.I)
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.one_re,
    Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, map_one] at h1 hI
  have hre : c'.re = c.re := by nlinarith
  have him : c'.im = -c.im := by nlinarith
  by_cases hc : c = 0
  · rw [hc, norm_zero, mul_zero]; linarith
  set y : ℂ := -(star c) / (‖c‖ : ℂ)
  have hnc : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
  have hyc : y * c = -(‖c‖ : ℂ) := by
    rw [show y * c = -(star c * c) / (‖c‖ : ℂ) by ring, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    field_simp
    push_cast; ring
  have hyy : star y * y = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    rw [show ‖y‖ = ‖-star c / (‖c‖ : ℂ)‖ from rfl, neg_div, norm_neg, norm_div, Complex.star_def,
      Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self hn]
    simp
  have hyc' : (star y * c').re = -‖c‖ := by
    have : c' = star c := Complex.ext (by simp [hre]) (by simp [him])
    rw [this, ← star_mul', hyc]
    simp
  have hQy := Complex.nonneg_iff.mp (h y)
  rw [hyy, one_mul] at hQy
  simp only [Complex.add_re, hyc, hyc', Complex.neg_re, Complex.ofReal_re] at hQy
  linarith [hQy.1]

/-! ### Monomials, degrees and the geometry of reflections -/

variable {V E Dir R P : Type*} [Fintype V] [DecidableEq E] (lk : V → E)

/-- The degree of the monomial `a` on the link `e`. -/
def deg (a : V → ℕ) (e : E) : ℕ := ∑ v ∈ Finset.univ.filter (fun v ↦ lk v = e), a v

/-- The monomial `a` has degree at most `d` on every link. -/
def Bounded (d : ℕ) (a : V → ℕ) : Prop := ∀ e, deg lk a e ≤ d

theorem deg_mono {a b : V → ℕ} (h : ∀ v, a v ≤ b v) (e : E) : deg lk a e ≤ deg lk b e :=
  Finset.sum_le_sum fun v _ ↦ h v

theorem Bounded.mono {d : ℕ} {a b : V → ℕ} (hb : Bounded lk d b) (h : ∀ v, a v ≤ b v) :
    Bounded lk d a := fun e ↦ (deg_mono lk h e).trans (hb e)

theorem le_deg (a : V → ℕ) (v : V) : a v ≤ deg lk a (lk v) :=
  Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩)

theorem deg_add (a b : V → ℕ) (e : E) : deg lk (a + b) e = deg lk a e + deg lk b e :=
  Finset.sum_add_distrib

/-- The geometry of a family of reflections of a torus, acting on the variables of the links. -/
structure Geometry (Dir R P : Type*) where
  /-- The action of a reflection on the variables (reflection and complex conjugation). -/
  σ : R → V → V
  /-- The side of a link: the two open halves and the fixed planes. -/
  side : R → E → SignType
  /-- The direction of a reflection. -/
  dir : R → Dir
  /-- The plane of a direction that contains a link, if any. -/
  π : Dir → E → Option P
  /-- The side of a plane. -/
  planeSide : R → P → SignType
  /-- The action of a reflection on the planes of its direction. -/
  ρ : R → P → P
  σ_σ : ∀ r v, σ r (σ r v) = v
  side_σ : ∀ r v, side r (lk (σ r v)) = -side r (lk v)
  lk_σ : ∀ r v w, lk v = lk w → lk (σ r v) = lk (σ r w)
  side_of_plane : ∀ r v t, π (dir r) (lk v) = some t → side r (lk v) = planeSide r t
  plane_σ : ∀ r v, π (dir r) (lk (σ r v)) = Option.map (ρ r) (π (dir r) (lk v))
  plane_σ_other : ∀ r δ v, δ ≠ dir r → π δ (lk (σ r v)) = π δ (lk v)
  ρ_ρ : ∀ r t, ρ r (ρ r t) = t
  planeSide_ρ : ∀ r t, planeSide r (ρ r t) = -planeSide r t
  cover_planes : ∀ δ t, ∃ r, dir r = δ ∧ planeSide r t = 0
  cover_links : ∀ v, ∃ δ t, π δ (lk v) = some t

/-! ### The argument -/

section Argument

variable {lk} [DecidableEq V] (g : Geometry lk Dir R P)

/-- The part of a monomial on one side of a reflection. -/
def restrict (r : R) (s : SignType) (a : V → ℕ) : V → ℕ :=
  fun v ↦ if g.side r (lk v) = s then a v else 0

/-- A monomial supported on the nonnegative side of a reflection. -/
def NonnegSupp (r : R) (a : V → ℕ) : Prop := ∀ v, a v ≠ 0 → g.side r (lk v) ≠ SignType.neg

omit [Fintype V] [DecidableEq E] in
theorem single_comp_σ (r : R) (v : V) :
    (Pi.single v 1 : V → ℕ) ∘ g.σ r = Pi.single (g.σ r v) 1 := by
  funext w
  simp only [Function.comp_apply, Pi.single_apply]
  by_cases h : w = g.σ r v
  · simp [h, g.σ_σ]
  · have h' : g.σ r w ≠ v := fun h' ↦ h (by rw [← h', g.σ_σ])
    simp [h, h']

omit [DecidableEq V] in
theorem bounded_comp {d : ℕ} (r : R) {a : V → ℕ} (ha : Bounded lk d a) :
    Bounded lk d (a ∘ g.σ r) := by
  intro e
  by_cases he : ∃ v₀, lk v₀ = e
  · obtain ⟨v₀, rfl⟩ := he
    have : deg lk (a ∘ g.σ r) (lk v₀) = deg lk a (lk (g.σ r v₀)) := by
      refine Finset.sum_nbij' (g.σ r) (g.σ r) ?_ ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact g.lk_σ r v v₀ hv
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have := g.lk_σ r w (g.σ r v₀) hw
        rwa [g.σ_σ] at this
      · intro v _; exact g.σ_σ r v
      · intro w _; exact g.σ_σ r w
      · intro v _; rfl
    rw [this]; exact ha _
  · push Not at he
    have : deg lk (a ∘ g.σ r) e = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      exact absurd (Finset.mem_filter.mp hv).2 (he v)
    rw [this]; exact Nat.zero_le _

variable (ω : (V → ℕ) → ℂ) (d : ℕ)
  (hRP : ∀ r a b, NonnegSupp g r a → NonnegSupp g r b → Bounded lk d a → Bounded lk d b →
    ∀ y : ℂ, 0 ≤ ω (a ∘ g.σ r + a) + y * ω (a ∘ g.σ r + b) + star y * ω (b ∘ g.σ r + a) +
      star y * y * ω (b ∘ g.σ r + b))
  (hrow : ∀ r v, g.side r (lk v) = 0 → ∃ s : Finset V, v ∈ s ∧ (∀ w ∈ s, lk w = lk v) ∧
    ∀ c, ∑ w ∈ s, ω (c + Pi.single w 1 + Pi.single (g.σ r w) 1) = ω c)

omit [DecidableEq V] in
include hRP in
theorem nonneg_apply {r : R} {a : V → ℕ} (ha : NonnegSupp g r a) (hb : Bounded lk d a) :
    0 ≤ ω (a ∘ g.σ r + a) := by
  simpa using hRP r a a ha ha hb hb 0

include hRP hrow in
/-- **Factors in the fixed planes can be deleted:** removing them does not decrease
`ω (Θa · a)`. -/
theorem re_le_restrict (r : R) : ∀ (n : ℕ) (a : V → ℕ),
    ∑ v ∈ Finset.univ.filter (fun v ↦ g.side r (lk v) = 0), a v = n →
    NonnegSupp g r a → Bounded lk d a →
    (ω (a ∘ g.σ r + a)).re ≤
      (ω (restrict g r SignType.pos a ∘ g.σ r + restrict g r SignType.pos a)).re := by
  intro n
  induction n with
  | zero =>
    intro a hsum ha _
    have h0 : ∀ v, g.side r (lk v) = 0 → a v = 0 := fun v hv ↦
      (Finset.sum_eq_zero_iff.mp hsum) v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    have : restrict g r SignType.pos a = a := by
      funext v
      simp only [restrict]
      split_ifs with h
      · rfl
      · by_contra hne
        have hne' : a v ≠ 0 := fun h' ↦ hne h'.symm
        rcases hs : g.side r (lk v) with _ | _ | _
        · exact hne' (h0 v hs)
        · exact ha v hne' hs
        · exact h hs
    rw [this]
  | succ n ih =>
    intro a hsum ha hb
    obtain ⟨v, hv, hav⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; omega)
    have hv0 : g.side r (lk v) = 0 := (Finset.mem_filter.mp hv).2
    set a' := Function.update a v (a v - 1)
    have ha_eq : a = a' + Pi.single v 1 := by
      funext w
      by_cases hw : w = v
      · subst hw; simp [a']; omega
      · simp [a', hw]
    have ha'le : ∀ w, a' w ≤ a w := fun w ↦ by
      by_cases hw : w = v
      · subst hw; simp [a']
      · simp [a', hw]
    have hb' : Bounded lk d a' := hb.mono lk ha'le
    have ha' : NonnegSupp g r a' := fun w hw ↦ ha w fun h ↦ hw (Nat.le_zero.mp (h ▸ ha'le w))
    have hsum' : ∑ w ∈ Finset.univ.filter (fun w ↦ g.side r (lk w) = 0), a' w = n := by
      have h1 := hsum
      rw [ha_eq, Pi.add_def] at h1
      simp only at h1
      rw [Finset.sum_add_distrib, Finset.sum_pi_single'] at h1
      simp only [hv, ite_true] at h1
      omega
    have hrestr : restrict g r SignType.pos a' = restrict g r SignType.pos a := by
      funext w
      simp only [restrict]
      by_cases hw : w = v
      · subst hw; simp [hv0]
      · simp [a', hw]
    obtain ⟨s, hvs, hlk, hsum_row⟩ := hrow r v hv0
    set c := a' ∘ g.σ r + a'
    have hterm (w : V) : ω (c + Pi.single w 1 + Pi.single (g.σ r w) 1) =
        ω ((a' + Pi.single w 1) ∘ g.σ r + (a' + Pi.single w 1)) := by
      congr 1
      rw [show (a' + Pi.single w 1) ∘ g.σ r = a' ∘ g.σ r + (Pi.single w 1 : V → ℕ) ∘ g.σ r
        from rfl, single_comp_σ]
      simp only [c]
      abel
    have hnonneg (w : V) (hw : w ∈ s) : 0 ≤ ω (c + Pi.single w 1 + Pi.single (g.σ r w) 1) := by
      rw [hterm]
      refine nonneg_apply g ω d hRP ?_ ?_
      · intro u hu
        by_cases huw : u = w
        · subst huw; rw [hlk u hw, hv0]; decide
        · refine ha' u fun h ↦ hu ?_
          simp [h, huw]
      · intro e
        rw [deg_add]
        have hdeg : deg lk (Pi.single w 1) e = deg lk (Pi.single v 1) e := by
          simp only [deg, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_filter,
            Finset.mem_univ, true_and, hlk w hw]
        rw [hdeg, ← deg_add, ← ha_eq]; exact hb e
    have hle : (ω (a ∘ g.σ r + a)).re ≤ (ω c).re := by
      rw [← hsum_row c]
      have hv_term : ω (a ∘ g.σ r + a) = ω (c + Pi.single v 1 + Pi.single (g.σ r v) 1) := by
        rw [hterm, ← ha_eq]
      rw [hv_term]
      have := Finset.single_le_sum (f := fun w ↦ ω (c + Pi.single w 1 + Pi.single (g.σ r w) 1))
        hnonneg hvs
      exact (Complex.le_def.mp this).1 |>.trans (by rw [Complex.re_sum])
    calc (ω (a ∘ g.σ r + a)).re ≤ (ω c).re := hle
      _ ≤ _ := ih a' hsum' ha' hb'
      _ = _ := by rw [hrestr]

end Argument

end ReflectionBound
