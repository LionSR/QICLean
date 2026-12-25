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

omit [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem restrict_le (r : R) (s : SignType) (a : V → ℕ) (v : V) : restrict g r s a v ≤ a v := by
  simp only [restrict]; split_ifs <;> omega

omit [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem restrict_of_ne {r : R} {s : SignType} (a : V → ℕ) {v : V} (h : g.side r (lk v) ≠ s) :
    restrict g r s a v = 0 := by
  simp [restrict, h]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem side_σ_ne {r : R} {s : SignType} (hs : s ≠ 0) {v : V} (h : g.side r (lk v) = s) :
    g.side r (lk (g.σ r v)) ≠ s := by
  rw [g.side_σ, h]; revert hs; cases s <;> decide

omit [DecidableEq V] in
/-- The two reflected halves have degree at most `d` on every link. -/
theorem bounded_reflect {r : R} {s : SignType} (hs : s ≠ 0) {a : V → ℕ} (ha : Bounded lk d a) :
    Bounded lk d (restrict g r s a + restrict g r s a ∘ g.σ r) := by
  intro e
  have hb : Bounded lk d (restrict g r s a) := ha.mono lk (restrict_le g r s a)
  rw [deg_add]
  by_cases he : g.side r e = s
  · have : deg lk (restrict g r s a ∘ g.σ r) e = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hve : lk v = e := (Finset.mem_filter.mp hv).2
      exact restrict_of_ne g a (side_σ_ne g hs (hve ▸ he))
    rw [this, add_zero]; exact hb e
  · have : deg lk (restrict g r s a) e = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hve : lk v = e := (Finset.mem_filter.mp hv).2
      exact restrict_of_ne g a (hve ▸ he)
    rw [this, zero_add]; exact bounded_comp g r hb e

include hRP hrow in
/-- **The reflected halves of a maximizer are maximizers** (Cauchy–Schwarz for the reflection
and the deletion of the factors in the fixed planes). -/
theorem reflect_max (r : R) {m : V → ℕ} (hmB : Bounded lk d m)
    (hmax : ∀ b, Bounded lk d b → ‖ω b‖ ≤ ‖ω m‖) (s : SignType) (hs : s ≠ 0) :
    ‖ω (restrict g r s m + restrict g r s m ∘ g.σ r)‖ = ‖ω m‖ := by
  set mn := restrict g r SignType.neg m
  set mp := restrict g r SignType.pos m
  set mz := restrict g r 0 m
  set F := mn ∘ g.σ r
  set G := mp + mz
  have hFσ : F ∘ g.σ r = mn := by funext v; simp [F, g.σ_σ]
  have hm : m = F ∘ g.σ r + G := by
    rw [hFσ]; funext v
    simp only [mn, mp, mz, G, restrict, Pi.add_apply]
    rcases g.side r (lk v) with _ | _ | _ <;> simp
  have hF : NonnegSupp g r F := fun v hv h ↦ by
    have hσv : g.side r (lk (g.σ r v)) = SignType.neg := by
      by_contra hne; exact hv (restrict_of_ne g m hne)
    rw [g.side_σ, h] at hσv; exact absurd hσv (by decide)
  have hG : NonnegSupp g r G := fun v hv h ↦ by
    apply hv
    simp [G, mp, mz, restrict, h]
  have hFB : Bounded lk d F :=
    bounded_comp g r (hmB.mono lk (restrict_le g r _ m))
  have hGB : Bounded lk d G := hmB.mono lk fun v ↦ by
    simp only [G, mp, mz, restrict, Pi.add_apply]
    rcases g.side r (lk v) with _ | _ | _ <;> simp
  have hcs := two_mul_norm_le (nonneg_apply g ω d hRP hF hFB) (nonneg_apply g ω d hRP hG hGB)
    (hRP r F G hF hG hFB hGB)
  have hstep := re_le_restrict g ω d hRP hrow r _ G rfl hG hGB
  have hGp : restrict g r SignType.pos G = mp := by
    funext v; simp only [G, mp, mz, restrict, Pi.add_apply]
    rcases g.side r (lk v) with _ | _ | _ <;> simp
  rw [hGp] at hstep
  rw [← hm] at hcs
  have h1 : (ω (F ∘ g.σ r + F)).re ≤ ‖ω m‖ := (Complex.re_le_norm _).trans
    (hmax _ (by rw [hFσ]; exact bounded_reflect g d (by decide) hmB))
  have h2 : (ω (mp ∘ g.σ r + mp)).re ≤ ‖ω m‖ := (Complex.re_le_norm _).trans
    (hmax _ (by rw [add_comm]; exact bounded_reflect g d (by decide) hmB))
  have hn1 : ‖ω (mn + mn ∘ g.σ r)‖ ≤ ‖ω m‖ := hmax _ (bounded_reflect g d (by decide) hmB)
  have hn2 : ‖ω (mp + mp ∘ g.σ r)‖ ≤ ‖ω m‖ := hmax _ (bounded_reflect g d (by decide) hmB)
  have hr1 : (ω (F ∘ g.σ r + F)).re ≤ ‖ω (mn + mn ∘ g.σ r)‖ := by
    rw [hFσ]; exact Complex.re_le_norm _
  have hr2 : (ω (mp ∘ g.σ r + mp)).re ≤ ‖ω (mp + mp ∘ g.σ r)‖ := by
    rw [add_comm]; exact Complex.re_le_norm _
  rcases s with _ | _ | _
  · exact absurd rfl hs
  · exact le_antisymm hn1 (by linarith)
  · exact le_antisymm hn2 (by linarith)

section Counting

variable [Fintype Dir] [Fintype P] [DecidableEq P]

/-- The planes of direction `δ` on which the monomial `a` has no factor. -/
def emptyPlanes (δ : Dir) (a : V → ℕ) : Finset P :=
  Finset.univ.filter fun t ↦ ∀ v, g.π δ (lk v) = some t → a v = 0

/-- The number of empty planes, over all directions. -/
def emptyCount (a : V → ℕ) : ℕ := ∑ δ, (emptyPlanes g δ a).card

omit [DecidableEq V] [Fintype Dir] [DecidableEq E] in
theorem emptyPlanes_reflect_other {r : R} {δ : Dir} (hδ : δ ≠ g.dir r) (s : SignType)
    (m : V → ℕ) :
    emptyPlanes g δ m ⊆ emptyPlanes g δ (restrict g r s m + restrict g r s m ∘ g.σ r) := by
  intro t ht
  simp only [emptyPlanes, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  intro v hv
  have h1 := Nat.le_zero.mp ((restrict_le g r s m v).trans (ht v hv).le)
  have h2 := Nat.le_zero.mp ((restrict_le g r s m (g.σ r v)).trans
    (ht _ (by rw [g.plane_σ_other r δ v hδ, hv])).le)
  simp [h1, h2]

omit [DecidableEq V] [Fintype Dir] [DecidableEq E] in
theorem emptyPlanes_reflect {r : R} {s : SignType} (hs : s ≠ 0) (m : V → ℕ) :
    (Finset.univ.filter fun t ↦ g.planeSide r t = 0) ∪
        (emptyPlanes g (g.dir r) m).filter (fun t ↦ g.planeSide r t = s) ∪
        ((emptyPlanes g (g.dir r) m).filter (fun t ↦ g.planeSide r t = s)).image (g.ρ r) ⊆
      emptyPlanes g (g.dir r) (restrict g r s m + restrict g r s m ∘ g.σ r) := by
  intro t ht
  simp only [emptyPlanes, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image] at ht ⊢
  intro v hv
  have hside := g.side_of_plane r v t hv
  rcases ht with (h0 | ⟨hE, hts⟩) | ⟨t', ⟨hE, hts⟩, rfl⟩
  · have h1 : restrict g r s m v = 0 := restrict_of_ne g m (by rw [hside, h0]; exact hs.symm)
    have h2 : restrict g r s m (g.σ r v) = 0 :=
      restrict_of_ne g m (by rw [g.side_σ, hside, h0]; exact hs.symm)
    simp [h1, h2]
  · have h1 := Nat.le_zero.mp ((restrict_le g r s m v).trans (hE v hv).le)
    have h2 : restrict g r s m (g.σ r v) = 0 :=
      restrict_of_ne g m (side_σ_ne g hs (by rw [hside, hts]))
    simp [h1, h2]
  · have h1 : restrict g r s m v = 0 :=
      restrict_of_ne g m (by
        rw [hside, g.planeSide_ρ, hts]; revert hs; cases s <;> decide)
    have hσv : g.π (g.dir r) (lk (g.σ r v)) = some t' := by
      rw [g.plane_σ, hv]; simp [g.ρ_ρ]
    have h2 := Nat.le_zero.mp ((restrict_le g r s m (g.σ r v)).trans (hE _ hσv).le)
    simp [h1, h2]

omit [DecidableEq V] [Fintype Dir] [DecidableEq E] in
theorem card_emptyPlanes_reflect {r : R} {s : SignType} (hs : s ≠ 0) (m : V → ℕ) :
    (Finset.univ.filter fun t ↦ g.planeSide r t = 0).card +
        2 * ((emptyPlanes g (g.dir r) m).filter (fun t ↦ g.planeSide r t = s)).card ≤
      (emptyPlanes g (g.dir r) (restrict g r s m + restrict g r s m ∘ g.σ r)).card := by
  set Z := Finset.univ.filter fun t ↦ g.planeSide r t = 0
  set N := (emptyPlanes g (g.dir r) m).filter (fun t ↦ g.planeSide r t = s)
  refine le_trans (le_of_eq ?_) (Finset.card_le_card (emptyPlanes_reflect g hs m))
  have hinj : Function.Injective (g.ρ r) := Function.LeftInverse.injective (g.ρ_ρ r)
  have hd1 : Disjoint Z N := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [Z, N, Finset.mem_filter] at h1 h2
    exact hs (h2.2 ▸ h1.2)
  have hd2 : Disjoint (Z ∪ N) (N.image (g.ρ r)) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp h2
    simp only [N, Finset.mem_filter] at ht'
    rcases Finset.mem_union.mp h1 with h | h <;>
      simp only [Z, N, Finset.mem_filter, g.planeSide_ρ, ht'.2] at h
    all_goals (have := h.2; revert hs this; cases s <;> decide)
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injective _ hinj]
  ring

omit [DecidableEq V] [Fintype Dir] [DecidableEq E] in
theorem card_emptyPlanes_split (r : R) (m : V → ℕ) :
    (emptyPlanes g (g.dir r) m).card =
      ((emptyPlanes g (g.dir r) m).filter (fun t ↦ g.planeSide r t = 0)).card +
      ((emptyPlanes g (g.dir r) m).filter (fun t ↦ g.planeSide r t = SignType.neg)).card +
      ((emptyPlanes g (g.dir r) m).filter (fun t ↦ g.planeSide r t = SignType.pos)).card := by
  rw [Finset.card_eq_sum_ones, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rcases g.planeSide r t with _ | _ | _ <;> simp

omit [DecidableEq V] [DecidableEq E] in
/-- **Counting empty planes:** if neither reflected half of `m` has more empty planes than `m`,
then the fixed planes of the reflection are empty in `m`. -/
theorem fixed_mem_emptyPlanes {r : R} {m : V → ℕ}
    (h1 : emptyCount g (restrict g r SignType.neg m + restrict g r SignType.neg m ∘ g.σ r) ≤
      emptyCount g m)
    (h2 : emptyCount g (restrict g r SignType.pos m + restrict g r SignType.pos m ∘ g.σ r) ≤
      emptyCount g m)
    {t : P} (ht : g.planeSide r t = 0) : t ∈ emptyPlanes g (g.dir r) m := by
  classical
  have hsplit (x : V → ℕ) : emptyCount g x = (emptyPlanes g (g.dir r) x).card +
      ∑ δ' ∈ Finset.univ.erase (g.dir r), (emptyPlanes g δ' x).card :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have hother (s : SignType) : ∑ δ' ∈ Finset.univ.erase (g.dir r), (emptyPlanes g δ' m).card ≤
      ∑ δ' ∈ Finset.univ.erase (g.dir r), (emptyPlanes g δ'
        (restrict g r s m + restrict g r s m ∘ g.σ r)).card :=
    Finset.sum_le_sum fun δ' hδ' ↦ Finset.card_le_card
      (emptyPlanes_reflect_other g (Finset.ne_of_mem_erase hδ') s m)
  have c1 := card_emptyPlanes_reflect g (r := r) (s := SignType.neg) (by decide) m
  have c2 := card_emptyPlanes_reflect g (r := r) (s := SignType.pos) (by decide) m
  have cs := card_emptyPlanes_split g r m
  have o1 := hother SignType.neg
  have o2 := hother SignType.pos
  rw [hsplit, hsplit] at h1 h2
  have hZ : (Finset.univ.filter fun t ↦ g.planeSide r t = 0).card ≤
      ((emptyPlanes g (g.dir r) m).filter (fun t ↦ g.planeSide r t = 0)).card := by omega
  have hsub : (emptyPlanes g (g.dir r) m).filter (fun t ↦ g.planeSide r t = 0) ⊆
      Finset.univ.filter fun t ↦ g.planeSide r t = 0 := fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2
  have hEq := Finset.eq_of_subset_of_card_le hsub hZ
  have : t ∈ (emptyPlanes g (g.dir r) m).filter (fun t ↦ g.planeSide r t = 0) := by
    rw [hEq]; simp [ht]
  exact (Finset.mem_filter.mp this).1

omit [DecidableEq P] [Fintype Dir] [Fintype P] in
include hRP hrow in
/-- **Reflection positivity in the planes of every direction bounds the monomials**: under the
hypotheses of reflection positivity and of the row identity for a family of reflections with the
geometry `g`, and `ω 1 = 1`, every monomial of degree at most `d` on every link has
`|ω a| ≤ 1`. -/
theorem norm_le_one [Finite Dir] [Finite P] (hω0 : ω 0 = 1) {a : V → ℕ} (ha : Bounded lk d a) :
    ‖ω a‖ ≤ 1 := by
  classical
  haveI := Fintype.ofFinite Dir
  haveI := Fintype.ofFinite P
  set S : Finset (V → ℕ) := (Finset.univ.image fun f : V → Fin (d + 1) ↦
    fun v ↦ (f v : ℕ)).filter (Bounded lk d)
  have memS : ∀ b, Bounded lk d b → b ∈ S := fun b hb ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨fun v ↦ ⟨b v, Nat.lt_succ_of_le ((le_deg lk b v).trans (hb _))⟩,
      Finset.mem_univ _, rfl⟩, hb⟩
  have h0b : Bounded lk d (0 : V → ℕ) := fun e ↦ by simp [deg]
  obtain ⟨m₀, hm₀S, hm₀⟩ := S.exists_max_image (fun b ↦ ‖ω b‖) ⟨0, memS 0 h0b⟩
  set K := S.filter fun b ↦ ‖ω b‖ = ‖ω m₀‖
  obtain ⟨m, hmK, hmT⟩ := K.exists_max_image (emptyCount g)
    ⟨m₀, Finset.mem_filter.mpr ⟨hm₀S, rfl⟩⟩
  obtain ⟨hmS, hmM⟩ := Finset.mem_filter.mp hmK
  have hmB : Bounded lk d m := (Finset.mem_filter.mp hmS).2
  have hmax : ∀ b, Bounded lk d b → ‖ω b‖ ≤ ‖ω m‖ := fun b hb ↦ hmM ▸ hm₀ b (memS b hb)
  -- the fixed planes of every reflection are empty in `m`
  have key (r : R) {t : P} (ht : g.planeSide r t = 0) : t ∈ emptyPlanes g (g.dir r) m := by
    have hK (s : SignType) (hs : s ≠ 0) :
        restrict g r s m + restrict g r s m ∘ g.σ r ∈ K :=
      Finset.mem_filter.mpr ⟨memS _ (bounded_reflect g d hs hmB),
        (reflect_max g ω d hRP hrow r hmB hmax s hs).trans hmM⟩
    exact fixed_mem_emptyPlanes g (hmT _ (hK _ (by decide))) (hmT _ (hK _ (by decide))) ht
  have hm0 : m = 0 := by
    funext v
    obtain ⟨δ, t, hvt⟩ := g.cover_links v
    obtain ⟨r, hr, h0⟩ := g.cover_planes δ t
    have := key r h0
    rw [hr] at this
    exact (Finset.mem_filter.mp this).2 v hvt
  calc ‖ω a‖ ≤ ‖ω m‖ := hmax a ha
    _ = 1 := by rw [hm0, hω0, norm_one]

end Counting

end Argument

end ReflectionBound
