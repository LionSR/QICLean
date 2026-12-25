/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.ReflectionPositivityBound
public import Mathlib.Data.ZMod.Basic

/-!
# Site reflections of the torus

The torus `(ℤ_{2h})^D` with links `(x, μ)` from the site `x` to `x + e_μ`. The site reflection
`r = (ν, p)` in the planes `x_ν = p` and `x_ν = p + h` maps the site `x` to the site with
`x_ν ↦ 2p - x_ν`; a link of direction `μ ≠ ν` goes to the reflected link, and a link of
direction `ν` to the reversed link starting at `2p - x_ν - 1`. On the matrix entries
`(e, i, j, b)` of the links (`b` for complex conjugation), the antilinear reflection `Θ` acts by
`(e, i, j, b) ↦ (θ e, i, j, !b)` for `μ ≠ ν` and `(e, i, j, b) ↦ (θ e, j, i, b)` for `μ = ν`
(the conjugate of `(U^†)ᵢⱼ` is `Uⱼᵢ`). `ReflectionTorus.geometry` checks the hypotheses of
`ReflectionBound.Geometry`; it uses that `2h` is even and `D ≥ 2`.

The torus, the even period and site reflections are those of arXiv:2404.16925
(lines 622–625: site reflection positivity).
-/

@[expose] public section

namespace ReflectionTorus

variable (D h : ℕ) [NeZero h]

/-- The sites of the torus `(ℤ_{2h})^D`. -/
abbrev Site := Fin D → ZMod (2 * h)

/-- The links `(x, μ)` from `x` to `x + e_μ`. -/
abbrev Link := Site D h × Fin D

/-- The matrix entries of the links, with a flag for complex conjugation. -/
abbrev Var (n : Type*) := Link D h × n × n × Bool

variable {D h}

instance : NeZero (2 * h) := ⟨by have := NeZero.ne h; omega⟩

/-- `(-z - 1).val = 2h - 1 - z.val`. -/
theorem val_neg_sub_one (z : ZMod (2 * h)) : (-z - 1).val = 2 * h - 1 - z.val := by
  have hz := ZMod.val_lt z
  have hpos : 0 < 2 * h := Nat.pos_of_ne_zero (NeZero.ne _)
  have : -z - 1 = ((2 * h - 1 - z.val : ℕ) : ZMod (2 * h)) := by
    rw [eq_comm, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_zmod_val,
      ZMod.natCast_self]
    push_cast; ring
  rw [this, ZMod.val_cast_of_lt (by omega)]

/-- `(-z).val = 2h - z.val` for `z ≠ 0`. -/
theorem val_neg' (z : ZMod (2 * h)) : (-z).val = if z = 0 then 0 else 2 * h - z.val := by
  split_ifs with hz
  · simp [hz]
  · have : NeZero z := ⟨hz⟩
    exact ZMod.val_neg_of_ne_zero z

/-- The side of a plane `x_ν = t` for the reflection in `x_ν = p`, `x_ν = p + h`. -/
def planeSide (p t : ZMod (2 * h)) : SignType :=
  if (t - p).val = 0 ∨ (t - p).val = h then 0
  else if (t - p).val < h then SignType.pos else SignType.neg

theorem planeSide_reflect (p t : ZMod (2 * h)) :
    planeSide p (2 * p - t) = -planeSide p t := by
  have e : 2 * p - t - p = -(t - p) := by ring
  have hz := ZMod.val_lt (t - p)
  simp only [planeSide, e, val_neg']
  by_cases h0 : t - p = 0
  · simp [h0]
  · have hv : (t - p).val ≠ 0 := by rwa [ZMod.val_ne_zero]
    simp only [h0, ite_false]
    split_ifs <;> first | rfl | omega

omit [NeZero h] in
theorem planeSide_self (p : ZMod (2 * h)) : planeSide p p = 0 := by
  simp [planeSide]

/-- The site reflection in the planes `x_ν = p` and `x_ν = p + h`. -/
def reflectSite (ν : Fin D) (p : ZMod (2 * h)) (x : Site D h) : Site D h :=
  Function.update x ν (2 * p - x ν)

/-- The reflected link; a link of direction `ν` is reversed, so it starts at `2p - x_ν - 1`. -/
def reflectLink (r : Fin D × ZMod (2 * h)) (l : Link D h) : Link D h :=
  if l.2 = r.1 then (Function.update l.1 r.1 (2 * r.2 - l.1 r.1 - 1), r.1)
  else (reflectSite r.1 r.2 l.1, l.2)

omit [NeZero h] in
theorem reflectLink_snd (r : Fin D × ZMod (2 * h)) (l : Link D h) :
    (reflectLink r l).2 = l.2 := by
  unfold reflectLink; split_ifs with hl <;> simp [hl]

omit [NeZero h] in
theorem reflectLink_reflectLink (r : Fin D × ZMod (2 * h)) (l : Link D h) :
    reflectLink r (reflectLink r l) = l := by
  obtain ⟨x, μ⟩ := l
  by_cases hμ : μ = r.1
  · subst hμ
    simp only [reflectLink, ite_true, Function.update_self, Function.update_idem, Prod.mk.injEq,
      and_true]
    funext y
    by_cases hy : y = r.1
    · subst hy; simp only [Function.update_self]; ring
    · simp [hy]
  · simp only [reflectLink, hμ, ite_false, reflectSite, Function.update_self,
      Function.update_idem, Prod.mk.injEq, and_true]
    funext y
    by_cases hy : y = r.1
    · subst hy; simp
    · simp [hy]

/-- The antilinear reflection on the matrix entries of the links. -/
def σ (n : Type*) (r : Fin D × ZMod (2 * h)) (v : Var D h n) : Var D h n :=
  if v.1.2 = r.1 then (reflectLink r v.1, v.2.2.1, v.2.1, v.2.2.2)
  else (reflectLink r v.1, v.2.1, v.2.2.1, !v.2.2.2)

omit [NeZero h] in
theorem σ_fst (n : Type*) (r : Fin D × ZMod (2 * h)) (v : Var D h n) :
    (σ n r v).1 = reflectLink r v.1 := by
  unfold σ; split_ifs <;> rfl

omit [NeZero h] in
theorem σ_σ (n : Type*) (r : Fin D × ZMod (2 * h)) (v : Var D h n) : σ n r (σ n r v) = v := by
  obtain ⟨l, i, j, b⟩ := v
  by_cases hl : l.2 = r.1
  · have : (reflectLink r l).2 = r.1 := by rw [reflectLink_snd, hl]
    simp [σ, hl, this, reflectLink_reflectLink]
  · have : ¬(reflectLink r l).2 = r.1 := by rw [reflectLink_snd]; exact hl
    simp [σ, hl, this, reflectLink_reflectLink]

/-- The side of a link for the reflection `r = (ν, p)`. -/
def linkSide (r : Fin D × ZMod (2 * h)) (l : Link D h) : SignType :=
  if l.2 = r.1 then (if (l.1 r.1 - r.2).val < h then SignType.pos else SignType.neg)
  else planeSide r.2 (l.1 r.1)

theorem linkSide_reflectLink (r : Fin D × ZMod (2 * h)) (l : Link D h) :
    linkSide r (reflectLink r l) = -linkSide r l := by
  obtain ⟨x, μ⟩ := l
  by_cases hμ : μ = r.1
  · subst hμ
    have e : 2 * r.2 - x r.1 - 1 - r.2 = -(x r.1 - r.2) - 1 := by ring
    simp only [linkSide, reflectLink, ite_true, Function.update_self]
    rw [e, val_neg_sub_one]
    have hz := ZMod.val_lt (x r.1 - r.2)
    split_ifs <;> first | rfl | omega
  · simp only [linkSide, reflectLink, hμ, ite_false, reflectSite, Function.update_self]
    exact planeSide_reflect _ _

/-- The plane of direction `δ` containing a link, if any. -/
def plane (δ : Fin D) (l : Link D h) : Option (ZMod (2 * h)) :=
  if l.2 = δ then none else some (l.1 δ)

/-- **The site reflections of the torus**, for `D ≥ 2`. -/
def geometry (n : Type*) (hD : 2 ≤ D) :
    ReflectionBound.Geometry (Prod.fst : Var D h n → Link D h) (Fin D) (Fin D × ZMod (2 * h))
      (ZMod (2 * h)) where
  σ := σ n
  side := linkSide
  dir := Prod.fst
  π := plane
  planeSide r := planeSide r.2
  ρ r t := 2 * r.2 - t
  σ_σ := σ_σ n
  side_σ r v := by rw [σ_fst, linkSide_reflectLink]
  lk_σ r v w hvw := by rw [σ_fst, σ_fst, hvw]
  side_of_plane r v t hv := by
    obtain ⟨⟨x, μ⟩, i, j, b⟩ := v
    simp only [plane] at hv
    split_ifs at hv with hμ
    cases hv
    simp [linkSide, hμ]
  plane_σ r v := by
    obtain ⟨⟨x, μ⟩, i, j, b⟩ := v
    rw [σ_fst]
    by_cases hμ : μ = r.1
    · subst hμ; simp [plane, reflectLink]
    · simp [plane, reflectLink, hμ, reflectSite]
  plane_σ_other r δ v hδ := by
    obtain ⟨⟨x, μ⟩, i, j, b⟩ := v
    rw [σ_fst]
    by_cases hμ : μ = r.1
    · subst hμ
      simp [plane, reflectLink, Function.update_of_ne hδ, Ne.symm hδ]
    · by_cases hμδ : μ = δ
      · subst hμδ; simp [plane, reflectLink, hμ]
      · simp [plane, reflectLink, hμ, hμδ, reflectSite, Function.update_of_ne hδ]
  ρ_ρ r t := by ring
  planeSide_ρ r t := planeSide_reflect _ _
  cover_planes δ t := ⟨(δ, t), rfl, planeSide_self t⟩
  cover_links v := by
    obtain ⟨⟨x, μ⟩, i, j, b⟩ := v
    by_cases hμ : μ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, x ⟨1, by omega⟩, by simp [plane, hμ]⟩
    · exact ⟨⟨0, by omega⟩, x ⟨0, by omega⟩, by simp [plane, hμ]⟩

end ReflectionTorus
