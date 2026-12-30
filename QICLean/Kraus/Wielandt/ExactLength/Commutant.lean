/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.ExactLength.InvariantProduct
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The commutant of a space normalized by the letters

If two spaces are normalized by the invertible letters and commute with each
other, one of the spaces consists of scalars. Along a normalized pencil the
product of two commutators vanishes. The invariant product lemma forces one
of the commutators itself to vanish.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap Filter

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {S W R : Submodule F (End F V)} {A : (End F V)ˣ} {N : ℕ}

private theorem normalized_pencil (hA : A.val ∈ S)
    (hn : ∀ B : (End F V)ˣ, B.val ∈ S → ConjInvariant W B)
    {X : End F V} (hx : X * A.val ∈ S)
    {t : F} (ht : IsUnit (1 + t • X)) : ConjInvariant W ht.unit := by
  have hm : (ht.unit * A).val ∈ S := by
    change (1 + t • X) * A.val ∈ S
    rw [add_mul, one_mul, smul_mul_assoc]
    exact S.add_mem hA (S.smul_mem _ hx)
  simpa using (hn _ hm).mul (hn _ hA).inv

private theorem scalar_of_common_action [Module.Finite F V]
    (hA : A.val ∈ S) (hfull : S ^ N = ⊤)
    (hn : ∀ B : (End F V)ˣ, B.val ∈ S → ConjInvariant W B)
    (hc : ∀ X : End F V, X * A.val ∈ S → ∀ Y ∈ W, Commute X Y) : W ≤ 1 := by
  have hstep (Y) (hY : Y ∈ W) (B) (hB : B ∈ S) :
      B * Y = (A.val * Y * (A⁻¹).val) * B := by
    have he := (hc (B * (A⁻¹).val) (by rwa [mul_assoc, Units.inv_mul, mul_one])
      _ ((hn _ hA Y).mpr hY)).eq
    have hh := congrArg (fun T : End F V ↦ T * A.val) he
    simp only [mul_assoc, Units.inv_mul, mul_one] at hh
    rw [← mul_assoc (A⁻¹).val, Units.inv_mul, one_mul] at hh
    simpa only [mul_assoc] using hh
  intro Y hY
  have hi (r : ℕ) : ∃ Z ∈ W, ∀ T ∈ S ^ r, T * Y = Z * T := by
    induction r with
    | zero =>
      refine ⟨Y, hY, ?_⟩
      rw [pow_zero, Submodule.one_eq_span]
      intro T hT
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hT
      rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    | succ r ih =>
      obtain ⟨Z, hZ, he⟩ := ih
      refine ⟨_, (hn _ hA Z).mpr hZ, ?_⟩
      rw [pow_succ']
      intro T hT
      refine Submodule.mul_induction_on hT ?_ ?_
      · intro B hB X hX
        rw [mul_assoc, he X hX, ← mul_assoc, hstep _ hZ _ hB, mul_assoc]
      · intro U T hu ht
        rw [add_mul, mul_add, hu, ht]
  obtain ⟨Z, _, hZ⟩ := hi N
  rw [hfull] at hZ
  have he : Y = Z := by simpa using hZ 1 Submodule.mem_top
  subst Z
  rw [Submodule.one_eq_span]
  cases subsingleton_or_nontrivial V with
  | inl h =>
    have hz : Y = 0 := LinearMap.ext fun x ↦ Subsingleton.elim _ _
    rw [hz]
    exact Submodule.zero_mem _
  | inr h =>
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one F hx
    apply Submodule.mem_span_singleton.mpr
    refine ⟨f (Y x), ?_⟩
    ext y
    have hv := LinearMap.congr_fun (hZ (f.smulRight y) Submodule.mem_top) x
    simpa only [mul_apply_eq_comp, smulRight_apply, hf, one_smul, LinearMap.smul_apply,
      one_apply_eq_self] using hv

variable [Module.Finite F V] [Infinite F]

private theorem commutator_mem (hA : A.val ∈ S)
    (hn : ∀ B : (End F V)ˣ, B.val ∈ S → ConjInvariant W B)
    {X : End F V} (hx : X * A.val ∈ S) {Y : End F V} (hy : Y ∈ W) :
    X * Y - Y * X ∈ W := by
  apply commutator_mem_of_pencil _ hy
  intro t ht T hT
  have hh := conjInvariant_iff.mp (normalized_pencil hA hn hx ht)
  exact hh.le ⟨T, hT, rfl⟩

private theorem commute_or (hA : A.val ∈ S) (hfull : S ^ N = ⊤)
    (hw : ∀ B : (End F V)ˣ, B.val ∈ S → ConjInvariant W B)
    (hr : ∀ B : (End F V)ˣ, B.val ∈ S → ConjInvariant R B)
    (hc : ∀ Y ∈ W, ∀ Z ∈ R, Commute Y Z)
    {X : End F V} (hx : X * A.val ∈ S) {Y Z : End F V} (hy : Y ∈ W) (hz : Z ∈ R) :
    Commute X Y ∨ Commute X Z := by
  by_contra! h
  obtain ⟨t, ht, hu⟩ :=
    ((eventually_cofinite_ne (0 : F)).and (eventually_isUnit_add_smul isUnit_one X)).exists
  let G := hu.unit
  let D := G.val * Y * (G⁻¹).val - Y
  have hd : D ∈ W := W.sub_mem ((normalized_pencil hA hw hx hu Y).mpr hy) hy
  have he : D * G.val = t • (X * Y - Y * X) := by
    unfold D
    rw [sub_mul, mul_assoc, Units.inv_mul, mul_one]
    change (1 + t • X) * Y - Y * (1 + t • X) = _
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      add_sub_add_left_eq_sub, smul_sub]
  have hne : D ≠ 0 := by
    intro he'
    rw [he', zero_mul] at he
    exact h.1 (sub_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_left ht))
  have hh : D * G.val ∈ W := he.symm ▸ W.smul_mem _ (commutator_mem hA hw hx hy)
  have hzg : G.val * Z - Z * G.val = t • (X * Z - Z * X) := by
    change (1 + t • X) * Z - Z * (1 + t • X) = _
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      add_sub_add_left_eq_sub, smul_sub]
  have hmem : G.val * Z - Z * G.val ∈ R := hzg.symm ▸ R.smul_mem _ (commutator_mem hA hr hx hz)
  have hnn : G.val * Z - Z * G.val ≠ 0 := by
    rw [hzg]
    exact smul_ne_zero ht (sub_ne_zero.mpr h.2)
  apply mul_ne_zero_of_conjInvariant hA hfull hw hd hne (fun T hT ↦ (hc T hT _ hmem).symm) hnn
  rw [mul_sub, ← mul_assoc, ← mul_assoc D Z, (hc _ hd _ hz).eq, mul_assoc Z,
    (hc _ hh _ hz).eq, sub_self]

/-- Two commuting subspaces invariant under conjugation by the unit letters
cannot both contain nonscalar operators. -/
theorem scalar_or_scalar_of_conjInvariant (hA : A.val ∈ S) (hfull : S ^ N = ⊤)
    (hw : ∀ B : (End F V)ˣ, B.val ∈ S → ConjInvariant W B)
    (hr : ∀ B : (End F V)ˣ, B.val ∈ S → ConjInvariant R B)
    (hc : ∀ Y ∈ W, ∀ Z ∈ R, Commute Y Z) : W ≤ 1 ∨ R ≤ 1 := by
  by_contra! h
  have h₁ := mt (scalar_of_common_action hA hfull hw) h.1
  have h₂ := mt (scalar_of_common_action hA hfull hr) h.2
  push Not at h₁ h₂
  obtain ⟨X, hx, Y, hy, hn⟩ := h₁
  obtain ⟨T, ht, Z, hz, hm⟩ := h₂
  have hs : (X + T) * A.val ∈ S := by rw [add_mul]; exact S.add_mem hx ht
  have htest := fun {P : End F V} (hp : P * A.val ∈ S) ↦
    commute_or hA hfull hw hr hc hp hy hz
  rcases htest hs with h | h
  · exact hn (by simpa using h.sub_left ((htest ht).resolve_right hm))
  · exact hm (by simpa using h.sub_left ((htest hx).resolve_left hn))

/-- A nonscalar space invariant under conjugation by every invertible letter
has only scalars in its commutant. -/
theorem scalar_of_commute_of_conjInvariant (hA : A.val ∈ S) (hfull : S ^ N = ⊤)
    (hw : ∀ B : (End F V)ˣ, B.val ∈ S → ConjInvariant W B)
    (hne : ¬ W ≤ 1) {T : End F V} (ht : ∀ Y ∈ W, Commute T Y) : ∃ c : F, T = c • 1 := by
  let R := (Subalgebra.centralizer F (W : Set (End F V))).toSubmodule
  have hr (B : (End F V)ˣ) (hb : B.val ∈ S) : ConjInvariant R B := by
    apply conjInvariant_of_mem
    intro X hx
    change ∀ Y ∈ W, Y * X = X * Y at hx
    change ∀ Y ∈ W, Y * (B.val * X * (B⁻¹).val) = B.val * X * (B⁻¹).val * Y
    intro Y hy
    obtain ⟨Z, hz, he⟩ : ∃ Z ∈ W, Y = B.val * Z * (B⁻¹).val :=
      ⟨_, ((hw _ hb).inv Y).mpr hy, by
        rw [inv_inv, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc,
          Units.mul_inv, mul_one]⟩
    rw [he, mul_assoc (B.val * Z), ← mul_assoc (B⁻¹).val, ← mul_assoc (B⁻¹).val,
      Units.inv_mul, one_mul, mul_assoc (B.val * X), ← mul_assoc (B⁻¹).val,
      ← mul_assoc (B⁻¹).val, Units.inv_mul, one_mul, ← mul_assoc, mul_assoc B.val Z, hx Z hz]
    simp only [mul_assoc]
  have hc : ∀ Y ∈ W, ∀ Z ∈ R, Commute Y Z := fun Y hy Z hz ↦
    (show ∀ G ∈ W, G * Z = Z * G from hz) Y hy
  have hle := (scalar_or_scalar_of_conjInvariant hA hfull hw hr hc).resolve_left hne
  have hm : T ∈ (1 : Submodule F (End F V)) := hle (show T ∈ R from fun Y hy ↦ (ht _ hy).symm.eq)
  rw [Submodule.one_eq_span] at hm
  obtain ⟨c, he⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨c, he.symm⟩

end Wielandt
