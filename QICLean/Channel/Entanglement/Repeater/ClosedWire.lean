/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.Repeater.FlatBell

/-!
# A closed quantum wire with optional local swaps

A register circulates along a directed walk. At a swap, the circulating
state is deposited as an external output, and a fresh external input
continues in its place. On other steps it is transmitted unchanged.
Prepare it as half of a maximally entangled pair at the initial vertex.
When it comes back, measure against the retained half in a flat Bell
basis. The resulting branch is $U/d$ with $U$ unitary, even on a sector
where the whole walk contains no swap.
-/

@[expose] public section

noncomputable section

namespace QuantumInfo.Repeater

open Matrix Finset
open scoped Matrix

variable {X A B : Type}

/-- Feed the first circulating output to the second operation. The
external slots of the two operations are distinct. -/
def thread (f : X × A → X × A) (g : X × B → X × B) : X × (A × B) → X × (A × B) :=
  fun u ↦
    let a := f (u.1, u.2.1)
    let b := g (a.1, u.2.2)
    (b.1, a.2, b.2)

/-- A wire leaves the circulating slot intact or places it among
the external outputs. In the latter case its final content comes
from the external inputs. -/
structure Wire (f : X × A → X × A) : Prop where
  injective : Function.Injective f
  form : f = id ∨
    ((∀ u v a, (f (u, a)).1 = (f (v, a)).1) ∧
      ∀ u v a b, (f (u, a)).2 = (f (v, b)).2 ↔
        u = v ∧ ∀ w, (f (w, a)).2 = (f (w, b)).2)

namespace Wire

theorem keep (X A : Type) : Wire (id : X × A → X × A) :=
  ⟨Function.injective_id, Or.inl rfl⟩

theorem exchange (X : Type) : Wire (Prod.swap : X × X → X × X) := by
  refine ⟨Prod.swap_injective, .inr ⟨fun _ _ _ ↦ rfl, ?_⟩⟩
  simp

/-- Arbitrary concatenations of the two steps are wires. -/
theorem seq {f : X × A → X × A} {g : X × B → X × B} (hf : Wire f) (hg : Wire g) :
    Wire (thread f g) := by
  constructor
  · rintro ⟨u, a, b⟩ ⟨v, a', b'⟩ he
    have h₁ := Prod.mk.inj he
    have h₂ := Prod.mk.inj h₁.2
    have h₃ := Prod.mk.inj (hg.injective (Prod.ext h₁.1 h₂.2))
    have h₄ := Prod.mk.inj (hf.injective (Prod.ext h₃.1 h₂.1))
    exact Prod.ext h₄.1 (Prod.ext h₄.2 h₃.2)
  rcases hf.form with rfl | ⟨hf₁, hf₂⟩
  · rcases hg.form with rfl | ⟨hg₁, hg₂⟩
    · exact .inl rfl
    refine .inr ⟨fun u v a ↦ hg₁ u v a.2, ?_⟩
    rintro u v ⟨a, b⟩ ⟨a', b'⟩
    simp only [thread, id_eq, Prod.mk.injEq]
    rw [hg₂ u v]
    constructor
    · rintro ⟨ha, huv, h⟩
      exact ⟨huv, fun w ↦ ⟨ha, h w⟩⟩
    exact fun ⟨h, he⟩ ↦ ⟨(he u).1, h, fun w ↦ (he w).2⟩
  refine .inr ⟨?_, ?_⟩
  · intro u v a
    simp only [thread, hf₁ u v a.1]
  rintro u v ⟨a, b⟩ ⟨a', b'⟩
  simp only [thread, Prod.mk.injEq]
  rw [hf₂ u v]
  constructor
  · rintro ⟨⟨h, he⟩, hg⟩
    refine ⟨h, fun w ↦ ⟨he w, ?_⟩⟩
    rwa [hf₁ w u a, hf₁ w v a']
  rintro ⟨rfl, he⟩
  exact ⟨⟨rfl, fun w ↦ (he w).1⟩, (he u).2⟩

end Wire

namespace FlatBell

variable [Fintype X] [DecidableEq X] (b : FlatBell X)

/-- The measured registers are the returning wire and the stored
half of the local pair, in that order. -/
def measure (o : X × X) : Matrix Unit (X × X) ℂ :=
  of fun _ p ↦ amp (Fintype.card X) * b.op o p.2 p.1

theorem measure_tp [Nonempty X] : Kraus.IsTP b.measure := by
  unfold Kraus.IsTP
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [Matrix.sum_apply, Matrix.one_apply, Matrix.mul_apply, conjTranspose_apply,
    measure, of_apply, Fintype.sum_unique, star_mul, star_amp, Prod.mk.injEq]
  have h (o : X × X) :
      star (b.op o r x) * amp (Fintype.card X) * (amp (Fintype.card X) * b.op o s y) =
      (Fintype.card X : ℂ)⁻¹ * (star (b.op o r x) * b.op o s y) := by
    rw [← amp_sq]
    ring
  simp_rw [h]
  rw [← mul_sum, b.frame]
  split <;> simp [Fintype.card_ne_zero]

variable [DecidableEq A] (o : X × X) (f : X × A → X × A)

/-- Physical contraction of one Bell row and the locally prepared
pair through the circulating register. -/
def close : Matrix A A ℂ :=
  of fun y x ↦ ∑ u, ∑ v, pair X u v *
    (if (f (u, x)).2 = y then b.measure o () ((f (u, x)).1, v) else 0)

/-- Strip the common amplitude from one measurement branch. -/
def action : Matrix A A ℂ :=
  of fun y x ↦ ∑ u, if (f (u, x)).2 = y then b.op o u (f (u, x)).1 else 0

theorem close_eq : b.close o f = (Fintype.card X : ℂ)⁻¹ • b.action o f := by
  ext y x
  simp only [close, action, of_apply, pair_apply, measure, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  split <;> simp [← mul_assoc, amp_sq]

variable [Fintype A]

private theorem gram (x y : A) :
    ((b.action o f)ᴴ * b.action o f) x y =
      ∑ u, ∑ v, if (f (u, x)).2 = (f (v, y)).2 then
        star (b.op o u (f (u, x)).1) * b.op o v (f (v, y)).1 else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, action, of_apply, star_sum, star_ite,
    star_zero, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_eq_single_of_mem (f (j, x)).2 (mem_univ _)]
  · simp [eq_comm (a := (f (i, y)).2)]
  intro k _ hk
  simp [Ne.symm hk]

/-- **Uniform closure.** Every report gives a unitary after removing
one common amplitude. This includes the entire sector in which the
wire is never exchanged with external data. -/
theorem action_unitary [Nonempty X] (hf : Wire f) : b.action o f ∈ unitaryGroup A ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  rcases hf.form with rfl | ⟨h₁, h₂⟩
  · have h : b.action o (id : X × A → X × A) = (b.op o).trace • 1 := by
      ext x y
      by_cases he : x = y
      · subst y
        simp [action, Matrix.trace]
      simp [action, he, Ne.symm he]
    rw [h, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      b.flat, one_smul]
  ext x y
  rw [gram, Matrix.one_apply]
  let c : X := Classical.arbitrary X
  by_cases ha : ∀ w, (f (w, x)).2 = (f (w, y)).2
  · have he : (f (c, x)).1 = (f (c, y)).1 ↔ x = y :=
      ⟨fun h ↦ (Prod.mk.inj (hf.injective (Prod.ext h (ha c)))).2, by rintro rfl; rfl⟩
    have hu : (b.op o)ᴴ * b.op o = 1 := (b.isUnitary o).1
    have h := congrArg (fun M ↦ M (f (c, x)).1 (f (c, y)).1) hu
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, he] at h
    have hcond (u v : X) : (f (u, x)).2 = (f (v, y)).2 ↔ u = v :=
      (h₂ u v x y).trans (and_iff_left ha)
    simp only [hcond, sum_ite_eq, mem_univ, ite_true]
    refine (sum_congr rfl fun i _ ↦ ?_).trans h
    rw [h₁ i c x, h₁ i c y]
  have he : x ≠ y := fun h ↦ ha (by rw [h]; intro; rfl)
  have hcond (u v : X) : (f (u, x)).2 ≠ (f (v, y)).2 :=
    fun h ↦ ha ((h₂ u v x y).mp h).2
  simp [hcond, he]

end FlatBell
end QuantumInfo.Repeater
