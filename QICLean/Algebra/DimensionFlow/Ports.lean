/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Algebra.DimensionFlow.Multipliers
public import QICLean.Algebra.DimensionFlow.Sectors

/-!
# Reversible vertex and edge maps for a common multiplier

At each vertex, separately regroup the fixed factors and permute
the slots for the common alphabet. Along active edges exchange a
register with part of a letter. The combined order isomorphism
tracks the slot permutation on the two summands, so we can close
the internal wires.
-/

@[expose] public section

noncomputable section

namespace DimensionFlow

variable {V E : Type} {H : E → V × V} {p q d : E → ℕ+} {T : Finset E}
  {A B : V → ℕ+} {a b : V → ℕ} {C : Type} {k : ℕ+}

/-- External or internal constant registers. -/
abbrev Factors {I : Type} (n : I → ℕ+) := (i : I) → Register (n i)

/-- Registers open to the outside. -/
abbrev Boundary (A : V → ℕ+) (a : V → ℕ) (C : Type) := Factors A × Local a C

/-- Forward and backward constant registers, plus a letter on each active edge. -/
abbrev Internal (p q : E → ℕ+) (T : Finset E) (C : Type) :=
  (Factors p × Factors q) × (T → C)

/-- Names of the endpoints of all edges. -/
abbrev src (H : E → V × V) (i : E) := (H i).1

abbrev dst (H : E → V × V) (i : E) := (H i).2

/-- The constant registers grouped by their endpoint. -/
abbrev Bundle (A : V → ℕ+) (f g : E → V) (p q : E → ℕ+) (v : V) :=
  Register (A v) × Factors (fun i : Fibre f v ↦ p i.val) ×
    Factors (fun i : Fibre g v ↦ q i.val)

/-- Besides its constant registers, each site has local and internal letter slots. -/
abbrev Ports (A : V → ℕ+) (a : V → ℕ) (f g : E → V) (p q : E → ℕ+)
    (T : Finset E) (C : Type) (v : V) :=
  Bundle A f g p q v × (Fin (a v) ⊕ Fibre (fun i : T ↦ f i.val) v → C)

/-- Group the full configuration by its sites, collecting the first
family of factors and the letters by `f`, the second family by `g`. -/
def group (A : V → ℕ+) (a : V → ℕ) (f g : E → V) (p q : E → ℕ+)
    (T : Finset E) (C : Type) [PartialOrder C] :
    Boundary A a C × Internal p q T C ≃o ((v : V) → Ports A a f g p q T C v) where
  toFun x v := ((x.1.1 v, fun i ↦ x.2.1.1 i.val, fun i ↦ x.2.1.2 i.val),
    slots (fun i : T ↦ f i.val) a C (x.1.2, x.2.2) v)
  invFun y := ((fun v ↦ (y v).1.1, fun v j ↦ (y v).2 (.inl j)),
    (fun i ↦ (y (f i)).1.2.1 ⟨i, rfl⟩, fun i ↦ (y (g i)).1.2.2 ⟨i, rfl⟩),
    fun i ↦ (y (f i.val)).2 (.inr ⟨i, rfl⟩))
  left_inv _ := rfl
  right_inv y := by
    funext v
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_
    · funext i; rcases i with ⟨i, rfl⟩; rfl
    · funext i; rcases i with ⟨i, rfl⟩; rfl
    funext i
    rcases i with j | ⟨j, rfl⟩ <;> rfl
  map_rel_iff' := by
    intro x y
    constructor
    · exact fun h ↦ ⟨⟨fun v ↦ (h v).1.1, fun v j ↦ (h v).2 (.inl j)⟩,
        ⟨fun i ↦ (h (f i)).1.2.1 ⟨i, rfl⟩, fun i ↦ (h (g i)).1.2.2 ⟨i, rfl⟩⟩,
        fun i ↦ (h (f i.val)).2 (.inr ⟨i, rfl⟩)⟩
    intro h v
    refine ⟨⟨h.1.1 v, fun i ↦ h.2.1.1 i.val, fun i ↦ h.2.1.2 i.val⟩, ?_⟩
    rintro (j | j)
    · exact h.1.2 v j
    exact h.2.2 j.val

section
variable [DecidableEq V] [Fintype E]

/-- Split one register into the factors assigned to a site. -/
def unbundle (A : V → ℕ+) (f g : E → V) (p q : E → ℕ+) (v : V) :
    Register (A v * ((∏ i : Fibre f v, p i.val) * ∏ i : Fibre g v, q i.val)) ≃o
      Bundle A f g p q v :=
  (Register.mul _ _).trans ((OrderIso.refl _).prodCongr
    ((Register.mul _ _).trans ((Register.pi _).prodCongr (Register.pi _))))

namespace Balanced

variable (h : Balanced H A B p q)

/-- Reversible regrouping at a single site. -/
def regroup (v : V) :
    Bundle A (dst H) (src H) p q v ≃o Bundle B (src H) (dst H) p q v := by
  have hv := congrFun h v
  simp only [Pi.mul_apply, traffic_fibres] at hv
  rw [mul_comm (∏ i : Fibre (fun j ↦ (H j).1) v, q i.val)] at hv
  refine (unbundle A (dst H) (src H) p q v).symm.trans ?_
  rw [show A v * ((∏ i : Fibre (dst H) v, p i.val) * ∏ i : Fibre (src H) v, q i.val) =
    B v * ((∏ i : Fibre (src H) v, p i.val) * ∏ i : Fibre (dst H) v, q i.val) from hv]
  exact unbundle B (src H) (dst H) p q v

variable (r : Pairing H T a b) (C : Type) [PartialOrder C]

/-- The local order isomorphism. -/
def gate (v : V) :
    Ports A a (dst H) (src H) p q T C v ≃o Ports B b (src H) (dst H) p q T C v :=
  (h.regroup v).prodCongr
    { toFun := fun x j ↦ x ((r v).symm j)
      invFun := fun y i ↦ y (r v i)
      left_inv := by intro x; funext i; simp
      right_inv := by intro y; funext i; simp
      map_rel_iff' := by
        intro x y
        exact ⟨fun h i ↦ by simpa using h (r v i), fun h j ↦ h _⟩ }

/-- All vertex maps in parallel. -/
def gates : ((v : V) → Ports A a (dst H) (src H) p q T C v) ≃o
    ((v : V) → Ports B b (src H) (dst H) p q T C v) where
  toFun x v := h.gate r C v (x v)
  invFun y v := (h.gate r C v).symm (y v)
  left_inv x := by funext v; exact (h.gate r C v).symm_apply_apply _
  right_inv y := by funext v; exact (h.gate r C v).apply_symm_apply _
  map_rel_iff' := by
    intro x y
    exact ⟨fun hh v ↦ (h.gate r C v).le_iff_le.mp (hh v),
      fun hh v ↦ (h.gate r C v).monotone (hh v)⟩

/-- Change the grouping, apply the local maps and group by the new endpoints. -/
def vertices : Boundary A a C × Internal p q T C ≃o Boundary B b C × Internal p q T C :=
  (group A a (dst H) (src H) p q T C).trans ((h.gates r C).trans
    (group B b (src H) (dst H) p q T C).symm)

end Balanced

end

namespace Partition

variable [DecidableEq E] (s : Partition T d p q k)

/-- Apply all edge exchanges after the vertex maps. -/
def cross (z : Internal p q T (Letter s.K s.R)) : Internal p q T (Letter s.K s.R) :=
  ((z.1.1, fun i ↦ if hi : i ∈ T then
    (Letter.move (s.divide i) (z.1.2 i, z.2 ⟨i, hi⟩)).1 else z.1.2 i),
   fun i ↦ (Letter.move (s.divide i.val) (z.1.2 i.val, z.2 i)).2)

theorem cross_involutive : Function.Involutive s.cross := by
  intro z
  have h (i : E) (hi : i ∈ T) :=
    Letter.move_involutive (s.divide i) (z.1.2 i, z.2 ⟨i, hi⟩)
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext i
    by_cases hi : i ∈ T
    · simpa only [cross, dite_eq_left hi] using congrArg Prod.fst (h i hi)
    simp only [cross, dite_eq_right hi]
  funext i
  simpa only [cross, dite_eq_left i.property] using congrArg Prod.snd (h i.val i.property)

theorem cross_monotone : Monotone s.cross := by
  intro x y h
  have hw (i : E) (hi : i ∈ T) :=
    Letter.move_monotone (s.divide i) (Prod.mk_le_mk.mpr ⟨h.1.2 i, h.2 ⟨i, hi⟩⟩)
  refine ⟨⟨h.1.1, fun i ↦ ?_⟩, fun i ↦ (hw i.val i.property).2⟩
  by_cases hi : i ∈ T
  · simpa only [cross, dite_eq_left hi] using (hw i hi).1
  simpa only [cross, dite_eq_right hi] using h.1.2 i

/-- The joint exchange is order preserving in both directions. -/
def edges : Internal p q T (Letter s.K s.R) ≃o Internal p q T (Letter s.K s.R) :=
  Equiv.toOrderIso ⟨s.cross, s.cross, s.cross_involutive, s.cross_involutive⟩
    s.cross_monotone s.cross_monotone

variable [DecidableEq V] [Fintype E] (h : Balanced H A B p q) (r : Pairing H T a b)

/-- Local maps followed by exchanges. The internal variables before
the operation are identified with those after the operation. -/
def update : Boundary A a (Letter s.K s.R) × Internal p q T (Letter s.K s.R) ≃o
    Boundary B b (Letter s.K s.R) × Internal p q T (Letter s.K s.R) :=
  (h.vertices r _).trans ((OrderIso.refl _).prodCongr s.edges)

theorem tracks : Tracks r Letter.sector (s.update h r) := by
  intro x
  rw [tags, r.permute_map Letter.sector (x.1.2, x.2.2)]
  refine Prod.ext rfl ?_
  funext i
  exact (Letter.sector_move (s.divide i.val) _ _).symm

/-- Closing all internal ports gives a permutation with the desired
external alphabets. No uniqueness of the internal assignment is required. -/
theorem permutation [Finite V] (hu : UnitFlow H T (excess a b)) :
    ∃ f : Boundary A a (Letter s.K s.R) ≃ Boundary B b (Letter s.K s.R), ∀ x y,
      (∃ z, s.update h r (x, z) = (y, z)) ↔ f x = y := by
  classical
  let := Fintype.ofFinite V
  exact (s.tracks h r).permutation hu Letter.low Letter.sector_low Letter.low_le

end Partition

end DimensionFlow
