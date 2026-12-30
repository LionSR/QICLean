/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.PureLOCC
public import QICLean.Channel.Entanglement.Repeater.Link

/-!
# Coherent codes for data and normalized pair resources

A resource is represented by a uniform sum of computational states
indexed by hidden coordinates. Its physical basis at any site may be
changed as long as equality of the local symbols is unchanged. When
an alphabet or a product is split, equality of the hidden cardinalities
also accounts for the normalization of the entangled pairs.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.PureLOCC

open Matrix ManyBody Finset
open scoped Matrix Kronecker

open QuantumInfo.Repeater

variable {V A B D : Type} {X Y : Bundle V}

/-- A uniform sum of distributed computational configurations. The
hidden index, and hence the number of terms, can depend on the logical
input. -/
structure Packet (V A : Type) where
  space : Bundle V
  Hidden : A → Type
  [finite : ∀ a, Fintype (Hidden a)]
  code : ∀ a, Hidden a → space.Label

attribute [instance] Packet.finite

namespace Packet

/-- Expose arbitrary local observations by a finite basis. An
observation is recorded by the set of letters that give that result.
The observation type itself need not be finite. -/
def alphabet (V D : Type) [Fintype D] [DecidableEq D] : Bundle V where
  basis _ := D → Bool

def label [Fintype D] [DecidableEq D] {T : V → Type}
    (f : (v : V) → D → T v) (d : D) : (alphabet V D).Label := by
  classical
  exact fun v x ↦ decide (f v x = f v d)

theorem label_eq [Fintype D] [DecidableEq D] {T : V → Type}
    (f : (v : V) → D → T v) (v : V) (a b : D) :
    label f a v = label f b v ↔ f v a = f v b := by
  classical
  constructor
  · intro h
    have he := congrFun h a
    simpa [label] using he
  intro he
  funext x
  simp only [label, he]

/-- A computational basis packet. -/
def point (x : A → X.Label) : Packet V A where
  space := X
  Hidden _ := Unit
  code a _ := x a

/-- Simultaneous data and resources. -/
def prod (p q : Packet V A) : Packet V A where
  space := p.space.prod q.space
  Hidden a := p.Hidden a × q.Hidden a
  code a i := PureLOCC.pair (p.code a i.1) (q.code a i.2)

/-- Change logical labels without changing any physical symbol. -/
def pull (p : Packet V A) (f : B → A) : Packet V B where
  space := p.space
  Hidden b := p.Hidden (f b)
  code b := p.code (f b)

/-- Place a prescribed observation at each site. -/
def observe [Fintype A] [DecidableEq A] (H : A → Type)
    [∀ a, Fintype (H a)] [∀ a, DecidableEq (H a)]
    {T : V → Type} (f : (v : V) → (a : A) → H a → T v) : Packet V A where
  space := alphabet V (Sigma H)
  Hidden := H
  code a i := label (fun v (p : Sigma H) ↦ f v p.1 p.2) ⟨a, i⟩

theorem observe_eq [Fintype A] [DecidableEq A] {H : A → Type}
    [∀ a, Fintype (H a)] [∀ a, DecidableEq (H a)]
    {T : V → Type} (f : (v : V) → (a : A) → H a → T v) (v : V) (a b : A)
    (i : H a) (j : H b) :
    (observe H f).code a i v = (observe H f).code b j v ↔ f v a i = f v b j :=
  label_eq (fun v (p : Sigma H) ↦ f v p.1 p.2) v ⟨a, i⟩ ⟨b, j⟩

theorem prod_eq (p q : Packet V A) (v : V) (a b : A) (i : (p.prod q).Hidden a)
    (j : (p.prod q).Hidden b) :
    (p.prod q).code a i v = (p.prod q).code b j v ↔
      p.code a i.1 v = p.code b j.1 v ∧ q.code a i.2 v = q.code b j.2 v :=
  Prod.mk.injEq _ _ _ _ |>.to_iff

variable [Fintype V]

/-- The vector with the normalization for uniform entangled pairs. -/
def state (p : Packet V A) (a : A) : p.space.Ket :=
  ∑ i, amp (Fintype.card (p.Hidden a)) • ket (p.code a i)

theorem state_point (x : A → X.Label) (a : A) :
    (point x).state a = ket (x a) := by
  change (∑ _ : Unit, amp (Fintype.card Unit) • ket (x a)) = _
  simp [amp]

theorem state_prod (p q : Packet V A) (a : A) :
    (p.prod q).state a = tensor (p.state a) (q.state a) := by
  have hc : amp (Fintype.card (p.Hidden a × q.Hidden a)) =
      amp (Fintype.card (p.Hidden a)) * amp (Fintype.card (q.Hidden a)) := by
    simp [amp, Real.sqrt_mul, mul_comm]
  change (∑ i : p.Hidden a × q.Hidden a, amp (Fintype.card (p.Hidden a × q.Hidden a)) •
    ket (PureLOCC.pair (p.code a i.1) (q.code a i.2))) = _
  simp only [state, Fintype.sum_prod_type, hc, tensor_sum_right, tensor_sum_left,
    tensor_smul_right, tensor_smul_left, tensor_ket, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp only [mul_comm]

theorem state_pull (p : Packet V A) (f : B → A) (a : B) :
    (p.pull f).state a = p.state (f a) := rfl

/-- Change the storage of a family of entangled states by local
operations. The same physical protocol works on every superposition
of logical inputs. -/
theorem repack [DecidableEq V] (p q : Packet V A) (e : ∀ a, p.Hidden a ≃ q.Hidden a)
    (h : ∀ v a b i j, p.code a i v = p.code b j v ↔
      q.code a (e a i) v = q.code b (e b j) v) :
    Sends p.state q.state := by
  have g := Sends.relabel (fun w : Σ a, p.Hidden a ↦ p.code w.1 w.2)
    (fun w ↦ q.code w.1 (e w.1 w.2)) (fun v a b ↦ h v a.1 b.1 a.2 b.2)
  have t := g.linear (D := p.Hidden) (fun a _ ↦ amp (Fintype.card (p.Hidden a)))
    (fun a i ↦ ⟨a, i⟩)
  apply t.mono
  refine fun _ ↦ ⟨(), 1, fun a ↦ ?_⟩
  rw [one_smul, state, ← (e a).sum_comp, Fintype.card_congr (e a)]

end Packet
end QuantumCircuit.PureLOCC
