/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.NetworkResources

/-!
# Bringing a coherent walk to finite-round LOCC

Each step uses only the two endpoints of its edge and the controls
already available there. An omitted reverse step is implemented by
reinterpreting the two local slots while teleporting a trivial register.
No classical report need distinguish these cases.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.Coherent

open QuantumInfo.Repeater PureLOCC Matrix Finset
open scoped Matrix Kronecker

variable {V E Z : Type} [Fintype V] [DecidableEq V]
  [Fintype Z] [DecidableEq Z] {a b c d : Shape V Z} {p : ℕ+}

namespace Network

variable (L : Layout V E Z)

/-- All data labels, keeping different sectors separate. -/
abbrev Letters (a : Shape V Z) := Σ z, Board a z

/-- Each site stores the flags locally available to it. -/
def tag (z : Z) : (Packet.alphabet V Z).Label :=
  Packet.label (flags L) z

omit [Fintype V] [DecidableEq V] in
theorem tag_eq (t : V) (z w : Z) :
    tag L z t = tag L w t ↔ Same L t z w :=
  (Packet.label_eq (flags L) t z w).trans (flags_eq L t z w)

/-- Each site additionally stores the integer value of its data register. -/
def sheet (a : Shape V Z) (z : Z) (x : Board a z) :
    (Packet.alphabet V (Letters a)).Label :=
  Packet.label (T := fun v ↦ (((v = L.source ∨ v = L.sink) → Z) ×
    ((e : E) → Near L v e → Bool)) × ℕ)
    (fun v (i : Letters a) ↦ (flags L v i.1, (i.2 v).val)) ⟨z, x⟩

theorem sheet_eq (t : V) {z w : Z} (x : Board a z) (y : Board a w) :
    sheet L a z x t = sheet L a w y t ↔
      Same L t z w ∧ (x t).val = (y t).val := by
  unfold sheet
  rw [Packet.label_eq, Prod.mk.injEq, flags_eq]

theorem sheet_one (t : V) {z w : Z} (x : Board (1 : Shape V Z) z) (y : Board 1 w) :
    sheet L 1 z x t = sheet L 1 w y t ↔ Same L t z w := by
  rw [sheet_eq]
  have h : (x t).val = (y t).val := congrArg Fin.val
    (Subsingleton.elim (α := Fin 1) (x t) (y t))
  simp only [h, and_true]

theorem sheet_slot (t u : V) {m : Z → ℕ+} {z w : Z}
    (x : Board (slot u m) z) (y : Board (slot u m) w) :
    sheet L (slot u m) z x t = sheet L (slot u m) w y t ↔
      Same L t z w ∧ (t = u → (Board.single u m z x).val = (Board.single u m w y).val) := by
  rw [sheet_eq]
  by_cases h : t = u
  · subst t
    exact and_congr_right' ⟨fun he _ ↦ he, fun he ↦ he rfl⟩
  have hx := (x t).isLt
  have hy := (y t).isLt
  simp only [slot, Pi.mulSingle_eq_of_ne h, Pi.one_apply, PNat.val_ofNat] at hx hy
  have he : (x t).val = (y t).val := by omega
  simp [h, he]

theorem sheet_split (ha : Visible L a) (hb : Visible L b) (t : V)
    {z w : Z} (x : Board (a * b) z) (y : Board (a * b) w) :
    sheet L (a * b) z x t = sheet L (a * b) w y t ↔
      sheet L a z (Board.split a b z x).1 t = sheet L a w (Board.split a b w y).1 t ∧
      sheet L b z (Board.split a b z x).2 t = sheet L b w (Board.split a b w y).2 t := by
  rw [sheet_eq, sheet_eq, sheet_eq]
  by_cases h : Same L t z w
  · simp only [h, true_and]
    exact digits (congrArg PNat.val (ha t z w h)) (congrArg PNat.val (hb t z w h)) (x t) (y t)
  simp only [h, false_and]

/-- A token at the current vertex and external data slots at the
vertices of a walk. -/
abbrev Ticket (p : ℕ+) (a : Shape V Z) := Σ z, Fin p × Board a z

attribute [local instance] finiteNonempty

def ticket (u : V) (i : Ticket p a) :
    ((site u (Fin p)).prod (Packet.alphabet V (Letters a))).Label :=
  PureLOCC.pair (pin u i.2.1) (sheet L a i.1 i.2.2)

theorem ticket_eq (u t : V) (i j : Ticket p a) :
    ticket L u i t = ticket L u j t ↔
      (t = u → i.2.1 = j.2.1) ∧ sheet L a i.1 i.2.2 t = sheet L a j.1 j.2.2 t := by
  simp only [ticket, PureLOCC.pair, Prod.mk.injEq, pin_eq]

/-- Follow the data permutation of a motion on each sector. -/
def step (f : (z : Z) → Motion p a b z) (i : Ticket p a) : Ticket p b :=
  let m := f i.1
  let k := m.step (i.2.1, m.read i.2.2)
  ⟨i.1, k.1, m.write.symm k.2⟩

variable [Fintype E] [DecidableEq E]

/-- The required LOCC action of an open walk before the final
pair measurement. -/
def Carries (p : ℕ+) (u v : V) (r : Price E) (f : (z : Z) → Motion p a b z) : Prop :=
  Sends (load L r Sigma.fst (ticket L u (p := p) (a := a))).state
    (fun i ↦ ket (ticket L v (step f i)))

theorem carries_send (e : E) (p : ℕ+) :
    Carries L p (L.edge e).1 (L.edge e).2 (pay e (fun _ ↦ p))
      (fun z ↦ Motion.pass p z) := by
  have h (i : Ticket p (1 : Shape V Z)) :
      step (fun z ↦ Motion.pass p z) i = i := rfl
  unfold Carries
  simp only [h]
  refine transfer L e (fun _ ↦ p) Sigma.fst (fun i ↦ i.2.1)
    (fun i ↦ tag L i.1) _ _ (u := (L.edge e).1) (v := (L.edge e).2)
    (fun _ ↦ Iff.rfl) (fun t _ _ ↦ (tag_eq L t _ _).mp) ?_ ?_
  · intro t i j
    rw [ticket_eq, sheet_one, tag_eq, Fin.val_inj]
    simp [and_comm]
  intro t i j
  rw [ticket_eq, sheet_one, tag_eq, Fin.val_inj, and_comm]


section Switch

variable {u v : V} {m : Z → ℕ+}

private abbrev content (i : Ticket p (slot v m)) :=
  Board.single v m i.1 i.2.2

private abbrev switch (u : V) (i : Ticket p (slot v m)) : Ticket p (slot u m) :=
  step (fun z ↦ Motion.change p z u v m) i

omit [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z] in
private theorem exchange_values (u : V) (i : Ticket p (slot v m)) (h : m i.1 = p) :
    (switch u i).2.1.val = (content i).val ∧ (content (switch u i)).val = i.2.1.val := by
  let P (g : Motion p (slot v m) (slot u m) i.1) :=
    let r := g.step (i.2.1, g.read i.2.2)
    r.1.val = (content i).val ∧
      (Board.single u m i.1 (g.write.symm r.2)).val = i.2.1.val
  change P (Motion.change p i.1 u v m)
  rw [Motion.change, dite_eq_left h]
  refine ⟨rfl, ?_⟩
  change ((Board.single u m i.1) ((Board.single u m i.1).symm
    (Fin.cast (congrArg PNat.val h).symm i.2.1))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

omit [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z] in
private theorem pass_values (u : V) (i : Ticket p (slot v m)) (h : m i.1 = 1) :
    (switch u i).2.1 = i.2.1 ∧ (content (switch u i)).val = 0 ∧ (content i).val = 0 := by
  have hv : (m i.1).val = 1 := congrArg PNat.val h
  have hi := (content i).isLt
  have ho : (content (switch u i)).val < (m i.1).val := (content (switch u i)).isLt
  refine ⟨?_, by omega, by omega⟩
  by_cases he : m i.1 = p
  · have hp : p.val = 1 := (congrArg PNat.val he).symm.trans hv
    exact Fin.ext (by omega)
  let P (g : Motion p (slot v m) (slot u m) i.1) :=
    (g.step (i.2.1, g.read i.2.2)).1 = i.2.1
  change P (Motion.change p i.1 u v m)
  rw [Motion.change, dite_eq_right he]
  rfl


theorem carries_swap (u v : V) (p : ℕ+) :
    Carries L p u v 1 (fun z ↦ Motion.change p z u v (fun _ ↦ p)) := by
  unfold Carries
  apply unload
  intro t i j
  rw [ticket_eq, ticket_eq, sheet_slot, sheet_slot]
  have hi := exchange_values u i rfl
  have hj := exchange_values u j rfl
  change ((t = u → i.2.1 = j.2.1) ∧ Same L t i.1 j.1 ∧
    (t = v → (content i).val = (content j).val)) ∧ Same L t i.1 j.1 ↔
    (t = v → (switch u i).2.1 = (switch u j).2.1) ∧ Same L t i.1 j.1 ∧
      (t = u → (content (switch u i)).val = (content (switch u j)).val)
  simp only [← Fin.val_inj, hi.1, hi.2, hj.1, hj.2, and_assoc, and_left_comm, and_comm,
    and_self_left]


private def amount (p : ℕ+) (b : Bool) := if b then p else 1

private def part (p : ℕ+) (f : Z → Bool) (z : Z) := if f z then (1 : ℕ+) else p

private def masked (b : Bool) (x : Fin p) : Option (Fin p) := if b then none else some x

private def piece (b : Bool) (x : Fin p) : Fin (amount p b) :=
  match b with
  | true => x
  | false => ⟨0, Nat.one_pos⟩

private theorem piece_val (b : Bool) (x : Fin p) :
    (piece b x).val = if b then x.val else 0 := by cases b <;> rfl

private theorem source_values {b c : Bool} (h : b = c) (x y : Fin p) :
    x = y ↔ masked b x = masked c y ∧ (piece b x).val = (piece c y).val := by
  subst c
  cases b <;> simp [masked, piece, Fin.val_inj]

omit [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z] in
private theorem target_values (u : V) (f : Z → Bool)
    (i j : Ticket p (slot v (part p f))) (h : f i.1 = f j.1) :
    ((content (switch u i)).val = (content (switch u j)).val ↔
      masked (f i.1) i.2.1 = masked (f j.1) j.2.1) ∧
    ((switch u i).2.1 = (switch u j).2.1 ↔
      (content i).val = (content j).val ∧
        (piece (f i.1) i.2.1).val = (piece (f j.1) j.2.1).val) := by
  cases hi : f i.1
  · have hj := h.symm.trans hi
    have ti := exchange_values u i (by simp [part, hi])
    have tj := exchange_values u j (by simp [part, hj])
    have hval : (switch u i).2.1 = (switch u j).2.1 ↔
        (content i).val = (content j).val := by rw [← Fin.val_inj, ti.1, tj.1]
    rw [hval, ti.2, tj.2]
    simp only [piece_val]
    simp [hj, masked, Fin.val_inj]
  have hj := h.symm.trans hi
  have ti := pass_values u i (by simp [part, hi])
  have tj := pass_values u j (by simp [part, hj])
  rw [ti.1, tj.1, ti.2.1, tj.2.1, ti.2.2, tj.2.2]
  simp only [piece_val]
  simp [hj, masked, Fin.val_inj]


theorem carries_back (e : E) (p : ℕ+) :
    Carries L p (L.edge e).2 (L.edge e).1 (reverse L e p).2.2
      (fun z ↦ Motion.change p z (L.edge e).2 (L.edge e).1
        (fun z ↦ if L.flag e z then 1 else p)) := by
  let u := (L.edge e).2
  let v := (L.edge e).1
  let f := L.flag e
  let w (i : Ticket p (slot v (part p f))) :=
    PureLOCC.pair (pin u (masked (f i.1) i.2.1)) (sheet L _ i.1 i.2.2)
  have hw (t : V) (i j : Ticket p (slot v (part p f))) :
      w i t = w j t ↔
        (t = u → masked (f i.1) i.2.1 = masked (f j.1) j.2.1) ∧
        Same L t i.1 j.1 ∧ (t = v → (content i).val = (content j).val) := by
    simp only [w, PureLOCC.pair, Prod.mk.injEq, pin_eq, sheet_slot]
  refine transfer L e (amount p) Sigma.fst (fun i ↦ piece (f i.1) i.2.1) w
    (ticket L u) (fun i ↦ ticket L v (switch u i))
    (u := u) (v := v) (fun _ ↦ or_comm) (fun t i j h ↦ ((hw t i j).mp h).2.1) ?_ ?_
  · intro t i j
    rw [hw, ticket_eq, sheet_slot]
    constructor
    · rintro ⟨⟨ht, hs⟩, he⟩
      have h (p : t = u) := (source_values (he.2 e (.inr p)) i.2.1 j.2.1).mp (ht p)
      exact ⟨⟨fun p ↦ (h p).1, hs⟩, fun p ↦ (h p).2⟩
    rintro ⟨⟨hm, hs⟩, ht⟩
    refine ⟨⟨fun p ↦ ?_, hs⟩, hs.1⟩
    exact (source_values (hs.1.2 e (.inr p)) _ _).mpr ⟨hm p, ht p⟩
  intro t i j
  rw [hw, ticket_eq, sheet_slot]
  constructor
  · rintro ⟨ht, he, hd⟩
    have h (p : t = v) :=
      (target_values u f i j (he.2 e (.inl p))).2.mp (ht p)
    refine ⟨⟨fun p ↦ ?_, he, fun p ↦ (h p).1⟩, fun p ↦ (h p).2⟩
    exact (target_values u f i j (he.2 e (.inr p))).1.mp (hd p)
  rintro ⟨⟨hm, he, hd⟩, ht⟩
  refine ⟨fun p ↦ ?_, he, fun p ↦ ?_⟩
  · exact (target_values u f i j (he.2 e (.inl p))).2.mpr ⟨hd p, ht p⟩
  exact (target_values u f i j (he.2 e (.inr p))).1.mpr (hm p)

end Switch


/-- Consecutive walks consume disjoint factors of the same edge
pairs. Carry unused slots, then use the retained pairs. -/
theorem carries_join {u v w : V} {r q : Price E}
    {f : (z : Z) → Motion p a b z} {g : (z : Z) → Motion p c d z}
    (ha : Visible L a) (hb : Visible L b) (hc : Visible L c) (hd : Visible L d)
    (hf : Carries L p u v r f) (hg : Carries L p v w q g) :
    Carries L p u w (r * q) (fun z ↦ (f z).join (g z)) := by
  let first (i : Ticket p (a * c)) : Ticket p a :=
    ⟨i.1, i.2.1, (Board.split a c i.1 i.2.2).1⟩
  let rest (i : Ticket p (a * c)) := (Board.split a c i.1 i.2.2).2
  let prev (i : Ticket p (a * c)) := step f (first i)
  let second (i : Ticket p (a * c)) : Ticket p c := ⟨i.1, (prev i).2.1, rest i⟩
  let last (i : Ticket p (a * c)) := step g (second i)
  let middle (i : Ticket p (a * c)) :=
    PureLOCC.pair (ticket L v (prev i)) (sheet L c i.1 (rest i))
  let out (i : Ticket p (a * c)) : Ticket p (b * d) :=
    ⟨i.1, (last i).2.1, (Board.split b d i.1).symm ((prev i).2.2, (last i).2.2)⟩
  have h₁ : Sends (load L r Sigma.fst (ticket L u (p := p) (a := a * c))).state
      (fun i ↦ ket (middle i)) := by
    apply frame L (pull L hf first) _ _ (fun i ↦ sheet L c i.1 (rest i))
    · exact fun t _ _ h ↦ ((sheet_eq L t _ _).mp h).1
    · intro t i j _
      rw [ticket_eq, ticket_eq, sheet_split L ha hc]
      exact and_assoc.symm
    exact fun _ _ _ ↦ (Prod.mk.injEq _ _ _ _).to_iff
  apply (keep L h₁ q).trans
  change Sends (load L q Sigma.fst middle).state (fun i ↦ ket (ticket L w (out i)))
  apply frame L (pull L hg second) _ _ (fun i ↦ sheet L b i.1 (prev i).2.2)
  · exact fun t _ _ h ↦ ((sheet_eq L t _ _).mp h).1
  · intro t i j _
    simp only [middle, PureLOCC.pair, Prod.mk.injEq, second]
    erw [ticket_eq L v t (prev i) (prev j), ticket_eq L v t (second i) (second j)]
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  intro t i j
  rw [ticket_eq, ticket_eq, sheet_split L hb hd]
  simp only [out, Equiv.apply_symm_apply]
  exact ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h ↦ ⟨h.1.1, h.2, h.1.2⟩⟩

/-- The same motion as in the ideal program is obtained on every
sector by a single finite-round LOCC circuit. -/
theorem carries {u v : V} {x : Bill V E Z} (h : Walk L p u v x) :
    Carries L p u v x.2.2 (fun z ↦ h.motion z) := by
  induction h with
  | send e => exact carries_send L e p
  | back e => exact carries_back L e p
  | swap u v => exact carries_swap L u v p
  | join h g ih ig =>
    exact carries_join L h.visible.1 h.visible.2 g.visible.1 g.visible.2 ih ig

end Network
end QuantumCircuit.Coherent
