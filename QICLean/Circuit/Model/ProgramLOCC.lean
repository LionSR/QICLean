/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.WalkLOCC

/-!
# Compiling coherent programs to finite-round LOCC

Prepare both halves of a pair at the base, preserve the second
half while the token travels, then apply the local Bell measurement.
Compute its Kraus action on every external basis vector and compose
these operations in series or in parallel on each sector.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit

open QuantumInfo.Repeater Matrix Finset
open scoped Matrix Kronecker

namespace PureLOCC

variable {V A B D I : Type} [Fintype V] [DecidableEq V] {X Y W : Bundle V}
  [Nonempty D]

/-- A one-site instrument on a factor of a distributed family.
All other data stay in place, up to local changes of layout. -/
theorem Implements.factor (u : V) [Finite D] [DecidableEq D] [Fintype B] [Nonempty B]
    [Fintype I] [Nonempty I] (K : I → Matrix B D ℂ) (hk : Kraus.IsTP K)
    (x : A → X.Label) (y : A → B → Y.Label) (w : A → W.Label) (d : A → D)
    (hx : ∀ t a b, x a t = x b t ↔ (t = u → d a = d b) ∧ w a t = w b t)
    (hy : ∀ t a b i j, y a i t = y b j t ↔ (t = u → i = j) ∧ w a t = w b t) :
    Implements (fun a ↦ ket (x a)) (fun i a ↦ ∑ j, K i j (d a) • ket (y a j)) := by
  classical
  let _ := Fintype.ofFinite D
  have h₁ := Sends.relabel x (fun a ↦ pair (pin u (d a)) (w a))
    (fun t a b ↦ by simp only [hx, pair, Prod.mk.injEq, pin_eq])
  have h₂ := ((atSite u K hk).pull d).right (fun a ↦ ket (w a))
  simp only [tensor_ket] at h₂
  apply h₁.thenDo
  apply h₂.append
  intro i
  have h₃ := Sends.relabel (fun a : A × B ↦ pair (pin u a.2) (w a.1))
    (fun a ↦ y a.1 a.2) (fun t a b ↦ by simp only [hy, pair, Prod.mk.injEq, pin_eq])
  have h₄ := h₃.linear (B := A) (D := fun _ ↦ B) (fun a j ↦ K i j (d a))
    (fun a j ↦ (a, j))
  simp only [tensor_sum_left, tensor_smul_left, tensor_ket]
  exact h₄.mono fun _ ↦ ⟨i, 1, fun _ ↦ (one_smul _ _).symm⟩

/-- Prepare a local uniform superposition, allowing simultaneous
local reindexings. -/
theorem Sends.uniform (u : V) [Fintype D] (x : A → X.Label) (y : A → D → Y.Label)
    (h : ∀ t a b i j, y a i t = y b j t ↔ (t = u → i = j) ∧ x a t = x b t) :
    Sends (fun a ↦ ket (x a)) (fun a ↦ ∑ i, amp (Fintype.card D) • ket (y a i)) := by
  classical
  let K : Unit → Matrix D Unit ℂ := fun _ ↦ of fun _ _ ↦ amp (Fintype.card D)
  have hk : Kraus.IsTP K := by
    unfold Kraus.IsTP
    ext a b
    simp [Matrix.mul_apply, K, amp_sq, Fintype.card_ne_zero,
      Subsingleton.elim a b]
  exact Implements.factor u K hk x y x (fun _ ↦ ()) (by simp) h

/-- A single local measurement row, with no quantum output on
that factor. -/
theorem Implements.measure (u : V) [Finite D] [DecidableEq D] [Fintype I] [Nonempty I]
    (K : I → Matrix Unit D ℂ) (hk : Kraus.IsTP K)
    (x : A → X.Label) (y : A → Y.Label) (d : A → D)
    (h : ∀ t a b, x a t = x b t ↔ (t = u → d a = d b) ∧ y a t = y b t) :
    Implements (fun a ↦ ket (x a)) (fun i a ↦ K i () (d a) • ket (y a)) := by
  simpa only [Fintype.sum_unique] using
    factor u K hk x (fun a _ ↦ y a) y d h (by simp)

end PureLOCC

namespace Coherent.Network

open PureLOCC

variable {V E Z : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype Z] [DecidableEq Z] {a b : Shape V Z} {p : ℕ+}

attribute [local instance] finiteNonempty

/-- Data and the conditional pair resources at the start of a program. -/
def launch (L : Layout V E Z) (a : Shape V Z) (r : Price E) : Packet V (Letters a) :=
  load L r Sigma.fst (fun i ↦ sheet L a i.1 i.2)

/-- Evaluate one response on the distributed data basis. -/
def readout (L : Layout V E Z) (f : Instrument a b) (o : f.Record) (i : Letters a) :
    (Packet.alphabet V (Letters b)).Ket :=
  ∑ y, f.unit o i.1 y i.2 • ket (sheet L b i.1 y)

/-- A finite-round implementation of a conditional-register instrument,
using precisely the pairs stipulated by its price. -/
def Executes (L : Layout V E Z) (r : Price E) (f : Instrument a b) : Prop :=
  Implements (launch L a r).state (readout L f)


section Loop

variable (L : Layout V E Z) (u : V)
  {r : Price E} (f : (z : Z) → Motion p a b z)

private def beginAt (i : Letters a × Fin p) : Ticket p a :=
  ⟨i.1.1, i.2, i.1.2⟩

private def saved (i : Letters a × Fin p) :=
  PureLOCC.pair (tag L i.1.1) (pin u i.2)

private def beginLabel (i : Letters a × Fin p) :=
  PureLOCC.pair (ticket L u (beginAt i)) (saved L u i)

private def finishLabel (i : Letters a × Fin p) :=
  PureLOCC.pair (ticket L u (step f (beginAt i))) (saved L u i)

private def data (i : Letters a × Fin p) :=
  sheet L b i.1.1 (step f (beginAt i)).2.2

private def both (i : Letters a × Fin p) := ((step f (beginAt i)).2.1, i.2)

private theorem lifted (h : Carries L p u u r f) :
    Sends (load L r (fun i : Letters a × Fin p ↦ i.1.1) (beginLabel L u)).state
      (fun i ↦ ket (finishLabel L u f i)) := by
  apply frame L (pull L h beginAt) _ _ (saved L u)
  · intro t i j he
    exact (tag_eq L t _ _).mp (congrArg Prod.fst he)
  · exact fun _ _ _ _ ↦ (Prod.mk.injEq _ _ _ _).to_iff
  exact fun _ _ _ ↦ (Prod.mk.injEq _ _ _ _).to_iff

private theorem pair_start (r : Price E) (a : Shape V Z) (p : ℕ+) :
    Sends (launch L a r).state (fun i ↦ ∑ j : Fin p, amp (Fintype.card (Fin p)) •
      (load L r (fun w : Letters a × Fin p ↦ w.1.1) (beginLabel L u)).state (i, j)) := by
  have h := Sends.uniform u (fun i : Letters a ↦ sheet L a i.1 i.2)
    (fun i (j : Fin p) ↦ beginLabel L u (i, j)) (by
      intro t x y i j
      simp only [beginLabel, saved, PureLOCC.pair, Prod.mk.injEq, pin_eq, tag_eq]
      erw [ticket_eq L u t (beginAt (x, i)) (beginAt (y, j))]
      exact ⟨And.left, fun h ↦ ⟨h, ((sheet_eq L t _ _).mp h.2).1, h.1⟩⟩)
  have g := h.right (fun i ↦ (stock L r).state i.1)
  simp only [tensor_sum_left, tensor_smul_left] at g
  unfold launch
  have he (B : Type) (X : Bundle V) (s : B → Z) (x : B → X.Label) :
      (load L r s x).state = fun i ↦ tensor (ket (x i)) ((stock L r).state (s i)) :=
    funext (load_state L _ _ _)
  simp only [he]
  exact g

omit [Fintype E] [DecidableEq E] in
private theorem pair_end (B : FlatBell (Fin p)) :
    Implements (fun i ↦ ket (finishLabel L u f i))
      (fun o i ↦ B.measure o () (both f i) • ket (data L f i)) := by
  apply Implements.measure u B.measure B.measure_tp
  intro t i j
  simp only [finishLabel, saved, PureLOCC.pair, Prod.mk.injEq, pin_eq, tag_eq, both]
  erw [ticket_eq L u t (step f (beginAt i)) (step f (beginAt j))]
  constructor
  · rintro ⟨⟨ht, hd⟩, _, hr⟩
    exact ⟨fun h ↦ ⟨ht h, hr h⟩, hd⟩
  rintro ⟨ht, hd⟩
  exact ⟨⟨fun h ↦ (ht h).1, hd⟩, ((sheet_eq L t _ _).mp hd).1, fun h ↦ (ht h).2⟩

/-- Physical branch vectors before removing the common scalar. -/
private def closed (B : FlatBell (Fin p)) (o : Fin p × Fin p) (i : Letters a) :=
  ∑ j : Fin p, amp (Fintype.card (Fin p)) •
    (B.measure o () (both f (i, j)) • ket (data L f (i, j)))

private theorem pair_run (B : FlatBell (Fin p)) (h : Carries L p u u r f) :
    Implements (launch L a r).state (closed L f B) := by
  have g := (lifted L u f h).thenDo (pair_end L u f B)
  apply (pair_start L u r a p).thenDo
  exact g.linear (B := Letters a) (D := fun _ ↦ Fin p)
    (fun _ _ ↦ amp (Fintype.card (Fin p))) Prod.mk


omit [Fintype V] [DecidableEq V] in
private theorem output_action {X Y : Type} [Fintype Y] [DecidableEq X] {W : Bundle V}
    (B : FlatBell (Fin p)) (g : Fin p × X → Fin p × X) (e : Y ≃ X)
    (x : X) (v : Y → W.Ket) (o : Fin p × Fin p) :
    (∑ y, B.action o g (e y) x • v y) =
      ∑ j, B.op o j (g (j, x)).1 • v (e.symm (g (j, x)).2) := by
  simp only [FlatBell.action, of_apply, sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem (e.symm (g (j, x)).2) (mem_univ _)]
  · simp
  intro y _ hy
  have h : (g (j, x)).2 ≠ e y := fun h ↦ hy (e.eq_symm_apply.mpr h.symm)
  rw [ite_eq_right h, zero_smul]

/-- Every closed walk realizes the ideal measurement branches
using local operations on the indicated entangled pairs. -/
theorem execute_loop {x : Bill V E Z} (h : Walk L p u u x) (B : FlatBell (Fin p)) :
    Executes L x.2.2 (Instrument.loop h B) := by
  apply (pair_run L u (fun z ↦ h.motion z) B (carries L h)).mono
  intro o
  refine ⟨o, (Fintype.card (Fin p) : ℂ)⁻¹, fun i ↦ ?_⟩
  let m := h.motion i.1
  have eq := output_action B m.step m.write (m.read i.2)
    (fun y ↦ ket (sheet L x.2.1 i.1 y)) o
  change closed L (fun z ↦ h.motion z) B o i =
    (Fintype.card (Fin p) : ℂ)⁻¹ •
      (∑ y, B.action o m.step (m.write y) (m.read i.2) • ket (sheet L x.2.1 i.1 y))
  rw [eq, Finset.smul_sum]
  unfold closed
  apply sum_congr rfl
  intro j _
  rw [smul_smul, smul_smul, FlatBell.measure, of_apply, ← mul_assoc, amp_sq]
  rfl

end Loop


section Programs

variable (L : Layout V E Z) {r q : Price E} {c d : Shape V Z}

theorem execute_idle (a : Shape V Z) : Executes L 1 (Instrument.idle a) := by
  let x (i : Letters a) := sheet L a i.1 i.2
  have h : Sends (launch L a 1).state (fun i ↦ ket (x i)) :=
    unload L Sigma.fst x x fun t i j ↦ ⟨And.left, fun h ↦ ⟨h, ((sheet_eq L t _ _).mp h).1⟩⟩
  apply h.mono
  refine fun _ ↦ ⟨(), 1, fun i ↦ ?_⟩
  simp [x, readout, Instrument.idle, Matrix.one_apply, ite_smul]

theorem execute_send (e : E) (m : Bool → ℕ+) :
    Executes L (pay e m) (Instrument.send (L.edge e).1 (L.edge e).2 (m ∘ L.flag e)) := by
  let u := (L.edge e).1
  let v := (L.edge e).2
  let n := m ∘ L.flag e
  let f (i : Letters (slot u n)) := Board.single u n i.1 i.2
  let y (i : Letters (slot u n)) :=
    sheet L (slot v n) i.1 ((Board.single v n i.1).symm (f i))
  have h : Sends (launch L (slot u n) (pay e m)).state (fun i ↦ ket (y i)) := by
    refine transfer L e m Sigma.fst f (fun i ↦ tag L i.1)
      (fun i ↦ sheet L (slot u n) i.1 i.2) y (u := u) (v := v)
      (fun _ ↦ Iff.rfl) (fun t _ _ ↦ (tag_eq L t _ _).mp) ?_ ?_
    · intro t i j
      rw [sheet_slot, tag_eq]
      exact ⟨And.left, fun h ↦ ⟨h, h.1⟩⟩
    intro t i j
    unfold y
    rw [sheet_slot, tag_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply h.mono
  refine fun _ ↦ ⟨(), 1, fun i ↦ ?_⟩
  change ket (y i) = (1 : ℂ) •
    ∑ x, (1 : Matrix (Fin (n i.1)) (Fin (n i.1)) ℂ) (Board.single v n i.1 x) (f i) •
      ket (sheet L (slot v n) i.1 x)
  simp [y, Matrix.one_apply, ← Equiv.eq_symm_apply, ite_smul]

section Trade

variable {m n h : ℕ+}

omit [Fintype E] [DecidableEq E] in
private theorem sheet_joint (w : V × V) (t : V) {z r : Z}
    (x : Board (jointSlots Z w m n) z) (y : Board (jointSlots Z w m n) r) :
    sheet L (jointSlots Z w m n) z x t = sheet L (jointSlots Z w m n) r y t ↔
      (t = w.1 → (Board.endpoints w m n z x).1 = (Board.endpoints w m n r y).1) ∧
      (t = w.2 → (Board.endpoints w m n z x).2 = (Board.endpoints w m n r y).2) ∧
      Same L t z r := by
  have hm : Visible L (slot w.1 (fun _ ↦ m)) := .single _ _ (fun _ _ _ ↦ rfl)
  have hn : Visible L (slot w.2 (fun _ ↦ n)) := .single _ _ (fun _ _ _ ↦ rfl)
  rw [sheet_split L hm hn, sheet_slot, sheet_slot]
  simp only [Board.endpoints, Equiv.trans_apply, Equiv.prodCongr_apply, Fin.val_inj]
  tauto

omit [Fintype E] [DecidableEq E] in
private theorem trade_output (w : V × V) (C : EdgeCode m n h) (o : Fin n × Fin n)
    (i : Letters (jointSlots Z w m n)) :
    let a := Board.endpoints w m n i.1 i.2
    let x (b : Fin n × Fin m) :=
      ket (sheet L (jointSlots Z w n m) i.1 ((Board.endpoints w n m i.1).symm b))
    (∑ p : Fin n × Fin h, C.write p a.1 •
      ∑ j, C.read o j (p.2, a.2) • x (p.1, j)) =
      (n.val : ℂ)⁻¹ • readout L (Instrument.trade Z w C) o i := by
  intro a x
  calc
    _ = ∑ b : Fin n × Fin m, handoff C.write (C.read o) b a • x b := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro l _
      simp only [handoff, of_apply, Finset.smul_sum, sum_smul, smul_smul]
      rw [sum_comm]
    _ = _ := by
      rw [C.factor o, ← (Board.endpoints w n m i.1).sum_comp]
      simp only [a, x, Equiv.symm_apply_apply, Matrix.smul_apply, smul_eq_mul, readout,
        Instrument.trade, submatrix_apply, Finset.smul_sum, smul_smul]

/-- The tail writes the local output and the message. Teleport only
the message, then apply the reported decoding instrument at the head.
The sector controls are spectators of all three operations. -/
theorem execute_trade (e : E) (C : EdgeCode m n h) :
    Executes L (pay e fun _ ↦ h) (Instrument.trade Z (L.edge e) C) := by
  let w := L.edge e
  let A := Letters (jointSlots Z w m n)
  let D := Fin n × Fin h
  let a (i : A) := Board.endpoints w m n i.1 i.2
  let old (i : A) := PureLOCC.pair (pin w.2 (a i).2) (tag L i.1)
  let pre (i : A) (p : D) := PureLOCC.pair (pin w.1 p) (old i)
  let side (b : A × D) := PureLOCC.pair (pin w.1 b.2.1) (old b.1)
  let arg (b : A × D) := (b.2.2, (a b.1).2)
  let keep (b : A × D) := PureLOCC.pair (pin w.1 b.2.1) (tag L b.1.1)
  let post (b : A × D) := PureLOCC.pair (pin w.2 (arg b)) (keep b)
  let out (b : A × D) (j : Fin m) := sheet L (jointSlots Z w n m) b.1.1
    ((Board.endpoints w n m b.1.1).symm (b.2.1, j))
  have ht : Kraus.IsTP (fun _ : Unit ↦ C.write) := by
    rw [Kraus.IsTP, Fintype.sum_unique]
    exact C.first
  have f := Implements.factor w.1 _ ht
    (fun i : A ↦ sheet L (jointSlots Z w m n) i.1 i.2) pre old (fun i ↦ (a i).1)
    (fun t i j ↦ by simp only [sheet_joint, old, a, PureLOCC.pair, Prod.mk.injEq, pin_eq, tag_eq])
    (fun _ _ _ _ _ ↦ by simp only [pre, PureLOCC.pair, Prod.mk.injEq, pin_eq])
  have g := transfer L e (fun _ ↦ h) (fun b : A × D ↦ b.1.1) (fun b ↦ b.2.2)
    side (fun b ↦ pre b.1 b.2) post (u := w.1) (v := w.2)
    (fun _ ↦ Iff.rfl)
    (fun t i j ↦ by
      simp only [side, old, PureLOCC.pair, Prod.mk.injEq, tag_eq]
      exact fun h ↦ h.2.2)
    (fun t i j ↦ by
      simp only [pre, side, old, PureLOCC.pair, Prod.mk.injEq, pin_eq, tag_eq, Fin.val_inj]
      exact ⟨fun h ↦ ⟨⟨fun e ↦ congrArg Prod.fst (h.1.1 e), h.1.2⟩,
          fun e ↦ congrArg Prod.snd (h.1.1 e)⟩,
        fun h ↦ ⟨⟨fun e ↦ Prod.ext (h.1.1 e) (h.2 e), h.1.2⟩, h.1.2.2⟩⟩)
    (fun t i j ↦ by
      simp only [post, arg, keep, side, old, PureLOCC.pair, Prod.mk.injEq, pin_eq, Fin.val_inj]
      tauto)
  have k := Implements.factor w.2 _ C.last post out keep arg
    (fun _ _ _ ↦ by simp only [post, PureLOCC.pair, Prod.mk.injEq, pin_eq])
    (fun _ _ _ _ _ ↦ by
      simp only [out, sheet_joint, Equiv.apply_symm_apply, keep, PureLOCC.pair, Prod.mk.injEq,
        pin_eq, tag_eq]
      tauto)
  let c (i : A) (p : D) := C.write p (a i).1
  let u (i : A) (p : D) := (i, p)
  unfold Executes launch
  rw [show (load L (pay e fun _ ↦ h) Sigma.fst
      (fun i : A ↦ sheet L (jointSlots Z w m n) i.1 i.2)).state = _ from
      funext (load_state L _ _ _)]
  apply (f.right (fun i ↦ (stock L (pay e fun _ ↦ h)).state i.1)).append
  intro _
  have hg := g.linear (D := fun _ ↦ D) c u
  simp only [tensor_sum_left, tensor_smul_left]
  simp only [c, u, load_state] at hg
  apply Sends.thenDo hg
  apply (k.linear (D := fun _ ↦ D) c u).mono
  exact fun o ↦ ⟨o, (n.val : ℂ)⁻¹, fun i ↦ trade_output L w C o i⟩

end Trade

omit [Fintype V] [DecidableEq V] in
private theorem lin_tensor {A B : Type} [Fintype A] [Fintype B] {X Y : Bundle V}
    (a : A → ℂ) (b : B → ℂ) (x : A → X.Ket) (y : B → Y.Ket) :
    tensor (∑ i, a i • x i) (∑ j, b j • y j) =
      ∑ k : A × B, (a k.1 * b k.2) • tensor (x k.1) (y k.2) := by
  rw [tensor_sum_left, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [tensor_sum_right, tensor_smul_left, tensor_smul_right, smul_smul, mul_comm]

omit [Fintype V] [DecidableEq V] in
private theorem lin_seq {A B : Type} [Fintype A] [Fintype B] {X : Bundle V}
    (a : A → ℂ) (b : Matrix B A ℂ) (x : B → X.Ket) :
    (∑ i, a i • ∑ j, b j i • x j) = ∑ j, (∑ i, b j i * a i) • x j := by
  simp only [Finset.smul_sum, smul_smul, sum_smul]
  rw [sum_comm]
  simp only [mul_comm]

/-- Sequential composition reuses the retained flags and untouched
factors of the shared pairs. -/
theorem execute_seq {f : Instrument a b} {g : Instrument b c}
    (hf : Executes L r f) (hg : Executes L q g) :
    Executes L (r * q) (f.seq g) := by
  unfold Executes at hf hg ⊢
  have hs := reserve L r q Sigma.fst (fun i : Letters a ↦ sheet L a i.1 i.2)
  apply hs.thenDo
  apply (hf.right (fun i ↦ (stock L q).state i.1)).append
  intro i
  have t := hg.linear (B := Letters a) (D := fun x ↦ Board b x.1)
    (fun x y ↦ f.unit i x.1 y x.2) (fun x y ↦ ⟨x.1, y⟩)
  have e (x : Letters a) : tensor (readout L f i x) ((stock L q).state x.1) =
      ∑ y, f.unit i x.1 y x.2 • (launch L b q).state ⟨x.1, y⟩ := by
    unfold readout launch
    simp only [tensor_sum_left, tensor_smul_left, load_state]
    rfl
  simp only [e]
  apply t.mono
  intro j
  refine ⟨(i, j), 1, fun x ↦ ?_⟩
  rw [one_smul]
  exact lin_seq (fun y ↦ f.unit i x.1 y x.2) (g.unit j x.1)
    (fun z ↦ ket (sheet L c x.1 z))


/-- Split the pairs and relabel the site registers locally for two
parallel programs, then recombine their data. -/
theorem execute_parallel {f : Instrument a b} {g : Instrument c d}
    (ha : Visible L a) (hb : Visible L b) (hc : Visible L c) (hd : Visible L d)
    (hf : Executes L r f) (hg : Executes L q g) :
    Executes L (r * q) (f.parallel g) := by
  let fst (x : Letters (a * c)) : Letters a := ⟨x.1, (Board.split a c x.1 x.2).1⟩
  let snd (x : Letters (a * c)) : Letters c := ⟨x.1, (Board.split a c x.1 x.2).2⟩
  have hs := split L r q Sigma.fst (fun x : Letters (a * c) ↦ sheet L _ x.1 x.2)
    (fun x ↦ sheet L a x.1 (fst x).2) (fun x ↦ sheet L c x.1 (snd x).2)
    (fun t _ _ _ ↦ sheet_split L ha hc t _ _)
  let y (x : Letters (b * d)) := Board.split b d x.1 x.2
  let w (x : Letters (b * d)) :=
    PureLOCC.pair (sheet L b x.1 (y x).1) (sheet L d x.1 (y x).2)
  have ho := Sends.relabel w (fun x ↦ sheet L _ x.1 x.2) (fun t i j ↦
    Iff.trans (Prod.mk.injEq _ _ _ _).to_iff (sheet_split L hb hd t i.2 j.2).symm)
  unfold Executes at hf hg ⊢
  apply hs.thenDo
  apply ((hf.pull fst).parallel (hg.pull snd)).append
  intro i
  let k (x : Letters (a * c)) (z : Board (b * d) x.1) :=
    (f.parallel g).unit i x.1 z x.2
  have he (x : Letters (a * c)) :
      tensor (readout L f i.1 (fst x)) (readout L g i.2 (snd x)) =
        ∑ z, k x z • ket (w ⟨x.1, z⟩) := by
    let A (z : Board b x.1) := f.unit i.1 x.1 z (fst x).2
    let B (z : Board d x.1) := g.unit i.2 x.1 z (snd x).2
    let X (z : Board b x.1) := ket (sheet L b x.1 z)
    let Y (z : Board d x.1) := ket (sheet L d x.1 z)
    have h := lin_tensor A B X Y
    rw [← (Board.split b d x.1).sum_comp] at h
    simp only [X, Y, tensor_ket] at h
    exact h
  simp only [he]
  have h := ho.linear (B := Letters (a * c)) (D := fun x ↦ Board (b * d) x.1)
    k (fun x z ↦ ⟨x.1, z⟩)
  exact h.mono (fun _ ↦ ⟨i, 1, fun _ ↦ (one_smul _ _).symm⟩)

/-- Every scheduled operation is implemented by a finite-round
LOCC circuit on the distributed controls and normalized pairs. -/
theorem execute (P : Program L a b r) : Executes L r P.eval := by
  induction P with
  | idle => exact execute_idle L _
  | send e m => exact execute_send L e m
  | trade e C => exact execute_trade L e C
  | loop h B => exact execute_loop L _ h B
  | parallel f g ih ig =>
    exact execute_parallel L f.visible.1 f.visible.2 g.visible.1 g.visible.2 ih ig
  | seq _ _ ih ig => exact execute_seq L ih ig

end Programs

end Coherent.Network
end QuantumCircuit
