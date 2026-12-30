/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.ProgramLOCC
public import QICLean.Circuit.Model.UniformDelivery

/-!
# Distributing the controls from a product of ordinary pairs

Start with one normalized maximally entangled pair on each edge and
the input alphabet at the source. Send each bit down its own trail,
at the same time extracting the pairs charged by the data operations.
In particular there is no free register for sharing a coherent bit.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit

open PureLOCC Matrix Finset DimensionFlow
open scoped Matrix Kronecker

open QuantumInfo.Repeater (amp)

variable {V E Z A : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

attribute [local instance] Coherent.Network.finiteNonempty

namespace PairNetwork

variable (G : E → V × V) (d : E → ℕ+)

/-- One basis label on each edge. -/
abbrev Index := (e : E) → Fin (d e)

/-- A half of a pair at each end of each edge. Both halves are
included even when the endpoints coincide. -/
def systems : Bundle V where
  basis v := ((e : E) → v = (G e).1 → Fin (d e)) × ((e : E) → v = (G e).2 → Fin (d e))

/-- The computational term with a common symbol at the two ends. -/
def ends (i : Index d) : (systems G d).Label :=
  fun _ ↦ (fun e _ ↦ i e, fun e _ ↦ i e)

omit [Fintype V] in
theorem ends_eq (v : V) (i j : Index d) :
    ends G d i v = ends G d j v ↔
      ∀ e, v = (G e).1 ∨ v = (G e).2 → (i e).val = (j e).val := by
  constructor
  · intro h e he
    apply congrArg Fin.val
    rcases he with he | he
    · exact congrFun (congrFun (congrArg Prod.fst h) e) he
    exact congrFun (congrFun (congrArg Prod.snd h) e) he
  intro h
  exact Prod.ext (funext fun e ↦ funext fun he ↦ Fin.ext (h e (.inl he)))
    (funext fun e ↦ funext fun he ↦ Fin.ext (h e (.inr he)))

/-- Tensor product of the edge pairs, in site order. -/
def resource : (systems G d).Ket :=
  ∑ i, amp (Fintype.card (Index d)) • ket (ends G d i)

end PairNetwork

namespace Coherent.Network

open PairNetwork

variable (L : Layout V E Z) (d : E → ℕ+) (r : Price E) (s : A → Z)

/-- Data at a site after the edges of a given set have been
processed. Only the sender has the whole input. -/
def Knows (S : Finset E) (t : V) (a b : A) : Prop :=
  (t = L.source → a = b) ∧
    ∀ e ∈ S, Near L t e → L.flag e (s a) = L.flag e (s b)

/-- To use an edge the tail must already hold its flag. -/
def Ready (S : Finset E) (e : E) : Prop :=
  ∀ a b, Knows L s S (L.edge e).1 a b → L.flag e (s a) = L.flag e (s b)

/-- Unprocessed edges still carry the original maximally entangled pair. -/
def size (S : Finset E) (a : A) (e : E) : ℕ+ :=
  if e ∈ S then r e (L.flag e (s a)) else d e

def memory (S : Finset E) (t : V) (a : A) :
    (t = L.source → A) × ((e : E) → e ∈ S → Near L t e → Bool) :=
  (fun _ ↦ a, fun e _ _ ↦ L.flag e (s a))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem memory_eq (S : Finset E) (t : V) (a b : A) :
    memory L s S t a = memory L s S t b ↔ Knows L s S t a b := by
  simp only [memory, Prod.mk.injEq, funext_iff, Knows]

variable [Fintype A] [DecidableEq A]

abbrev Info (S : Finset E) (t : V) :=
  (t = L.source → A) × ((e : E) → e ∈ S → Near L t e → Bool)

/-- Distributed state during the control-distribution part of the circuit. -/
def stage (S : Finset E) : Packet V A :=
  Packet.observe (fun a ↦ Index (size L d r s S a))
    (T := fun t ↦ Info (A := A) L S t × ((e : E) → Near L t e → ℕ))
    (fun t a i ↦ (memory L s S t a, look L t fun e ↦ (i e).val))

omit [Fintype V] [DecidableEq V] in
theorem stage_eq {S : Finset E} (t : V) {a b : A}
    (i : Index (size L d r s S a)) (j : Index (size L d r s S b)) :
    (stage L d r s S).code a i t = (stage L d r s S).code b j t ↔
      Knows L s S t a b ∧ ∀ e, Near L t e → (i e).val = (j e).val := by
  unfold stage
  rw [Packet.observe_eq, Prod.mk.injEq, memory_eq, look_eq]

/-- Initially the original edge labels are the only hidden variables,
and only the source has the input. -/
theorem start_stage [Nonempty A] {G : E → V × V} (ho : Orients G L.edge) :
    Sends (fun a ↦ tensor (ket (pin L.source a)) (resource G d)) (stage L d r s ∅).state := by
  classical
  let x (i : A × Index d) := PureLOCC.pair (pin L.source i.1) (ends G d i.2)
  have hd (a : A) : size L d r s ∅ a = d := by funext e; simp [size]
  let f (a : A) : Index d ≃ Index (size L d r s ∅ a) :=
    Equiv.piCongrRight fun e ↦ finCongr (congrArg (fun k : E → ℕ+ ↦ (k e).val) (hd a).symm)
  have h (t : V) (i j : A × Index d) :
      x i t = x j t ↔ (stage L d r s ∅).code i.1 (f i.1 i.2) t =
        (stage L d r s ∅).code j.1 (f j.1 j.2) t := by
    have hn (e) : Near L t e ↔ t = (G e).1 ∨ t = (G e).2 := by
      rcases ho e with h | h
      · simp [Near, h]
      simp [Near, h, or_comm]
    rw [stage_eq]
    simp only [x, PureLOCC.pair, Prod.mk.injEq, pin_eq, ends_eq, Knows, hn, notMem_empty,
      false_implies, implies_true, and_true]
    rfl
  have g := (Sends.relabel x _ h).linear (B := A) (D := fun _ ↦ Index d)
    (fun _ _ ↦ amp (Fintype.card (Index d))) Prod.mk
  simp only [resource, tensor_sum_right, tensor_smul_right, tensor_ket]
  apply g.mono
  refine fun _ ↦ ⟨(), 1, fun a ↦ ?_⟩
  rw [one_smul, Packet.state]
  let e : Index d ≃ (stage L d r s ∅).Hidden a := f a
  rw [← e.sum_comp, Fintype.card_congr e]
  rfl


section Focus

variable (S : Finset E) (e : E)

private abbrev Others (e : E) := {j : E // j ≠ e}

private abbrev restIndex (a : A) :=
  (j : Others e) → Fin (size L d r s S a j.val)

private def rest : Packet V A :=
  Packet.observe (restIndex L d r s S e)
    (T := fun t ↦ Info (A := A) L S t × ((j : Others e) → Near L t j.val → ℕ))
    (fun t a i ↦ (memory L s S t a, fun j _ ↦ (i j).val))

omit [Fintype V] [DecidableEq V] in
private theorem rest_eq {a b : A} (t : V) (i : restIndex L d r s S e a)
    (j : restIndex L d r s S e b) :
    (rest L d r s S e).code a i t = (rest L d r s S e).code b j t ↔
      Knows L s S t a b ∧ ∀ k : Others e, Near L t k.val → (i k).val = (j k).val := by
  unfold rest
  rw [Packet.observe_eq, Prod.mk.injEq, memory_eq]
  simp only [funext_iff]

private def separate (a : A) (T : Finset E) (n : ℕ+)
    (he : size L d r s T a e = n)
    (ho : ∀ j, j ≠ e → size L d r s T a j = size L d r s S a j) :
    Index (size L d r s T a) ≃ Fin n × restIndex L d r s S e a :=
  (Equiv.piSplitAt e (fun j ↦ Fin (size L d r s T a j))).trans
    ((finCongr (congrArg PNat.val he)).prodCongr
      (Equiv.piCongrRight fun j ↦ finCongr (congrArg PNat.val (ho j.val j.property))))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] in
private theorem isolate {D D' : E → ℕ+} (i : Index D) (j : Index D') (t : V) :
    (∀ k, Near L t k → (i k).val = (j k).val) ↔
      (Near L t e → (i e).val = (j e).val) ∧
      ∀ k : Others e, Near L t k.val → (i k.val).val = (j k.val).val := by
  refine ⟨fun h ↦ ⟨h e, fun k ↦ h k.val⟩, fun h k hk ↦ ?_⟩
  by_cases he : k = e
  · subst k; exact h.1 hk
  exact h.2 ⟨k, he⟩ hk

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
  (f : B ↪ Bool) (c : A → B)

private abbrev Half (b : B) := Fin (r e (f b))

local instance sigmaSome {C : Type} [Nonempty C] {H : C → Type} [∀ b, Nonempty (H b)] :
    Nonempty (Sigma H) := ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩

private def old : Packet V A where
  space := (site (L.edge e).1 (Σ _ : B, Fin (d e))).prod (site (L.edge e).2 (Fin (d e)))
  Hidden _ := Fin (d e)
  code a i := PureLOCC.pair (pin (L.edge e).1 (⟨c a, i⟩ : Σ _ : B, Fin (d e)))
    (pin (L.edge e).2 i)

private def fresh : Packet V A where
  space := (site (L.edge e).1 (Sigma (Half r e f))).prod (site (L.edge e).2 (Sigma (Half r e f)))
  Hidden a := Half r e f (c a)
  code a i := PureLOCC.pair (pin (L.edge e).1 (⟨c a, i⟩ : Sigma (Half r e f)))
    (pin (L.edge e).2 (⟨c a, i⟩ : Sigma (Half r e f)))

omit [Fintype V] [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] in
private theorem old_eq (t : V) (a b : A) (i j : Fin (d e)) :
    (old L d e c).code a i t = (old L d e c).code b j t ↔
      (t = (L.edge e).1 → c a = c b) ∧ (Near L t e → i.val = j.val) := by
  simp only [old, PureLOCC.pair, Prod.mk.injEq, pin_eq, Sigma.mk.injEq,
    heq_eq_eq, Near, Fin.val_inj, or_imp, imp_and, and_assoc]

omit [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem same_half {b b' : B} (i : Half r e f b) (j : Half r e f b') :
    (⟨b, i⟩ : Sigma (Half r e f)) = ⟨b', j⟩ ↔ b = b' ∧ i.val = j.val := by
  classical
  by_cases h : b = b'
  · subst b'; simp [Fin.val_inj]
  simp [h]

omit [Fintype V] [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] in
private theorem fresh_eq (t : V) (a b : A) (i : Half r e f (c a)) (j : Half r e f (c b)) :
    (fresh L r e f c).code a i t = (fresh L r e f c).code b j t ↔
      (Near L t e → c a = c b) ∧ (Near L t e → i.val = j.val) := by
  simp only [fresh, PureLOCC.pair, Prod.mk.injEq, pin_eq, same_half r e f i j, Near,
    or_imp, imp_and, and_and_and_comm]

omit [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] in
private theorem extract (budget : ∑ b, (r e (f b)).val ≤ (d e).val) :
    Sends (old L d e c).state (fresh L r e f c).state := by
  have hc : Fintype.card (Sigma (Half r e f)) ≤ Fintype.card (Fin (d e)) := by
    simpa only [Fintype.card_sigma, Half, Fintype.card_fin] using budget
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hc
  let _ : NeZero (d e).val := ⟨(d e).ne_zero⟩
  have h := (Spread.distribute j (L.edge e).1 (L.edge e).2).pull c
  simp only [Spread.before, Spread.after, tensor_ket] at h
  exact h


omit [Fintype E] [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] in
private theorem knows_insert (t : V) (a b : A) :
    Knows L s (insert e S) t a b ↔
      (Near L t e → L.flag e (s a) = L.flag e (s b)) ∧ Knows L s S t a b := by
  simp only [Knows, forall_mem_insert]
  exact and_left_comm

private theorem open_edge (he : e ∉ S) (hr : Ready L s S e)
    (hc : ∀ a b, c a = c b ↔ L.flag e (s a) = L.flag e (s b)) :
    Sends (stage L d r s S).state
      (fun a ↦ tensor ((old L d e c).state a) ((rest L d r s S e).state a)) := by
  let p := (old L d e c).prod (rest L d r s S e)
  let g (a) : (stage L d r s S).Hidden a ≃ p.Hidden a :=
    separate L d r s S e a S (d e) (by simp [size, he]) (fun _ _ ↦ rfl)
  have h : Sends (stage L d r s S).state p.state := by
    apply Packet.repack _ _ g
    intro t a b i j
    unfold p
    erw [stage_eq, isolate L e i j, Packet.prod_eq, old_eq, rest_eq]
    refine ⟨fun H ↦ ⟨⟨?_, H.2.1⟩, H.1, H.2.2⟩, fun H ↦ ⟨H.2.1, H.1.2, H.2.2⟩⟩
    intro ht
    subst t
    exact (hc _ _).mpr (hr _ _ H.1)
  rw [show p.state = fun a ↦ tensor ((old L d e c).state a)
    ((rest L d r s S e).state a) from funext (Packet.state_prod _ _)] at h
  exact h

private theorem close_edge (hc : ∀ a, f (c a) = L.flag e (s a)) :
    Sends (fun a ↦ tensor ((fresh L r e f c).state a) ((rest L d r s S e).state a))
      (stage L d r s (insert e S)).state := by
  let p := (fresh L r e f c).prod (rest L d r s S e)
  let g (a) : (stage L d r s (insert e S)).Hidden a ≃ p.Hidden a :=
    separate L d r s S e a (insert e S) (r e (f (c a))) (by simp [size, hc])
      (fun j hj ↦ by simp [size, hj])
  have h : Sends p.state (stage L d r s (insert e S)).state := by
    apply Packet.repack _ _ (fun a ↦ (g a).symm)
    intro t a b i j
    obtain ⟨i, rfl⟩ := (g a).surjective i
    obtain ⟨j, rfl⟩ := (g b).surjective j
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    unfold p
    erw [stage_eq, isolate L e i j, knows_insert, Packet.prod_eq, fresh_eq, rest_eq]
    rw [← hc, ← hc, EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun H ↦ ⟨⟨H.1.1, H.2.1⟩, H.1.2, H.2.2⟩,
      fun H ↦ ⟨⟨H.1.1, H.2.1⟩, H.1.2, H.2.2⟩⟩
  rw [show p.state = fun a ↦ tensor ((fresh L r e f c).state a)
    ((rest L d r s S e).state a) from funext (Packet.state_prod _ _)] at h
  exact h

omit [DecidableEq B] in
/-- Share the next control with the far endpoint and prepare the
pair used by the scheduled data operations on that edge. -/
theorem advance (he : e ∉ S) (hr : Ready L s S e) (hc : ∀ a, f (c a) = L.flag e (s a))
    (budget : ∑ b, (r e (f b)).val ≤ (d e).val) :
    Sends (stage L d r s S).state (stage L d r s (insert e S)).state := by
  classical
  have ht (a b : A) : c a = c b ↔ L.flag e (s a) = L.flag e (s b) := by
    rw [← hc, ← hc, EmbeddingLike.apply_eq_iff_eq]
  apply (open_edge L d r s S e c he hr ht).trans
  apply Sends.trans ((extract L d r e f c budget).right (rest L d r s S e).state)
  exact close_edge L d r s S e f c hc

end Focus


section Order

variable {H : E → V × V} {src dst : V} {T : Finset E} {n : ℕ}
  (P : Strands H src dst T n) (z : A → Sector n)

omit [Fintype A] [DecidableEq A] [Fintype E] [Fintype V] [DecidableEq V] in
private theorem along {u v : V} {R S : Finset E} (i : Fin n)
    (h : Strand (layout P).edge u v R)
    (hf : ∀ e ∈ R, (layout P).flag e = fun x ↦ x i)
    (ha : ∀ a b, Knows (layout P) z S u a b → z a i = z b i)
    (hn : ¬R ⊆ S) :
    ∃ e, e ∉ S ∧ Ready (layout P) z S e := by
  induction h with
  | nil => exact (hn (empty_subset _)).elim
  | @step e v R he _ ih =>
    have hflag := hf e (mem_insert_self _ _)
    by_cases hS : e ∈ S
    · refine ih (fun f h ↦ hf f (mem_insert_of_mem h)) ?_
        (fun h ↦ hn (insert_subset hS h))
      intro a b hab
      have h := hab.2 e hS (.inr rfl)
      simpa only [hflag] using h
    refine ⟨e, hS, fun a b h ↦ ?_⟩
    rw [hflag]
    exact ha a b h

omit [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] in
theorem available (S : Finset E) (hn : S ≠ univ) :
    ∃ e, e ∉ S ∧ Ready (layout P) z S e := by
  obtain ⟨e, he⟩ := not_forall.mp (fun h ↦ hn (eq_univ_of_forall h))
  by_cases h : e ∈ T
  · obtain ⟨i, hi⟩ := (P.cover e).mp h
    refine along P z i (P.follows i) (fun _ h ↦ flag_on P h)
      (fun a b h ↦ ?_) (fun hp ↦ he (hp hi))
    rw [h.1 rfl]
  exact ⟨e, he, fun _ _ _ ↦ by simp [layout, h]⟩

/-- Process the original pairs in trail order. Inactive edges have
one possible control, hence no overhead. -/
theorem distribute (budget : spent T r ≤ d) (S : Finset E) :
    Sends (stage (layout P) d r z S).state (stage (layout P) d r z univ).state := by
  by_cases hs : S = univ
  · subst S
    exact Sends.refl _
  obtain ⟨e, he, hr⟩ := available P z S hs
  have hn : Sends (stage (layout P) d r z S).state
      (stage (layout P) d r z (insert e S)).state := by
    have hb := budget e
    by_cases h : e ∈ T
    · refine advance (layout P) d r z S e (Function.Embedding.refl Bool)
        (fun a ↦ (layout P).flag e (z a)) he hr (fun _ ↦ rfl) ?_
      simp only [Function.Embedding.refl_apply, Fintype.sum_bool, add_comm (r e true).val]
      rw [spent, ite_eq_left h] at hb
      exact hb
    let f : Unit ↪ Bool := ⟨fun _ ↦ true, fun _ _ _ ↦ Subsingleton.elim ..⟩
    refine advance (layout P) d r z S e f (fun _ ↦ ()) he hr
      (fun _ ↦ by change true = _; simp [layout, h]) ?_
    rw [Fintype.sum_unique]
    rw [spent, ite_eq_right h] at hb
    exact hb
  exact hn.trans (distribute budget (insert e S))
termination_by Fintype.card E - S.card
decreasing_by
  have hl := card_le_univ (insert e S)
  rw [card_insert_of_notMem he] at hl ⊢
  omega

end Order


section Boundary

variable {G : E → V × V} {src dst : V} {m : ℕ+} {d : E → ℕ+}
  (T : Routing G d src dst m)

private theorem knows_all (hst : src ≠ dst) (v : V)
    (i j : Letters (slot src T.width)) :
    Knows (layout T.paths) Sigma.fst univ v i j ↔
      sheet (layout T.paths) (slot src T.width) i.1 i.2 v =
        sheet (layout T.paths) (slot src T.width) j.1 j.2 v := by
  rw [sheet_slot]
  constructor
  · intro h
    refine ⟨⟨?_, fun e ↦ h.2 e (mem_univ _)⟩, ?_⟩
    · rintro (hv | hv)
      · exact congrArg Sigma.fst (h.1 hv)
      change v = dst at hv
      subst v
      funext l
      obtain ⟨e, he, hf⟩ := T.sink_flag hst l
      have hq := h.2 e (mem_univ _) (.inr he.symm)
      simpa only [hf] using hq
    intro hv
    rw [h.1 hv]
  rintro ⟨h, hi⟩
  refine ⟨fun hv ↦ ?_, fun e _ ↦ h.2 e⟩
  have he := h.1 (.inl hv)
  have hx := hi hv
  obtain ⟨z, x⟩ := i
  obtain ⟨w, y⟩ := j
  change z = w at he
  subst w
  have hy := (Board.single src T.width z).injective (Fin.ext hx)
  exact congrArg (Sigma.mk z) hy

/-- At the end of the distribution, every site has exactly the
control information assumed by the data circuit. -/
theorem finish_stage (hst : src ≠ dst) :
    Sends (stage (layout T.paths) d T.price
      (fun i : Letters (slot src T.width) ↦ i.1) univ).state
      (launch (layout T.paths) (slot src T.width) T.price).state := by
  let X := slot src T.width
  let ℒ := layout T.paths
  let g (i : Letters X) : (stage ℒ d T.price Sigma.fst univ).Hidden i ≃
      (launch ℒ X T.price).Hidden i :=
    (Equiv.piCongrRight (fun e ↦ finCongr (show
      (size ℒ d T.price (fun i : Letters X ↦ i.1) univ i e).val =
        (T.price e (ℒ.flag e i.1)).val by simp [size]))).trans
        (Equiv.uniqueProd _ Unit).symm
  apply Packet.repack _ _ g
  intro v i j x y
  unfold launch
  erw [stage_eq, load_eq, knows_all T hst]
  have hs := (sheet_eq ℒ v (a := X) i.2 j.2).mp
  exact ⟨fun h ↦ ⟨h.1, (hs h.1).1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

/-- All flags and all conditional pair resources are obtained from
the original network, leaving the input in the correct data layout. -/
theorem setup (hst : src ≠ dst) :
    Sends (fun i : Fin m ↦ tensor (ket (pin src i)) (resource G d))
      (fun i ↦ (launch (layout T.paths) (slot src T.width) T.price).state
        (T.alphabet src i)) := by
  let A := Letters (slot src T.width)
  let _ : Nonempty A := ⟨T.alphabet src ⟨0, m.pos⟩⟩
  have h := Sends.relabel (pin src (A := Fin m)) (fun i ↦ pin src (T.alphabet src i))
    (fun t i j ↦ by rw [pin_eq, pin_eq]; simp only [EmbeddingLike.apply_eq_iff_eq])
  have hk := start_stage (layout T.paths) d T.price (fun i : A ↦ i.1) T.orients
  have hg := distribute d T.price T.paths (fun i : A ↦ i.1) T.budget ∅
  apply Sends.trans (h.right (fun _ ↦ resource G d))
  exact ((hk.trans hg).trans (finish_stage T hst)).pull (T.alphabet src)

end Boundary

end Coherent.Network
end QuantumCircuit
