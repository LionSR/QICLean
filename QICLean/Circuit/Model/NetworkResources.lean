/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.ResourceCode
public import QICLean.Circuit.Model.ConditionalLink
public import QICLean.Circuit.Model.SectorProgram

/-!
# Charge accounting by normalized entangled pairs

Each charge is a conditional maximally entangled pair with one
basis index visible at both ends. Every site also holds its prescribed
flags. Regrouping these pairs is a local operation even on coherent
superpositions of sectors with different alphabet sizes.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.Coherent

open PureLOCC Finset Matrix
open scoped Matrix Kronecker

variable {V E Z A : Type} {X Y W : Bundle V}

namespace Network

variable (L : Layout V E Z)

/-- An edge is visible at either of its endpoints. -/
def Near (v : V) (e : E) : Prop := v = (L.edge e).1 ∨ v = (L.edge e).2

/-- All locally available classical symbols, stored coherently. -/
def flags (v : V) (z : Z) :
    ((v = L.source ∨ v = L.sink) → Z) × ((e : E) → Near L v e → Bool) :=
  (fun _ ↦ z, fun e _ ↦ L.flag e z)

theorem flags_eq (v : V) (z w : Z) : flags L v z = flags L v w ↔ Same L v z w := by
  simp only [flags, Prod.mk.injEq, funext_iff, Same, Near]

/-- One pair index on each edge, with its size set by the local flag. -/
abbrev Coins (r : Price E) (z : Z) := (e : E) → Fin (r e (L.flag e z))

/-- The two endpoints see the same pair index. -/
def look (v : V) (x : E → ℕ) : (e : E) → Near L v e → ℕ := fun e _ ↦ x e

theorem look_eq (v : V) (x y : E → ℕ) :
    look L v x = look L v y ↔ ∀ e, Near L v e → x e = y e := by
  simp only [look, funext_iff]

variable [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z]

/-- The normalized resource family. Equal index values at endpoints
give one maximally entangled pair per edge. -/
def stock (r : Price E) : Packet V Z :=
  Packet.observe (Coins L r) (T := fun v ↦
    (((v = L.source ∨ v = L.sink) → Z) × ((e : E) → Near L v e → Bool)) ×
      ((e : E) → Near L v e → ℕ))
    (fun v z i ↦ (flags L v z, look L v fun e ↦ (i e).val))

theorem stock_eq {r : Price E} {z w : Z} (v : V) (i : Coins L r z) (j : Coins L r w) :
    (stock L r).code z i v = (stock L r).code w j v ↔
      Same L v z w ∧ ∀ e, Near L v e → (i e).val = (j e).val := by
  unfold stock
  rw [Packet.observe_eq, Prod.mk.injEq, flags_eq, look_eq]

/-- A data register together with the resources needed to operate on it. -/
def load (r : Price E) (s : A → Z) (x : A → X.Label) : Packet V A :=
  (Packet.point x).prod ((stock L r).pull s)

theorem load_eq {r : Price E} {s : A → Z} {x : A → X.Label} {a b : A}
    (v : V) (i : (load L r s x).Hidden a) (j : (load L r s x).Hidden b) :
    (load L r s x).code a i v = (load L r s x).code b j v ↔
      x a v = x b v ∧ Same L v (s a) (s b) ∧
        ∀ e, Near L v e → (i.2 e).val = (j.2 e).val := by
  unfold load
  erw [Packet.prod_eq]
  exact and_congr_right' (stock_eq L v i.2 j.2)

theorem load_state [Fintype V] (r : Price E) (s : A → Z) (x : A → X.Label) (a : A) :
    (load L r s x).state a = tensor (ket (x a)) ((stock L r).state (s a)) := by
  unfold load
  rw [Packet.state_prod, Packet.state_point, Packet.state_pull]
  rfl

omit [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z] in
theorem digits {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (x : Fin (m * n))
    (y : Fin (m' * n')) :
    x.val = y.val ↔
      ((finProdFinEquiv (m := m) (n := n)).symm x).1.val =
        ((finProdFinEquiv (m := m') (n := n')).symm y).1.val ∧
      ((finProdFinEquiv (m := m) (n := n)).symm x).2.val =
        ((finProdFinEquiv (m := m') (n := n')).symm y).2.val := by
  subst m' n'
  rw [Fin.val_inj, Fin.val_inj, Fin.val_inj, ← Prod.ext_iff, EmbeddingLike.apply_eq_iff_eq]

omit [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z] in
/-- Split one index independently at each edge. -/
def divide (r q : Price E) (z : Z) : Coins L (r * q) z ≃ Coins L r z × Coins L q z where
  toFun x :=
    (fun e ↦ ((finProdFinEquiv (m := r e (L.flag e z)) (n := q e (L.flag e z))).symm
      (x e)).1, fun e ↦
      ((finProdFinEquiv (m := r e (L.flag e z)) (n := q e (L.flag e z))).symm (x e)).2)
  invFun y e := finProdFinEquiv (y.1 e, y.2 e)
  left_inv x := by
    funext e
    exact (finProdFinEquiv (m := r e (L.flag e _)) (n := q e (L.flag e _))).apply_symm_apply (x e)
  right_inv y := by
    apply Prod.ext <;> funext e
    · exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (y.1 e, y.2 e))
    exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (y.1 e, y.2 e))

omit [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z] in
private theorem divide_eq {r q : Price E} {z w : Z} {v : V} (h : Same L v z w)
    (i : Coins L (r * q) z) (j : Coins L (r * q) w) :
    (∀ e, Near L v e → (i e).val = (j e).val) ↔
      (∀ e, Near L v e → ((divide L r q z i).1 e).val = ((divide L r q w j).1 e).val) ∧
      (∀ e, Near L v e → ((divide L r q z i).2 e).val = ((divide L r q w j).2 e).val) := by
  rw [← forall_and]
  apply forall_congr'
  intro e
  rw [← imp_and]
  apply forall_congr'
  intro he
  exact digits (congrArg (fun b ↦ (r e b).val) (h.2 e he))
    (congrArg (fun b ↦ (q e b).val) (h.2 e he)) (i e) (j e)


variable [Fintype V] [DecidableEq V]

/-- Change the data layout by a local relabelling, leaving the
pairs untouched. The shared flags remain available as controls. -/
theorem relabel (r : Price E) (s : A → Z) (x : A → X.Label) (y : A → Y.Label)
    (h : ∀ v a b, Same L v (s a) (s b) → (x a v = x b v ↔ y a v = y b v)) :
    Sends (load L r s x).state (load L r s y).state := by
  refine Packet.repack (load L r s x) (load L r s y) (fun a ↦ Equiv.refl _) ?_
  intro v a b i j
  rw [load_eq, load_eq]
  by_cases he : Same L v (s a) (s b)
  · rw [h v a b he]
    rfl
  simp [he]

/-- No resources apart from known flags. -/
theorem unload (s : A → Z) (x : A → X.Label) (y : A → Y.Label)
    (h : ∀ v a b, (x a v = x b v ∧ Same L v (s a) (s b)) ↔ y a v = y b v) :
    Sends (load L 1 s x).state (fun a ↦ ket (y a)) := by
  have he (a) : (load L 1 s x).Hidden a ≃ (Packet.point y).Hidden a :=
    Equiv.prodUnique Unit ((e : E) → Fin 1)
  have g : Sends (load L 1 s x).state (Packet.point y).state := by
    apply Packet.repack _ _ he
    intro v a b i j
    rw [load_eq]
    change _ ↔ y a v = y b v
    have hu (e : E) : (i.2 e).val = (j.2 e).val :=
      congrArg Fin.val (Subsingleton.elim (α := Fin 1) (i.2 e) (j.2 e))
    rw [← h]
    simp only [hu, implies_true, and_true]
  rw [show (Packet.point y).state = fun a ↦ ket (y a) from funext (Packet.state_point _)] at g
  exact g

/-- Reserve part of the pairs for a subsequent operation. -/
theorem reserve (r q : Price E) (s : A → Z) (x : A → X.Label) :
    Sends (load L (r * q) s x).state
      (fun a ↦ tensor ((load L r s x).state a) ((stock L q).state (s a))) := by
  let f := (load L r s x).prod ((stock L q).pull s)
  let e (a) : (load L (r * q) s x).Hidden a ≃ f.Hidden a :=
    ((Equiv.refl Unit).prodCongr (divide L r q (s a))).trans (Equiv.prodAssoc _ _ _).symm
  have g : Sends (load L (r * q) s x).state f.state := by
    apply Packet.repack _ _ e
    intro v a b i j
    rw [load_eq]
    unfold f
    rw [Packet.prod_eq, load_eq]
    change _ ↔ _ ∧ (stock L q).code (s a) (divide L r q (s a) i.2).2 v =
      (stock L q).code (s b) (divide L r q (s b) j.2).2 v
    rw [stock_eq]
    by_cases he : Same L v (s a) (s b)
    · erw [divide_eq L (r := r) (q := q) he i.2 j.2]
      simp only [he, true_and, and_assoc]
      rfl
    simp [he]
  have he : f.state = fun a ↦ tensor ((load L r s x).state a) ((stock L q).state (s a)) :=
    funext fun a ↦ Packet.state_prod _ _ a
  rwa [← he]

/-- Split a packet across two operations, copying only controls
that are already present locally. -/
theorem split (r q : Price E) (s : A → Z) (x : A → X.Label) (y : A → Y.Label)
    (w : A → W.Label)
    (h : ∀ v a b, Same L v (s a) (s b) →
      (x a v = x b v ↔ y a v = y b v ∧ w a v = w b v)) :
    Sends (load L (r * q) s x).state
      (fun a ↦ tensor ((load L r s y).state a) ((load L q s w).state a)) := by
  let f := (load L r s y).prod (load L q s w)
  let e (a) : (load L (r * q) s x).Hidden a ≃ f.Hidden a :=
    ((Equiv.uniqueProd _ Unit).trans (divide L r q (s a))).trans
      ((Equiv.uniqueProd _ Unit).prodCongr (Equiv.uniqueProd _ Unit)).symm
  have g : Sends (load L (r * q) s x).state f.state := by
    apply Packet.repack _ _ e
    intro v a b i j
    rw [load_eq]
    unfold f
    rw [Packet.prod_eq, load_eq, load_eq]
    by_cases he : Same L v (s a) (s b)
    · erw [divide_eq L (r := r) (q := q) he i.2 j.2, h v a b he]
      simp only [he, true_and]
      rw [and_and_and_comm]
      rfl
    simp [he]
  have he : f.state = fun a ↦ tensor ((load L r s y).state a) ((load L q s w).state a) :=
    funext fun a ↦ Packet.state_prod _ _ a
  rwa [← he]


section Transfer

variable (e : E) (m : Bool → ℕ+)

omit [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z] in
/-- A charge supported at one edge has just one nontrivial index. -/
def take (z : Z) : Coins L (pay e m) z ≃ Fin (m (L.flag e z)) := by
  have hv : (pay e m e (L.flag e z)).val = (m (L.flag e z)).val := by
    rw [pay, Pi.mulSingle_eq_same]
  apply Equiv.ofBijective (fun i : Coins L (pay e m) z ↦ Fin.cast hv (i e))
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro i j he
    funext w
    by_cases hw : w = e
    · subst w
      have hd := congrArg Fin.val he
      exact Fin.ext hd
    apply Fin.ext
    have hw' : (pay e m w (L.flag w z)).val = 1 := by
      rw [pay, Pi.mulSingle_eq_of_ne hw]; rfl
    have hi := (i w).isLt
    have hj := (j w).isLt
    omega
  rw [Fintype.card_pi, Fintype.card_fin]
  simp only [Fintype.card_fin]
  rw [prod_eq_single_of_mem e (mem_univ _), hv]
  intro w _ hw
  rw [pay, Pi.mulSingle_eq_of_ne hw]
  rfl

omit [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z] in
private theorem take_eq {z w : Z} {v : V} (i : Coins L (pay e m) z) (j : Coins L (pay e m) w) :
    (∀ k, Near L v k → (i k).val = (j k).val) ↔
      (Near L v e → (take L e m z i).val = (take L e m w j).val) := by
  refine ⟨fun h ↦ h e, fun h k hk ↦ ?_⟩
  by_cases he : k = e
  · subst k; exact h hk
  have hi := (i k).isLt
  have hj := (j k).isLt
  simp only [pay, Pi.mulSingle_eq_of_ne he, Pi.one_apply] at hi hj
  exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)).trans
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)).symm

private theorem value {d : Bool → ℕ+} {b c : Bool} (h : b = c)
    (i : Fin (d b)) (j : Fin (d c)) :
    (⟨b, i⟩ : Σ l, Fin (d l)) = ⟨c, j⟩ ↔ i.val = j.val := by
  subst c
  simp [Fin.val_inj]

private theorem double {d : Bool → ℕ+} {b c : Bool} (h : b = c)
    (i r : Fin (d b)) (j s : Fin (d c)) :
    (⟨b, i, r⟩ : Σ l, Fin (d l) × Fin (d l)) = ⟨c, j, s⟩ ↔
      i.val = j.val ∧ r.val = s.val := by
  subst c
  simp [Fin.val_inj]

local instance finiteNonempty (d : ℕ+) : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩

local instance sigmaNonempty {D : Bool → Type} [∀ b, Nonempty (D b)] :
    Nonempty (Sigma D) := ⟨⟨false, Classical.arbitrary _⟩⟩

private abbrev H (m : Bool → ℕ+) (b : Bool) := Fin (m b)

variable {u v : V} (s : A → Z)
  (msg : (a : A) → Fin (m (L.flag e (s a)))) (w : A → W.Label)

private def prepare (u v : V) : Packet V A where
  space := ((site u (Σ b, H m b × H m b)).prod (site v (Sigma (H m)))).prod W
  Hidden a := H m (L.flag e (s a))
  code a i := PureLOCC.pair (PureLOCC.pair
    (pin u (⟨L.flag e (s a), msg a, i⟩ : Σ b, H m b × H m b))
    (pin v (⟨L.flag e (s a), i⟩ : Sigma (H m)))) (w a)

omit [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z] in
private theorem prepare_state (u v : V) :
    (prepare L e m s msg w u v).state = fun a ↦
      tensor (Teleport.input (H m) u v ⟨L.flag e (s a), msg a⟩) (ket (w a)) := by
  funext a
  simp only [Teleport.input, tensor_sum_left, tensor_smul_left, tensor_ket]
  rfl

omit [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z] [Fintype V] in
private theorem prepare_eq {a b : A} (t : V)
    (i : H m (L.flag e (s a))) (j : H m (L.flag e (s b)))
    (orient : Near L t e ↔ t = u ∨ t = v)
    (hw : w a t = w b t → Same L t (s a) (s b)) :
    (prepare L e m s msg w u v).code a i t = (prepare L e m s msg w u v).code b j t ↔
      w a t = w b t ∧ (t = u → (msg a).val = (msg b).val) ∧ (Near L t e → i.val = j.val) := by
  simp only [prepare, PureLOCC.pair, Prod.mk.injEq, pin_eq]
  by_cases h : w a t = w b t
  · by_cases ht : Near L t e
    · have he := (hw h).2 e ht
      have hd := double (d := m) he (msg a) i (msg b) j
      have hf := value (d := m) he i j
      have hos := orient.mp ht
      simp only [h, and_true, true_and, ht, forall_const, hd, hf]
      constructor
      · rintro ⟨hu, hv⟩
        exact ⟨fun p ↦ (hu p).1, hos.elim (fun p ↦ (hu p).2) hv⟩
      rintro ⟨hm, hr⟩
      exact ⟨fun p ↦ ⟨hm p, hr⟩, fun _ ↦ hr⟩
    have hu : t ≠ u := fun h ↦ ht (orient.mpr (.inl h))
    have hv : t ≠ v := fun h ↦ ht (orient.mpr (.inr h))
    simp [hu, hv, ht]
  simp [h]


/-- An ordinary movement of one conditional register. The hypotheses
identify the data that stay put and the single factor that moves, by
equality of local symbols at each site. -/
theorem transfer (x : A → X.Label) (y : A → Y.Label)
    (orient : ∀ t, Near L t e ↔ t = u ∨ t = v)
    (hw : ∀ t a b, w a t = w b t → Same L t (s a) (s b))
    (hx : ∀ t a b, x a t = x b t ∧ Same L t (s a) (s b) ↔
      w a t = w b t ∧ (t = u → (msg a).val = (msg b).val))
    (hy : ∀ t a b, y a t = y b t ↔
      w a t = w b t ∧ (t = v → (msg a).val = (msg b).val)) :
    Sends (load L (pay e m) s x).state (fun a ↦ ket (y a)) := by
  let f := prepare L e m s msg w u v
  let d (a) : (load L (pay e m) s x).Hidden a ≃ f.Hidden a :=
    (Equiv.uniqueProd _ Unit).trans (take L e m (s a))
  have h : Sends (load L (pay e m) s x).state f.state := by
    apply Packet.repack _ _ d
    intro t a b i j
    rw [load_eq, ← and_assoc, hx]
    erw [take_eq L e m i.2 j.2]
    unfold f
    erw [prepare_eq L e m s msg w t (d a i) (d b j) (orient t) (hw t a b)]
    rw [and_assoc]
    rfl
  apply h.trans
  unfold f
  rw [prepare_state]
  have g := ((Teleport.transfer (H m) u v).pull
    (fun a ↦ ⟨L.flag e (s a), msg a⟩)).right (fun a ↦ ket (w a))
  apply g.append
  intro _
  let r (a) := PureLOCC.pair (PureLOCC.pair
    (pin u (⟨L.flag e (s a), ()⟩ : Σ _ : Bool, Unit))
    (pin v (⟨L.flag e (s a), msg a⟩ : Sigma (H m)))) (w a)
  have hr (t : V) (a b : A) : r a t = r b t ↔ y a t = y b t := by
    rw [hy]
    simp only [r, PureLOCC.pair, Prod.mk.injEq, pin_eq]
    by_cases h : w a t = w b t
    · by_cases ht : Near L t e
      · have hf := (hw t a b h).2 e ht
        have hm := value (d := m) hf (msg a) (msg b)
        have he : (⟨L.flag e (s a), ()⟩ : Σ _ : Bool, Unit) =
            ⟨L.flag e (s b), ()⟩ := by rw [hf]
        simp only [h, he, hm, implies_true, and_true, true_and]
      have hu : t ≠ u := fun h ↦ ht ((orient t).mpr (.inl h))
      have hv : t ≠ v := fun h ↦ ht ((orient t).mpr (.inr h))
      simp [hu, hv]
    simp [h]
  simp only [Teleport.output, tensor_ket]
  exact Sends.relabel r y hr

end Transfer


section Composition

variable {r : Price E} {s : A → Z} {x : A → X.Label} {y : A → Y.Label}
  {B : Type} {U U' : Bundle V}

/-- Change the set of logical parameters on a paid operation. -/
theorem pull (h : Sends (load L r s x).state (fun a ↦ ket (y a))) (f : B → A) :
    Sends (load L r (fun b ↦ s (f b)) (fun b ↦ x (f b))).state (fun b ↦ ket (y (f b))) := by
  exact h.pull f

/-- Leave another packet of pairs undisturbed while executing the
first operation, even when all sizes depend on the same flags. -/
theorem keep (h : Sends (load L r s x).state (fun a ↦ ket (y a))) (q : Price E) :
    Sends (load L (r * q) s x).state (load L q s y).state := by
  apply (reserve L r q s x).trans
  have he : (load L q s y).state = fun a ↦ tensor (ket (y a)) ((stock L q).state (s a)) :=
    funext (load_state L _ _ _)
  rw [he]
  exact h.right _

/-- Extend the data on which a paid operation acts by local spectators
at each site and reindex the result. -/
theorem frame (h : Sends (load L r s x).state (fun a ↦ ket (y a)))
    (x' : A → U.Label) (y' : A → U'.Label) (w : A → W.Label)
    (hw : ∀ t a b, w a t = w b t → Same L t (s a) (s b))
    (hx : ∀ t a b, Same L t (s a) (s b) →
      (x' a t = x' b t ↔ x a t = x b t ∧ w a t = w b t))
    (hy : ∀ t a b, y' a t = y' b t ↔ y a t = y b t ∧ w a t = w b t) :
    Sends (load L r s x').state (fun a ↦ ket (y' a)) := by
  have g := split L r 1 s x' x w hx
  rw [mul_one] at g
  have k := unload L s w w (fun t a b ↦ ⟨And.left, fun he ↦ ⟨he, hw t a b he⟩⟩)
  apply g.trans
  apply (Sends.parallel h k).trans
  simp only [tensor_ket]
  exact Sends.relabel _ _ (fun t a b ↦ (Iff.trans (Prod.mk.injEq _ _ _ _).to_iff
    (hy t a b).symm))

end Composition

end Network
end QuantumCircuit.Coherent
