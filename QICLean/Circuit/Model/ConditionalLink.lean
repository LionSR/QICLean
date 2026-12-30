/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.PureLOCC
public import QICLean.Channel.Entanglement.Repeater.Link

/-!
# Teleportation with coherently selected dimensions

The endpoints share the value of the control in the computational
basis. Measure by the Bell rows for the selected dimension and split
the outcome uniformly over the other dimension's report set. After
the controlled correction the amplitude is the same on both sectors.
The two local operations are actual finite-round LOCC.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.PureLOCC

open Matrix ManyBody Finset
open scoped Matrix Kronecker

variable {V A B I : Type} [DecidableEq V]

/-- Place a system at one vertex. All other sites have just one
basis element. -/
def site (u : V) (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] : Bundle V where
  basis v := v = u → A

variable [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]

/-- The computational configuration representing one local symbol. -/
def pin (u : V) (a : A) : (site u A).Label := fun _ _ ↦ a

theorem pin_eq (u v : V) (a b : A) : pin u a v = pin u b v ↔ (v = u → a = b) :=
  ⟨fun h p ↦ congrFun h p, fun f ↦ funext f⟩

private def constant (u : V) (A : Type) : A ≃ (u = u → A) where
  toFun a _ := a
  invFun f := f rfl
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev outside {v u : V} (h : v ≠ u) (A : Type) : Unique (v = u → A) where
  default e := (h e).elim
  uniq _ := funext fun e ↦ (h e).elim

variable [Fintype V]

/-- An exact local instrument with its original outcome alphabet.
Its action on the distinguished basis is specified without an
unspecified branch rescaling. -/
theorem localInstrument (u : V) [Fintype I] (K : I → Matrix B A ℂ)
    (hK : Kraus.IsTP K) :
    ∃ L : Layer (Geometry.sites V) KrausGate (site u A).basis (site u B).basis,
      L.Forall KrausGate.ev KrausFamily.IsTP ∧ ∃ e : L.Index ≃ I, ∀ i a,
        L.kraus KrausGate.ev i *ᵥ ket (pin u a) = ∑ b, K (e i) b a • ket (pin u b) := by
  let k (v : V) : KrausFamily ((site u A).basis v) ((site u B).basis v) :=
    ⟨v = u → I, fun a ↦ of fun y x ↦ if h : v = u then K (a h) (y h) (x h) else 1⟩
  have hk (v : V) : (k v).IsTP := by
    by_cases hv : v = u
    · subst v
      change Kraus.IsTP (fun a : u = u → I ↦ of fun (y : u = u → B) (x : u = u → A) ↦
        if h : u = u then K (a h) (y h) (x h) else 1)
      simp only [↓reduceDIte]
      unfold Kraus.IsTP
      rw [← (constant u I).sum_comp]
      exact KrausFamily.IsTP.reindex (K := ⟨I, K⟩) hK (constant u A).symm (constant u B).symm
    let _ := outside hv I
    let _ : Unique ((site u B).basis v) := outside hv B
    let _ : Unique ((site u A).basis v) := outside hv A
    change (∑ a : v = u → I, ((k v).op a)ᴴ * (k v).op a) = 1
    ext i j
    rw [Fintype.sum_unique, Matrix.mul_apply, Fintype.sum_unique]
    simp [k, hv, Matrix.one_apply, Subsingleton.elim i j]
  let L : Layer (Geometry.sites V) KrausGate (site u A).basis (site u B).basis :=
    Layer.ofOnsite k
  let e : L.Index ≃ I :=
    { toFun := fun i ↦ i.2 ⟨u, by simp [L, Layer.ofOnsite]⟩ rfl
      invFun := fun i ↦ (fun b ↦ absurd b.property (Finset.notMem_empty _), fun _ _ ↦ i)
      left_inv := by
        intro i
        refine Prod.ext (funext fun b ↦ absurd b.property (Finset.notMem_empty _)) ?_
        funext v
        obtain ⟨v, hv⟩ := v
        apply funext
        intro h
        change v = u at h
        subst v
        rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨L, Layer.forall_ofOnsite _ hk, e, ?_⟩
  intro i a
  funext d
  rw [Layer.kraus_ofOnsite]
  simp only [mulVec, dotProduct, ket, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true, piKronecker_apply]
  rw [prod_eq_single_of_mem u (mem_univ _)]
  · have hd : d = pin u (d u rfl) := funext fun v ↦ funext fun p ↦ by subst v; rfl
    have he (b : B) : d = pin u b ↔ b = d u rfl :=
      ⟨fun p ↦ (congrFun (congrFun p u) rfl).symm, fun p ↦ p.symm ▸ hd⟩
    simp only [Finset.sum_apply, Pi.smul_apply, ket, he, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    change (if h : u = u then K _ (d u h) a else 1) = _
    rw [dite_eq_left rfl]
    rfl
  intro v _ hv
  simp [k, hv]

/-- Implement any finite local instrument on one site. -/
theorem Implements.atSite (u : V) [Fintype I] (K : I → Matrix B A ℂ)
    (hK : Kraus.IsTP K) :
    Implements (fun a ↦ ket (pin u a))
      (fun i a ↦ ∑ b, K i b a • ket (pin u b)) := by
  obtain ⟨L, hL, e, he⟩ := localInstrument u K hK
  refine ⟨Circuit.ofLayer L, ⟨hL, fun _ ↦ trivial⟩, fun q ↦ ?_⟩
  rw [Circuit.kraus_ofLayer]
  exact ⟨_, 1, fun a ↦ by rw [one_smul]; exact he _ a⟩

/-- A local isometry has a single Kraus operator. -/
theorem Sends.isometry (u : V) (K : Matrix B A ℂ) (hK : K.IsIsometry) :
    Sends (fun a ↦ ket (pin u a)) (fun a ↦ ∑ b, K b a • ket (pin u b)) :=
  Implements.atSite u (fun _ : Unit ↦ K) (by simpa [Kraus.IsTP, IsIsometry] using hK)


section Control

variable {Z : Type} [Fintype Z] [DecidableEq Z]
  {D R : Z → Type}
  [∀ z, Fintype (D z)] [∀ z, DecidableEq (D z)] [Nonempty (Sigma D)]
  [∀ z, Fintype (R z)] [∀ z, DecidableEq (R z)] [Nonempty (Sigma R)]

omit [Nonempty (Sigma D)] [Nonempty (Sigma R)] [∀ z, Fintype (D z)] [∀ z, DecidableEq (R z)] in
private theorem direct_sum [Fintype I] (K : (z : Z) → I → Matrix (R z) (D z) ℂ)
    (h : ∀ z, Kraus.IsTP (K z)) :
    Kraus.IsTP (fun i ↦ blockDiagonal' (fun z ↦ K z i)) := by
  unfold Kraus.IsTP
  simp only [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
  ext ⟨z, x⟩ ⟨w, y⟩
  rw [Matrix.sum_apply]
  by_cases hz : z = w
  · subst w
    have he := congrArg (fun M ↦ M x y) (h z)
    simpa only [blockDiagonal'_apply_eq, Matrix.sum_apply, Matrix.one_apply, Sigma.mk.injEq,
      heq_eq_eq, true_and] using he
  simp [blockDiagonal'_apply_ne _ _ _ hz, hz]

/-- A block-controlled instrument can use one common report set
even when the local data dimension depends on the control. -/
theorem Implements.control (u : V) [Fintype I] [Nonempty I]
    (K : (z : Z) → I → Matrix (R z) (D z) ℂ) (h : ∀ z, Kraus.IsTP (K z)) :
    Implements (fun a : Σ z, D z ↦ ket (pin u a))
      (fun i a ↦ ∑ b : R a.1, K a.1 i b a.2 • ket (pin u (Sigma.mk a.1 b))) := by
  have hh := Implements.atSite u _ (direct_sum K h)
  apply hh.mono
  intro i
  refine ⟨i, 1, fun ⟨z, a⟩ ↦ ?_⟩
  rw [one_smul, Fintype.sum_sigma, sum_eq_single_of_mem z (mem_univ _)]
  · simp only [blockDiagonal'_apply_eq]
  intro w _ hw
  simp only [blockDiagonal'_apply_ne _ _ _ hw, zero_smul, sum_const_zero]

theorem Sends.control (u : V) (K : (z : Z) → Matrix (R z) (D z) ℂ)
    (h : ∀ z, (K z).IsIsometry) :
    Sends (fun a : Σ z, D z ↦ ket (pin u a))
      (fun a ↦ ∑ b : R a.1, K a.1 b a.2 • ket (pin u (Sigma.mk a.1 b))) :=
  Implements.control u (fun z (_ : Unit) ↦ K z)
    (fun z ↦ by simpa [Kraus.IsTP, IsIsometry] using h z)

end Control


namespace Teleport

open QuantumInfo.Repeater

variable (H : Bool → Type) [∀ b, Fintype (H b)] [∀ b, DecidableEq (H b)]
  [∀ b, Nonempty (H b)]

local instance sigmaNonempty {D : Bool → Type} [∀ b, Nonempty (D b)] :
    Nonempty (Sigma D) := ⟨⟨false, Classical.arbitrary _⟩⟩

/-- One ordinary Bell record in each sector, with one of the two
records sampled independently of the input. -/
abbrev Report := (H false × H false) × (H true × H true)

/-- Order the selected report first. -/
def split (b : Bool) : Report H ≃ (H b × H b) × (H (!b) × H (!b)) :=
  match b with
  | false => Equiv.refl _
  | true => Equiv.prodComm _ _

/-- Bell rows with the amplitudes of the additional reports. -/
def row (b : Bool) (i : Report H) : Matrix Unit (H b × H b) ℂ :=
  (Fintype.card (H (!b)) : ℂ)⁻¹ • bell (H b) (split H b i).1

theorem row_tp (b : Bool) : Kraus.IsTP (row H b) := by
  let e := split H b
  have ht := bell_tp (H b)
  unfold Kraus.IsTP at ht ⊢
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [e, row, Equiv.apply_symm_apply, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, star_inv₀, star_natCast, smul_smul, sum_const, card_univ,
    Fintype.card_prod, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_mul]
  have hn : (Fintype.card (H (!b)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.smul_sum, ht, mul_mul_mul_comm,
    mul_inv_cancel₀ hn, mul_one, one_smul]

/-- The two inputs at the sender share one sector label. The other
half of the pair is at the second endpoint. -/
def input (u v : V) (a : Sigma H) :
    ((site u (Σ b, H b × H b)).prod (site v (Sigma H))).Ket :=
  ∑ r, amp (Fintype.card (H a.1)) •
    tensor (ket (pin u (⟨a.1, a.2, r⟩ : Σ b, H b × H b)))
      (ket (pin v (Sigma.mk a.1 r)))

/-- After the correction both endpoint labels survive. -/
def output (u v : V) (a : Sigma H) :
    ((site u (Σ _ : Bool, Unit)).prod (site v (Sigma H))).Ket :=
  tensor (ket (pin u (⟨a.1, ()⟩ : Σ _ : Bool, Unit))) (ket (pin v a))


private def error (i : Report H) (b : Bool) : Matrix (H b) (H b) ℂ :=
  errorOp (H b) (split H b i).1

private def remote (v : V) (i : Report H) (a : Sigma H) : (site v (Sigma H)).Ket :=
  ∑ r, error H i a.1 r a.2 • ket (pin v (Sigma.mk a.1 r))

private def bit (u : V) (a : Sigma H) : (site u (Σ _ : Bool, Unit)).Ket :=
  ket (pin u (⟨a.1, ()⟩ : Σ _ : Bool, Unit))

private theorem measure (u v : V) :
    Implements (input H u v) (fun i a ↦ tensor (bit H u a) (remote H v i a)) := by
  have h := (Implements.control u (D := fun b ↦ H b × H b) (R := fun _ ↦ Unit)
    (row H) (row_tp H)).right
      (fun c : Σ b, H b × H b ↦ ket (pin v (Sigma.mk c.1 c.2.2)))
  have h' := h.linear (B := Sigma H) (D := fun a ↦ H a.1)
    (fun a _ ↦ amp (Fintype.card (H a.1))) (fun a r ↦ ⟨a.1, a.2, r⟩)
  apply h'.mono
  intro i
  refine ⟨i, (Fintype.card (H false) : ℂ)⁻¹ * (Fintype.card (H true) : ℂ)⁻¹,
    fun ⟨b, x⟩ ↦ ?_⟩
  simp only [Fintype.sum_unique, row, Matrix.smul_apply, smul_eq_mul, bell, of_apply, bit, remote,
    error, tensor_sum_right, Finset.smul_sum]
  apply sum_congr rfl
  intro r _
  rw [tensor_smul_left, tensor_smul_right, smul_smul, smul_smul]
  congr 1
  have hprod : (Fintype.card (H false) : ℂ)⁻¹ * (Fintype.card (H true) : ℂ)⁻¹ =
      (Fintype.card (H b) : ℂ)⁻¹ * (Fintype.card (H (!b)) : ℂ)⁻¹ := by
    cases b
    · rfl
    exact mul_comm _ _
  rw [hprod, ← amp_sq (Fintype.card (H b))]
  ring

omit [DecidableEq V] [Fintype V] in
private theorem collapse {C D : Type} [Fintype C] [Fintype D] [DecidableEq C]
    {X : Bundle V} (E : Matrix D C ℂ) (h : Eᴴ * E = 1) (f : C → X.Ket) (x : C) :
    (∑ r, E r x • ∑ s, Eᴴ s r • f s) = f x := by
  have hm (s) : ∑ r, E r x * Eᴴ s r = if s = x then 1 else 0 := by
    simp_rw [mul_comm (E _ x)]
    rw [← Matrix.mul_apply, h, Matrix.one_apply]
  simp only [Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, hm]
  simp [ite_smul]

private theorem correct (v : V) (i : Report H) :
    Sends (remote H v i) (fun a ↦ ket (pin v a)) := by
  have he (b) : (error H i b)ᴴ * (error H i b) = 1 :=
    (errorOp_unitary (H b) (split H b i).1).1
  have h := Sends.control (D := H) (R := H) v (fun b ↦ (error H i b)ᴴ)
    (fun b ↦ by
      rw [IsIsometry, conjTranspose_conjTranspose]
      exact (errorOp_unitary (H b) (split H b i).1).2)
  have h' := h.linear (B := Sigma H) (D := fun a ↦ H a.1)
    (fun a r ↦ error H i a.1 r a.2) (fun a r ↦ ⟨a.1, r⟩)
  apply h'.mono
  refine fun _ ↦ ⟨(), 1, fun ⟨b, x⟩ ↦ ?_⟩
  rw [one_smul]
  exact collapse _ (he b) (fun s ↦ ket (pin v (Sigma.mk b s))) x

/-- Corrected transmission for a pair whose dimension is controlled
by a shared bit. The source keeps its bit. Both transfer directions
are allowed, including when one of the spaces has dimension one. -/
theorem transfer (u v : V) : Sends (input H u v) (output H u v) :=
  (measure H u v).append fun i ↦ (correct H v i).left (bit H u)

end Teleport

/-- Recover a local register given the action of an identified
unitary between finite alphabets. -/
theorem Sends.undo (v : V) (K : Matrix B A ℂ) (hK : K.IsUnitaryBetween) :
    Sends (fun a ↦ ∑ b, K b a • ket (pin v b)) (fun a ↦ ket (pin v a)) := by
  have ht : Kᴴ.IsIsometry := by
    rw [IsIsometry, conjTranspose_conjTranspose]
    exact hK.2
  have h := (Sends.isometry v Kᴴ ht).linear (B := A) (D := fun _ ↦ B)
    (fun a b ↦ K b a) (fun _ b ↦ b)
  apply h.mono
  refine fun _ ↦ ⟨(), 1, fun a ↦ ?_⟩
  rw [one_smul]
  exact Teleport.collapse K hK.1 (fun s ↦ ket (pin v s)) a


namespace Spread

open QuantumInfo.Repeater

variable {C Z : Type} [AddCommGroup C] [DecidableEq C] [Fintype C]
  [Fintype Z] [DecidableEq Z]
  {H : Z → Type} [∀ z, Fintype (H z)] [∀ z, Nonempty (H z)]
  [∀ z, DecidableEq (H z)] [Nonempty (Sigma H)]

/-- A shift of the embedded basis positions of one summand. -/
def select (e : Sigma H ↪ C) (z : Z) (r : C) : Matrix (H z) C ℂ :=
  of fun i j ↦ if r + e ⟨z, i⟩ = j then amp (Fintype.card (H z)) else 0

omit [Fintype Z] [DecidableEq Z] [∀ z, DecidableEq (H z)] [Nonempty (Sigma H)] in
theorem select_tp (e : Sigma H ↪ C) (z : Z) : Kraus.IsTP (select e z) := by
  unfold Kraus.IsTP
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, select, of_apply]
  rw [sum_comm]
  have step (i : H z) : (∑ r, star (if r + e ⟨z, i⟩ = x then amp (Fintype.card (H z)) else 0) *
      (if r + e ⟨z, i⟩ = y then amp (Fintype.card (H z)) else 0)) =
      if x = y then (Fintype.card (H z) : ℂ)⁻¹ else 0 := by
    rw [sum_eq_single_of_mem (x - e ⟨z, i⟩) (mem_univ _)]
    · simp only [sub_add_cancel, ite_true, star_amp, mul_ite, amp_sq, mul_zero]
    intro r _ hr
    have hh : r + e ⟨z, i⟩ ≠ x := fun h ↦ hr (eq_sub_iff_add_eq.mpr h)
    rw [ite_eq_right hh, star_zero, zero_mul]
  simp only [step, sum_const, card_univ, Matrix.one_apply, nsmul_eq_mul]
  split <;> simp [Fintype.card_ne_zero]

/-- A pair with one common alphabet, and the local control available
at the first endpoint only. -/
def before (C : Type) [Fintype C] [DecidableEq C] [Nonempty C]
    [Nonempty (Σ _ : Z, C)] (u v : V) (z : Z) :
    ((site u (Σ _ : Z, C)).prod (site v C)).Ket :=
  ∑ j, amp (Fintype.card C) •
    tensor (ket (pin u (⟨z, j⟩ : Σ _ : Z, C))) (ket (pin v j))

/-- Normalized smaller pairs, sharing the control coherently. -/
def after (H : Z → Type) [∀ z, Fintype (H z)] [∀ z, DecidableEq (H z)]
    [Nonempty (Sigma H)] (u v : V) (z : Z) :
    ((site u (Sigma H)).prod (site v (Sigma H))).Ket :=
  ∑ j, amp (Fintype.card (H z)) •
    tensor (ket (pin u (Sigma.mk z j))) (ket (pin v (Sigma.mk z j)))

variable [Nonempty (Σ _ : Z, C)]

private def shifted (e : Sigma H ↪ C) (u v : V) (r : C) (z : Z) :
    ((site u (Sigma H)).prod (site v C)).Ket :=
  ∑ j, amp (Fintype.card (H z)) •
    tensor (ket (pin u (Sigma.mk z j))) (ket (pin v (r + e ⟨z, j⟩)))

omit [Fintype V] [DecidableEq V] in
private theorem select_sum {D X : Type} [Fintype D] [Fintype X] [DecidableEq X]
    {Y : Bundle V} (t : D → X) (c : ℂ) (f : D → X → Y.Ket) :
    (∑ x, ∑ d, (if t d = x then c else 0) • f d x) = ∑ d, c • f d (t d) := by
  rw [sum_comm]
  simp [ite_smul]

private theorem measure (e : Sigma H ↪ C) (u v : V) :
    Implements (before C u v) (shifted e u v) := by
  have h := (Implements.control (D := fun _ : Z ↦ C) (R := H) u (select e) (select_tp e)).right
    (fun a : Σ _ : Z, C ↦ ket (pin v a.2))
  have h' := h.linear (B := Z) (D := fun _ ↦ C)
    (fun _ _ ↦ amp (Fintype.card C)) (fun z j ↦ ⟨z, j⟩)
  apply h'.mono
  intro r
  refine ⟨r, amp (Fintype.card C), fun z ↦ ?_⟩
  rw [← Finset.smul_sum]
  congr 1
  simp only [tensor_sum_left, tensor_smul_left, select, of_apply, shifted]
  exact select_sum (fun j : H z ↦ r + e ⟨z, j⟩) (amp (Fintype.card (H z)))
    (fun j x ↦ tensor (ket (pin u (Sigma.mk z j))) (ket (pin v x)))

/-- A single pair with room for the direct sum of all the requested
alphabets suffices to share the flag and a normalized conditional
pair. A cyclic shift at the sender is the only classical message. -/
theorem distribute (e : Sigma H ↪ C) (u v : V) :
    Sends (before C u v) (after H u v) := by
  apply (measure e u v).append
  intro r
  have hh := Sends.relabel (fun a : Sigma H ↦ pin v (r + e a)) (fun a ↦ pin v a)
    (fun w a b ↦ by simp only [pin_eq, add_right_inj, EmbeddingLike.apply_eq_iff_eq])
  exact (hh.left (fun a ↦ ket (pin u a))).linear (D := H)
    (fun z _ ↦ amp (Fintype.card (H z))) (fun z j ↦ ⟨z, j⟩)

end Spread

end QuantumCircuit.PureLOCC
