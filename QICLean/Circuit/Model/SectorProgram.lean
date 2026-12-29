/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.CoherentRoute
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween

/-!
# Matrix semantics of a coherently controlled schedule

All regroupings split registers locally using products of finite
alphabets. The measurement record of a closed walk has fixed size
independently of which links were used. Each program has one common
amplitude per record and reversible matrices on every sector.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.Coherent

open Matrix QuantumInfo.Repeater Finset
open scoped Matrix Kronecker

variable {V E Z : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {L : Layout V E Z} {a b c d : Shape V Z} {x y : Bill V E Z} {r : Price E}
  {u v : V} {p : ℕ+}

/-- Product basis of the data registers in a sector. -/
abbrev Board (a : Shape V Z) (z : Z) := (v : V) → Fin (a v z)

namespace Board

/-- Read the only nontrivial register. -/
def single (v : V) (m : Z → ℕ+) (z : Z) : Board (slot v m) z ≃ Fin (m z) := by
  have hv : (slot v m v z).val = (m z).val := by rw [slot, Pi.mulSingle_eq_same]
  let f (x : Board (slot v m) z) : Fin (m z) := Fin.cast hv (x v)
  apply Equiv.ofBijective f
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro x y he
    funext w
    by_cases hw : w = v
    · subst w
      have ht := congrArg Fin.val he
      exact Fin.ext ht
    have hw' : (slot v m w z).val = 1 := by
      rw [slot, Pi.mulSingle_eq_of_ne hw]; rfl
    apply Fin.ext
    have hx := (x w).isLt
    have hy := (y w).isLt
    omega
  rw [Fintype.card_pi, Fintype.card_fin]
  simp only [Fintype.card_fin]
  rw [prod_eq_single_of_mem v (mem_univ _), hv]
  intro w _ hw
  rw [slot, Pi.mulSingle_eq_of_ne hw]
  rfl

/-- Split the basis at each vertex separately. -/
def split (a b : Shape V Z) (z : Z) : Board (a * b) z ≃ Board a z × Board b z where
  toFun x := (fun v ↦ (finProdFinEquiv (m := a v z) (n := b v z)).symm (x v) |>.1,
    fun v ↦ (finProdFinEquiv (m := a v z) (n := b v z)).symm (x v) |>.2)
  invFun y v := finProdFinEquiv (y.1 v, y.2 v)
  left_inv x := by
    funext v
    exact (finProdFinEquiv (m := a v z) (n := b v z)).apply_symm_apply (x v)
  right_inv y := by
    apply Prod.ext <;> funext v
    · exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (y.1 v, y.2 v))
    exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (y.1 v, y.2 v))

/-- Read the two fixed endpoint registers in their declared order. -/
def endpoints (w : V × V) (m n : ℕ+) (z : Z) :
    Board (jointSlots Z w m n) z ≃ Fin m × Fin n :=
  (split _ _ z).trans ((single w.1 (fun _ ↦ m) z).prodCongr (single w.2 (fun _ ↦ n) z))

end Board


/-- On a fixed sector, the external input and output slots can be
placed in one order along the walk. Each slot is read or written at
the corresponding vertex. -/
structure Motion (p : ℕ+) (a b : Shape V Z) (z : Z) where
  Slots : Type
  [finite : Fintype Slots]
  [decidable : DecidableEq Slots]
  read : Board a z ≃ Slots
  write : Board b z ≃ Slots
  step : Fin p × Slots → Fin p × Slots
  wire : Wire step

attribute [instance] Motion.finite Motion.decidable

namespace Motion

variable {z : Z}

/-- No external slot is used if the register is simply passed on. -/
def pass (p : ℕ+) (z : Z) : Motion p (1 : Shape V Z) 1 z where
  Slots := Board (1 : Shape V Z) z
  read := .refl _
  write := .refl _
  step := id
  wire := .keep _ _

/-- At an omitted transmission a complete external slot replaces
the circulating register. Otherwise only the trivial slot is present. -/
def change (p : ℕ+) (z : Z) (u v : V) (m : Z → ℕ+) :
    Motion p (slot v m) (slot u m) z :=
  if h : m z = p then
    { Slots := Fin p
      read := (Board.single v m z).trans (finCongr (congrArg PNat.val h))
      write := (Board.single u m z).trans (finCongr (congrArg PNat.val h))
      step := Prod.swap
      wire := .exchange _ }
  else
    { Slots := Fin (m z)
      read := Board.single v m z
      write := Board.single u m z
      step := id
      wire := .keep _ _ }

/-- Concatenation follows the same order for every choice of flags. -/
def join (f : Motion p a b z) (g : Motion p c d z) :
    Motion p (a * c) (b * d) z where
  Slots := f.Slots × g.Slots
  read := (Board.split a c z).trans (f.read.prodCongr g.read)
  write := (Board.split b d z).trans (f.write.prodCongr g.write)
  step := thread f.step g.step
  wire := f.wire.seq g.wire

end Motion

/-- The circulating register and all data slots, computed directly
from the steps of the walk. -/
def Walk.motion (z : Z) : {u v : V} → {x : Bill V E Z} →
    Walk L p u v x → Motion p x.1 x.2.1 z
  | _, _, _, .send _ => .pass p z
  | _, _, _, .back e => .change p z (L.edge e).2 (L.edge e).1
      (fun z ↦ if L.flag e z then 1 else p)
  | _, _, _, .swap u v => .change p z u v (fun _ ↦ p)
  | _, _, _, .join h g => (h.motion z).join (g.motion z)


/-- A single set of records and a single normalisation for the
whole direct sum. -/
structure Instrument (a b : Shape V Z) where
  Record : Type
  [finite : Fintype Record]
  scalar : ℂ
  normalized : (Fintype.card Record : ℂ) * (star scalar * scalar) = 1
  unit : Record → (z : Z) → Matrix (Board b z) (Board a z) ℂ
  iso : ∀ i z, (unit i z).IsIsometry

attribute [instance] Instrument.finite

namespace Instrument

/-- Keep all local registers. -/
def idle (a : Shape V Z) : Instrument a a where
  Record := Unit
  scalar := 1
  normalized := by simp
  unit _ _ := 1
  iso _ _ := by simp [IsIsometry]

/-- Send a register intact. -/
def send (u v : V) (m : Z → ℕ+) : Instrument (slot u m) (slot v m) where
  Record := Unit
  scalar := 1
  normalized := by simp
  unit _ z := (1 : Matrix (Fin (m z)) (Fin (m z)) ℂ).submatrix
    (Board.single v m z) (Board.single u m z)
  iso _ z := by
    have h : (1 : Matrix (Fin (m z)) (Fin (m z)) ℂ).IsIsometry := by simp [IsIsometry]
    exact h.reindex _ (Board.single v m z).symm (Board.single u m z).symm

/-- Exchange the sizes at the two endpoints. All sectors share
the same transmitted dimension and measurement. -/
def trade {m n s : ℕ+} (Z : Type) (w : V × V) (C : EdgeCode m n s) :
    Instrument (jointSlots Z w m n) (jointSlots Z w n m) where
  Record := Fin n × Fin n
  scalar := (n.val : ℂ)⁻¹
  normalized := by
    have hn : (n.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    simp [Fintype.card_prod, hn, mul_assoc]
  unit i z := (C.unit i).submatrix (Board.endpoints w n m z) (Board.endpoints w m n z)
  iso i z := (C.iso i).reindex _ (Board.endpoints w n m z).symm (Board.endpoints w m n z).symm

/-- Close the register by the same local Bell measurement at every
sector, including sectors with no exchanges. -/
def loop (h : Walk L p u u x) (b : FlatBell (Fin p)) : Instrument x.1 x.2.1 where
  Record := Fin p × Fin p
  scalar := (p.val : ℂ)⁻¹
  normalized := by
    have hp : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
    simp [Fintype.card_prod, hp, mul_assoc]
  unit i z :=
    let f := h.motion z
    (b.action i f.step).submatrix f.write f.read
  iso i z := by
    let f := h.motion z
    have hv : Nonempty (Fin p) := ⟨⟨0, p.pos⟩⟩
    have hu : (b.action i f.step).IsIsometry := (b.action_unitary i f.step f.wire).1
    exact hu.reindex _ f.write.symm f.read.symm

/-- Physical matrix on the data slots, including both amplitudes
from the newly prepared pair and its final measurement. -/
theorem loop_branch (h : Walk L p u u x) (b : FlatBell (Fin p))
    (i : Fin p × Fin p) (z : Z) :
    let f := h.motion z
    (loop h b).scalar • (loop h b).unit i z =
      (b.close i f.step).submatrix f.write f.read := by
  dsimp only [loop]
  rw [FlatBell.close_eq, Fintype.card_fin]
  rfl

theorem normalized_mul {I J : Type} [Fintype I] [Fintype J] {r s : ℂ}
    (hr : (Fintype.card I : ℂ) * (star r * r) = 1)
    (hs : (Fintype.card J : ℂ) * (star s * s) = 1) :
    (Fintype.card (I × J) : ℂ) * (star (r * s) * (r * s)) = 1 := by
  rw [Fintype.card_prod, Nat.cast_mul, star_mul]
  calc
    _ = ((Fintype.card I : ℂ) * (star r * r)) *
        ((Fintype.card J : ℂ) * (star s * s)) := by ac_rfl
    _ = _ := by rw [hr, hs, one_mul]

/-- Parallel evaluation uses tensor products with independent
classical records. -/
def parallel (f : Instrument a b) (g : Instrument c d) : Instrument (a * c) (b * d) where
  Record := f.Record × g.Record
  scalar := f.scalar * g.scalar
  normalized := normalized_mul f.normalized g.normalized
  unit i z := (f.unit i.1 z ⊗ₖ g.unit i.2 z).submatrix
    (Board.split b d z) (Board.split a c z)
  iso i z := ((f.iso i.1 z).kronecker _ _ (g.iso i.2 z)).reindex _
    (Board.split b d z).symm (Board.split a c z).symm

/-- Sequential evaluation retains both classical records. -/
def seq (f : Instrument a b) (g : Instrument b c) : Instrument a c where
  Record := f.Record × g.Record
  scalar := f.scalar * g.scalar
  normalized := normalized_mul f.normalized g.normalized
  unit i z := g.unit i.2 z * f.unit i.1 z
  iso i z := (g.iso i.2 z).mul _ _ (f.iso i.1 z)

end Instrument

/-- Evaluate each schedule without case analysis on the sector in
the choice of measurement record or its normalisation. -/
def Program.eval : {a b : Shape V Z} → {r : Price E} → Program L a b r → Instrument a b
  | _, _, _, .idle _ => .idle _
  | _, _, _, .send e m => .send (L.edge e).1 (L.edge e).2 (m ∘ L.flag e)
  | _, _, _, .trade e C => .trade Z (L.edge e) C
  | _, _, _, .loop h b => .loop h b
  | _, _, _, .parallel f g => .parallel f.eval g.eval
  | _, _, _, .seq f g => .seq f.eval g.eval

namespace Instrument

variable [Fintype Z] [DecidableEq Z] (f : Instrument a b)

/-- Coherently assemble all sectors. No sector measurement is made. -/
def joint (i : f.Record) : Matrix (Σ z, Board b z) (Σ z, Board a z) ℂ :=
  blockDiagonal' (f.unit i)

theorem joint_isometry (i : f.Record) : (f.joint i).IsIsometry := by
  unfold joint IsIsometry
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
  have hu (z : Z) : (f.unit i z)ᴴ * f.unit i z = 1 := f.iso i z
  simp_rw [hu]
  exact blockDiagonal'_one

/-- Each outcome has the same probability, also for a superposition
of different input dimensions. -/
theorem joint_tp : Kraus.IsTP (fun i ↦ f.scalar • f.joint i) := by
  unfold Kraus.IsTP
  have hi (i : f.Record) : (f.joint i)ᴴ * f.joint i = 1 := f.joint_isometry i
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hi, smul_smul]
  rw [← sum_smul, sum_const, card_univ, nsmul_eq_mul,
    mul_comm f.scalar (star f.scalar), f.normalized, one_smul]

end Instrument
end QuantumCircuit.Coherent
