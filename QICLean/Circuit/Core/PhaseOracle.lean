/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.QueryReuse
import QICLean.Algebra.Unitary.MatrixCoordinateInclusion
import QICLean.Analysis.Isometry.FramePerturbation

/-!
# Compiling phase queries to bit queries

The first site stores the workspace. The second stores an address and a
one-qubit target, prepared in the minus state for a query and in the
plus state for a bypass. One ordinary XOR call suffices in both cases.

The final observable vanishes off the encoded output subspace.
This implements compression without postselection. A bypass arm reads
the Hermitian part of an arbitrary block by interference. The same
fixed query register selects a parity character at every workspace
address, paying the largest number of bits occurring in one character.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumCircuit

namespace Oracle

variable {ι P α : Type} [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P]
  [Fintype α] [DecidableEq α]

local notation "Str" => (ι → Bool)

/-- One cell for arbitrary fixed gates, one cell for XOR calls. -/
abbrev workspace : Geometry Bool where
  Cell := Bool
  cell
    | false => Finset.univ
    | true => {true}
  cost _ := 0

/-- A work site and a query site. -/
def wires (ι P : Type) : Bool → Type
  | false => P
  | true => ι × Bool

instance : ∀ s, Fintype (wires ι P s)
  | false => inferInstanceAs (Fintype P)
  | true => inferInstanceAs (Fintype (ι × Bool))

instance : ∀ s, DecidableEq (wires ι P s)
  | false => inferInstanceAs (DecidableEq P)
  | true => inferInstanceAs (DecidableEq (ι × Bool))

local notation "Sys" => wires ι P
local notation "Reg" => Config (wires ι P)
local notation "Op" => Matrix Reg Reg ℂ
local notation "Gates" => GateSum KrausGate (Oracle (ι × Bool))
local notation "Circ" => Circuit workspace Gates Sys Sys

private def unpack : Reg ≃ P × ι × Bool where
  toFun x := (x false, x true)
  invFun z s := Bool.rec (motive := wires ι P) z.1 z.2 s
  left_inv x := by funext s; cases s <;> rfl
  right_inv _ := rfl

private noncomputable def weight : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private theorem weight_norm : star weight * weight + star weight * weight = 1 := by
  have he : (↑(Real.sqrt 2) : ℂ) * ↑(Real.sqrt 2) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
  simp only [weight, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, he]
  norm_num

private noncomputable def direction (a : Option ι) (v : Bool) : ℂ :=
  if a.isSome && v then -weight else weight

omit [Fintype ι] [DecidableEq ι] in
private theorem direction_norm (a : Option ι) :
    ∑ v, star (direction a v) * direction a v = 1 := by
  cases a <;> simpa [direction, Fintype.sum_bool, ← two_mul] using weight_norm

private noncomputable def code (a : P → Option ι) (i : ι) : Matrix Reg P ℂ :=
  fun x y ↦ if (unpack x).1 = y ∧ (unpack x).2.1 = (a y).getD i then
    direction (a y) (unpack x).2.2 else 0

private theorem code_iso (a : P → Option ι) (i : ι) :
    (code a i).IsIsometry := by
  ext p q
  rw [Matrix.mul_apply, ← unpack.symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p (fun u _ hu ↦ ?_) (by simp)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single ((a p).getD i) (fun u _ hu ↦ ?_) (by simp)]
    · by_cases hp : p = q
      · subst q
        simpa [code, unpack] using direction_norm (a p)
      simp [code, unpack, hp]
    simp [code, unpack, hu]
  simp [code, unpack, hu]

private def perm (b : Str) : Equiv.Perm Reg :=
  (unpack.trans (Equiv.prodCongr (Equiv.refl P) (xorPerm b))).trans unpack.symm

private theorem perm_code (b : Str) (a : P → Option ι) (i : ι) :
    (perm (P := P) b).permMatrix ℂ * code a i = code a i * phase a b := by
  ext x y
  rw [phase, Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  obtain ⟨⟨p,j,v⟩,rfl⟩ := unpack.symm.surjective x
  by_cases hp : p = y
  · subst y
    by_cases hj : j = (a p).getD i
    · subst j
      cases h : a p with
      | none => simp [code, perm, direction, h, xorPerm]
      | some k =>
        cases h' : b k <;> cases v <;> simp [code, perm, direction, h, xorPerm, h']
    simp [code, perm, xorPerm, hj]
  simp [code, perm, hp]

private abbrev evalBit (b : Str) : Interpretation (S := Bool) Gates :=
  KrausGate.ev.sum (Oracle.ev (bitQuery b))

private def cell (d : Bool) (g : Gates (workspace.cell d) Sys Sys) : Circ :=
  Circuit.ofLayer (Layer.single (Γ := workspace) d g)

private theorem cell_count (d : Bool) (g : Gates (workspace.cell d) Sys Sys) :
    (cell d g).queryCount = Oracle.callCount g := by
  unfold cell Circuit.queryCount Circuit.ofLayer
  rw [Circuit.total]
  have he : (Finset.univ.sup fun _ : (Layer.single (Γ := workspace) d g).Index ↦ 0) =
      (0 : ℕ) := Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)
  simp only [Circuit.total_done, he, add_zero, Layer.cellCost]
  let : Unique (Layer.single (Γ := workspace) d g).cells :=
    ⟨⟨⟨d, Finset.mem_singleton_self d⟩⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.property)⟩
  rw [Fintype.sum_unique]
  rfl

private theorem cell_map (d : Bool) (g : Gates (workspace.cell d) Sys Sys)
    (z : GateFamily.Outcome g) (hz : ∀ i, i = z)
    (b : Str) (ρ : Op) :
    (cell d g).map (evalBit b) ρ =
      place (workspace.cell d) (evalBit b g z) * ρ *
        (place (workspace.cell d) (evalBit b g z))ᴴ := by
  let e : (Layer.single (Γ := workspace) d g).Index ≃ GateFamily.Outcome g :=
    ⟨fun i ↦ i.1 ⟨d,Finset.mem_singleton_self _⟩,
      fun k ↦ (fun ⟨_, h⟩ ↦ cast (by cases Finset.mem_singleton.mp h; rfl) k, fun _ ↦ ()),
      fun _ ↦ Prod.ext (funext fun ⟨_, h⟩ ↦ by cases Finset.mem_singleton.mp h; rfl) rfl,
      fun _ ↦ rfl⟩
  let : Subsingleton (Layer.single (Γ := workspace) d g).Index :=
    ⟨fun i j ↦ e.injective ((hz _).trans (hz _).symm)⟩
  rw [cell, Circuit.map_ofLayer, KrausFamily.map_apply]
  change (∑ i, (Layer.single (Γ := workspace) d g).kraus (evalBit b) i * ρ *
    ((Layer.single (Γ := workspace) d g).kraus (evalBit b) i)ᴴ) = _
  rw [Fintype.sum_subsingleton _ (e.symm z), Layer.kraus_single]
  rfl

private theorem known (A : Op) :
    ∃ c : Circ, c.queryCount = 0 ∧ ∀ b ρ, c.map (evalBit b) ρ = A * ρ * Aᴴ := by
  let e : RegionConfig Sys (workspace.cell false) → Reg :=
    fun x s ↦ x ⟨s,Finset.mem_univ _⟩
  let g : Gates (workspace.cell false) Sys Sys := .inl (.single (A.submatrix e e))
  refine ⟨cell false g, cell_count _ _, fun b ρ ↦ ?_⟩
  have he : place (workspace.cell false) (evalBit b g ()) = A := by
    ext x y
    rw [place_apply, ite_eq_left (by simp)]
    rfl
  rw [cell_map false g () (fun i ↦ Subsingleton.elim (α := Unit) i ()) b ρ, he]

private theorem ask :
    ∃ c : Circ, c.queryCount = 1 ∧ ∀ b ρ,
      c.map (evalBit b) ρ =
        (perm (P := P) b).permMatrix ℂ * ρ * ((perm (P := P) b).permMatrix ℂ)ᴴ := by
  let g : Gates (workspace.cell true) Sys Sys := .inr (.call (Layer.singletonEquiv Sys true).symm)
  refine ⟨cell true g, cell_count _ _, fun b ρ ↦ ?_⟩
  have he : place (workspace.cell true) (evalBit b g ()) =
      (perm (P := P) b).permMatrix ℂ := by
    ext x y
    rw [place_apply]
    have hb (x y : ι × Bool) :
        bitQuery b x y = if xorPerm b x = y then 1 else 0 := by
      simp [bitQuery, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    rw [show evalBit b g () (fun v ↦ x v) (fun v ↦ y v) =
      bitQuery b (x true) (y true) from rfl, hb (x true) (y true)]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    have hp : perm b x = y ↔ x false = y false ∧ xorPerm b (x true) = y true := by
      rw [← unpack.injective.eq_iff, Prod.ext_iff]
      rfl
    simp only [Finset.mem_singleton, Bool.forall_bool, Bool.false_eq_true, not_false_eq_true,
      forall_true_left, not_true_eq_false, IsEmpty.forall_iff, and_true]
    rw [← ite_and]
    split <;> split <;> first | rfl | tauto
  rw [cell_map true g () (fun i ↦ Subsingleton.elim (α := Unit) i ()) b ρ, he]

omit [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] in
private theorem comp_count (c d : Circ) :
    (c.comp d).queryCount ≤ c.queryCount + d.queryCount :=
  Circuit.total_comp _ _ _

private theorem compile_aux {a : P → Option ι} {n : ℕ} {W : Str → Matrix P P ℂ}
    (h : PhaseWord a n W) (i : ι) :
    ∃ c : Circ, c.queryCount ≤ n ∧ ∀ b, ∃ V ∈ unitary (Matrix Reg Reg ℂ),
      V * code a i = code a i * W b ∧ ∀ ρ, c.map (evalBit b) ρ = V * ρ * Vᴴ := by
  induction h with
  | nil =>
    refine ⟨Circuit.done _, le_rfl, fun b ↦ ⟨1, one_mem _, ?_, fun ρ ↦ ?_⟩⟩
    · rw [Matrix.one_mul, Matrix.mul_one]
    rw [Circuit.map_done, LinearMap.id_apply, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  | @step n W _ S hS ih =>
    obtain ⟨c,hc,hv⟩ := ih
    obtain ⟨d,hd,hd'⟩ := ask (ι := ι) (P := P)
    have he : (code a i * S)ᴴ * (code a i * S) = (code a i)ᴴ * code a i := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (code a i)ᴴ,
        show (code a i)ᴴ * code a i = 1 from code_iso _ _, Matrix.one_mul]
      exact hS.1
    obtain ⟨T,hT⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq _ _ he
    obtain ⟨z,hz,hz'⟩ := known T.val
    refine ⟨(c.comp d).comp z, ?_, fun b ↦ ?_⟩
    · have hm := comp_count c d
      have hm' := comp_count (c.comp d) z
      omega
    obtain ⟨V,hV,hV',hm⟩ := hv b
    let X := (perm (P := P) b).permMatrix ℂ
    have hx : X ∈ unitary _ := Equiv.Perm.permMatrix_mem_unitaryGroup _
    refine ⟨T.val * (X * V), mul_mem T.property (mul_mem hx hV), ?_, fun ρ ↦ ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hV', ← Matrix.mul_assoc X, perm_code,
        ← Matrix.mul_assoc T.val, ← Matrix.mul_assoc T.val, ← hT]
      simp only [Matrix.mul_assoc]
    rw [Circuit.map_comp, LinearMap.comp_apply, Circuit.map_comp, LinearMap.comp_apply,
      hz', hd', hm]
    simp only [X, conjTranspose_mul, Matrix.mul_assoc]

/-- A phase word including bypass labels can be run in the XOR circuit
model at unit cost per call, with exact unitary semantics on the whole
register and the indicated action on the code subspace. -/
theorem PhaseWord.compile [Nonempty ι] {a : P → Option ι} {n : ℕ}
    {W : Str → Matrix P P ℂ} (h : PhaseWord a n W) :
    ∃ (B : Matrix Reg P ℂ) (c : Circ), B.IsIsometry ∧ c.queryCount ≤ n ∧
      ∀ b, ∃ V ∈ _root_.unitary (Matrix Reg Reg ℂ), V * B = B * W b ∧
        ∀ ρ, c.map (KrausGate.ev.sum (Oracle.ev (bitQuery b))) ρ = V * ρ * Vᴴ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨c,hc,hc'⟩ := compile_aux h i
  exact ⟨_, c, code_iso a i, hc, hc'⟩

omit [DecidableEq α] [Fintype α] [DecidableEq P] in
/-- Lifting the encoding spaces along an isometric intertwiner leaves
the compressed transformation unchanged. -/
theorem intertwine_block {β γ : Type} [Fintype β] [DecidableEq β]
    {B : Matrix P β ℂ} {V : Matrix P P ℂ} {F : Matrix β β ℂ}
    (hb : B.IsIsometry) (he : V * B = B * F) (J : Matrix β α ℂ) (K : Matrix β γ ℂ) :
    (B * K)ᴴ * V * (B * J) = Kᴴ * F * J := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, he,
    ← Matrix.mul_assoc _ _ J, ← Matrix.mul_assoc _ B, Matrix.mul_assoc Kᴴ Bᴴ B,
    show Bᴴ * B = 1 from hb]
  simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- A block between isometries is a contraction. -/
theorem block_norm {V : Matrix P P ℂ} {J K : Matrix P α ℂ}
    (hv : V ∈ unitary _) (hj : J.IsIsometry) (hk : K.IsIsometry) :
    ‖Kᴴ * V * J‖ ≤ 1 := by
  refine l2_opNorm_mul_le_one _ _ (l2_opNorm_mul_le_one _ _ ?_ ?_)
    (l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hj)
  · rw [l2_opNorm_conjTranspose]
    exact l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hk
  exact l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hv.1

local notation "Wide" => wires ι ((α ⊕ α) ⊕ ι × (α × Str))

set_option synthInstance.maxSize 256 in
/-- A simultaneous block encoding in the XOR model. Only the private
factor in the workspace can depend on the number of possible input strings. -/
theorem Witness.block_encoding [Nonempty ι] {U : Str → Matrix α α ℂ} {C : ℝ}
    (h : Witness (changeOf U) C) (n : ℕ) (hn : 0 < n) :
    ∃ (J K : Matrix (Config Wide) α ℂ) (c : Circuit workspace Gates Wide Wide),
      J.IsIsometry ∧ K.IsIsometry ∧ c.queryCount ≤ n ∧
      ∀ b, ∃ V ∈ unitary (Matrix (Config Wide) (Config Wide) ℂ),
        ‖Kᴴ * V * J - U b‖ ≤ 2 * C / (n + C) ∧
        ∀ ρ, c.map (KrausGate.ev.sum (Oracle.ev (bitQuery b))) ρ = V * ρ * Vᴴ := by
  obtain ⟨S,hS⟩ := h.transducer
  obtain ⟨a,J,K,W,hj,hk,hW,he⟩ := hS.reuse n hn
  obtain ⟨B,c,hb,hc,hv⟩ := hW.compile
  refine ⟨_, _, c, IsIsometry.mul _ _ hb hj, IsIsometry.mul _ _ hb hk, hc, fun b ↦ ?_⟩
  obtain ⟨V,hV,hV',hm⟩ := hv b
  refine ⟨V,hV,?_,hm⟩
  rw [intertwine_block hb hV']
  exact he b

end Oracle

/-- Existence of an XOR-query circuit with a bounded Hermitian output
observable, a fixed initial density matrix, and unitary action on the full
space. Q bounds worst-case calls. The error is uniform over input strings. -/
def QueryUpperBound {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℂ) (Q δ : ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (Γ : Geometry S)
    (Z : S → Type) (_ : ∀ s, Fintype (Z s)) (_ : ∀ s, DecidableEq (Z s))
    (c : Circuit Γ (GateSum KrausGate (Oracle (ι × Bool))) Z Z)
    (ρ A : Matrix (Config Z) (Config Z) ℂ),
    (c.queryCount : ℝ) ≤ Q ∧ ρ.PosSemidef ∧ ρ.trace = 1 ∧ A.IsHermitian ∧ ‖A‖ ≤ 1 ∧
    ∀ b, ∃ V ∈ unitary (Matrix (Config Z) (Config Z) ℂ),
      (∀ σ, c.map (KrausGate.ev.sum (Oracle.ev (Oracle.bitQuery b))) σ = V * σ * Vᴴ) ∧
      ‖(V * ρ * Vᴴ * A).trace - f b‖ ≤ δ

open Oracle

variable {ι α P : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype P] [DecidableEq P] {f g : (ι → Bool) → ℂ} {Q R δ ε : ℝ}

/-- Cost monotonicity and the triangle inequality for the output mean. -/
theorem QueryUpperBound.approx (h : QueryUpperBound f Q δ)
    (hq : Q ≤ R) (he : ∀ b, δ + ‖f b - g b‖ ≤ ε) : QueryUpperBound g R ε := by
  obtain ⟨S,_,_,Γ,Z,_,_,c,ρ,A,hc,hρ,h₁,ha,hA,hv⟩ := h
  refine ⟨S,_,_,Γ,Z,_,_,c,ρ,A,hc.trans hq,hρ,h₁,ha,hA,fun b ↦ ?_⟩
  obtain ⟨V,hV,hm,he'⟩ := hv b
  exact ⟨V,hV,hm,(norm_sub_le_norm_sub_add_norm_sub _ (f b) _).trans
    ((add_le_add_left he' _).trans (he b))⟩

/-- For uniform error below one the two bounds can be compared directly. -/
theorem QueryLowerBound.le {n : ℕ} (hl : QueryLowerBound f n)
    (hu : QueryUpperBound f Q δ) (hδ : δ < 1) : (n : ℝ) ≤ Q := by
  obtain ⟨S,_,_,Γ,Z,_,_,c,ρ,A,hc,_,_,_,_,hv⟩ := hu
  have hn : n ≤ c.queryCount := by
    apply (hl c KrausGate.ev ρ (fun _ ↦ A) bitQuery_linear).1
    intro b
    obtain ⟨V,_,hm,he⟩ := hv b
    simpa only [Circuit.readoutMean, Circuit.sum_branchMean, hm] using he.trans_lt hδ
  exact (Nat.cast_le.mpr hn).trans hc

/-- Exact queries for the records of a bounded readout. -/
theorem Readout.query {D : Finset ι} (h : Readout D f) :
    QueryUpperBound f D.card 0 := by
  obtain ⟨hc,hρ,h₁,ha,hA,he⟩ := h.parallel
  refine ⟨↥D,_,_,Geometry.sites _,registers D,_,_,Oracle.parallel D,_,_,?_,hρ,h₁,ha,hA,fun b ↦ ?_⟩
  · exact_mod_cast hc.le
  refine ⟨(parallelPerm D b).permMatrix ℂ,Equiv.Perm.permMatrix_mem_unitaryGroup _,
    parallel_map D b,?_⟩
  rw [← parallel_map, he, sub_self, norm_zero]

omit [DecidableEq α] [DecidableEq P] in
private theorem trace_code {β : Type} [Fintype β] (V : Matrix P P ℂ) (J : Matrix P α ℂ)
    (K : Matrix P β ℂ) (ρ : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (V * (J * ρ * Jᴴ) * Vᴴ * (K * B * Kᴴ)).trace =
      (ρ * ((Kᴴ * V * J)ᴴ * B * (Kᴴ * V * J))).trace := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [trace_mul_comm V, Matrix.mul_assoc, trace_mul_comm J]
  simp only [Matrix.mul_assoc]

private theorem trace_dist {V U ρ B : Matrix α α ℂ}
    (hv : ‖V‖ ≤ 1) (hu : U ∈ unitary _) (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1)
    (hB : ‖B‖ ≤ 1) :
    ‖(ρ * (Vᴴ * B * V)).trace - (ρ * (Uᴴ * B * U)).trace‖ ≤ 2 * ‖V - U‖ := by
  have he : Vᴴ * B * V - Uᴴ * B * U = Vᴴ * B * (V - U) + (V - U)ᴴ * (B * U) := by
    rw [Matrix.mul_sub, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_assoc Vᴴ,
      Matrix.mul_assoc Uᴴ, Matrix.mul_assoc Vᴴ B U]
    abel
  have hl : ‖Vᴴ * B‖ ≤ 1 := l2_opNorm_mul_le_one _ _ (by rwa [l2_opNorm_conjTranspose]) hB
  have hr : ‖B * U‖ ≤ 1 := by rwa [CStarRing.norm_mul_mem_unitary _ hu]
  rw [← trace_sub, ← Matrix.mul_sub, he, two_mul]
  refine (hρ.norm_trace_mul_le _).trans ?_
  rw [h₁, Complex.one_re, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hl)
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hr).trans
    (l2_opNorm_conjTranspose _).le)

private theorem block_trace {V : Matrix P P ℂ} {U ρ B : Matrix α α ℂ}
    {J K : Matrix P α ℂ} (hv : V ∈ unitary _) (hu : U ∈ unitary _)
    (hj : J.IsIsometry) (hk : K.IsIsometry) (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1)
    (hB : ‖B‖ ≤ 1) :
    ‖(V * (J * ρ * Jᴴ) * Vᴴ * (K * B * Kᴴ)).trace - (ρ * (Uᴴ * B * U)).trace‖ ≤
      2 * ‖Kᴴ * V * J - U‖ := by
  rw [trace_code]
  exact trace_dist (block_norm hv hj hk) hu hρ h₁ hB

private theorem encode {β : Type} [Fintype β] [DecidableEq β] {ρ : Matrix α α ℂ}
    {B : Matrix β β ℂ} {J : Matrix P α ℂ} {K : Matrix P β ℂ}
    (hj : J.IsIsometry) (hk : K.IsIsometry) (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1)
    (hb : B.IsHermitian) (hB : ‖B‖ ≤ 1) :
    (J * ρ * Jᴴ).PosSemidef ∧ (J * ρ * Jᴴ).trace = 1 ∧
      (K * B * Kᴴ).IsHermitian ∧ ‖K * B * Kᴴ‖ ≤ 1 := by
  refine ⟨hρ.mul_mul_conjTranspose_same J, ?_, ?_, ?_⟩
  · rw [trace_mul_cycle, show Jᴴ * J = 1 from hj, Matrix.one_mul, h₁]
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hb.eq, Matrix.mul_assoc]
  have hn := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hk
  exact l2_opNorm_mul_le_one _ _ (l2_opNorm_mul_le_one _ _ hn hB)
    (by rwa [l2_opNorm_conjTranspose])

set_option synthInstance.maxSize 256 in
/-- **From a witness to a measured circuit.** The unknown bits enter only
through calls to the ordinary XOR oracle. Mixed inputs are allowed. -/
theorem Oracle.Witness.query [Nonempty ι] {U : (ι → Bool) → Matrix α α ℂ} {C : ℝ}
    (h : Witness (changeOf U) C) (n : ℕ) (hn : 0 < n) {ρ B : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) (hb : B.IsHermitian) (hB : ‖B‖ ≤ 1) :
    QueryUpperBound (fun b ↦ (ρ * ((U b)ᴴ * B * U b)).trace) n (4 * C / (n + C)) := by
  obtain ⟨_,hs⟩ := h.transducer
  obtain ⟨J,K,c,hj,hk,hc,hv⟩ := h.block_encoding n hn
  obtain ⟨hρ',h₁',hb',hB'⟩ := encode hj hk hρ h₁ hb hB
  refine ⟨Bool,_,_,workspace,_,_,_,c,_,_,Nat.cast_le.mpr hc,hρ',h₁',hb',hB',fun b ↦ ?_⟩
  obtain ⟨V,hV,he,hm⟩ := hv b
  refine ⟨V,hV,hm,(block_trace hV (hs.unitary b) hj hk hρ h₁ hB).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans (by ring_nf; exact le_rfl)

namespace Oracle

variable {a : P → Option ι} {n k : ℕ} {W F : (ι → Bool) → Matrix P P ℂ}

omit [Fintype ι] [DecidableEq ι] in
/-- Use a second word on the same register. -/
theorem PhaseWord.then_word (h : PhaseWord a n W) (g : PhaseWord a k F) :
    PhaseWord a (n + k) (fun b ↦ F b * W b) := by
  induction g with
  | nil => simpa
  | step _ hS ih =>
    simp only [Matrix.mul_assoc, ← Nat.add_assoc]
    simpa only [Matrix.mul_assoc] using ih.step hS

omit [Fintype ι] [DecidableEq ι] in
/-- Absorb a final known unitary into the last step of a nonempty word. -/
theorem PhaseWord.post (h : PhaseWord a n W) (hn : 0 < n)
    {S : Matrix P P ℂ} (hs : S ∈ _root_.unitary _) :
    PhaseWord a n (fun b ↦ S * W b) := by
  cases h with
  | nil => omega
  | step h hT => simpa only [Matrix.mul_assoc] using h.step (mul_mem hs hT)

omit [Fintype ι] [DecidableEq ι] [Fintype P] [Fintype α] in
private theorem phase_bypass (a : P → Option ι) (b : ι → Bool) :
    phase (Sum.elim a (fun _ : α ↦ none)) b =
      fromBlocks (phase a b) 0 0 1 := by
  ext i j
  cases i <;> cases j <;> simp [phase, diagonal_apply, Matrix.one_apply]
  split <;> rfl

omit [DecidableEq P] in
private theorem bypass_iso {β : Type} [DecidableEq β]
    {J : Matrix P β ℂ} (h : J.IsIsometry) :
    (fromBlocks J 0 0 (1 : Matrix α α ℂ)).IsIsometry := by
  simp [IsIsometry, fromBlocks_conjTranspose, fromBlocks_multiply, show Jᴴ * J = 1 from h]

omit [Fintype ι] [DecidableEq ι] in
/-- Direct sum with a reference register leaves the call count unchanged. -/
theorem PhaseWord.bypass (h : PhaseWord a n W) (α : Type) [Fintype α] [DecidableEq α] :
    PhaseWord (Sum.elim a (fun _ : α ↦ none)) n (fun b ↦ fromBlocks (W b) 0 0 1) := by
  induction h with
  | nil =>
    simp only [fromBlocks_one]
    exact .nil
  | @step n W h S hs ih =>
    have hs' : fromBlocks S 0 0 (1 : Matrix α α ℂ) ∈ _root_.unitary _ := by
      refine ⟨bypass_iso (J := S) hs.1, ?_⟩
      simp [Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
        show S * Sᴴ = 1 from hs.2]
    simpa only [phase_bypass, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, zero_add, add_zero] using ih.step hs'

/-- Measure any block of a word with a bounded observable. The input
and output isometries can have different domains. -/
theorem PhaseWord.measured [Nonempty ι] {β : Type} [Fintype β] [DecidableEq β]
    (h : PhaseWord a n W) {ρ : Matrix α α ℂ} {B : Matrix β β ℂ}
    {J : Matrix P α ℂ} {K : Matrix P β ℂ} (hj : J.IsIsometry) (hk : K.IsIsometry)
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) (hb : B.IsHermitian) (hB : ‖B‖ ≤ 1) :
    QueryUpperBound (fun b ↦ (ρ * ((Kᴴ * W b * J)ᴴ * B * (Kᴴ * W b * J))).trace) n 0 := by
  obtain ⟨R,c,hr,hc,hv⟩ := h.compile
  obtain ⟨hρ',h₁',hb',hB'⟩ := encode (IsIsometry.mul _ _ hr hj)
    (IsIsometry.mul _ _ hr hk) hρ h₁ hb hB
  refine ⟨Bool,_,_,workspace,_,_,_,c,_,_,Nat.cast_le.mpr hc,hρ',h₁',hb',hB',fun b ↦ ?_⟩
  obtain ⟨V,hV,hv',hm⟩ := hv b
  exact ⟨V,hV,hm,by rw [trace_code, intertwine_block hr hv', sub_self, norm_zero]⟩

/-- A simultaneous approximation by a block of a word of n calls.
Both encoding maps are independent of the string. -/
def BlockQuery (T : (ι → Bool) → Matrix α α ℂ) (n : ℕ) (δ : ℝ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (a : P → Option ι)
    (W : (ι → Bool) → Matrix P P ℂ) (J K : Matrix P α ℂ),
    J.IsIsometry ∧ K.IsIsometry ∧ PhaseWord a n W ∧ ∀ b, ‖Kᴴ * W b * J - T b‖ ≤ δ

/-- A block approximating a unitary gives a circuit for any bounded
observable with at most twice the error and the same query count. -/
theorem BlockQuery.observed [Nonempty ι] {T : (ι → Bool) → Matrix α α ℂ}
    (h : BlockQuery T n δ) (hu : ∀ b, T b ∈ unitary _) {ρ B : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) (hb : B.IsHermitian) (hB : ‖B‖ ≤ 1) :
    QueryUpperBound (fun b ↦ (ρ * ((T b)ᴴ * B * T b)).trace) n (2 * δ) := by
  obtain ⟨P, _, _, a, W, J, K, hj, hk, hw, he⟩ := h
  refine (hw.measured hj hk hρ h₁ hb hB).approx le_rfl fun b ↦ ?_
  rw [zero_add]
  exact (trace_dist (block_norm (hw.unitary b) hj hk) (hu b) hρ h₁ hB).trans
    (mul_le_mul_of_nonneg_left (he b) (by norm_num))

private noncomputable def plus (J : Matrix P α ℂ) : Matrix (P ⊕ α) α ℂ :=
  weight • fromRows J 1

omit [DecidableEq P] in
private theorem plus_iso {J : Matrix P α ℂ} (hj : J.IsIsometry) : (plus J).IsIsometry := by
  rw [IsIsometry, plus, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    show Jᴴ * J = 1 from hj, conjTranspose_one, Matrix.one_mul, smul_smul, smul_add,
    ← add_smul, weight_norm, one_smul]

private noncomputable def exchange (α : Type) [DecidableEq α] :
    Matrix (α ⊕ α) (α ⊕ α) ℂ := fromBlocks 0 1 1 0

private theorem exchange_spec :
    (exchange α).IsHermitian ∧ ‖exchange α‖ ≤ 1 := by
  have hh : (exchange α).IsHermitian := by
    simp [IsHermitian, exchange, fromBlocks_conjTranspose]
  refine ⟨hh, l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one ?_⟩
  rw [hh.eq]
  simp [exchange, fromBlocks_multiply]

omit [DecidableEq P] in
private theorem exchange_block (V : Matrix P P ℂ) (J K : Matrix P α ℂ) :
    let F : Matrix (α ⊕ α) α ℂ := (fromBlocks K 0 0 (1 : Matrix α α ℂ))ᴴ *
      fromBlocks V 0 0 (1 : Matrix α α ℂ) * plus J
    let L := Kᴴ * V * J
    Fᴴ * exchange α * F = (2 : ℂ)⁻¹ • (L + Lᴴ) := by
  dsimp only
  have hw : star weight * weight = (2 : ℂ)⁻¹ := by
    have ha := weight_norm
    rw [← two_mul] at ha
    exact eq_inv_of_mul_eq_one_right ha
  have he : (fromBlocks K 0 0 (1 : Matrix α α ℂ))ᴴ *
      fromBlocks V 0 0 (1 : Matrix α α ℂ) * plus J =
      weight • (fromRows (Kᴴ * V * J) 1) := by
    simp [plus, Matrix.mul_smul, fromBlocks_conjTranspose, fromBlocks_multiply,
      fromBlocks_mul_fromRows]
  rw [he, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hw, Matrix.mul_assoc, exchange, fromBlocks_mul_fromRows,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp [add_comm]

/-- Interfere the computed and reference arms. The exact mean is the
Hermitian part of the compressed map against the initial density. -/
theorem PhaseWord.interference [Nonempty ι] (h : PhaseWord a n W)
    {J K : Matrix P α ℂ} (hj : J.IsIsometry) (hk : K.IsIsometry)
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) :
    QueryUpperBound (fun b ↦
      (ρ * ((2 : ℂ)⁻¹ • ((Kᴴ * W b * J) + (Kᴴ * W b * J)ᴴ))).trace) n 0 := by
  have hm := (h.bypass α).measured (plus_iso hj) (bypass_iso (α := α) hk)
    hρ h₁ exchange_spec.1 exchange_spec.2
  simpa only [exchange_block] using hm

/-- Coherent selection of a parity character at each basis vector. -/
def parityGate (I : P → Finset ι) (b : ι → Bool) : Matrix P P ℂ :=
  diagonal (fun p ↦ parityOn (I p) b)

private def address (a : P → Option ι) : Matrix (P × Option ι) P ℂ :=
  coordinateInclusion ⟨fun p ↦ (p,a p), fun _ _ e ↦ congrArg Prod.fst e⟩

private theorem address_iso (a : P → Option ι) : (address a).IsIsometry :=
  coordinateInclusion_isometry _

private theorem phase_address (a : P → Option ι) (b : ι → Bool) :
    phase Prod.snd b * address a = address a * phase a b := by
  ext x p
  rw [phase, phase, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [show address a x p = if x = (p,a p) then 1 else 0 from rfl]
  by_cases hx : x = (p,a p)
  · subst x
    simp
  simp [hx]

omit [Fintype ι] [DecidableEq ι] in
private theorem split_set (I : Finset ι) (hi : I.card ≤ n + 1) :
    ∃ (i : Option ι) (R : Finset ι), R.card ≤ n ∧ ∀ b : ι → Bool,
      (if i.any b then (-1 : ℂ) else 1) * parityOn R b = parityOn I b := by
  classical
  rcases I.eq_empty_or_nonempty with h | ⟨i,hi'⟩
  · exact ⟨none,I,by simp [h],fun b ↦ by simp⟩
  refine ⟨some i,I.erase i,by rw [Finset.card_erase_of_mem hi']; omega,fun b ↦ ?_⟩
  exact Finset.mul_prod_erase _ (fun i ↦ if b i then (-1 : ℂ) else 1) hi'

omit [Fintype ι] [Fintype P] [DecidableEq ι] in
private theorem parityGate_empty (I : P → Finset ι) (hi : ∀ p, (I p).card ≤ 0)
    (b : ι → Bool) : parityGate I b = 1 := by
  have he (p : P) : I p = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hi p))
  simp [parityGate, he, parityOn, diagonal_one]

omit [Fintype ι] [DecidableEq ι] in
private theorem parityGate_step (I : P → Finset ι) (hi : ∀ p, (I p).card ≤ n + 1) :
    ∃ (a : P → Option ι) (R : P → Finset ι), (∀ p, (R p).card ≤ n) ∧
      ∀ b, phase a b * parityGate R b = parityGate I b := by
  choose a R hr he using fun p ↦ split_set (I p) (hi p)
  refine ⟨a,R,hr,fun b ↦ ?_⟩
  rw [phase, parityGate, parityGate, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i ↦ he i b)

local notation "Label" => (P × Option ι)
local notation "Embed" => Matrix Label P ℂ

private theorem select_end {I : P → Finset ι} (hi : ∀ p, (I p).card ≤ n)
    {J : Embed} (hj : J.IsIsometry) {Y : (ι → Bool) → Matrix Label Label ℂ}
    (hw : PhaseWord Prod.snd n Y) (hY : ∀ b, Y b * J = J * parityGate I b)
    (K : Embed) (hk : K.IsIsometry) :
    ∃ (L : Embed) (Z : (ι → Bool) → Matrix Label Label ℂ), L.IsIsometry ∧
      PhaseWord Prod.snd n Z ∧ ∀ b, Z b * L = K * parityGate I b := by
  by_cases hn : 0 < n
  · obtain ⟨S,hS⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq K J
      ((show Kᴴ * K = 1 from hk).trans (show Jᴴ * J = 1 from hj).symm)
    refine ⟨J,_,hj,hw.post hn S.property,fun b ↦ ?_⟩
    rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, ← hS]
  obtain rfl := Nat.eq_zero_of_not_pos hn
  refine ⟨K,_,hk,.nil,fun b ↦ ?_⟩
  rw [parityGate_empty I hi, Matrix.mul_one, Matrix.one_mul]

/-- Select parities in superposition with a single fixed address
register. Every row may involve a different subset of at most n bits.
The extra register returns to its initial encoding. -/
theorem parity_select (I : P → Finset ι) (hi : ∀ p, (I p).card ≤ n) :
    ∃ (J : Embed) (Y : (ι → Bool) → Matrix Label Label ℂ), J.IsIsometry ∧
      PhaseWord Prod.snd n Y ∧ ∀ b, Y b * J = J * parityGate I b := by
  induction n generalizing I with
  | zero =>
    refine ⟨_,_,address_iso (fun _ ↦ none),.nil,fun b ↦ ?_⟩
    rw [parityGate_empty I hi, Matrix.mul_one, Matrix.one_mul]
  | succ n ih =>
    obtain ⟨a,R,hr,he⟩ := parityGate_step I hi
    obtain ⟨J,Y,hj,hy,hY⟩ := ih R hr
    obtain ⟨L,W,hl,hw,hW⟩ := select_end hr hj hy hY _ (address_iso a)
    obtain ⟨S,hS⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq L (address a)
      ((show Lᴴ * L = 1 from hl).trans (show (address a)ᴴ * address a = 1 from address_iso a).symm)
    refine ⟨L,_,hl,hw.step S.property,fun b ↦ ?_⟩
    rw [Matrix.mul_assoc, hW, ← Matrix.mul_assoc, Matrix.mul_assoc _ (phase _ _),
      phase_address, ← Matrix.mul_assoc, ← hS, Matrix.mul_assoc, he]

end Oracle

end QuantumCircuit
