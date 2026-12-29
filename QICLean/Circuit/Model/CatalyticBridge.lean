/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Repeater.ReturnedArms
public import QICLean.Circuit.Model.Bridge
import QICLean.Circuit.Core.Coarsen
import QICLean.Channel.KrausMap.KrausFamilyComp

/-!
# A two-relay obstruction stable under borrowed EPR pairs

A protocol receives an arbitrary extra maximally entangled pair on
each of the six unordered pairs of parties. It is tested against a
terminal pair together with the return of all six pairs. The bound
on the joint overlap is independent of the borrowed dimensions.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.TwoRelay

open Matrix ManyBody QuantumInfo QuantumInfo.Repeater Borrowed Finset
open scoped Matrix Kronecker ComplexOrder

/-- Dimensions of borrowed maximally entangled pairs. A pair of
dimension one represents an unused link. -/
structure Loan where
  a : ℕ+
  b : ℕ+
  c : ℕ+
  d : ℕ+
  direct : ℕ+
  bridge : ℕ+

/-- Unassisted link dimensions and the additional shared pairs.
The first relay has the arms `m,l`, the second has `n,h`. -/
structure Experiment where
  m : ℕ+
  n : ℕ+
  l : ℕ+
  h : ℕ+
  r : ℕ+
  balanced : m.val * n.val = l.val * h.val
  extra : Loan

namespace Experiment

variable (p : Experiment)

/-- Full target dimension. -/
abbrev D := p.m.val * p.n.val

/-- The two factors by which the reshaped relay dimensions grow. -/
abbrev left := p.extra.a.val * p.extra.c.val * p.extra.direct.val
abbrev right := p.extra.b.val * p.extra.d.val
abbrev size := p.D * p.left * p.right
abbrev center := p.r.val * p.extra.bridge.val

abbrev Z := Fin p.D
abbrev G := Fin p.extra.direct
abbrev F := Fin p.extra.bridge
abbrev A := Fin p.extra.a
abbrev B := Fin p.extra.b
abbrev C := Fin p.extra.c
abbrev E := Fin p.extra.d
abbrev X := Fin p.m × p.A
abbrev Y := Fin p.n × p.B
abbrev L := Fin p.l × p.C
abbrev R := Fin p.h × p.E
abbrev U := p.X × p.Y
abbrev V := p.L × p.R
abbrev H := p.A × p.B
abbrev K := p.C × p.E

local instance letters (d : ℕ+) : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩

/-- Physical input. At a relay the last factor includes both the
original bridge and the borrowed bridge pair. -/
def before : Party → Type
  | (false, false) => p.V × p.G
  | (false, true) => p.U × p.G
  | (true, false) => (p.L × p.X) × Fin p.center
  | (true, true) => (p.R × p.Y) × Fin p.center

/-- Physical outputs at the terminals and two relays. -/
def after (d : ℕ) : Party → Type
  | (false, false) => (Fin d × p.K) × p.G
  | (false, true) => (Fin d × p.H) × p.G
  | (true, false) => (p.A × p.C) × p.F
  | (true, true) => (p.B × p.E) × p.F

instance (u : Party) : Fintype (p.before u) := by
  rcases u with ⟨_ | _, _ | _⟩ <;> unfold before <;> infer_instance

instance (u : Party) : DecidableEq (p.before u) := by
  rcases u with ⟨_ | _, _ | _⟩ <;> unfold before <;> infer_instance

variable {d : ℕ}

instance (u : Party) : Fintype (p.after d u) := by
  rcases u with ⟨_ | _, _ | _⟩ <;> unfold after <;> infer_instance

/-- Arrange the physical input by party. -/
def arrange : Input p.V p.U p.G × Terminal.Pair p.center ≃ Config p.before where
  toFun z u := match u with
    | (false, false) => z.1.1.1
    | (false, true) => z.1.1.2
    | (true, false) => ((z.1.2.1.1, z.1.2.2.1), z.2.1)
    | (true, true) => ((z.1.2.1.2, z.1.2.2.2), z.2.2)
  invFun x := (((x (false, false), x (false, true)),
    ((x (true, false)).1.1, (x (true, true)).1.1),
    ((x (true, false)).1.2, (x (true, true)).1.2)),
    (x (true, false)).2, (x (true, true)).2)
  left_inv _ := rfl
  right_inv x := by funext u; rcases u with ⟨_ | _, _ | _⟩ <;> rfl

/-- Arrange the two terminal outputs and all returned arms by party. -/
def collect (d : ℕ) : Output (Fin d) p.H p.K p.G p.F ≃ Config (p.after d) where
  toFun z u := match u with
    | (false, false) => z.1.1
    | (false, true) => z.1.2
    | (true, false) => ((z.2.1.1.1, z.2.1.2.1), z.2.2.1)
    | (true, true) => ((z.2.1.1.2, z.2.1.2.2), z.2.2.2)
  invFun x := ((x (false, false), x (false, true)),
    (((x (true, false)).1.1, (x (true, true)).1.1),
    ((x (true, false)).1.2, (x (true, true)).1.2)),
    (x (true, false)).2, (x (true, true)).2)
  left_inv _ := rfl
  right_inv x := by funext u; rcases u with ⟨_ | _, _ | _⟩ <;> rfl

local instance decU : DecidableEq p.U := inferInstanceAs (DecidableEq (p.X × p.Y))
local instance decV : DecidableEq p.V := inferInstanceAs (DecidableEq (p.L × p.R))

/-- The product of the five original pairs and six borrowed pairs.
Identical endpoints are grouped in a product basis. -/
def initial : Matrix (Config p.before) (Config p.before) ℂ :=
  Bridge.insert p.arrange * density start * (Bridge.insert p.arrange)ᴴ

/-- Projector testing the terminal pair and all the returns. -/
def target (d : ℕ) : Matrix (Config (p.after d)) (Config (p.after d)) ℂ :=
  (density (finish (Z := Fin d) (H := p.H) (K := p.K) (G := p.G) (F := p.F))).submatrix
    (p.collect d).symm (p.collect d).symm

/-- The set of all outputs of finite-round protocols. -/
def released (d : ℕ) : Set (Matrix (Config (p.after d)) (Config (p.after d)) ℂ) :=
  {ρ | ∃ Φ, IsFiniteRoundLOCC Party (X := p.before) (Z := p.after d) Φ ∧ Φ p.initial = ρ}

theorem initial_state : p.initial.PosSemidef ∧ p.initial.trace = 1 := by
  constructor
  · exact (density_pos _).mul_mul_conjTranspose_same _
  rw [initial, trace_mul_comm _ (Bridge.insert p.arrange)ᴴ, ← Matrix.mul_assoc,
    Bridge.insert_isometry (Nat.mul_pos p.r.pos p.extra.bridge.pos), Matrix.one_mul,
    density_trace]

theorem target_state (hd : 0 < d) : (p.target d).PosSemidef ∧ (p.target d).trace = 1 ∧
    p.target d * p.target d = p.target d := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact ⟨(density_pos _).submatrix _, by rw [target, trace_submatrix_equiv, density_trace],
    by rw [target, submatrix_mul_equiv, density_self]⟩

private def rows : Fin p.size ≃ Row p.Z p.H p.K p.G :=
  Fintype.equivOfCardEq (by
    simp only [Row, Z, H, K, G, A, B, C, E, Fintype.card_prod, Fintype.card_fin,
      size, left, right]
    ac_rfl)

private def outgoing : Fin p.size ≃ (p.V × p.G) × p.H :=
  Fintype.equivOfCardEq (by
    simp only [V, L, R, H, G, A, B, C, E, Fintype.card_prod, Fintype.card_fin,
      size, D, left, right, p.balanced]
    ac_rfl)

private def incoming : Fin p.size ≃ (p.U × p.G) × p.K :=
  Fintype.equivOfCardEq (by
    simp only [U, X, Y, K, G, C, E, A, B, Fintype.card_prod, Fintype.card_fin,
      size, D, left, right]
    ac_rfl)

private def apart {X Y G A B : Type} :
    ((X × Y) × G) × (A × B) ≃ ((X × G) × A) × (Y × B) where
  toFun i := (((i.1.1.1, i.1.2), i.2.1), (i.1.1.2, i.2.2))
  invFun i := ((((i.1.1.1, i.2.1), i.1.1.2)), (i.1.2, i.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev locals (d : ℕ) := (u : Party) → Matrix (p.after d u) (p.before u) ℂ

private def relay (M : p.locals d) (i j : p.F) : Matrix (p.V × p.H) (p.U × p.K) ℂ :=
  of fun a b ↦ ∑ k : Fin p.center,
    M (true, false) ((a.2.1, b.2.1), i) ((a.1.1, b.1.1), k) *
    M (true, true) ((a.2.2, b.2.2), j) ((a.1.2, b.1.2), k) *
    (1 / ((p.center : ℝ).sqrt : ℂ))

private theorem branch_eq (M : p.locals d) :
    (piKronecker M).submatrix (p.collect d) (Equiv.refl _) * Bridge.insert p.arrange =
      Borrowed.branch (M (false, false)) (M (false, true)) (p.relay M) := by
  ext y x
  rw [Bridge.effective_apply]
  simp only [submatrix_apply, Equiv.refl_apply, piKronecker_apply,
    Fintype.prod_prod_type, Fintype.prod_bool, collect, arrange, Equiv.coe_fn_mk,
    Borrowed.branch, kroneckerMap_apply, middle, relay, of_apply, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  conv_rhs =>
    lhs
    change M (false, false) y.1.1 x.1.1 * M (false, true) y.1.2 x.1.2
  ac_rfl

private theorem effective_rank (M : p.locals d) :
    (Bridge.acrossBond (p.incoming.trans apart) (p.outgoing.trans apart)
      (interior p.outgoing p.incoming (p.relay M))).rank ≤ p.r.val * Fintype.card p.F := by
  let P : Matrix ((((p.L × p.G) × p.A) × ((p.X × p.G) × p.C)) × p.F) (Fin p.center) ℂ :=
    of fun x k ↦ M (true, false) ((x.1.1.2, x.1.2.2), x.2)
      ((x.1.1.1.1, x.1.2.1.1), k) *
      (1 : Matrix p.G p.G ℂ) x.1.1.1.2 x.1.2.1.2
  let Q : Matrix (Fin p.center) (((p.R × p.B) × (p.Y × p.E)) × p.F) ℂ :=
    of fun k y ↦ M (true, true) ((y.1.1.2, y.1.2.2), y.2)
      ((y.1.1.1, y.1.2.1), k) * (1 / ((p.center : ℝ).sqrt : ℂ))
  have he : Bridge.acrossBond (p.incoming.trans apart) (p.outgoing.trans apart)
      (interior p.outgoing p.incoming (p.relay M)) = P * Q := by
    ext x y
    simp only [Bridge.acrossBond, Bridge.across, of_apply, Equiv.symm_trans_apply,
      Borrowed.interior, submatrix_apply, Equiv.apply_symm_apply]
    simp only [apart, Equiv.coe_fn_symm_mk, Borrowed.lift, move, Equiv.coe_fn_mk, submatrix_apply,
      kroneckerMap_apply, relay, P, Q, of_apply, Matrix.mul_apply, Finset.sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ac_rfl
  rw [he, Fintype.card_fin]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width P).trans_eq (Fintype.card_fin _))

private theorem size_pos : 0 < p.size := by
  exact Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos p.m.pos p.n.pos)
      (Nat.mul_pos (Nat.mul_pos p.extra.a.pos p.extra.c.pos) p.extra.direct.pos))
    (Nat.mul_pos p.extra.b.pos p.extra.d.pos)

private theorem effective {ρ : Matrix (Config (p.after d)) (Config (p.after d)) ℂ}
    (h : ρ ∈ p.released d) :
    ∃ (J : Type) (_ : Fintype J) (M : J → p.locals d),
      Kraus.IsTP (fun i ↦ Borrowed.branch (M i (false, false)) (M i (false, true))
        (p.relay (M i))) ∧
      Kraus.map (fun i ↦ Borrowed.branch (M i (false, false)) (M i (false, true))
        (p.relay (M i))) (density start) = ρ.submatrix (p.collect d) (p.collect d) := by
  obtain ⟨Φ, hΦ, rfl⟩ := h
  obtain ⟨c, hc, rfl⟩ := isFiniteRoundLOCC_iff.mp hΦ
  let M : c.Index → p.locals d := fun i ↦ c.partyKraus KrausGate.ev i
  let K := (c.krausFamily KrausGate.ev).reindex (Equiv.refl _) (p.collect d)
  have hk : K.IsTP := (c.isTP_krausFamily KrausGate.ev hc).reindex _ _
  have ht := Bridge.effective_tp p.arrange (Nat.mul_pos p.r.pos p.extra.bridge.pos) hk
  have he : (fun i ↦ K.op i * Bridge.insert p.arrange) =
      fun i ↦ Borrowed.branch (M i (false, false)) (M i (false, true)) (p.relay (M i)) := by
    funext i
    change (c.kraus KrausGate.ev i).submatrix (p.collect d) (Equiv.refl _) *
      Bridge.insert p.arrange = _
    rw [c.kraus_eq_piKronecker_partyKraus KrausGate.ev i]
    exact p.branch_eq _
  refine ⟨c.Index, inferInstance, M, he ▸ ht, ?_⟩
  rw [← he]
  have hm : K.map p.initial =
      ((c.map KrausGate.ev) p.initial).submatrix (p.collect d) (p.collect d) :=
    Layer.map_submatrix_of_op (K := c.krausFamily KrausGate.ev)
      (K' := K) (Equiv.refl _) (Equiv.refl _) (p.collect d) (fun _ ↦ rfl) p.initial
  rw [← hm]
  simp only [KrausFamily.map, Kraus.mapLM_apply, Kraus.map, initial, conjTranspose_mul,
    Matrix.mul_assoc]
  rfl

private theorem score (hd : 0 < d) (hle : d ≤ p.D) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ B, Bridge.Length (p.incoming.trans apart) (p.outgoing.trans apart) p.r B →
      traceNorm B ^ 2 ≤ b * p.size * Relay.mass B)
    {ρ : Matrix (Config (p.after d)) (Config (p.after d)) ℂ}
    (h : ρ ∈ closure (p.released d)) :
    ((d : ℝ) / p.D * (p.target d * ρ).trace.re) ^ 3 ≤ b := by
  have hc : Continuous (fun M : Matrix (Config (p.after d)) (Config (p.after d)) ℂ ↦
      ((d : ℝ) / p.D * (p.target d * M).trace.re) ^ 3) :=
    (continuous_const.mul (Complex.continuous_re.comp
      ((continuous_const.matrix_mul continuous_id).matrix_trace))).pow 3
  refine closure_minimal (s := p.released d) ?_ (isClosed_le hc (continuous_const (y := b))) h
  intro ρ hρ
  obtain ⟨J, hJ, M, ht, he⟩ := p.effective hρ
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let a : Fin d ↪ p.Z := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  have hx := smaller p.rows p.outgoing p.incoming (p.incoming.trans apart)
    (p.outgoing.trans apart) p.size_pos hb hs a (fun i ↦ M i (false, false))
    (fun i ↦ M i (false, true)) (fun i ↦ p.relay (M i))
    (fun i ↦ p.effective_rank (M i)) ht
  rw [he, Fintype.card_fin, Fintype.card_fin] at hx
  change ((d : ℝ) / p.D * (p.target d * ρ).trace.re) ^ 3 ≤ b
  rw [← trace_submatrix_equiv (p.collect d) (p.target d * ρ),
    ← submatrix_mul_equiv _ _ (p.collect d) (p.collect d) (p.collect d)]
  simpa only [target, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] using hx

private theorem left_pos : 0 < p.left :=
  Nat.mul_pos (Nat.mul_pos p.extra.a.pos p.extra.c.pos) p.extra.direct.pos

private theorem right_pos : 0 < p.right := Nat.mul_pos p.extra.b.pos p.extra.d.pos

private theorem cancel (α β : ℕ) :
    Bridge.coefficient p.size p.r (α * p.left) (β * p.right) =
      Bridge.coefficient p.D p.r α β := by
  have hd : 0 < p.D := Nat.mul_pos p.m.pos p.n.pos
  have hr := p.r.pos
  have hu := p.left_pos
  have hv := p.right_pos
  unfold Bridge.coefficient size
  push_cast
  field_simp

/-- A uniform upper bound on the probability of passing the joint
test for a terminal pair and all six returns. It holds in the
closure of finite-round LOCC, independently of the loan dimensions. -/
theorem dimension_overlap (hd : 0 < d) (hle : d ≤ p.D) {α β : ℕ} (ha : 0 < α)
    (hl : (p.r.val - 1) * p.l.val + α ≤ p.m.val)
    (hh : p.h.val + β ≤ p.r.val * p.n.val)
    {ρ : Matrix (Config (p.after d)) (Config (p.after d)) ℂ} (h : ρ ∈ closure (p.released d)) :
    ((d : ℝ) / p.D * (p.target d * ρ).trace.re) ^ 3 ≤ Bridge.coefficient p.D p.r α β := by
  have hb : 0 ≤ Bridge.coefficient p.D p.r α β :=
    Bridge.coefficient_nonneg (finProdFinEquiv (m := p.m.val) (n := p.n.val)).symm
      p.r.pos (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
  apply p.score hd hle hb _ h
  intro M hB
  rw [← p.cancel α β]
  apply hB.trace_coefficient p.size_pos p.r.pos (Nat.mul_pos ha p.left_pos)
  · have he : Fintype.card ((p.L × p.G) × p.A) = p.l.val * p.left := by
      simp only [L, G, C, A, left, Fintype.card_fin, Fintype.card_prod]
      ac_rfl
    have hi : Fintype.card ((p.X × p.G) × p.C) = p.m.val * p.left := by
      simp only [X, G, A, C, left, Fintype.card_fin, Fintype.card_prod]
      ac_rfl
    rw [he, hi, ← Nat.mul_assoc, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hl
  · have he : Fintype.card (p.R × p.B) = p.h.val * p.right := by
      simp only [R, E, B, right, Fintype.card_fin, Fintype.card_prod]
      ac_rfl
    have hi : Fintype.card (p.Y × p.E) = p.n.val * p.right := by
      simp only [Y, B, E, right, Fintype.card_fin, Fintype.card_prod]
      ac_rfl
    rw [he, hi, ← Nat.mul_assoc p.r.val p.n.val p.right, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hh

/-- At the full cut the loan dimensions and the terminal scaling factor
both disappear. -/
theorem joint_overlap {α β : ℕ} (ha : 0 < α)
    (hl : (p.r.val - 1) * p.l.val + α ≤ p.m.val)
    (hh : p.h.val + β ≤ p.r.val * p.n.val)
    {ρ : Matrix (Config (p.after p.D)) (Config (p.after p.D)) ℂ}
    (h : ρ ∈ closure (p.released p.D)) :
    (p.target p.D * ρ).trace.re ^ 3 ≤ Bridge.coefficient p.D p.r α β := by
  have hd : 0 < p.D := Nat.mul_pos p.m.pos p.n.pos
  have h' := p.dimension_overlap hd le_rfl ha hl hh h
  rwa [div_self (by exact_mod_cast hd.ne' : (p.D : ℝ) ≠ 0), one_mul] at h'

/-- With a qubit bridge and crossed arms of dimensions `3k,2k`,
the cube of the joint overlap is at most `575/576`. -/
theorem qubit_scaled {k : ℕ} (hk : 0 < k) (hm : p.m.val = 3 * k) (hn : p.n.val = 2 * k)
    (hl : p.l.val = 2 * k) (hh : p.h.val = 3 * k) (hr : p.r.val = 2)
    {ρ : Matrix (Config (p.after p.D)) (Config (p.after p.D)) ℂ}
    (h : ρ ∈ closure (p.released p.D)) :
    (p.target p.D * ρ).trace.re ^ 3 ≤ 575 / 576 := by
  refine (p.joint_overlap (β := k) hk (by rw [hr, hl, hm]; omega)
    (by rw [hr, hh, hn]; omega) h).trans_eq ?_
  rw [Bridge.coefficient, D, hm, hn, hr]
  push_cast
  field_simp
  ring

/-- Allow any size of output register in the terminal cut. -/
theorem receiver_cut (hd : 0 < d) {ρ : Matrix (Config (p.after d)) (Config (p.after d)) ℂ}
    (h : ρ ∈ closure (p.released d)) :
    (d : ℝ) * (p.target d * ρ).trace.re ≤ p.D := by
  have hc : Continuous (fun M : Matrix (Config (p.after d)) (Config (p.after d)) ℂ ↦
      (d : ℝ) * (p.target d * M).trace.re) :=
    continuous_const.mul (Complex.continuous_re.comp
      ((continuous_const.matrix_mul continuous_id).matrix_trace))
  refine closure_minimal (s := p.released d) ?_
    (isClosed_le hc (continuous_const (y := (p.D : ℝ)))) h
  intro ρ hρ
  obtain ⟨J, hJ, M, ht, he⟩ := p.effective hρ
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hx := terminal_cut (fun i ↦ M i (false, false))
    (fun i ↦ M i (false, true)) (fun i ↦ p.relay (M i)) ht
  have hv : Fintype.card p.V = p.D * Fintype.card p.K := by
    simp only [V, L, R, K, Fintype.card_prod, Fintype.card_fin, D, p.balanced]
    ac_rfl
  rw [he, Fintype.card_fin, hv, Nat.cast_mul, mul_right_comm] at hx
  change (d : ℝ) * (p.target d * ρ).trace.re ≤ p.D
  rw [← trace_submatrix_equiv (p.collect d) (p.target d * ρ),
    ← submatrix_mul_equiv _ _ (p.collect d) (p.collect d) (p.collect d)]
  have hk : (0 : ℝ) < Fintype.card p.K := Nat.cast_pos.mpr Fintype.card_pos
  simpa only [target, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] using
    le_of_mul_le_mul_right hx hk

/-- The exact dimension shortfall persists even with arbitrary
maximally entangled loans on all six links. -/
theorem dimension_loss {α β : ℕ} (ha : 0 < α)
    (hl : (p.r.val - 1) * p.l.val + α ≤ p.m.val)
    (hh : p.h.val + β ≤ p.r.val * p.n.val)
    (hd : 0 < d) (h : p.target d ∈ closure (p.released d)) :
    (d : ℝ) + (α : ℝ) * β / (72 * (p.r.val : ℝ) ^ 2) ≤ p.D := by
  obtain ⟨_, h₁, h₂⟩ := p.target_state hd
  have hu := p.receiver_cut hd h
  rw [h₂, h₁, Complex.one_re, mul_one] at hu
  have he := p.dimension_overlap hd (by exact_mod_cast hu) ha hl hh h
  rw [h₂, h₁, Complex.one_re, mul_one] at he
  exact loss_of_overlap (Nat.mul_pos p.m.pos p.n.pos) he

/-- The explicit integer loss remains uniform over all loans. -/
theorem qubit_loss {k : ℕ} (hk : 0 < k) (hm : p.m.val = 3 * k) (hn : p.n.val = 2 * k)
    (hl : p.l.val = 2 * k) (hh : p.h.val = 3 * k) (hr : p.r.val = 2)
    (hd : 0 < d) (h : p.target d ∈ closure (p.released d)) :
    288 * d ≤ 1727 * k ^ 2 := by
  have he := p.dimension_loss (β := k) hk (by rw [hr, hl, hm]; omega)
    (by rw [hr, hh, hn]; omega) hd h
  rw [D, hm, hn, hr] at he
  push_cast at he
  have hv : (288 : ℝ) * d ≤ 1727 * (k : ℝ) ^ 2 := by nlinarith only [he]
  exact_mod_cast hv

end Experiment

end QuantumCircuit.TwoRelay
