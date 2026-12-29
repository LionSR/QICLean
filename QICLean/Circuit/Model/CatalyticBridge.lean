/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Repeater.WeightedReturn
public import QICLean.Circuit.Model.Bridge
public import QICLean.Circuit.Model.ProductEvent
import QICLean.Circuit.Core.Coarsen
import QICLean.Channel.KrausMap.KrausFamilyComp

/-!
# Two-relay obstructions under borrowed entanglement

A protocol receives an arbitrary extra maximally entangled pair on
each of the six unordered pairs of parties. It is tested against a
terminal pair together with the return of all six pairs. The bound
on the joint overlap is independent of the borrowed dimensions.
For exact postselection, allow arbitrary invertible changes of
the two terminal spectra and a nonuniform central pair.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.TwoRelay

open Matrix ManyBody QuantumInfo QuantumInfo.Repeater Borrowed Finset
open scoped Matrix Kronecker ComplexOrder

/-- Dimensions of borrowed entangled pairs. A pair of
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

private def relay (w : Terminal.Pair p.center → ℂ) (M : p.locals d) (i j : p.F) :
    Matrix (p.V × p.H) (p.U × p.K) ℂ :=
  of fun a b ↦ ∑ k : Fin p.center,
    M (true, false) ((a.2.1, b.2.1), i) ((a.1.1, b.1.1), k) *
      ∑ l, M (true, true) ((a.2.2, b.2.2), j) ((a.1.2, b.1.2), l) * w (k, l)

private theorem branch_eq (w : Terminal.Pair p.center → ℂ) (M : p.locals d) :
    (piKronecker M).submatrix (p.collect d) (Equiv.refl _) * Bridge.attach p.arrange w =
      Borrowed.branch (M (false, false)) (M (false, true)) (p.relay w M) := by
  ext y x
  rw [Bridge.attach_mul, Fintype.sum_prod_type]
  simp only [submatrix_apply, Equiv.refl_apply, piKronecker_apply,
    Fintype.prod_prod_type, Fintype.prod_bool, collect, arrange, Equiv.coe_fn_mk,
    Borrowed.branch, kroneckerMap_apply, middle, relay, of_apply, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  conv_rhs =>
    lhs
    change M (false, false) y.1.1 x.1.1 * M (false, true) y.1.2 x.1.2
  ac_rfl

private theorem effective_rank (w : Terminal.Pair p.center → ℂ) (M : p.locals d) :
    (Bridge.acrossBond (p.incoming.trans apart) (p.outgoing.trans apart)
      (interior p.outgoing p.incoming (p.relay w M))).rank ≤ p.r.val * Fintype.card p.F := by
  let P : Matrix ((((p.L × p.G) × p.A) × ((p.X × p.G) × p.C)) × p.F) (Fin p.center) ℂ :=
    of fun x k ↦ M (true, false) ((x.1.1.2, x.1.2.2), x.2)
      ((x.1.1.1.1, x.1.2.1.1), k) *
      (1 : Matrix p.G p.G ℂ) x.1.1.1.2 x.1.2.1.2
  let Q : Matrix (Fin p.center) (((p.R × p.B) × (p.Y × p.E)) × p.F) ℂ :=
    of fun k y ↦ ∑ l, M (true, true) ((y.1.1.2, y.1.2.2), y.2)
      ((y.1.1.1, y.1.2.1), l) * w (k, l)
  have he : Bridge.acrossBond (p.incoming.trans apart) (p.outgoing.trans apart)
      (interior p.outgoing p.incoming (p.relay w M)) = P * Q := by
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

private theorem product_map {J : Type} [Fintype J] (M : J → p.locals d)
    (w : Terminal.Pair p.center → ℂ) (σ : Matrix (Input p.V p.U p.G) (Input p.V p.U p.G) ℂ) :
    Kraus.map (fun i ↦ Borrowed.branch (M i (false, false)) (M i (false, true))
      (p.relay w (M i))) σ =
      (Kraus.map (fun i ↦ piKronecker (M i))
        (Bridge.attach p.arrange w * σ * (Bridge.attach p.arrange w)ᴴ)).submatrix
        (p.collect d) (p.collect d) := by
  let K := KrausFamily.mk J fun i ↦ piKronecker (M i)
  let K' := K.reindex (Equiv.refl _) (p.collect d)
  let X := Bridge.attach p.arrange w * σ * (Bridge.attach p.arrange w)ᴴ
  have hm : K'.map X = (K.map X).submatrix (p.collect d) (p.collect d) :=
    Layer.map_submatrix_of_op (K := K)
      (K' := K') (Equiv.refl _) (Equiv.refl _) (p.collect d) (fun _ ↦ rfl) X
  change _ = (K.map X).submatrix (p.collect d) (p.collect d)
  rw [← hm]
  simp_rw [← p.branch_eq w]
  simp only [KrausFamily.map, Kraus.mapLM_apply, Kraus.map, X, conjTranspose_mul,
    Matrix.mul_assoc]
  rfl

private theorem product_budget {J : Type} [Fintype J] (M : J → p.locals d)
    {w : Terminal.Pair p.center → ℂ} (hw : star w ⬝ᵥ w = 1)
    (ht : (KrausFamily.mk J (fun i ↦ piKronecker (M i))).IsTraceNonincreasing) :
    ∑ i, frobeniusNormSq (Borrowed.branch (M i (false, false)) (M i (false, true))
      (p.relay w (M i))) ≤ Fintype.card (Input p.V p.U p.G) := by
  let B := fun i ↦ Borrowed.branch (M i (false, false)) (M i (false, true))
    (p.relay w (M i))
  let A := Bridge.attach p.arrange w
  have hb := (Complex.le_def.mp (KrausFamily.trace_map_le ht
    (Matrix.PosSemidef.one.mul_mul_conjTranspose_same A))).1
  rw [Matrix.mul_one, trace_mul_comm A, Bridge.attach_isometry p.arrange hw,
    trace_one, Complex.natCast_re] at hb
  have he : ∑ i, frobeniusNormSq (B i) = (Kraus.map B 1).trace.re := by
    simp only [frobeniusNormSq_eq_re_trace_mul_conjTranspose, Kraus.map,
      Matrix.mul_one, Matrix.trace_sum, Complex.re_sum]
  rw [he, p.product_map, trace_submatrix_equiv, Matrix.mul_one]
  exact hb

private theorem effective_pair {w : Terminal.Pair p.center → ℂ}
    (hw : star w ⬝ᵥ w = 1) {σ : Matrix (Input p.V p.U p.G) (Input p.V p.U p.G) ℂ}
    {ρ : Matrix (Config (p.after d)) (Config (p.after d)) ℂ}
    (h : ∃ Φ, IsFiniteRoundLOCC Party (X := p.before) (Z := p.after d) Φ ∧
      Φ (Bridge.attach p.arrange w * σ * (Bridge.attach p.arrange w)ᴴ) = ρ) :
    ∃ (J : Type) (_ : Fintype J) (M : J → p.locals d),
      Kraus.IsTP (fun i ↦ Borrowed.branch (M i (false, false)) (M i (false, true))
        (p.relay w (M i))) ∧
      Kraus.map (fun i ↦ Borrowed.branch (M i (false, false)) (M i (false, true))
        (p.relay w (M i))) σ = ρ.submatrix (p.collect d) (p.collect d) := by
  obtain ⟨Φ, hΦ, rfl⟩ := h
  obtain ⟨c, hc, rfl⟩ := isFiniteRoundLOCC_iff.mp hΦ
  let M : c.Index → p.locals d := fun i ↦ c.partyKraus KrausGate.ev i
  let K := (c.krausFamily KrausGate.ev).reindex (Equiv.refl _) (p.collect d)
  have hk : K.IsTP := (c.isTP_krausFamily KrausGate.ev hc).reindex _ _
  have ht := Bridge.attach_tp p.arrange hw hk
  have he : (fun i ↦ K.op i * Bridge.attach p.arrange w) =
      fun i ↦ Borrowed.branch (M i (false, false)) (M i (false, true)) (p.relay w (M i)) := by
    funext i
    change (c.kraus KrausGate.ev i).submatrix (p.collect d) (Equiv.refl _) *
      Bridge.attach p.arrange w = _
    rw [c.kraus_eq_piKronecker_partyKraus KrausGate.ev i]
    exact p.branch_eq w _
  refine ⟨c.Index, inferInstance, M, he ▸ ht, ?_⟩
  rw [p.product_map]
  have hM : (fun i ↦ piKronecker (M i)) = c.kraus KrausGate.ev := by
    funext i
    exact (c.kraus_eq_piKronecker_partyKraus KrausGate.ev i).symm
  rw [hM]
  rfl

private theorem effective {ρ : Matrix (Config (p.after d)) (Config (p.after d)) ℂ}
    (h : ρ ∈ p.released d) :
    ∃ (J : Type) (_ : Fintype J) (M : J → p.locals d),
      Kraus.IsTP (fun i ↦ Borrowed.branch (M i (false, false)) (M i (false, true))
        (p.relay (omegaVec p.center) (M i))) ∧
      Kraus.map (fun i ↦ Borrowed.branch (M i (false, false)) (M i (false, true))
        (p.relay (omegaVec p.center) (M i))) (density start) =
        ρ.submatrix (p.collect d) (p.collect d) :=
  p.effective_pair (w := omegaVec p.center)
    (by rw [star_omegaVec, omegaVec_dotProduct_self (Nat.mul_pos p.r.pos p.extra.bridge.pos)])
    (σ := density start) h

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
    (fun i ↦ M i (false, true)) (fun i ↦ p.relay (omegaVec p.center) (M i))
    (fun i ↦ p.effective_rank (omegaVec p.center) (M i)) ht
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

private theorem coeff_nonneg {α β : ℕ}
    (hl : (p.r.val - 1) * p.l.val + α ≤ p.m.val)
    (hh : p.h.val + β ≤ p.r.val * p.n.val) :
    0 ≤ Bridge.coefficient p.D p.r α β :=
    Bridge.coefficient_nonneg (finProdFinEquiv (m := p.m.val) (n := p.n.val)).symm
      p.r.pos (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)

private theorem bound {α β : ℕ} (ha : 0 < α)
    (hl : (p.r.val - 1) * p.l.val + α ≤ p.m.val)
    (hh : p.h.val + β ≤ p.r.val * p.n.val)
    (M : Matrix (Fin p.size) (Fin p.size) ℂ)
    (hB : Bridge.Length (p.incoming.trans apart) (p.outgoing.trans apart) p.r M) :
    traceNorm M ^ 2 ≤ Bridge.coefficient p.D p.r α β * p.size * Relay.mass M := by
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

/-- A uniform upper bound on the probability of passing the joint
test for a terminal pair and all six returns. It holds in the
closure of finite-round LOCC, independently of the loan dimensions. -/
theorem dimension_overlap (hd : 0 < d) (hle : d ≤ p.D) {α β : ℕ} (ha : 0 < α)
    (hl : (p.r.val - 1) * p.l.val + α ≤ p.m.val)
    (hh : p.h.val + β ≤ p.r.val * p.n.val)
    {ρ : Matrix (Config (p.after d)) (Config (p.after d)) ℂ} (h : ρ ∈ closure (p.released d)) :
    ((d : ℝ) / p.D * (p.target d * ρ).trace.re) ^ 3 ≤ Bridge.coefficient p.D p.r α β :=
  p.score hd hle (p.coeff_nonneg hl hh) (p.bound ha hl hh) h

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
    (fun i ↦ M i (false, true)) (fun i ↦ p.relay (omegaVec p.center) (M i)) ht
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

/-- Extra data for an exact return. Identify the two incoming
terminal spaces with their equal-sized output spaces. Apply the same
invertible filter on the corresponding input and output terminal.
The absorbed central input is any unit vector. The central output
can have any full-rank normalized coefficient matrix. The filtered
boundary states need not have trace one. -/
structure Filtered where
  a : p.V × p.G ≃ (p.Z × p.K) × p.G
  b : p.U × p.G ≃ (p.Z × p.H) × p.G
  P : Matrix ((p.Z × p.K) × p.G) ((p.Z × p.K) × p.G) ℂ
  Q : Matrix ((p.Z × p.H) × p.G) ((p.Z × p.H) × p.G) ℂ
  hP : ∃ P', P' * P = 1
  hQ : ∃ Q', Q' * Q = 1
  w : Terminal.Pair p.center → ℂ
  hw : star w ⬝ᵥ w = 1
  C : Matrix p.F p.F ℂ
  hc : ∑ i, ∑ j, Complex.normSq (C i j) = 1
  hC : C.rank = Fintype.card p.F

namespace Filtered

variable {p} (u : p.Filtered)

/-- Filtered source, with the central input attached. -/
def input : Matrix (Config p.before) (Config p.before) ℂ :=
  let J := Bridge.attach p.arrange u.w
  J * filtered (u.P.submatrix u.a u.a) (u.Q.submatrix u.b u.b) (density start) * Jᴴ

/-- Filtered return with the specified central pair. -/
def target : Matrix (Config (p.after p.D)) (Config (p.after p.D)) ℂ :=
  (filtered u.P u.Q (projector u.C)).submatrix (p.collect p.D).symm (p.collect p.D).symm

private theorem exact_witness {t : ℝ} (ht : 0 < t)
    (h : (t : ℂ) • u.target ∈ closure (productEvents Party (Y := p.after p.D) u.input)) :
    ∃ M, Bridge.Length (p.incoming.trans apart) (p.outgoing.trans apart) p.r M ∧
      0 < Relay.mass M ∧ (t * Relay.mass M) ^ p.size ≤ Relay.volume M := by
  rw [(isCompact_productEvents (Y := p.after p.D) u.input).isClosed.closure_eq] at h
  obtain ⟨J, _, M, hm, he⟩ := h
  obtain ⟨P', hP⟩ := u.hP
  obtain ⟨Q', hQ⟩ := u.hQ
  refine filtered_witness u.a u.b hP hQ (fun i ↦ M i (false, false))
    (fun i ↦ M i (false, true)) (fun i ↦ p.relay u.w (M i))
    p.rows p.outgoing p.incoming _ _ p.size_pos u.hc u.hC
    (fun i ↦ p.effective_rank u.w (M i)) (p.product_budget M u.hw hm) ht ?_
  rw [p.product_map]
  unfold input at he
  rw [he]
  ext x y
  simp only [target, submatrix_apply, Matrix.smul_apply, Equiv.symm_apply_apply]

/-- Upper bound on the scale of an exact return. For normalized
states this is the total probability of success. No conditions
are placed on the failed records. The same bound holds for limits
of subnormalized successful outputs at fixed local dimensions. -/
theorem success_le {α β : ℕ} (ha : 0 < α)
    (hl : (p.r.val - 1) * p.l.val + α ≤ p.m.val)
    (hh : p.h.val + β ≤ p.r.val * p.n.val) {t : ℝ}
    (h : (t : ℂ) • u.target ∈ closure (productEvents Party (Y := p.after p.D) u.input)) :
    t ≤ Bridge.coefficient p.D p.r α β := by
  have hb := p.coeff_nonneg hl hh
  by_cases ht : 0 < t
  · obtain ⟨M, hM, hm, hv⟩ := u.exact_witness ht h
    exact Relay.probability_le p.size_pos hb hm hv (p.bound ha hl hh M hM)
  exact (le_of_not_gt ht).trans hb

/-- In particular, the exact terminal pair with all returns is
outside the closure of the deterministic outputs. -/
theorem excluded {α β : ℕ} (ha : 0 < α) (hb : 0 < β)
    (hl : (p.r.val - 1) * p.l.val + α ≤ p.m.val)
    (hh : p.h.val + β ≤ p.r.val * p.n.val) :
    u.target ∉ closure {ρ | ∃ Φ, IsFiniteRoundLOCC Party (X := p.before)
      (Z := p.after p.D) Φ ∧ Φ u.input = ρ} := by
  intro h
  refine (Bridge.coefficient_lt_one (Nat.mul_pos p.m.pos p.n.pos)
    p.r.pos ha hb).not_ge (u.success_le ha hl hh ?_)
  rw [Complex.ofReal_one, one_smul]
  refine closure_mono ?_ h
  rintro ρ ⟨Φ, hΦ, rfl⟩
  exact hΦ.mem_productEvents _

/-- For the crossed `3k,2k` arms this controls the probability
itself, without taking a cube root. -/
theorem qubit_success {k : ℕ} (hk : 0 < k) (hm : p.m.val = 3 * k) (hn : p.n.val = 2 * k)
    (hl : p.l.val = 2 * k) (hh : p.h.val = 3 * k) (hr : p.r.val = 2) {t : ℝ}
    (h : (t : ℂ) • u.target ∈ closure (productEvents Party (Y := p.after p.D) u.input)) :
    t ≤ 575 / 576 := by
  refine (u.success_le (β := k) hk (by rw [hr, hl, hm]; omega)
    (by rw [hr, hh, hn]; omega) h).trans_eq ?_
  rw [Bridge.coefficient, D, hm, hn, hr]
  push_cast
  field_simp
  ring

end Filtered

/-- Arbitrary independent pure pairs on the five peripheral
links in Schmidt bases, and an arbitrary full-rank pure central
pair. All dimensions refer to the respective Schmidt supports. -/
structure PureLoans where
  a : Weights p.A
  b : Weights p.B
  c : Weights p.C
  e : Weights p.E
  g : Weights p.G
  L : Matrix p.F p.F ℂ
  normalized : ∑ i, ∑ j, Complex.normSq (L i j) = 1
  full : L.rank = Fintype.card p.F

namespace PureLoans

/-- Combine the two bridge registers separately at each relay. -/
def joint : Terminal.Pair p.r × (p.F × p.F) ≃ Terminal.Pair p.center :=
  (Equiv.prodProdProdComm _ _ _ _).trans (finProdFinEquiv.prodCongr finProdFinEquiv)

/-- Separate the two loan registers at the receiver. -/
def groupT : p.V ≃ p.Z × p.K :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    ((finProdFinEquiv.trans (finCongr p.balanced.symm)).prodCongr (.refl _))

/-- Separate the two loan registers at the source. -/
def groupS : p.U ≃ p.Z × p.H :=
  (Equiv.prodProdProdComm _ _ _ _).trans (finProdFinEquiv.prodCongr (.refl _))

variable {p} (x : p.PureLoans)

/-- The original maximally entangled bridge pair tensored with
the central loan. -/
def bond (i : Terminal.Pair p.center) : ℂ :=
  omegaVec p.r ((joint p).symm i).1 *
    x.L ((joint p).symm i).2.1 ((joint p).symm i).2.2

theorem bond_norm : star x.bond ⬝ᵥ x.bond = 1 := by
  have hc : ∑ ij : p.F × p.F, star (x.L ij.1 ij.2) * x.L ij.1 ij.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      ← Complex.ofReal_sum, x.normalized, Complex.ofReal_one]
  rw [dotProduct, ← (joint p).sum_comp, Fintype.sum_prod_type]
  refine Eq.trans (b := (star (omegaVec p.r) ⬝ᵥ omegaVec p.r) *
    (∑ ij : p.F × p.F, star (x.L ij.1 ij.2) * x.L ij.1 ij.2)) ?_ ?_
  · rw [dotProduct, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.star_apply, bond, Equiv.symm_apply_apply, star_mul]
    ac_rfl
  rw [hc, mul_one, star_omegaVec, omegaVec_dotProduct_self p.r.pos]

/-- Give the new and the returned pairs the same amplitudes.
Each filter acts on precisely one end of each peripheral loan. -/
def experiment : p.Filtered where
  a := (groupT p).prodCongr (.refl _)
  b := (groupS p).prodCongr (.refl _)
  P := (x.c.tensor x.e).gate x.g p.Z
  Q := (x.a.tensor x.b).gate (Weights.flat p.G) p.Z
  hP := Weights.gate_invertible _ _ _
  hQ := Weights.gate_invertible _ _ _
  w := x.bond
  hw := x.bond_norm
  C := x.L
  hc := x.normalized
  hC := x.full

/-- The scale in `Filtered.success_le` is the actual probability
of returning the six loans together with the terminal pair. -/
theorem states :
    x.experiment.input.PosSemidef ∧ x.experiment.input.trace = 1 ∧
    x.experiment.target.PosSemidef ∧ x.experiment.target.trace = 1 := by
  let _ : Nonempty p.Z := ⟨⟨0, Nat.mul_pos p.m.pos p.n.pos⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((density_pos _).mul_mul_conjTranspose_same _).mul_mul_conjTranspose_same _
  · rw [Filtered.input]
    dsimp only
    rw [trace_mul_comm _ (Bridge.attach p.arrange _)ᴴ, ← Matrix.mul_assoc,
      Bridge.attach_isometry p.arrange x.experiment.hw, Matrix.one_mul]
    exact Weights.start_trace (x.c.tensor x.e) (x.a.tensor x.b) x.g (groupT p) (groupS p)
  · apply Matrix.PosSemidef.submatrix
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply (posSemidef_vecMulVec_self_star _).smul
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [Filtered.target, trace_submatrix_equiv]
  exact Weights.target_trace (x.c.tensor x.e) (x.a.tensor x.b) x.g x.normalized

/-- Select an arbitrary subset of the full adaptive records. On
that event require the exact terminal pair and all the loans, with
total probability `t`. The other branches may consume the loans. -/
theorem success_event {α β : ℕ} (ha : 0 < α)
    (hl : (p.r.val - 1) * p.l.val + α ≤ p.m.val)
    (hh : p.h.val + β ≤ p.r.val * p.n.val)
    (c : Circuit (Geometry.sites Party) KrausGate p.before (p.after p.D))
    (hc : c.Forall KrausGate.ev KrausFamily.IsTP) (S : Finset c.Index) {t : ℝ}
    (h : ∑ i ∈ S, c.kraus KrausGate.ev i * x.experiment.input * (c.kraus KrausGate.ev i)ᴴ =
      (t : ℂ) • x.experiment.target) :
    t ≤ Bridge.coefficient p.D p.r α β := by
  apply x.experiment.success_le ha hl hh
  rw [← h]
  exact subset_closure (c.selected_mem_productEvents hc S _)

end PureLoans

end Experiment

end QuantumCircuit.TwoRelay
