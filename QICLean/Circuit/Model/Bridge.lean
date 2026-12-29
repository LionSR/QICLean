/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Repeater.Fidelity
public import QICLean.Circuit.Model.LOCC
import QICLean.Circuit.Core.Coarsen
import QICLean.Channel.KrausMap.KrausFamilyComp
import QICLean.Channel.Entanglement.SeparableOverlap

/-!
# Four-party LOCC on the two-relay bridge

Each of the two terminals has local dimension `D`. The other parties
are the two relays, with their respective halves of the shared pair of
dimension `r` and of the four incident arm links. We group circuit paths
into product operators on these four parties. This gives a strict upper
bound even when all four parties adapt to all earlier outcomes.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody QuantumInfo QuantumInfo.Repeater
open QuantumInfo.Repeater.Terminal QuantumInfo.Repeater.Bridge
open scoped Matrix Kronecker ComplexOrder

namespace QuantumCircuit.TwoRelay

/-- Terminals in the first row, relays in the second row. -/
abbrev Party := Bool × Bool

/-- The physical input space at each of the four sites. -/
def wires (D r : ℕ) (X Y L R : Type) : Party → Type
  | (false, _) => Fin D
  | (true, false) => L × X × Fin r
  | (true, true) => R × Y × Fin r

/-- The terminals keep the output pair. Relays have trivial output. -/
def ends (d : ℕ) : Party → Type
  | (false, _) => Fin d
  | (true, _) => Unit

variable {D d r : ℕ} {X Y L R : Type}

instance [Fintype X] [Fintype Y] [Fintype L] [Fintype R] (p : Party) :
    Fintype (wires D r X Y L R p) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> unfold wires <;> infer_instance

instance [DecidableEq X] [DecidableEq Y] [DecidableEq L] [DecidableEq R] (p : Party) :
    DecidableEq (wires D r X Y L R p) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> unfold wires <;> infer_instance

instance (p : Party) : Fintype (ends d p) := by
  rcases p with ⟨_ | _, _⟩ <;> unfold ends <;> infer_instance

/-- Assign the endpoint coordinates and the six relay coordinates to the four parties. -/
def layout (e : Fin D ≃ X × Y) (f : Fin D ≃ L × R) (r : ℕ) :
    Links D × Pair r ≃ Config (wires D r X Y L R) where
  toFun z p := match p with
    | (false, false) => z.1.1.1
    | (false, true) => z.1.1.2
    | (true, false) => ((f z.1.2.1).1, (e z.1.2.2).1, z.2.1)
    | (true, true) => ((f z.1.2.1).2, (e z.1.2.2).2, z.2.2)
  invFun x := (((x (false, false), x (false, true)),
    f.symm ((x (true, false)).1, (x (true, true)).1),
    e.symm ((x (true, false)).2.1, (x (true, true)).2.1)),
    (x (true, false)).2.2, (x (true, true)).2.2)
  left_inv z := by simp
  right_inv x := by
    funext p
    rcases p with ⟨_ | _, _ | _⟩ <;> simp <;> rfl

/-- Relabel the output by the two terminal indices. -/
def flatten (d : ℕ) : Pair d ≃ Config (ends d) where
  toFun y p := match p with
    | (false, false) => y.1
    | (false, true) => y.2
    | (true, _) => ()
  invFun x := (x (false, false), x (false, true))
  left_inv _ := rfl
  right_inv x := by
    funext p
    rcases p with ⟨_ | _, _ | _⟩ <;> rfl

/-- All linear maps from the four input spaces to two output spaces. -/
abbrev Protocol (D r d : ℕ) (X Y L R : Type) :=
  Matrix (Config (wires D r X Y L R)) (Config (wires D r X Y L R)) ℂ →ₗ[ℂ]
    Matrix (Config (ends d)) (Config (ends d)) ℂ

variable (e : Fin D ≃ X × Y) (f : Fin D ≃ L × R)

/-- Local output embeddings can be included in the endpoint factors. -/
theorem product (J : Matrix (Fin D) (Fin d) ℂ)
    (K : (p : Party) → Matrix (ends d p) (wires D r X Y L R p) ℂ) :
    ProductBranch e f (layout e f r)
      ((J ⊗ₖ J) * (piKronecker K).submatrix (flatten d) (Equiv.refl _)) := by
  refine ⟨Matrix.of fun y x ↦ ∑ u : Fin d, J y u * K (false, false) u x,
    Matrix.of fun x y ↦ ∑ u : Fin d, J y u * K (false, true) u x,
    fun j ↦ Matrix.of fun l x ↦ K (true, false) () (l, x, j),
    fun j ↦ Matrix.of fun u y ↦ K (true, true) () (u, y, j), ?_⟩
  intro y x j j'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, submatrix_apply, Equiv.refl_apply, piKronecker_apply,
    Fintype.prod_prod_type, Fintype.prod_bool, flatten, layout, Equiv.coe_fn_mk,
    of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ac_rfl

variable [Fintype X] [Fintype Y] [Fintype L] [Fintype R]
  [DecidableEq X] [DecidableEq Y] [DecidableEq L] [DecidableEq R]

/-- The observed output of the four-party circuit on the five pairs. -/
def result (Φ : Protocol D r d X Y L R) : Matrix (Pair d) (Pair d) ℂ :=
  (Φ (state (layout e f r))).submatrix (flatten d) (flatten d)

/-- The complete records of an adaptive circuit, after local isometric
embedding of its two outputs, give trace-preserving product operators. -/
theorem embedded_branches {Φ : Protocol D r d X Y L R} (h : IsFiniteRoundLOCC Party Φ)
    {J : Matrix (Fin D) (Fin d) ℂ} (hj : Jᴴ * J = 1) :
    ∃ K : KrausFamily (Config (wires D r X Y L R)) (Pair D),
      K.IsTP ∧ (∀ i, ProductBranch e f (layout e f r) (K.op i)) ∧
      K.map (state (layout e f r)) = (J ⊗ₖ J) * result e f Φ * (J ⊗ₖ J)ᴴ := by
  obtain ⟨c, hc, rfl⟩ := isFiniteRoundLOCC_iff.mp h
  let L := KrausFamily.single (J ⊗ₖ J)
  let K := (c.krausFamily KrausGate.ev).reindex (Equiv.refl _) (flatten d)
  have ht : L.IsTP := by
    change (∑ _ : Unit, (J ⊗ₖ J)ᴴ * (J ⊗ₖ J)) = 1
    rw [Fintype.sum_unique, conjTranspose_kronecker, ← mul_kronecker_mul,
      hj, one_kronecker_one]
  have hk : K.IsTP := (c.isTP_krausFamily KrausGate.ev hc).reindex _ _
  refine ⟨L.comp K, ht.comp hk, ?_, ?_⟩
  · change ∀ i : Unit × c.Index, ProductBranch e f (layout e f r)
      ((J ⊗ₖ J) * (c.kraus KrausGate.ev i.2).submatrix (flatten d) (Equiv.refl _))
    intro i
    rw [c.kraus_eq_piKronecker_partyKraus KrausGate.ev i.2]
    exact product e f J _
  have hmap : K.map (state (layout e f r)) = result e f (c.map KrausGate.ev) :=
    Layer.map_submatrix_of_op (K := c.krausFamily KrausGate.ev)
      (K' := K) (Equiv.refl _) (Equiv.refl _) (flatten d) (fun _ ↦ rfl) (state (layout e f r))
  rw [KrausFamily.map_comp, hmap]
  exact KrausFamily.map_single _ _

/-- Relabel the outputs of a protocol aimed at the full terminal dimension. -/
theorem branches {Φ : Protocol D r D X Y L R} (h : IsFiniteRoundLOCC Party Φ) :
    ∃ K : KrausFamily (Config (wires D r X Y L R)) (Pair D),
      K.IsTP ∧ (∀ i, ProductBranch e f (layout e f r) (K.op i)) ∧
      K.map (state (layout e f r)) = result e f Φ := by
  simpa only [one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
    embedded_branches e f h (J := 1) (by rw [conjTranspose_one, Matrix.one_mul])

/-- The receiver cut, with all other parties allowed to collaborate.
The input may be any positive semidefinite matrix. -/
theorem receiver_overlap {Φ : Protocol D r d X Y L R} (h : IsFiniteRoundLOCC Party Φ)
    (hd : 0 < d) {ρ : Matrix (Config (wires D r X Y L R)) (Config (wires D r X Y L R)) ℂ}
    (hρ : ρ.PosSemidef) :
    (d : ℝ) * (trace (omegaProj d * (Φ ρ).submatrix (flatten d) (flatten d))).re ≤
      D * (trace ((Φ ρ).submatrix (flatten d) (flatten d))).re := by
  obtain ⟨c, _, rfl⟩ := isFiniteRoundLOCC_iff.mp h
  let Other := Fin D × (L × X × Fin r) × (R × Y × Fin r)
  let split : Fin D × Other ≃ Config (wires D r X Y L R) :=
    { toFun := fun z p ↦ match p with
        | (false, false) => z.1
        | (false, true) => z.2.1
        | (true, false) => z.2.2.1
        | (true, true) => z.2.2.2
      invFun := fun x ↦ (x (false, false), x (false, true), x (true, false), x (true, true))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by funext p; rcases p with ⟨_ | _, _ | _⟩ <;> rfl }
  let K := c.partyKraus KrausGate.ev
  let S : SeparableOperation (Fin D) Other (Fin d) (Fin d) :=
    { Index := c.Index
      left := fun i ↦ K i (false, false)
      right := fun i ↦ Matrix.of fun b x ↦ K i (false, true) b x.1 *
        K i (true, false) () x.2.1 * K i (true, true) () x.2.2 }
  have hs : S.map (ρ.submatrix split split) =
      (c.map KrausGate.ev ρ).submatrix (flatten d) (flatten d) := by
    apply Layer.map_submatrix_of_op (K := c.krausFamily KrausGate.ev)
      (K' := S.toKrausFamily) (Equiv.refl c.Index) split (flatten d) _ ρ
    change ∀ i : c.Index, K i (false, false) ⊗ₖ
      (Matrix.of fun (b : Fin d) (x : Other) ↦ K i (false, true) b x.1 *
        K i (true, false) () x.2.1 * K i (true, true) () x.2.2) =
      (c.kraus KrausGate.ev i).submatrix (flatten d) split
    intro i
    rw [c.kraus_eq_piKronecker_partyKraus KrausGate.ev i]
    ext y x
    change _ = piKronecker (K i) ((flatten d) y) (split x)
    rw [piKronecker_apply]
    simp only [kroneckerMap_apply, of_apply, Fintype.prod_prod_type, Fintype.prod_bool,
      flatten, split, Equiv.coe_fn_mk]
    ac_rfl
  rw [← hs]
  refine (S.omega_overlap_le hd (hρ.submatrix split)).trans ?_
  have hp : (S.map (ρ.submatrix split split)).PosSemidef :=
    S.toKrausFamily.map_posSemidef (hρ.submatrix split)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((min_le_left _ _).trans_eq (Fintype.card_fin D)))
    (Complex.nonneg_iff.mp hp.trace_nonneg).1

theorem receiver_cut {Φ : Protocol D r d X Y L R} (h : IsFiniteRoundLOCC Party Φ)
    (hd : 0 < d) {ρ : Matrix (Config (wires D r X Y L R)) (Config (wires D r X Y L R)) ℂ}
    (hρ : ρ.PosSemidef)
    (he : (Φ ρ).submatrix (flatten d) (flatten d) = omegaProj d) :
    d ≤ D := by
  have hp := receiver_overlap h hd hρ
  rw [he, omegaProj_mul_self, trace_omegaProj hd, Complex.one_re, mul_one, mul_one] at hp
  exact_mod_cast hp

omit [Fintype X] [Fintype Y] [Fintype L] [Fintype R]
  [DecidableEq X] [DecidableEq Y] [DecidableEq L] [DecidableEq R] in
theorem state_pos (r : ℕ) : (state (layout e f r)).PosSemidef := by
  rw [state, input_eq]
  exact (((omegaProj_posSemidef D).kronecker (omegaProj_posSemidef D)).submatrix
    _).mul_mul_conjTranspose_same _

/-- Strict loss relative to the cut under arbitrary finite-round LOCC. -/
theorem strict_cut [Nonempty Y] (hD : 0 < D) (hr : 0 < r)
    (hl : (r - 1) * Fintype.card L < Fintype.card X)
    (hu : Fintype.card R < r * Fintype.card Y)
    {Φ : Protocol D r d X Y L R} (h : IsFiniteRoundLOCC Party Φ)
    (hd : 0 < d) (he : result e f Φ = omegaProj d) :
    d < D := by
  refine lt_of_le_of_ne (receiver_cut h hd (state_pos e f r) he) ?_
  rintro rfl
  obtain ⟨K, ht, hk, hm⟩ := branches e f h
  exact no_saturation hD hr hl hu hk ht (hm.trans he)

/-- In the network with arms of dimensions `(3,2)` and `(2,3)`, a
shared qubit pair between the relays permits at most five levels. -/
theorem qubit_bridge {Φ : Protocol 6 2 d (Fin 3) (Fin 2) (Fin 2) (Fin 3)}
    (h : IsFiniteRoundLOCC Party Φ) (hd : 0 < d)
    (he : result (finProdFinEquiv (m := 3) (n := 2)).symm
      (finProdFinEquiv (m := 2) (n := 3)).symm Φ = omegaProj d) :
    d ≤ 5 := by
  exact Nat.le_of_lt_succ (strict_cut _ _ (by decide) (by decide)
    (by simp) (by simp) h hd he)

/-- All output states on the terminals achieved with finite-round,
finite-outcome LOCC on the specified bridge. -/
def outputs (r d : ℕ) : Set (Matrix (Pair d) (Pair d) ℂ) :=
  {ρ | ∃ Φ : Protocol D r d X Y L R, IsFiniteRoundLOCC Party Φ ∧ result e f Φ = ρ}

/-- The interior matrix upper bound passes to the closure of the
set of achievable output states. -/
theorem closure_overlap (hD : 0 < D) (hr : 0 < r)
    {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ B, Length e f r B → traceNorm B ^ 2 ≤ b * D * Relay.mass B)
    {ρ : Matrix (Pair D) (Pair D) ℂ} (h : ρ ∈ closure (outputs e f r D)) :
    (trace (omegaProj D * ρ)).re ^ 3 ≤ b := by
  have hc : Continuous (fun M : Matrix (Pair D) (Pair D) ℂ ↦
      (trace (omegaProj D * M)).re ^ 3) :=
    (Complex.continuous_re.comp
      ((continuous_const.matrix_mul continuous_id).matrix_trace)).pow 3
  refine closure_minimal (s := outputs e f r D) ?_ (isClosed_le hc (continuous_const (y := b))) h
  rintro _ ⟨Φ, hh, rfl⟩
  obtain ⟨K, ht, hk, hm⟩ := branches e f hh
  change (trace (omegaProj D * result e f Φ)).re ^ 3 ≤ b
  rw [← hm]
  exact Bridge.overlap_le hD hr hb hs hk ht

omit [Fintype X] [Fintype Y] [Fintype L] [Fintype R]
  [DecidableEq X] [DecidableEq Y] [DecidableEq L] [DecidableEq R] in
/-- Embedding both output alphabets scales the overlap by `d/D`. -/
theorem embedded_overlap (a : Fin d ↪ Fin D) (hd : 0 < d)
    (ρ : Matrix (Pair d) (Pair d) ℂ) :
    let J := basisInclusion a ⊗ₖ basisInclusion a
    (trace (omegaProj D * (J * ρ * Jᴴ))).re =
      ((d : ℝ) / D) * (trace (omegaProj d * ρ)).re := by
  let J := basisInclusion a ⊗ₖ basisInclusion a
  let g : Pair d ↪ Pair D :=
    ⟨fun p ↦ (a p.1, a p.2), fun _ _ h ↦
      Prod.ext (a.injective (Prod.mk.inj h).1) (a.injective (Prod.mk.inj h).2)⟩
  have hg₀ (x y : Fin d) : g (x, y) = (a x, a y) := rfl
  have hg : J = basisInclusion g := by
    ext ⟨x, y⟩ ⟨z, t⟩
    simp only [J, basisInclusion, kronecker_apply, submatrix_apply, id_eq,
      hg₀, Matrix.one_apply, Prod.mk.injEq]
    by_cases hx : x = a z <;> by_cases hy : y = a t <;> simp [hx, hy]
  have he : Jᴴ * omegaProj D * J = (((d : ℝ) / D : ℝ) : ℂ) • omegaProj d := by
    rw [hg]
    ext ⟨x, y⟩ ⟨z, t⟩
    rw [mul_basisInclusion_apply, conjTranspose_basisInclusion_mul_apply]
    simp only [hg₀, omegaProj_apply_ite, a.injective.eq_iff,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast]
    split
    · have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ hd', mul_one]
    exact (mul_zero _).symm
  change (trace (omegaProj D * (J * ρ * Jᴴ))).re = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm _ Jᴴ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- The ordinary terminal cut also bounds exact targets in the closure. -/
theorem closure_cut (hd : 0 < d) (h : omegaProj d ∈ closure (outputs e f r d)) :
    d ≤ D := by
  have hc : Continuous (fun M : Matrix (Pair d) (Pair d) ℂ ↦
      (d : ℝ) * (trace (omegaProj d * M)).re) :=
    continuous_const.mul (Complex.continuous_re.comp
      ((continuous_const.matrix_mul continuous_id).matrix_trace))
  have hc' : Continuous (fun M : Matrix (Pair d) (Pair d) ℂ ↦ (D : ℝ) * M.trace.re) :=
    continuous_const.mul (Complex.continuous_re.comp continuous_id.matrix_trace)
  have hp : (d : ℝ) * (trace (omegaProj d * omegaProj d)).re ≤ D * (omegaProj d).trace.re := by
    refine closure_minimal (s := outputs e f r d) ?_ (isClosed_le hc hc') h
    rintro _ ⟨Φ, hh, rfl⟩
    exact receiver_overlap hh hd (state_pos e f r)
  rw [omegaProj_mul_self, trace_omegaProj hd, Complex.one_re, mul_one, mul_one] at hp
  exact_mod_cast hp

variable [Nonempty Y] {α β : ℕ}

/-- Uniform dimension and fidelity tradeoff including all limits of
finite-round four-party LOCC. -/
theorem dimension_overlap (hr : 0 < r) (ha : 0 < α)
    (hl : (r - 1) * Fintype.card L + α ≤ Fintype.card X)
    (hh : Fintype.card R + β ≤ r * Fintype.card Y)
    (hd : 0 < d) (hdD : d ≤ D) {ρ : Matrix (Pair d) (Pair d) ℂ}
    (h : ρ ∈ closure (outputs e f r d)) :
    (((d : ℝ) / D) * (trace (omegaProj d * ρ)).re) ^ 3 ≤ coefficient D r α β := by
  have hc : Continuous (fun M : Matrix (Pair d) (Pair d) ℂ ↦
      (((d : ℝ) / D) * (trace (omegaProj d * M)).re) ^ 3) :=
    (continuous_const.mul (Complex.continuous_re.comp
      ((continuous_const.matrix_mul continuous_id).matrix_trace))).pow 3
  refine closure_minimal (s := outputs e f r d) ?_
    (isClosed_le hc (continuous_const (y := coefficient D r α β))) h
  rintro _ ⟨Φ, hΦ, rfl⟩
  let a : Fin d ↪ Fin D := ⟨Fin.castLE hdD, Fin.castLE_injective hdD⟩
  have hj : (basisInclusion a)ᴴ * basisInclusion a = 1 := basisInclusion_isIsometry a
  obtain ⟨K, ht, hk, hm⟩ := embedded_branches e f hΦ hj
  have hu := quantitative (hd.trans_le hdD) hr ha hl hh hk ht
  change (trace (omegaProj D * K.map (state (layout e f r)))).re ^ 3 ≤ _ at hu
  rw [hm, embedded_overlap a hd] at hu
  exact hu

/-- Convert a cubed overlap estimate at exact recovery into a
linear loss in the alphabet size. -/
theorem loss_of_overlap (h : 0 < D) (hu : ((d : ℝ) / D) ^ 3 ≤ coefficient D r α β) :
    (d : ℝ) + (α : ℝ) * β / (72 * (r : ℝ) ^ 2) ≤ D := by
  have hD : (0 : ℝ) < D := by exact_mod_cast h
  rw [coefficient] at hu
  let x := (d : ℝ) / D
  have hx : 3 * x - 2 ≤ x ^ 3 := by
    have hp : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hD.le
    nlinarith only [mul_nonneg (sq_nonneg (x - 1)) (by linarith : 0 ≤ x + 2)]
  have hm := mul_le_mul_of_nonneg_left (hx.trans hu) hD.le
  rw [mul_sub, mul_div_cancel₀ _ hD.ne', mul_left_comm _ 3,
    show (D : ℝ) * x = d from mul_div_cancel₀ _ hD.ne'] at hm
  rw [show 72 * (r : ℝ) ^ 2 = 24 * (r : ℝ) ^ 2 * 3 by ring, ← div_div]
  linarith only [hm]

/-- A loss linear in the product of the two dimension gaps. -/
theorem dimension_loss (hr : 0 < r) (ha : 0 < α)
    (hl : (r - 1) * Fintype.card L + α ≤ Fintype.card X)
    (hh : Fintype.card R + β ≤ r * Fintype.card Y)
    (hd : 0 < d) (h : omegaProj d ∈ closure (outputs e f r d)) :
    (d : ℝ) + (α : ℝ) * β / (72 * (r : ℝ) ^ 2) ≤ D := by
  have he := closure_cut e f hd h
  have hu := dimension_overlap e f hr ha hl hh hd he h
  rw [omegaProj_mul_self, trace_omegaProj hd, Complex.one_re, mul_one] at hu
  exact loss_of_overlap (hd.trans_le he) hu

/-- Integer form for crossed arms of sizes `m,n`. The second
identification allows any ordering of the receiver's `m*n` levels. -/
theorem crossed_loss {m n : ℕ} [NeZero n] (f : Fin (m * n) ≃ Fin n × Fin m)
    (hr : 0 < r) (hl : (r - 1) * n < m) (hu : m ≤ r * n) (hd : 0 < d)
    (h : omegaProj d ∈ closure (outputs finProdFinEquiv.symm f r d)) :
    72 * r ^ 2 * d + (m - (r - 1) * n) * (r * n - m) ≤ 72 * r ^ 2 * (m * n) := by
  have hv := dimension_loss finProdFinEquiv.symm f (α := m - (r - 1) * n)
    (β := r * n - m) hr (by omega)
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega) hd h
  let c := 72 * (r : ℝ) ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hh := mul_le_mul_of_nonneg_left hv hc.le
  rw [mul_add, mul_div_cancel₀ _ hc.ne'] at hh
  unfold c at hh
  exact_mod_cast hh

/-- Uniform fractional loss for a shared qubit pair and arms
`3k, 2k`. The ordinary cut would allow `1728 k²` on the right. -/
theorem qubit_scaled {k : ℕ} (hk : 0 < k) (hd : 0 < d)
    (f : Fin (3 * k * (2 * k)) ≃ Fin (2 * k) × Fin (3 * k))
    (h : omegaProj d ∈ closure (outputs (finProdFinEquiv (m := 3 * k) (n := 2 * k)).symm
      f 2 d)) :
    288 * d ≤ 1727 * k ^ 2 := by
  let : NeZero (2 * k) := ⟨by omega⟩
  have hv := crossed_loss f (by decide) (by omega) (by omega) hd h
  rw [show 3 * k - (2 - 1) * (2 * k) = k by omega,
    show 2 * (2 * k) - 3 * k = k by omega] at hv
  nlinarith only [hv]

end QuantumCircuit.TwoRelay
