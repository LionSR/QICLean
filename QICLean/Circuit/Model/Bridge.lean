/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Repeater.Fidelity
public import QICLean.Circuit.Model.LOCC
import QICLean.Circuit.Core.Coarsen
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

theorem product
    (K : (p : Party) → Matrix (ends D p) (wires D r X Y L R p) ℂ) :
    ProductBranch e f (layout e f r)
      ((piKronecker K).submatrix (flatten D) (Equiv.refl _)) := by
  refine ⟨K (false, false), Matrix.of fun u y ↦ K (false, true) y u,
    fun j ↦ Matrix.of fun l x ↦ K (true, false) () (l, x, j),
    fun j ↦ Matrix.of fun u y ↦ K (true, true) () (u, y, j), ?_⟩
  intro y x j j'
  simp only [submatrix_apply, Equiv.refl_apply, piKronecker_apply,
    Fintype.prod_prod_type, Fintype.prod_bool, flatten, layout, Equiv.coe_fn_mk,
    of_apply]
  ac_rfl

variable [Fintype X] [Fintype Y] [Fintype L] [Fintype R]
  [DecidableEq X] [DecidableEq Y] [DecidableEq L] [DecidableEq R]

/-- The observed output of the four-party circuit on the five pairs. -/
def result (Φ : Protocol D r d X Y L R) : Matrix (Pair d) (Pair d) ℂ :=
  (Φ (state (layout e f r))).submatrix (flatten d) (flatten d)

/-- The complete records of an adaptive circuit give a trace-preserving
family of product operators in the two-relay layout. -/
theorem branches {Φ : Protocol D r D X Y L R} (h : IsFiniteRoundLOCC Party Φ) :
    ∃ K : KrausFamily (Config (wires D r X Y L R)) (Pair D),
      K.IsTP ∧ (∀ i, ProductBranch e f (layout e f r) (K.op i)) ∧
      K.map (state (layout e f r)) = result e f Φ := by
  obtain ⟨c, hc, rfl⟩ := isFiniteRoundLOCC_iff.mp h
  refine ⟨(c.krausFamily KrausGate.ev).reindex (Equiv.refl _) (flatten D),
    (c.isTP_krausFamily KrausGate.ev hc).reindex _ _, ?_, ?_⟩
  · change ∀ i : c.Index, ProductBranch e f (layout e f r) ((c.kraus KrausGate.ev i).submatrix
      (flatten D) (Equiv.refl _))
    intro i
    rw [c.kraus_eq_piKronecker_partyKraus KrausGate.ev i]
    exact product e f _
  exact Layer.map_submatrix_of_op (K := c.krausFamily KrausGate.ev)
    (K' := (c.krausFamily KrausGate.ev).reindex (Equiv.refl _) (flatten D))
    (Equiv.refl _) (Equiv.refl _) (flatten D) (fun _ ↦ rfl) (state (layout e f r))


/-- The receiver cut, with all other parties allowed to collaborate.
The input may be any positive semidefinite matrix. -/
theorem receiver_cut {Φ : Protocol D r d X Y L R} (h : IsFiniteRoundLOCC Party Φ)
    (hd : 0 < d) {ρ : Matrix (Config (wires D r X Y L R)) (Config (wires D r X Y L R)) ℂ}
    (hρ : ρ.PosSemidef)
    (he : (Φ ρ).submatrix (flatten d) (flatten d) = omegaProj d) :
    d ≤ D := by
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
  have hs : S.map (ρ.submatrix split split) = omegaProj d := by
    refine Eq.trans ?_ he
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
  have hu := S.le_card_of_map_eq_omegaProj hd (hρ.submatrix split) hs
  exact (hu.trans (min_le_left _ _)).trans_eq (Fintype.card_fin D)

/-- Strict loss relative to the cut under arbitrary finite-round LOCC. -/
theorem strict_cut [Nonempty Y] (hD : 0 < D) (hr : 0 < r)
    (hl : (r - 1) * Fintype.card L < Fintype.card X)
    (hu : Fintype.card R < r * Fintype.card Y)
    {Φ : Protocol D r d X Y L R} (h : IsFiniteRoundLOCC Party Φ)
    (hd : 0 < d) (he : result e f Φ = omegaProj d) :
    d < D := by
  have hp : (state (layout e f r)).PosSemidef := by
    rw [state, input_eq]
    exact (((omegaProj_posSemidef D).kronecker (omegaProj_posSemidef D)).submatrix
      _).mul_mul_conjTranspose_same _
  refine lt_of_le_of_ne (receiver_cut h hd hp he) ?_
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

end QuantumCircuit.TwoRelay
