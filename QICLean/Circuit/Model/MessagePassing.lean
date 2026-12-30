/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Algebra.DimensionFlow.Saturation
public import QICLean.Channel.Entanglement.Repeater.OneWay
public import QICLean.Circuit.Core.Channel
public import QICLean.Circuit.Core.Update

/-!
# Communication budgets on finite Kraus circuits

Each nonlocal gate consists of a local isometry, a single ideal quantum
message, and a complete instrument local to the receiver. On every edge
the product of all message dimensions must fit the available dimension.
All local operations and classical reports are free.

A dimension route compiles into a circuit with no dependence of the
subsequent transmissions on the reports. Each branch is proportional to
an isometry on the entire joint input. A single final receiver can
therefore recover all of it by using the reports.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.MessagePassing

open Matrix ManyBody DimensionFlow
open QuantumInfo.Repeater (handoff exchange_handoff uniform_tp)
open scoped Matrix

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- One cell per labelled edge, including parallel edges. -/
abbrev geometry (G : E → V × V) : Geometry V where
  Cell := E
  cell e := {(G e).1, (G e).2}
  cost _ := 1

variable [Fintype V] {G : E → V × V} {X Y Z : V → Type} {d w t : E → ℕ+}

/-- The gate on an edge sends just one register of dimension at most
`r`. Its two local operations are specified on their full input spaces. -/
def Sends (G : E → V × V) (e : E) (r : ℕ+)
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Fintype (Y v)]
    (K : KrausGate ((geometry G).cell e) X Y) : Prop :=
  ∃ (h : (G e).1 ≠ (G e).2) (s : ℕ), 0 < s ∧ s ≤ (r : ℕ) ∧
    ∃ (A : Matrix (Y (G e).1 × Fin s) (X (G e).1) ℂ)
      (B : K.Index → Matrix (Y (G e).2) (Fin s × X (G e).2) ℂ),
      A.IsIsometry ∧ Kraus.IsTP B ∧
      ∀ o, K.op o = (handoff A (B o)).submatrix
        (pairConfigEquiv Y h rfl) (pairConfigEquiv X h rfl)

/-- The indicated factors pay for all the nonlocal gates of the layer. -/
def LayerFits (G : E → V × V) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Fintype (Y v)] (L : Layer (geometry G) KrausGate X Y) (w : E → ℕ+) : Prop :=
  ∀ e : L.cells, Sends (X := X) (Y := Y) G e (w e) (L.gate e)

/-- A per-edge product budget for a circuit. A layer splits off a
factor `w e` for each edge. The remaining factors `t` cover every
continuation. The trace-preservation condition is imposed separately. -/
def Fits (G : E → V × V) : {X Z : V → Type} →
    [∀ v, Fintype (X v)] → [∀ v, DecidableEq (X v)] →
    Circuit (geometry G) KrausGate X Z → (E → ℕ+) → Prop
  | _, _, _, _, .done _, _ => True
  | _, _, _, _, @Circuit.step _ _ _ _ _ _ _ _ _ _ L next, d =>
    ∃ w t : E → ℕ+, w * t ≤ d ∧
      LayerFits G L w ∧ ∀ i, Fits G (next i) t

variable [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

omit [Fintype V] in
theorem Fits.mono {c : Circuit (geometry G) KrausGate X Y} (hc : Fits G c d) (h : d ≤ w) :
    Fits G c w := by
  cases c with
  | done => trivial
  | step L next =>
    obtain ⟨u, t, hle, hs, hn⟩ := hc
    exact ⟨u, t, hle.trans h, hs, hn⟩

omit [Fintype V] in
theorem Fits.comp : {X Y : V → Type} → [∀ v, Fintype (X v)] → [∀ v, DecidableEq (X v)] →
    [∀ v, Fintype (Y v)] → [∀ v, DecidableEq (Y v)] → {d : E → ℕ+} →
    {c : Circuit (geometry G) KrausGate X Y} → {c' : Circuit (geometry G) KrausGate Y Z} →
    Fits G c d → Fits G c' w → Fits G (c.comp c') (d * w)
  | _, _, f₁, δ₁, f₂, δ₂, d, .done _, _, _, hc' => by
    obtain rfl : f₁ = f₂ := Subsingleton.elim _ _
    obtain rfl : δ₁ = δ₂ := Subsingleton.elim _ _
    exact hc'.mono (le_mul_of_one_le_left' (show 1 ≤ d from fun _ ↦ one_le))
  | _, _, _, _, _, _, _, @Circuit.step _ _ _ _ _ _ _ _ _ _ _ next, _, hc, hc' => by
    obtain ⟨u, t, hle, hs, hn⟩ := hc
    refine ⟨u, t * w, ?_, hs, fun i ↦ Fits.comp (c := next i) (hn i) hc'⟩
    rw [← mul_assoc]
    exact mul_le_mul_left hle w

/-- A physical circuit changes local dimensions with a reversible
branch on every outcome. A later correction may act on all outputs. -/
def Transfer (G : E → V × V) (d : E → ℕ+) (X Y : V → Type)
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Fintype (Y v)] : Prop :=
  ∃ c : Circuit (geometry G) KrausGate X Y,
    c.Forall KrausGate.ev KrausFamily.IsTP ∧ c.IsUnbranched ∧ Fits G c d ∧
      ∀ i, ∃ (z : ℂ) (W : Matrix (Config Y) (Config X) ℂ),
        W.IsIsometry ∧ c.kraus KrausGate.ev i = z • W

theorem Transfer.idle (G : E → V × V) (d : E → ℕ+) (X : V → Type)
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] : Transfer G d X X := by
  refine ⟨.done X, trivial, trivial, trivial, fun _ ↦ ⟨1, 1, ?_, ?_⟩⟩
  · simp [IsIsometry]
  simp

variable [∀ v, Fintype (Y v)]

theorem Transfer.mono (h : Transfer G d X Y) (hle : d ≤ w) : Transfer G w X Y := by
  obtain ⟨c, ht, hu, hb, hm⟩ := h
  exact ⟨c, ht, hu, hb.mono hle, hm⟩

theorem Transfer.comp [∀ v, DecidableEq (Y v)] [∀ v, Fintype (Z v)]
    (h : Transfer G d X Y) (h' : Transfer G w Y Z) : Transfer G (d * w) X Z := by
  obtain ⟨c, ht, hu, hb, hm⟩ := h
  obtain ⟨c', ht', hu', hb', hm'⟩ := h'
  refine ⟨c.comp c', ht.comp _ ht', hu.comp hu', hb.comp hb', fun i ↦ ?_⟩
  obtain ⟨z, W, hw, he⟩ := hm (c.compIndexEquiv c' i).1
  obtain ⟨z', W', hw', he'⟩ := hm' (c.compIndexEquiv c' i).2
  refine ⟨z' * z, W' * W, IsIsometry.mul _ _ hw' hw, ?_⟩
  rw [Circuit.kraus_comp, he, he', Matrix.smul_mul, Matrix.mul_smul, smul_smul]



omit [∀ v, Fintype (X v)] in
private theorem place_isometry {D : Finset V} (hY : ∀ v ∉ D, Y v = X v)
    (W : Matrix (RegionConfig Y D) (RegionConfig X D) ℂ) (hw : W.IsIsometry) :
    (placeBetween D hY W).IsIsometry := by
  classical
  unfold IsIsometry
  rw [placeBetween_conjTranspose, placeBetween_mul, hw, placeBetween_eq_place, place_one]

private theorem transfer_of_gate (e : E) (r : ℕ+)
    (hY : ∀ v ∉ (geometry G).cell e, Y v = X v)
    (K : KrausGate ((geometry G).cell e) X Y) (hk : K.IsTP) (hs : Sends G e r K)
    (ho : ∀ i, ∃ (z : ℂ)
      (W : Matrix (RegionConfig Y ((geometry G).cell e)) (RegionConfig X ((geometry G).cell e)) ℂ),
      W.IsIsometry ∧ K.op i = z • W) : Transfer G (Pi.mulSingle e r) X Y := by
  classical
  let L : Layer (geometry G) KrausGate X Y := Layer.gateAt e hY K
  refine ⟨Circuit.ofLayer L, ?_, Circuit.isUnbranched_ofLayer _, ?_, ?_⟩
  · refine ⟨Layer.forall_gateAt (Γ := geometry G) (P := KrausFamily.IsTP)
      KrausGate.ev ?_ e hY K hk, fun _ ↦ trivial⟩
    exact (KrausFamily.isUnitary_single (one_mem _)).isTP
  · refine ⟨Pi.mulSingle e r, 1, by simp, ?_, fun _ ↦ trivial⟩
    rintro ⟨i, hi⟩
    have hi' : i = e := Finset.mem_singleton.mp hi
    subst i
    rw [Pi.mulSingle_eq_same]
    exact hs
  intro i
  obtain ⟨z, W, hw, he⟩ := ho (i.1.1 ⟨e, Finset.mem_singleton_self _⟩)
  refine ⟨z, placeBetween _ hY W, place_isometry hY W hw, ?_⟩
  rw [Circuit.kraus_ofLayer]
  dsimp only [L]
  rw [Layer.kraus_gateAt]
  exact (congrArg (placeBetween _ hY) he).trans (placeBetween_smul _ _ _)

/-- Introduce a two-site gate via explicit local operations and the
matrix of a single transmission. -/
theorem Transfer.of_handoff (e : E) (r : ℕ+) (h : (G e).1 ≠ (G e).2)
    (hY : ∀ v ∉ (geometry G).cell e, Y v = X v)
    [Nonempty (X (G e).2)] {s : ℕ} (hs : 0 < s) (hr : s ≤ (r : ℕ))
    (A : Matrix (Y (G e).1 × Fin s) (X (G e).1) ℂ)
    (B : X (G e).2 × X (G e).2 → Matrix (Y (G e).2) (Fin s × X (G e).2) ℂ)
    (W : X (G e).2 × X (G e).2 → Matrix (Y (G e).1 × Y (G e).2)
      (X (G e).1 × X (G e).2) ℂ)
    (ha : A.IsIsometry) (hb : Kraus.IsTP B) (hw : ∀ i, (W i).IsIsometry)
    (ho : ∀ i, handoff A (B i) = (Fintype.card (X (G e).2) : ℂ)⁻¹ • W i) :
    Transfer G (Pi.mulSingle e r) X Y := by
  let K : KrausFamily (X (G e).1 × X (G e).2) (Y (G e).1 × Y (G e).2) :=
    ⟨X (G e).2 × X (G e).2, fun i ↦ handoff A (B i)⟩
  let a := pairConfigEquiv X h rfl
  let b := pairConfigEquiv Y h rfl
  have hk : K.IsTP := by
    change Kraus.IsTP (fun i ↦ handoff A (B i))
    simp_rw [ho]
    exact uniform_tp W hw
  refine transfer_of_gate e r hY (K.reindex a b) (hk.reindex a b)
    ⟨h, s, hs, hr, A, B, ha, hb, fun _ ↦ rfl⟩ ?_
  intro i
  change X (G e).2 × X (G e).2 at i
  refine ⟨(Fintype.card (X (G e).2) : ℂ)⁻¹, reindex b.symm a.symm (W i),
    (hw i).reindex _ _ _, ?_⟩
  change (handoff A (B i)).submatrix b a = _
  rw [ho]
  rfl



/-- Site-dependent basis sets prescribed by their positive dimensions. -/
abbrev Wires (a : V → ℕ+) (v : V) := Fin (a v)

omit [Fintype V] in
private def leftPart {x y : V} (h : x ≠ y) (m n : ℕ+) (a : V → ℕ+) :
    Wires (pair (x, y) m n * a) x ≃ Fin m × Fin (a x) :=
  Fintype.equivOfCardEq (by simp [Wires, pair, h])

omit [Fintype V] in
private def rightPart {x y : V} (h : x ≠ y) (m n : ℕ+) (a : V → ℕ+) :
    Wires (pair (x, y) m n * a) y ≃ Fin n × Fin (a y) :=
  Fintype.equivOfCardEq (by simp [Wires, pair, h.symm])

/-- A dimension exchange is implementable while carrying arbitrary
additional local registers. A loop needs no communication. -/
theorem Transfer.exchange (G : E → V × V) (e : E) {m n r : ℕ+}
    (h : Matrix.Exchange m n r) (a : V → ℕ+) :
    Transfer G (Pi.mulSingle e r) (Wires (pair (G e) m n * a)) (Wires (pair (G e) n m * a)) := by
  by_cases he : (G e).1 = (G e).2
  · have hp : pair (G e) m n = pair (G e) n m := by rw [pair, pair, he, mul_comm]
    rw [hp]
    exact Transfer.idle _ _ _
  obtain ⟨s, hs, hr, A, B, W, ha, hb, hw, ho⟩ :=
    exchange_handoff h (leftPart he m n a) (rightPart he m n a)
      (leftPart he n m a) (rightPart he n m a)
  refine Transfer.of_handoff e r he ?_ hs hr A B W ha hb hw ho
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  simp [Wires, pair, hv.1, hv.2]

variable {a b : V → ℕ+}

/-- Compile a route into a circuit. The induction permits arbitrary
spectators, so parallel composition can be implemented in sequence.
All reports are saved until the end. -/
theorem transfer_of_route_with (h : Route G d a b) (k : V → ℕ+) :
    Transfer G d (Wires (a * k)) (Wires (b * k)) := by
  induction h generalizing k with
  | idle => exact Transfer.idle _ _ _
  | exchange e h => exact Transfer.exchange _ e h k
  | @parallel a b c f u w _ _ ih ih' =>
    have h₁ := ih (c * k)
    have h₂ := ih' (b * k)
    rw [mul_left_comm c, mul_left_comm f] at h₂
    rw [mul_assoc, mul_assoc]
    exact h₁.comp h₂
  | seq _ _ ih ih' => exact (ih k).comp (ih' k)
  | mono _ hle ih => exact (ih k).mono hle

/-- A route gives a trace-preserving circuit in the stated message
budget with every branch proportional to an isometry. -/
theorem transfer_of_route (h : Route G d a b) : Transfer G d (Wires a) (Wires b) := by
  have ht := transfer_of_route_with h 1
  rw [mul_one, mul_one] at ht
  exact ht

/-- Every feasible profile change is implemented on all sufficiently
large powers by a circuit with a nonadaptive transmission schedule. -/
theorem eventually_transfer [Fintype E] (h : Feasible G d a b) :
    ∀ᶠ j : ℕ in Filter.atTop, Transfer G (d ^ j) (Wires (a ^ j)) (Wires (b ^ j)) :=
  h.routable.mono fun _ hj ↦ transfer_of_route hj

end QuantumCircuit.MessagePassing
