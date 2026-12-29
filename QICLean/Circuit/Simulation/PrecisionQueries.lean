/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Simulation.LocalQueries
public import QICLean.ManyBody.Dynamics.OperatorWeight
import QICLean.Analysis.Exponential.CommutingTransport

/-!
# Precision lower bounds from operator weight

A word P with normalized coefficient a in an evolved observable gives the
input density (1 + P) / dim. A change of axes conditioned on one bit
per site of its support turns a local mean into a times a parity sign.
There is no extra evolution time. This gives query lower bounds even
for arbitrarily short times.

For longer times we also allow repeated records, applying multiple
windows of local fields before the input-independent pulse schedule.
-/

@[expose] public section

open Matrix ManyBody ManyBody.WeakLink ManyBody.WeakLink.LayeredGraph
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumCircuit

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : LayeredGraph V E} {x y : V} {S D : Finset V} {a t s r : ℝ}

local notation "Q" => (fun _ : V ↦ Fin 2)
local notation "Op" => Matrix (Config Q) (Config Q) ℂ
local notation "Axis" => Matrix (Fin 2) (Fin 2) ℂ
local notation "dimQ" => (Fintype.card (Config Q) : ℂ)

variable {X Z : Axis}
  {P B R : Matrix (Config (fun _ : V ↦ Fin 2)) (Config (fun _ : V ↦ Fin 2)) ℂ}
  {U : (V → Bool) → Matrix (Config (fun _ : V ↦ Fin 2)) (Config (fun _ : V ↦ Fin 2)) ℂ}

private noncomputable def axis (X : Axis) (y : V) (b : V → Bool) : Op :=
  if b y then placeAt y X else 1

private theorem axis_unitary (f : Frame X Z) (y : V) (b : V → Bool) :
    axis X y b ∈ unitary Op := by
  unfold axis
  split
  · exact placeAt_mem_unitaryGroup f.ux
  exact one_mem _

private theorem axis_support (X : Axis) (y : V) (b : V → Bool) :
    axis X y b ∈ supportedOperators Q {y} := by
  unfold axis
  split
  · exact placeAt_mem_supportedOperators _ _
  exact one_mem _

private theorem axis_disjoint (f : Frame X Z) (b : V → Bool) (hy : y ∉ D)
    (h : B ∈ supportedOperators Q D) :
    (axis X y b)ᴴ * B * axis X y b = B := by
  have hc := commute_of_mem_supportedOperators_of_disjoint h (axis_support X y b)
    (Finset.disjoint_singleton_right.mpr hy)
  have hu : (axis X y b)ᴴ * axis X y b = 1 := (axis_unitary f y b).1
  rw [Matrix.mul_assoc, hc.eq, ← Matrix.mul_assoc, hu, Matrix.one_mul]

private noncomputable def changeSlice (f : Frame X Z) (H : G.Slice Q id Finset.univ)
    (y : V) : G.Slice Q id Finset.univ where
  term b e := (axis X y b)ᴴ * H.term b e * axis X y b
  allowed b e := by
    obtain ⟨hh,hs,hb⟩ := H.allowed b e
    have hu := axis_unitary f y b
    refine ⟨?_,?_,?_⟩
    · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hh.eq, Matrix.mul_assoc]
    · by_cases hy : y ∈ G.pair e
      · have h := supportedOperators_mono (Finset.singleton_subset_iff.mpr hy)
          (axis_support X y b)
        exact mul_mem (mul_mem (star_mem h) hs) h
      rw [axis_disjoint f b hy hs]
      exact hs
    · rw [CStarRing.norm_mul_mem_unitary _ hu, ← star_eq_conjTranspose,
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)]
      exact hb
  inactive _ _ h := False.elim (h (Finset.subset_univ _))
  depends e := by
    refine ⟨G.pair e, Finset.card_le_two, fun _ hi ↦ hi, fun b b' hb ↦ ?_⟩
    obtain ⟨I,_,hi,he⟩ := H.depends e
    rw [he b b' fun i hi' ↦ hb i (hi i hi')]
    by_cases hy : y ∈ G.pair e
    · simp only [axis, hb y hy]
    have h := (H.allowed b' e).2.1
    rw [axis_disjoint f b hy h, axis_disjoint f b' hy h]

private theorem changeAxes (f : Frame X Z) (y : V) (p : G.Program Q id Finset.univ t U) :
    G.Program Q id Finset.univ t (fun b ↦ (axis X y b)ᴴ * U b * axis X y b) := by
  induction p with
  | nil =>
    have he (b : V → Bool) : (axis X y b)ᴴ * 1 * axis X y b = 1 := by
      rw [Matrix.mul_one]
      exact (axis_unitary f y b).1
    simp only [he]
    exact .nil
  | @cons t τ W H ht _ ih =>
    have he : (fun b ↦ (axis X y b)ᴴ * (W b * (H.ham b).hermitianUnitaryPath τ) *
        axis X y b) = (fun b ↦ ((axis X y b)ᴴ * W b * axis X y b) *
          ((changeSlice f H y).ham b).hermitianUnitaryPath τ) := by
      funext b
      have hh : (changeSlice f H y).ham b = (axis X y b)ᴴ * H.ham b * axis X y b := by
        simp only [Slice.ham, changeSlice, Matrix.mul_sum, Matrix.sum_mul]
      have hu := axis_unitary f y b
      have hr : axis X y b * (axis X y b)ᴴ = 1 := hu.2
      rw [hh, hermitianUnitaryPath_conjTranspose_mul_mul hu]
      simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ (axis X y b) (axis X y b)ᴴ,
        hr, Matrix.mul_one]
    rw [he]
    exact .cons _ ht ih

private theorem change_sign (f : Frame X Z) (h : Word X D P) (hy : y ∈ D)
    (hxy : y ≠ x) (b : V → Bool) (W : Op) :
    (P * (((axis X y b)ᴴ * W * axis X y b)ᴴ * placeAt x Z *
      ((axis X y b)ᴴ * W * axis X y b))).trace =
    (if b y then -1 else 1) * (P * (Wᴴ * placeAt x Z * W)).trace := by
  let L := axis X y b
  have hc : L * placeAt x Z * Lᴴ = placeAt x Z := by
    have ha : Lᴴ = L := by
      simp only [L, axis]
      split
      · exact (isHermitian_placeAt (X := Q) (v := y) f.hx).eq
      exact conjTranspose_one
    rw [ha]
    simpa only [L, show (axis X y b)ᴴ = axis X y b from ha] using
      axis_disjoint f b (y := y) (by simpa using hxy)
        (placeAt_mem_supportedOperators (X := Q) x Z)
  have hs : L * P * Lᴴ = (if b y then (-1 : ℂ) else 1) • P := by
    simp only [L, axis]
    split
    · rw [(isHermitian_placeAt (X := Q) (v := y) f.hx).eq, h.anti y hy, neg_mul,
        Matrix.mul_assoc, f.sq y, Matrix.mul_one, neg_one_smul]
    simp
  have he : (Lᴴ * W * L)ᴴ * placeAt x Z * (Lᴴ * W * L) =
      Lᴴ * (Wᴴ * (L * placeAt x Z * Lᴴ) * W) * L := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [he, hc, ← Matrix.mul_assoc P _ L, trace_mul_cycle,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hs]
  simp only [Matrix.mul_assoc, Matrix.smul_mul, trace_smul, smul_eq_mul]

private theorem signs (f : Frame X Z) (h : Word X D P)
    (hw : Schedule G.Allowed t B) (he : (P * (Bᴴ * placeAt x Z * B)).trace = a * dimQ)
    (hS : S ⊆ D.erase x) :
    ∃ W, G.Program Q id Finset.univ t W ∧
      ∀ b, (P * ((W b)ᴴ * placeAt x Z * W b)).trace = a * Oracle.parityOn S b * dimQ := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨_, Program.constant id hw, fun b ↦ ?_⟩
    simpa [Oracle.parityOn] using he
  | @insert y S hy ih =>
    obtain ⟨hy',hS'⟩ := Finset.insert_subset_iff.mp hS
    obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hy'
    obtain ⟨W,hW,hb⟩ := ih hS'
    refine ⟨_,changeAxes f y hW,fun b ↦ ?_⟩
    rw [change_sign f h hd hne, hb, Oracle.parityOn, Oracle.parityOn, Finset.prod_insert hy]
    ring

private theorem word_pos (h : Word X D P) : (1 + P).PosSemidef := by
  have he : ((2 : ℂ)⁻¹) • ((1 + P)ᴴ * (1 + P)) = 1 + P := by
    rw [conjTranspose_add, conjTranspose_one, h.hermitian.eq, add_mul, one_mul, mul_add,
      mul_one, h.square, add_comm P 1, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [← he]
  exact (posSemidef_conjTranspose_mul_self _).smul (by positivity)

private theorem trace_axis (f : Frame X Z) (x : V) :
    (placeAt (X := Q) x Z).trace = 0 := by
  have w : Word X {x} (placeAt (X := Q) x Z) := by
    refine ⟨placeAt_mem_supportedOperators _ _, isHermitian_placeAt f.hz, f.swap.sq x, ?_⟩
    intro y hy
    obtain rfl := Finset.mem_singleton.mp hy
    rw [← placeAt_mul, ← placeAt_mul, f.anti, placeAt_neg, neg_neg]
  exact w.trace_zero f (Finset.mem_singleton_self _)

private theorem inv_nat_nonneg (n : ℕ) : 0 ≤ (n : ℂ)⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp only [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im, and_true]
  positivity

private theorem density_response {H : Type} [Fintype H] [DecidableEq H]
    {P C : Matrix H H ℂ} {z d : ℂ} (hd : d ≠ 0) (hc : C.trace = 0)
    (he : (P * C).trace = z * d) :
    ((d⁻¹ • (1 + P)) * C).trace = z := by
  rw [Matrix.smul_mul, trace_smul, add_mul, one_mul, trace_add, he,
    hc, zero_add, smul_eq_mul, mul_comm z, inv_mul_cancel_left₀ hd]

private theorem mean_word {ι : Type} {u : ι → V} {A : (ι → Bool) → Op}
    (f : Frame X Z) (h : Word X D P) (hx : x ∈ D)
    (p : G.Program Q u Finset.univ t A) {g : (ι → Bool) → ℂ}
    (hs : B ∈ supportedOperators Q {x}) (hh : B.IsHermitian) (hu : B ∈ unitary Op)
    (hz : B.trace = 0) (hA : ∀ b, (P * ((A b)ᴴ * B * A b)).trace = g b * dimQ) :
    LocalMean G Q u x t g := by
  have hd : dimQ ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hn : 0 ≤ dimQ⁻¹ := inv_nat_nonneg _
  refine ⟨A,dimQ⁻¹ • (1 + P),B,p,(word_pos h).smul hn,?_,hs,hh,
    (CStarRing.norm_of_mem_unitary hu).le, fun b ↦ ?_⟩
  · rw [trace_smul, trace_add, h.trace_zero f hx, add_zero, trace_one,
      smul_eq_mul, inv_mul_cancel₀ hd]
  have ha : A b * (A b)ᴴ = 1 := (p.schedule b).unitary.2
  apply density_response hd _ (hA b)
  rw [trace_mul_cycle, ha, one_mul, hz]

variable {m : ℕ} {T δ : ℝ}

/-- One bit per site away from the source. The word's coefficient equals
the amplitude of an exact parity response with no extra time. -/
theorem local_parity_of_spreads (h : G.Spreads x S t a) :
    ∃ (I : Finset V) (b : ℝ), S.erase x ⊆ I ∧ a ≤ b ∧
      LocalMean G Q id x t (fun c ↦ b * Oracle.parityOn I c) := by
  obtain ⟨X,Z,hX,hZ,ha,hx,hz⟩ := anticommuting_paulis
  have f := Frame.mk hX hZ hx hz ha
  obtain ⟨W,D,τ,b,hD,hS,hτ,hb,hw,_,P,hp,he⟩ := h X Z f
  obtain ⟨U,hu,hh⟩ := signs f hp hw he (Finset.Subset.refl (D.erase x))
  exact ⟨D.erase x,b, Finset.erase_subset_erase _ hS,hb,mean_word f hp hD (hu.pad hτ)
    (placeAt_mem_supportedOperators _ _) (isHermitian_placeAt f.hz)
    (placeAt_mem_unitaryGroup f.uz) (trace_axis f x) hh⟩

/-- Resolving a scaled parity still requires half as many queries as
there are bits, even for arbitrarily small nonzero amplitude. -/
theorem QueryUpperBound.scaled_parity {ι : Type} [Fintype ι] [DecidableEq ι]
    {I : Finset ι} {q : ℝ} (h : QueryUpperBound (fun b ↦ a * Oracle.parityOn I b) q δ)
    (hδ : 0 ≤ δ) (ha : δ < a) : (I.card : ℝ) ≤ 2 * q := by
  obtain ⟨S,_,_,Γ,Z,_,_,c,ρ,A,hc,_,_,_,_,hv⟩ := h
  have hpos : 0 < a := hδ.trans_lt ha
  have hn : I.card ≤ 2 * c.queryCount := by
    apply c.parity_le_queryCount_of_map KrausGate.ev ρ ((a : ℂ)⁻¹ • A) Oracle.bitQuery_linear
    intro b
    obtain ⟨V,_,hm,he⟩ := hv b
    have h₀ : (a : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [hm, Matrix.mul_smul, trace_smul, smul_eq_mul, ← inv_mul_cancel_left₀ h₀
      (Oracle.parityOn I b), ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos, inv_mul_lt_iff₀ hpos, mul_one]
    exact he.trans_lt ha
  exact (show (I.card : ℝ) ≤ 2 * c.queryCount by exact_mod_cast hn).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))

private theorem cost_parity {ι : Type} {I : Finset ι} {u : ι → V}
    (p : LocalMean G Q u x T (fun b ↦ a * Oracle.parityOn I b))
    (e : ι → Fin m × V) (he : Function.Injective e) (hu : ∀ i, (e i).2 = u i)
    (hδ : 0 ≤ δ) (ha : δ < a) :
    I.card ≤ 2 * simulationCost G x m T δ := by
  have h : LocalMean G Q Prod.snd x T (fun b ↦ a * Oracle.parityOn (I.image e) b) := by
    obtain ⟨W,ρ,B,hW,hρ,h₁,hB,hh,hb,hf⟩ := p
    refine ⟨_,ρ,B,hW.reindex e hu,hρ,h₁,hB,hh,hb,fun b ↦ ?_⟩
    simp only [hf, Oracle.parityOn, Finset.prod_image he.injOn, Function.comp_apply]
  have hl := (simulationCost_bound G x m T hδ Q _ h).scaled_parity hδ ha
  rw [Finset.card_image_of_injective _ he] at hl
  exact_mod_cast hl

/-- A word on N sites forces at least (N-1)/2 ordinary oracle queries
for any absolute precision below its coefficient. -/
theorem simulationCost_spreads (h : G.Spreads x S t a) (hm : 0 < m)
    (hδ : 0 ≤ δ) (ha : δ < a) :
    S.card ≤ 2 * simulationCost G x m t δ + 1 := by
  obtain ⟨I,b,hI,hb,hp⟩ := local_parity_of_spreads h
  have H := (Finset.card_le_card hI).trans
    (cost_parity hp (fun z ↦ (⟨0,hm⟩,z)) (fun _ _ e ↦ congrArg Prod.snd e)
      (fun _ ↦ rfl) hδ (ha.trans_le hb))
  by_cases hx : x ∈ S
  · rw [Finset.card_erase_of_mem hx] at H
    omega
  rw [Finset.erase_eq_of_notMem hx] at H
  omega

private theorem phases_sign {ι : Type} [Fintype ι] {u : ι → V}
    (h : Word X D P) (f : Frame X Z) (hu : ∀ i, u i ∈ D) (hr : 0 < r)
    (b : Fin m × ι → Bool) :
    phases u X r m b * P * (phases u X r m b)ᴴ = Oracle.parity b • P := by
  apply phases_induction (u := u) f.swap hr (fun A z ↦ A * P * Aᴴ = z • P) _ _ _ b
  · simp
  · intro A B p q ha hb
    rw [conjTranspose_mul, Matrix.mul_assoc A B, ← Matrix.mul_assoc, Matrix.mul_assoc A,
      hb, Matrix.mul_smul, Matrix.smul_mul, ha, smul_smul, mul_comm q]
  · intro i
    simp only [conjTranspose_smul, Complex.star_def, Complex.conj_I,
      (isHermitian_placeAt (X := Q) (v := u i) f.hx).eq, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_one_smul]
    rw [h.anti _ (hu i), neg_mul, Matrix.mul_assoc, f.sq, Matrix.mul_one]

private theorem trace_phases {ι : Type} [Fintype ι] {u : ι → V}
    (h : Word X D P) (f : Frame X Z) (hu : ∀ i, u i ∈ D) (hr : 0 < r)
    (he : (P * (Bᴴ * placeAt x Z * B)).trace = a * dimQ) (b : Fin m × ι → Bool) :
    (P * ((B * phases u X r m b)ᴴ * placeAt x Z * (B * phases u X r m b))).trace =
      a * Oracle.parity b * dimQ := by
  let L := phases u X r m b
  have h₀ : P * ((B * L)ᴴ * placeAt x Z * (B * L)) =
      P * Lᴴ * (Bᴴ * placeAt x Z * B) * L := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h₀, trace_mul_cycle, ← Matrix.mul_assoc L, phases_sign h f hu hr,
    Matrix.smul_mul, trace_smul, he, smul_eq_mul]
  ring

/-- Every site reached by the word can carry one bit per phase window,
including the source. Positions outside S need no incident edges. -/
theorem local_windows_of_spreads (h : G.Spreads x S t a)
    (he : ∀ y ∈ S, ∃ e, y ∈ G.pair e ∧ r ≤ G.weight e) (hr : 0 < r)
    (ht : m * (Real.pi / r) + t ≤ T) :
    ∃ b : ℝ, a ≤ b ∧ LocalMean G Q (fun i : Fin m × ↥S ↦ i.2.val) x T
      (fun c ↦ b * Oracle.parity c) := by
  obtain ⟨X,Z,hX,hZ,ha,hx,hz⟩ := anticommuting_paulis
  have f := Frame.mk hX hZ hx hz ha
  obtain ⟨W,D,τ,b,hD,hS,hτ,hb,hw,_,P,hp,h⟩ := h X Z f
  have hf := program_phases (u := (Subtype.val : ↥S → V)) Subtype.val_injective
    (fun i ↦ he i.val i.property) hr f.swap m
  have hu := hf.trans (Program.constant _ hw)
  have hh := trace_phases (m := m) (u := (Subtype.val : ↥S → V)) hp f
    (fun i ↦ hS i.property) hr h
  exact ⟨b,hb,mean_word f hp hD (hu.pad ((add_le_add_right hτ _).trans ht))
    (placeAt_mem_supportedOperators _ _) (isHermitian_placeAt f.hz)
    (placeAt_mem_unitaryGroup f.uz) (trace_axis f x) hh⟩

/-- Query lower bound from a single output word and k phase windows. -/
theorem simulationCost_windows {k : ℕ} (h : G.Spreads x S t a)
    (he : ∀ y ∈ S, ∃ e, y ∈ G.pair e ∧ r ≤ G.weight e) (hr : 0 < r)
    (ht : k * (Real.pi / r) + t ≤ T) (hk : k ≤ m) (hδ : 0 ≤ δ) (ha : δ < a) :
    k * S.card ≤ 2 * simulationCost G x m T δ := by
  obtain ⟨b,hb,hp⟩ := local_windows_of_spreads h he hr ht
  let e : Fin k × ↥S → Fin m × V := Prod.map (Fin.castLE hk) Subtype.val
  have hi : Function.Injective e :=
    (Fin.castLE_injective hk).prodMap Subtype.val_injective
  have hq := cost_parity (I := Finset.univ) hp e hi (fun _ ↦ rfl) hδ (ha.trans_le hb)
  simpa using hq

variable {k d : ℕ} {j p : ℝ} {w : ℕ → ℕ → V}

/-- An explicit obstruction at all time scales of a square array of
side length 2^k d. At d = 1, the time can be arbitrarily short. -/
theorem simulationCost_square (h : G.Square w (2 ^ k * d) j)
    (hd : 0 < d) (hj : 0 < j) (hp : 0 ≤ p) (h₁ : p ≤ 1)
    (ht : Real.pi * (d * p + (d - 1 : ℝ) / 2) / j ≤ T)
    (hm : 0 < m) (hδ : 0 ≤ δ) (ha : δ < (p / 4) ^ (2 * d * 4 ^ k)) :
    (2 ^ k * d) ^ 2 ≤ 2 * simulationCost G (w 0 0) m T δ + 1 := by
  rw [← h.card]
  apply simulationCost_spreads _ hm hδ ha
  exact (h.spreads hd hj hp h₁).mono (Finset.Subset.refl _) ht le_rfl

end QuantumCircuit
