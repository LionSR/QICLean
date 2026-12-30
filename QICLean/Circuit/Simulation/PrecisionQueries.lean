/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Simulation.LocalQueries
public import QICLean.Circuit.Simulation.LocalExpansion
public import QICLean.ManyBody.Dynamics.OperatorGrowth
import Mathlib.Analysis.Real.Pi.Bounds
import QICLean.Analysis.Exponential.CommutingTransport

/-!
# The short-time cost of high precision

A word P with normalized coefficient a in an evolved observable gives the
input density (1 + P) / dim. A change of axes conditioned on one bit
per site of its support turns a local mean into a times a parity sign.
There is no extra evolution time. This gives query lower bounds even
for arbitrarily short times.

For longer times we also allow repeated records, applying multiple
windows of local fields before the input-independent pulse schedule.

For one bit per site on a graph with at least quadratic lower growth
and bounded incident strength, the two bounds give the joint scaling
in size, duration and accuracy. This includes every finite cube of
dimension at least two. Embedded squares give sharper constants.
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

variable {J z : ℝ} {n L : ℕ}

/-- Uniform short-time query bound for any load at each site. -/
theorem simulationCost_short (x : V) (hz : 2 ≤ z) (hJ : 0 ≤ J)
    (hg : ∀ x, ∑ e with x ∈ G.pair e, G.weight e ≤ J)
    (ht : 16 * J * z ^ 2 * T ≤ 1) (hn : 0 < n) (he : 4 / z ^ (n + 1) ≤ δ) :
    simulationCost G x m T δ ≤ 3 * n := by
  apply Nat.sInf_le
  change SimulationBound G x m T δ _
  by_cases hm : m = 0
  · subst m
    intro X _ _ f p
    exact (simulationBound_register G x 0 T (le_trans (by positivity) he) X f p).approx
      (by simp) fun _ ↦ by simp
  have : Nonempty (Fin m × V) := ⟨(⟨0,Nat.pos_of_ne_zero hm⟩,x)⟩
  intro X _ _ f p
  obtain ⟨U,ρ,B,hp,hρ,h₁,hs,hb,hB,hf⟩ := p
  rw [← funext hf]
  exact (program_query_short hz hJ hg hp ht hs hb hB hρ h₁ hn).approx le_rfl fun b ↦
    by simpa using he

omit [Fintype V] [Fintype E] in
private theorem subsquare (h : G.Square w L j) (hn : n ≤ L) : G.Square w n j :=
  ⟨fun i k i' k' a b c d ↦ h.injective i k i' k' (a.trans_le hn) (b.trans_le hn)
    (c.trans_le hn) (d.trans_le hn),
    fun i k a b ↦ h.row i k (a.trans_le hn) (b.trans_le hn),
    fun i k a b ↦ h.col i k (a.trans_le hn) (b.trans_le hn)⟩

/-- Accuracy is limited by the next dyadic square that does not fit
in the query budget. The ambient graph may be larger than the square. -/
theorem simulationCost_threshold (h : G.Square w L j) (hj : 0 < j)
    (ht : 0 ≤ T) (hp : j * T ≤ Real.pi) (hm : 0 < m) (hδ : 0 ≤ δ) :
    let N := 2 * simulationCost G (w 0 0) m T δ + 1
    L ^ 2 ≤ 4 * N ∨ (j * T / (4 * Real.pi)) ^ (8 * N) ≤ δ := by
  intro N
  have hn : 0 < N := Nat.succ_pos _
  let l := Nat.log 4 N + 1
  have hn' : N < 4 ^ l := Nat.lt_pow_succ_log_self (by decide) _
  have hl : 4 ^ l ≤ 4 * N := by
    rw [show l = Nat.log 4 N + 1 by rfl, pow_succ', Nat.mul_le_mul_left_iff (by decide)]
    exact Nat.pow_log_le_self _ hn.ne'
  have he : (2 ^ l * 1) ^ 2 = 4 ^ l := by
    rw [mul_one, ← pow_mul, mul_comm l, pow_mul]
    norm_num
  by_cases hd : L ^ 2 ≤ 4 * N
  · exact .inl hd
  right
  have hg := subsquare (n := 2 ^ l * 1) h
    ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (he.le.trans (hl.trans (le_of_not_ge hd))))
  have h₀ := Real.pi_pos
  refine (pow_le_pow_of_le_one (by positivity : 0 ≤ j * T / (4 * Real.pi))
    ((div_le_one (by positivity)).mpr (by linarith)) (by omega : 2 * 1 * 4 ^ l ≤ 8 * N)).trans ?_
  by_contra! ha
  rw [show j * T / (4 * Real.pi) = (j * T / Real.pi) / 4 by ring] at ha
  have htime : Real.pi * ((1 : ℕ) * (j * T / Real.pi) + ((1 : ℕ) - 1 : ℝ) / 2) / j ≤ T := by
    apply le_of_eq
    push_cast
    field_simp
    ring
  exact hn'.not_ge (he.ge.trans (simulationCost_square hg (by decide) hj
    (by positivity) ((div_le_one h₀).mpr hp) htime hm hδ ha))

/-- Logarithmic accuracy scale in the short-time regime. -/
noncomputable def resolution (z δ : ℝ) : ℝ := Real.log δ⁻¹ / Real.log z

private theorem resolution_nonneg (hz : 2 ≤ z) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    0 ≤ resolution z δ :=
  div_nonneg (Real.log_nonneg ((one_le_inv₀ hδ).mpr h₁)) (Real.log_nonneg (by linarith))

private theorem resolution_tail (hz : 2 ≤ z) (hδ : 0 < δ) :
    4 / z ^ (⌈resolution z δ⌉₊ + 1 + 1) ≤ δ := by
  let k := ⌈resolution z δ⌉₊
  have hp : 0 < z := by linarith
  have h : δ⁻¹ ≤ z ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact (div_le_iff₀ (Real.log_pos (by linarith : 1 < z))).mp
      (Nat.le_ceil (resolution z δ))
  rw [div_le_iff₀ (by positivity), pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
  calc
    (4:ℝ) = 1 * 2 * 2 := by norm_num
    _ ≤ _ := by
      gcongr
      rw [mul_comm δ]
      exact (inv_le_iff_one_le_mul₀ hδ).mp h

private theorem resolution_of_power (hz : 2 ≤ z) (hδ : 0 < δ)
    {A N : ℕ} {c : ℝ} (he : (z ^ A)⁻¹ ≤ c) (ha : c ^ N ≤ δ) :
    resolution z δ ≤ (N : ℝ) * A := by
  have hz' : 0 < z := by linarith
  have hb : δ⁻¹ ≤ (z ^ A) ^ N := by
    have hl := (pow_le_pow_left₀ (by positivity) he N).trans ha
    rw [inv_pow] at hl
    simpa only [inv_inv] using
      (inv_le_inv₀ hδ (by positivity : 0 < ((z ^ A) ^ N)⁻¹)).mpr hl
  have hl := Real.log_le_log (inv_pos.mpr hδ) hb
  rw [Real.log_pow, Real.log_pow] at hl
  rw [resolution, div_le_iff₀ (Real.log_pos (by linarith : 1 < z)), mul_assoc]
  exact hl

private theorem resolution_le (hz : 2 ≤ z) (hδ : 0 < δ)
    (h : 64 * j * z ^ 2 * T = 1) {N : ℕ}
    (ha : (j * T / (4 * Real.pi)) ^ (8 * N) ≤ δ) : resolution z δ ≤ 96 * N := by
  have hz' : 0 < z := by linarith
  have hπ := Real.pi_pos
  have hz₁ : 256 * Real.pi ≤ z ^ 10 := calc
    _ ≤ (2:ℝ) ^ 10 := by linarith [Real.pi_lt_four]
    _ ≤ _ := by gcongr
  have ht : j * T = (64 * z ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
  have he : (z ^ 12)⁻¹ ≤ j * T / (4 * Real.pi) := by
    rw [ht]
    field_simp
    linarith
  have hl := resolution_of_power hz hδ he ha
  push_cast at hl
  linarith

/-- No dependence on the load in the precision term. The full register
always gives an independent upper bound. -/
theorem simulationCost_resolution (x : V) (hz : 2 ≤ z) (hJ : 0 ≤ J)
    (hg : ∀ x, ∑ e with x ∈ G.pair e, G.weight e ≤ J) (ht : 16 * J * z ^ 2 * T ≤ 1)
    (hm : 0 < m) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    (simulationCost G x m T δ : ℝ) + 1 ≤
      7 * min (m * (Fintype.card V : ℝ)) (1 + resolution z δ) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 7)]
  refine le_min ?_ ?_
  · have hr : simulationCost G x m T δ ≤ m * Fintype.card V :=
      Nat.sInf_le (show m * Fintype.card V ∈ {k | SimulationBound G x m T δ k} from
        simulationBound_register G x m T hδ.le)
    have : Nonempty V := ⟨x⟩
    have hpos : 1 ≤ m * Fintype.card V := Nat.succ_le_of_lt (by positivity)
    exact_mod_cast (show simulationCost G x m T δ + 1 ≤ 7 * (m * Fintype.card V) by omega)
  have hc := resolution_nonneg hz hδ h₁
  have hn := simulationCost_short (m := m) x hz hJ hg ht (Nat.succ_pos _)
    (resolution_tail hz hδ)
  have hh : (simulationCost G x m T δ : ℝ) ≤ 3 * ((⌈resolution z δ⌉₊ : ℝ) + 1) := by
    exact_mod_cast hn
  linarith [Nat.ceil_lt_add_one hc]

/-- Sharp joint time, precision and size dependence for one record
per site in a square. For higher loads the two bounds still agree
until the number of required calls reaches the number of sites. -/
theorem simulationCost_precision (h : G.Square w L j) (hj : 0 < j)
    (hg : ∀ x, ∑ e with x ∈ G.pair e, G.weight e ≤ 4 * j)
    (hz : 2 ≤ z) (ht : 64 * j * z ^ 2 * T = 1)
    (hm : 0 < m) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    let C := simulationCost G (w 0 0) m T δ
    min ((L : ℝ) ^ 2) (1 + resolution z δ) ≤ 192 * ((C : ℝ) + 1) ∧
      (C : ℝ) + 1 ≤ 7 * min (m * (Fintype.card V : ℝ)) (1 + resolution z δ) := by
  intro C
  have hz' : 0 < z := by linarith
  have htime : 0 ≤ T := by
    rw [show T = (64 * j * z ^ 2)⁻¹ from eq_inv_of_mul_eq_one_right ht]
    positivity
  have hpi : j * T ≤ Real.pi := by
    rw [show j * T = (64 * z ^ 2)⁻¹ from eq_inv_of_mul_eq_one_right (by linarith)]
    exact (inv_le_one_of_one_le₀ (by nlinarith)).trans (by linarith [Real.pi_gt_three])
  refine ⟨?_,simulationCost_resolution _ hz (by positivity) hg (by linarith) hm hδ h₁⟩
  rcases simulationCost_threshold h hj htime hpi hm hδ.le with hsize | hres
  · refine (min_le_left _ _).trans ?_
    exact_mod_cast (show L ^ 2 ≤ 192 * (C + 1) by change L ^ 2 ≤ 4 * (2 * C + 1) at hsize; omega)
  refine (min_le_right _ _).trans ?_
  have hl : resolution z δ ≤ 96 * ((2 * C + 1 : ℕ) : ℝ) := resolution_le hz hδ ht hres
  push_cast at hl
  linarith [(Nat.cast_nonneg (α := ℝ) C)]

open ManyBody.WeakLink.Fibre

private def coords (d : ℕ) (i k : ℕ) : Vertex (Fin (d + 1)) d :=
  (⟨min i d, by omega⟩,⟨min k d, by omega⟩)

private theorem plane_square (d : ℕ) (hj : 0 < j) :
    ((path d).graph d (fun _ ↦ hj.le) hj).Square (coords d) (d + 1) j := by
  constructor
  · intro i k i' k' hi hk hi' hk' he
    have h₁ := congrArg (fun v : Vertex (Fin (d + 1)) d ↦ v.1.val) he
    have h₂ := congrArg (fun v : Vertex (Fin (d + 1)) d ↦ v.2.val) he
    simp only [coords] at h₁ h₂
    omega
  · intro i k hi hk
    let p : Fin d := ⟨i,by omega⟩
    let y := (coords d i k).2
    have he : (p.castSucc,y) = coords d i k := Prod.ext (Fin.ext (by simp [coords,p]; omega)) rfl
    have he' : (p.succ,y) = coords d (i+1) k := Prod.ext (Fin.ext (by simp [coords,p]; omega)) rfl
    refine ⟨Sum.inl (p,y),?_,le_rfl⟩
    exact congrArg₂ (fun a b ↦ ({a,b} : Finset (Vertex (Fin (d + 1)) d))) he he'
  intro i k hi hk
  let p : Fin d := ⟨k,by omega⟩
  let y := (coords d i k).1
  have he : (y,p.castSucc) = coords d i k := Prod.ext rfl (Fin.ext (by simp [coords,p]; omega))
  have he' : (y,p.succ) = coords d i (k+1) := Prod.ext rfl (Fin.ext (by simp [coords,p]; omega))
  refine ⟨Sum.inr (y,p),?_,le_rfl⟩
  exact congrArg₂ (fun a b ↦ ({a,b} : Finset (Vertex (Fin (d + 1)) d))) he he'

private theorem short_scale {u : ℝ} (hu : 0 < u) (hu' : 4 * u ≤ 1) :
    2 ≤ (Real.sqrt u)⁻¹ ∧ u * (Real.sqrt u)⁻¹ ^ 2 = 1 := by
  constructor
  · have h : Real.sqrt u ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    simpa using (inv_le_inv₀ (by norm_num : (0:ℝ) < 1 / 2)
      (by positivity : 0 < Real.sqrt u)).mpr h
  rw [inv_pow, Real.sq_sqrt hu.le]
  field_simp

/-- Any finite nearest-neighbour square, including non-dyadic sides.
One independent bit at each site. The same constants work uniformly
in the lattice size, duration and accuracy. -/
theorem simulationCost_plane (d : ℕ) (hj : 0 < j) (ht : 0 < T) (hs : 256 * j * T ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    let C := simulationCost ((path d).graph d (fun _ ↦ hj.le) hj) (0,0) 1 T δ
    let R := min ((d + 1 : ℝ) ^ 2) (1 + resolution (Real.sqrt (64 * j * T))⁻¹ δ)
    R ≤ 192 * ((C : ℝ) + 1) ∧ (C : ℝ) + 1 ≤ 7 * R := by
  obtain ⟨hz,he⟩ := short_scale (by positivity : 0 < 64 * j * T) (by linarith)
  have hr : 64 * j * (Real.sqrt (64 * j * T))⁻¹ ^ 2 * T = 1 := by linarith
  have he (x : Vertex (Fin (d + 1)) d) :
      ∑ e with x ∈ ((path d).graph d (fun _ ↦ hj.le) hj).pair e,
        ((path d).graph d (fun _ ↦ hj.le) hj).weight e ≤ 4 * j := by
    refine ((path_netBound d).regular.incident (fun _ ↦ hj.le) hj x).trans ?_
    norm_num
    linarith
  have ha := simulationCost_precision (plane_square d hj) hj he hz hr
    (by decide : 0 < 1) hδ h₁
  simpa only [Vertex, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, one_mul, pow_two, show coords d 0 0 = (0,0) from
      Prod.ext (Fin.ext (Nat.zero_min d)) (Fin.ext (Nat.zero_min d))] using ha

variable {I : Type} {F : Fibre V I} {D C Δ : ℕ}

/-- For graphs of at least quadratic growth there is an obstruction at
every query budget, up to the full volume. No maximum degree is needed. -/
theorem simulationCost_threshold_of_growth (hf : F.Realized G j)
    (hg : F.LowerGrowth D C) (hD : 2 ≤ D) (hj : 0 < j) (x : V)
    (ht : 0 ≤ T) (hp : j * T ≤ Real.pi) (hm : 0 < m) (hδ : 0 ≤ δ) :
    let N := 2 * simulationCost G x m T δ + 2
    Fintype.card V < N ∨ (j * T / (4 * Real.pi)) ^ (4 * (6 ^ D * C * N)) ≤ δ := by
  intro N
  by_cases h : Fintype.card V < N
  · exact .inl h
  right
  by_contra! ha
  have hn : 0 < N := by unfold N; omega
  obtain ⟨A,hn',hs⟩ := hf.spreads hg hD hj x hn (Nat.le_of_not_gt h)
    (by decide : 0 < 1) (by positivity : 0 ≤ j * T / Real.pi)
    ((div_le_one Real.pi_pos).mpr hp)
  simp only [Nat.cast_one,one_mul,sub_self,zero_div,add_zero,one_pow,Nat.div_one] at hs
  rw [show Real.pi * (j * T / Real.pi) / j = T by field_simp,
    show j * T / Real.pi / 4 = j * T / (4 * Real.pi) by ring] at hs
  have hu := simulationCost_spreads hs hm hδ ha
  rw [hn'] at hu
  unfold N at hu
  omega

private theorem growth_angle (hz : 2 ≤ z) (h : 16 * (Δ * j) * z ^ 2 * T = 1) :
    (z ^ (10+Δ))⁻¹ ≤ j * T / (4 * Real.pi) := by
  have hz' : 0 < z := by linarith
  have hΔ : (Δ : ℝ) ≤ 2 ^ Δ := by exact_mod_cast (Nat.lt_two_pow_self (n:=Δ)).le
  have h₁ : 64 * Real.pi * Δ ≤ z ^ (8+Δ) := calc
    _ ≤ 2 ^ 8 * (2 : ℝ) ^ Δ := by
      gcongr
      linarith [Real.pi_lt_four]
    _ = 2 ^ (8+Δ) := (pow_add _ _ _).symm
    _ ≤ _ := by gcongr
  have ht : 0 < j * T := by
    by_contra! ht
    have := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ 16 * (Δ : ℝ) * z ^ 2) ht
    linarith
  rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm _ (z ^ _), ← mul_div_assoc,
    le_div_iff₀ (by positivity),one_mul]
  rw [show 10+Δ = 8+Δ+2 by omega,pow_add]
  calc
    _ = (64 * Real.pi * Δ) * z ^ 2 * (j*T) := by linear_combination -4 * Real.pi * h
    _ ≤ _ := by gcongr

/-- For every output in a graph with uniform lower growth and bounded
incident strength. The two bounds match for one bit per site, uniformly
in the number of sites, time and precision. -/
theorem simulationCost_growth (hf : F.Realized G j)
    (hg : F.LowerGrowth D C) (hD : 2 ≤ D) (hj : 0 < j) (x : V)
    (hΔ : 0 < Δ) (hv : ∀ v, ∑ e with v ∈ G.pair e, G.weight e ≤ Δ * j)
    (ht : 0 < T) (hs : 64 * (Δ * j) * T ≤ 1)
    (hm : 0 < m) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    let Q' := simulationCost G x m T δ
    let H := resolution (Real.sqrt (16 * (Δ * j) * T))⁻¹ δ
    min (Fintype.card V : ℝ) (1 + H) ≤
        (8 * 6 ^ D * C * (10 + Δ) + 2 : ℝ) * (Q' + 1 : ℝ) ∧
      (Q' + 1 : ℝ) ≤ 7 * min (m * (Fintype.card V : ℝ)) (1 + H) := by
  intro q H
  have hdt : (1:ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hpi : j * T ≤ Real.pi := by
    have h' := mul_le_mul_of_nonneg_right hdt (by positivity : 0 ≤ j * T)
    linarith [Real.pi_gt_three]
  let z := (Real.sqrt (16 * (Δ * j) * T))⁻¹
  obtain ⟨hz,he⟩ := short_scale (by positivity : 0 < 16 * (Δ * j) * T) (by linarith)
  have ha : 16 * (Δ * j) * z ^ 2 * T = 1 := by unfold z; linarith
  refine ⟨?_,simulationCost_resolution x hz (by positivity) hv ha.le hm hδ h₁⟩
  have hq := simulationCost_threshold_of_growth hf hg hD hj x ht.le hpi hm hδ.le
  change Fintype.card V < 2*q+2 ∨ _ at hq
  rcases hq with hl | hl
  · refine (min_le_left _ _).trans ?_
    have hl' : (Fintype.card V : ℝ) < 2 * q + 2 := by exact_mod_cast hl
    rw [← mul_add_one] at hl'
    exact hl'.le.trans (by gcongr; exact le_add_of_nonneg_left (by positivity))
  refine (min_le_right _ _).trans ?_
  have hb : H ≤ ((4 * (6 ^ D * C * (2*q+2)) : ℕ) : ℝ) * (↑(10+Δ : ℕ) : ℝ) :=
    resolution_of_power hz hδ (growth_angle hz ha) hl
  push_cast at hb
  linarith [Nat.cast_nonneg (α:=ℝ) q]

private theorem cube_card (D d : ℕ) :
    Fintype.card (BoxSite d (List.replicate D d)) = (d+1) ^ (D+1) := by
  induction D with
  | zero => exact (Fintype.card_fin (d+1)).trans (pow_one _).symm
  | succ D ih =>
    rw [List.replicate_succ]
    change Fintype.card (Fin (d+1) × BoxSite d (List.replicate D d)) = _
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ' _ (D+1)]

/-- A cube of arbitrary dimension q = D+2, arbitrary side d+1,
arbitrary output site, and one record per site. -/
theorem simulationCost_cube (D d : ℕ) (x : Vertex (BoxSite d (List.replicate D d)) d)
    (hj : 0 < j) (ht : 0 < T) (hs : 128 * (D + 2 : ℝ) * j * T ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    let q := D + 2
    let G := (box d (List.replicate D d)).graph d (fun _ ↦ hj.le) hj
    let N := simulationCost G x 1 T δ
    let H := resolution (Real.sqrt (32 * q * j * T))⁻¹ δ
    let R := min ((d+1 : ℝ) ^ q) (1 + H)
    R ≤ (8 * 6 ^ q * (q : ℝ) ^ q * (10 + 2*q) + 2 : ℝ) * (N + 1 : ℝ) ∧
      (N + 1 : ℝ) ≤ 7 * R := by
  intro q G N H R
  have hf : (box d (List.replicate D d)).BoxGrowth (List.replicate (D+1) d) := by
    rw [List.replicate_succ]
    exact box_growth _ _
  have hg : ((path d).prod (box d (List.replicate D d))).BoxGrowth (List.replicate q d) := by
    rw [show q = D+1+1 from rfl,List.replicate_succ]
    exact (path_boxGrowth d).prod hf
  have ha := realized_graph hf.distance d (fun _ ↦ hj.le) hj (fun _ ↦ le_rfl) le_rfl
  have he (v : Vertex (BoxSite d (List.replicate D d)) d) :
      ∑ e with v ∈ G.pair e, G.weight e ≤ (↑(2*q : ℕ) : ℝ) * j := by
    refine (hf.toNetBound.regular.incident (fun _ ↦ hj.le) hj v).trans ?_
    rw [List.length_replicate]
    unfold q
    push_cast
    linarith
  have hs' : 64 * (↑(2*q : ℕ) * j) * T ≤ 1 := by unfold q; push_cast; linarith
  have hw := simulationCost_growth ha hg.lowerGrowth (by unfold q; omega) hj x
    (by unfold q; omega : 0 < 2*q) he ht hs' (by decide : 0 < 1) hδ h₁
  have hc : Fintype.card (Vertex (BoxSite d (List.replicate D d)) d) = (d+1) ^ q := by
    rw [Fintype.card_prod,Fintype.card_fin,cube_card]
    exact (pow_succ' _ _).symm
  rw [hc,show 16 * (↑(2*q : ℕ) * j) * T = 32 * q * j * T by push_cast; ring] at hw
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,one_mul] using hw

end QuantumCircuit
