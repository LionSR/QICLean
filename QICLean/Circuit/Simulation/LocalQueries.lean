/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.PhaseOracle
public import QICLean.ManyBody.Dynamics.BoxSimulation
import QICLean.Analysis.Exponential.UnitaryEvolution

/-!
# Queries for local Hamiltonian simulation

The target is one local output mean. Each edge term in a time slice may be
controlled by at most two endpoint bits. The time table and ordinary controls
are known, and all computations other than queries are free.

* `LocalMean.query_lower`: a qubit program accesses a constant fraction of
  the propagation volume in a finite anisotropic box. The resulting lower
  bound applies to every adaptive circuit, including its average cost.
* `LocalMean.query_upper`: a single layer of coherent bit queries simulates
  every such mean to fixed error at a matching cost for m ≤ rT/(2π).
* `program_query`: an integrated witness caps the cost even for arbitrarily
  many addresses or switches in time.
* `simulationCost_box`: at all loads m, the least worst-case cost is of
  order min(m,rT) times the propagation volume for fixed dimension and
  accuracy, 0 < j ≤ r and 2π ≤ rT.

See the original no-fast-forwarding reduction of Berry et al. (quant-ph/0508139,
Theorem 3) and the local simulation gate bounds of Haah et al. (arXiv:1801.03922).
We count queries to individual bits, with unrestricted processing and readout.
-/

@[expose] public section

open Matrix ManyBody ManyBody.WeakLink ManyBody.WeakLink.Fibre
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumCircuit

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {X : V → Type} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    {G : LayeredGraph V E} {u : ι → V} {x : V} {T : ℝ}
    {f : (ι → Bool) → ℂ}

/-- A scalar response of a finite program. The Hamiltonian and its unknown
records are local. The input state may be entangled. -/
def LocalMean (G : LayeredGraph V E) (X : V → Type)
    [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    (u : ι → V) (x : V) (T : ℝ) (f : (ι → Bool) → ℂ) : Prop :=
  ∃ (U : (ι → Bool) → Matrix (Config X) (Config X) ℂ)
    (ρ B : Matrix (Config X) (Config X) ℂ),
    G.Program X u Finset.univ T U ∧ ρ.PosSemidef ∧ ρ.trace = 1 ∧
    B ∈ supportedOperators X {x} ∧ B.IsHermitian ∧ ‖B‖ ≤ 1 ∧
    ∀ b, (ρ * ((U b)ᴴ * B * U b)).trace = f b

variable [Fintype ι] {D : Finset V} {U : (ι → Bool) → Matrix (Config X) (Config X) ℂ}
  {ρ B : Matrix (Config X) (Config X) ℂ}

/-- The quantum output of a restricted program is an ordinary bounded
function of the records it can use. -/
theorem readout_of_program (p : G.Program X u D T U)
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) (hb : B.IsHermitian) (hB : ‖B‖ ≤ 1) :
    Readout (LayeredGraph.addresses u D) (fun b ↦ (ρ * ((U b)ᴴ * B * U b)).trace) := by
  constructor
  · intro b
    dsimp only
    have h := (p.schedule b).unitary
    constructor
    · rw [← trace_conjTranspose, conjTranspose_mul, hρ.isHermitian.eq, trace_mul_comm,
        conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hb.eq, mul_assoc]
    refine (hρ.norm_trace_mul_le _).trans ?_
    rw [h₁, Complex.one_re, one_mul, CStarRing.norm_mul_mem_unitary _ h,
      ← Matrix.star_eq_conjTranspose, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem h)]
    exact hB
  intro b b' he
  have he' := p.congr (b := b) (b' := b')
    (fun i hi ↦ he i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
  dsimp only
  rw [he']

variable {Y : Type} [Fintype Y] [DecidableEq Y] {F : Fibre Y E} {n m : ℕ}
    {j r v s : ℝ} {ds : List ℕ}

/-- At most m records at each site. -/
def LoadAtMost (u : ι → V) (m : ℕ) : Prop :=
  ∀ z, (Finset.univ.filter fun i ↦ u i = z).card ≤ m

/-- A single nonadaptive set of input bits suffices at any accuracy,
even when the initial state and measurement are fixed in advance. -/
theorem LocalMean.readout {u : ι → Vertex Y n} {x : Vertex Y n}
    {X : Vertex Y n → Type} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    (g : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r) (hjr : j ≤ r)
    (hb : Balanced ds j r v) (hs : 0 ≤ s)
    (p : LocalMean (F.graph n (fun _ ↦ hj.le) hr) X u x T f) (hm : LoadAtMost u m) :
    ∃ (D : Finset ι) (h : (ι → Bool) → ℂ),
      (D.card : ℝ) ≤ m * (enlargement ds.length s * coneVolume ds n v r T) ∧
      Readout D h ∧ ∀ b, ‖h b - f b‖ ≤ Real.exp (-s) := by
  have : Nonempty Y := ⟨x.2⟩
  obtain ⟨U,ρ,B,hp,hρ,h₁,hsup,hbase,hB,he⟩ := p
  have ht := (hp.schedule (fun _ ↦ false)).nonneg
  obtain ⟨W,hw,herr⟩ := g.simulate hj hr hjr hb hs x hp
  refine ⟨_,_, g.card_addresses x (hj.le.trans hb.1) hr.le ht hs hm,
    readout_of_program hw hρ h₁ hbase hB, fun b ↦ ?_⟩
  rw [← he b, ← trace_sub, ← mul_sub]
  refine (hρ.norm_trace_mul_le _).trans ?_
  rw [h₁, Complex.one_re, one_mul]
  exact (herr B hsup b).trans (mul_le_of_le_one_left (Real.exp_pos _).le hB)

/-- At the same duration as the simulation problem, a qubit program
on the fixed box realizes parity on this many records. -/
theorem LocalMean.exists_parity [Nontrivial Y] (g : F.BoxGrowth ds) (n : ℕ) (y : Y)
    (hj : 0 < j) (hr : 0 < r) (hb : Balanced ds j r v) (ht : 0 ≤ T)
    (hm : 2 * Real.pi * m ≤ r * T) :
    ∃ R : Finset (Vertex Y n),
      coneVolume ds n v r T ≤ (1 + probeScale ds.length) ^ (ds.length + 1) * R.card ∧
      LoadAtMost (fun i : Fin m × ↥R ↦ i.2.val) m ∧
      LocalMean (F.graph n (fun _ ↦ hj.le) hr) (fun _ ↦ Fin 2)
        (fun i : Fin m × ↥R ↦ i.2.val) (line n y 0) T Oracle.parity := by
  obtain ⟨A,Z,hA,hZ,ha,hx,hz⟩ := anticommuting_paulis
  obtain ⟨R,t,W,φ,hR,_,hφ,he⟩ := g.parity_program n y hj hr hb ht
    (LayeredGraph.Frame.mk hA hZ hx hz ha)
  obtain ⟨ht',hp,hm'⟩ := he m hm
  let Q := fun _ : Vertex Y n ↦ Fin 2
  let ψ := productVector (X := Q) φ
  let B := placeAt (X := Q) (line n y 0) A
  have hu : B ∈ unitary (Matrix (Config Q) (Config Q) ℂ) :=
    placeAt_mem_unitaryGroup (X := Q) hA
  refine ⟨R,hR,probe_load Subtype.val_injective m,_,vecMulVec ψ (star ψ),B,hp.pad ht',
    Matrix.posSemidef_vecMulVec_self_star _, ?_,placeAt_mem_supportedOperators _ _, ?_,
    (CStarRing.norm_of_mem_unitary hu).le, ?_⟩
  · rw [trace_vecMulVec, dotProduct_comm]
    exact (star_productVector_dotProduct (X := Q) φ φ).trans (Finset.prod_eq_one fun z _ ↦ hφ z)
  · change Bᴴ = B
    rw [show B = placeAt (X := Q) (line n y 0) A from rfl, ← placeAt_conjTranspose, hx.eq]
  intro b
  rw [trace_vecMulVec_mul, Oracle.parity, Oracle.parityOn, ← hm' b]
  unfold meanIn
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]

omit [Fintype ι] in
/-- Relabelling and identifying records at a site preserve realizability. -/
theorem LocalMean.reindex {κ : Type} {w : κ → V} (h : LocalMean G X u x T f)
    (e : ι → κ) (he : ∀ i, w (e i) = u i) :
    LocalMean G X w x T (fun b ↦ f (b ∘ e)) := by
  obtain ⟨U,ρ,B,hp,hρ,h₁,hsup,hbase,hB,hf⟩ := h
  exact ⟨_,ρ,B,hp.reindex e he,hρ,h₁,hsup,hbase,hB,fun _ ↦ hf _⟩

/-- The full register offers m records at each site, independently of
which records the program uses. -/
theorem load_snd (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) :
    LoadAtMost (Prod.snd : Fin m × V → V) m :=
  probe_load Function.injective_id m

/-- A hard response on the full register, with m bits at every site.
The program uses k of the m time windows subject to the time budget. -/
theorem LocalMean.hard_response [Nontrivial Y] (g : F.BoxGrowth ds) (n : ℕ) (y : Y)
    (hj : 0 < j) (hr : 0 < r) (hb : Balanced ds j r v) (ht : 0 ≤ T)
    {k : ℕ} (hk : k ≤ m) (hkt : 2 * Real.pi * k ≤ r * T) :
    ∃ D : Finset (Fin m × Vertex Y n),
      k * coneVolume ds n v r T ≤ (1 + probeScale ds.length) ^ (ds.length + 1) * D.card ∧
      LocalMean (F.graph n (fun _ ↦ hj.le) hr) (fun _ ↦ Fin 2) Prod.snd
        (line n y 0) T (Oracle.parityOn D) := by
  obtain ⟨R,hR,_,hp⟩ := exists_parity g n y hj hr hb ht hkt
  let e : (Fin k × ↥R) ↪ (Fin m × Vertex Y n) :=
    ⟨fun i ↦ (Fin.castLE hk i.1,i.2.val),
      fun _ _ h ↦ Prod.ext (Fin.castLE_injective hk (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h))⟩
  refine ⟨Finset.univ.map e,?_,?_⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Nat.cast_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  have he : Oracle.parityOn (Finset.univ.map e) = fun b ↦ Oracle.parity (b ∘ e) := by
    funext b
    rw [Oracle.parityOn, Finset.prod_map]
    rfl
  rw [he]
  exact hp.reindex e fun _ ↦ rfl

/-- A single fixed local mean witnesses a query lower bound on the full
input register. One can take k = min(m, floor(rT/(2π))). -/
theorem LocalMean.query_lower [Nontrivial Y] (g : F.BoxGrowth ds) (n : ℕ) (y : Y)
    (hj : 0 < j) (hr : 0 < r) (hb : Balanced ds j r v) (ht : 0 ≤ T)
    {k : ℕ} (hk : k ≤ m) (hkt : 2 * Real.pi * k ≤ r * T) :
    ∃ (f : (Fin m × Vertex Y n → Bool) → ℂ) (N : ℕ),
      LocalMean (F.graph n (fun _ ↦ hj.le) hr) (fun _ ↦ Fin 2) Prod.snd
        (line n y 0) T f ∧ QueryLowerBound f N ∧
      k * coneVolume ds n v r T ≤ 2 * (1 + probeScale ds.length) ^ (ds.length + 1) * N := by
  obtain ⟨D,hD,hp⟩ := hard_response g n y hj hr hb ht hk hkt
  refine ⟨_, _, hp,Oracle.parity_lower D,hD.trans ?_⟩
  rw [mul_comm (2 : ℝ), mul_assoc]
  have h : 0 ≤ probeScale ds.length := by unfold probeScale; positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (show D.card ≤ 2 * ((D.card + 1) / 2) by omega)

open Oracle

/-- A single layer of bit queries suffices for all inputs, with a known
state and observable. All costs apart from calls to the bit oracle are
free in this model. -/
theorem LocalMean.query_upper [DecidableEq ι] {u : ι → Vertex Y n} {x : Vertex Y n}
    {X : Vertex Y n → Type} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    (g : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r) (hjr : j ≤ r)
    (hb : Balanced ds j r v) (hs : 0 ≤ s)
    (p : LocalMean (F.graph n (fun _ ↦ hj.le) hr) X u x T f) (hm : LoadAtMost u m) :
    ∃ (D : Finset ι) (ρ A : Matrix (Config (registers D)) (Config (registers D)) ℂ),
      ((Oracle.parallel D).queryCount : ℝ) ≤ m * (enlargement ds.length s *
        coneVolume ds n v r T) ∧ ρ.PosSemidef ∧ ρ.trace = 1 ∧ A.IsHermitian ∧ ‖A‖ ≤ 1 ∧
        ∀ b, ‖((Oracle.parallel D).map (KrausGate.ev.sum (Oracle.ev (bitQuery b))) ρ *
          A).trace - f b‖ ≤ Real.exp (-s) := by
  obtain ⟨D,h,hD,hrd,he⟩ := p.readout g hj hr hjr hb hs hm
  obtain ⟨hq,hρ,h₁,ha,hA,hb⟩ := hrd.parallel
  refine ⟨D,_,_,?_,hρ,h₁,ha,hA, fun b ↦ ?_⟩
  · rw [hq]
    exact hD
  rw [hb]
  exact he b

/-! ## Bounds independent of the number of switches -/

/-- Total interaction budget on edges retained inside D. -/
noncomputable def internalWeight (G : LayeredGraph V E) (D : Finset V) : ℝ :=
  ∑ e with G.pair e ⊆ D, G.weight e

omit [Fintype V] in
theorem internalWeight_nonneg : 0 ≤ internalWeight G D :=
  Finset.sum_nonneg fun e _ ↦ G.nonneg e

omit [Fintype V] in
theorem internalWeight_le :
    internalWeight G D ≤ ∑ z ∈ D, ∑ e with z ∈ G.pair e, G.weight e := by
  simp only [internalWeight, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split
  next he =>
    have hs : G.src e ∈ G.pair e := by simp [LayeredGraph.pair]
    refine le_trans ?_ (Finset.single_le_sum (f := fun z ↦
      if z ∈ G.pair e then G.weight e else 0)
      (fun z _ ↦ ite_nonneg (G.nonneg e) le_rfl) (he hs))
    simp [hs]
  exact Finset.sum_nonneg fun _ _ ↦ ite_nonneg (G.nonneg e) le_rfl

variable [DecidableEq ι]

/-- Each local two-record control gives an exact chord rule, with
no assumption on commutators between the different edges. -/
theorem slice_chords (H : G.Slice X u D) : ChordRule H.ham := by
  refine ChordRule.sum Finset.univ (fun e b ↦ H.term b e) fun e _ ↦ ?_
  obtain ⟨I,hI,_,he⟩ := H.depends e
  exact ChordRule.of_two I hI he

/-- Inactive edges carry no cost. Each active edge contributes at most
twice its norm budget, independent of the number of records per site. -/
theorem slice_variation (H : G.Slice X u D) :
    variation H.ham ≤ 2 * internalWeight G D := by
  refine (variation_sum_le Finset.univ (fun e b ↦ H.term b e)).trans ?_
  rw [internalWeight, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split
  next hd =>
    obtain ⟨I,hI,_,he⟩ := H.depends e
    exact (variation_le I he (fun b ↦ (H.allowed b e).2.2)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (G.nonneg e))
  next hd =>
    refine (variation_le ∅ (fun b c _ ↦ ?_) (C := 0) (fun b ↦ ?_)).trans (by simp)
    · rw [H.inactive b e hd, H.inactive c e hd]
    rw [H.inactive b e hd, norm_zero]

omit [DecidableEq ι] in
/-- A finite local program has an integrated query witness. The price
does not include any charge per time slice. -/
theorem program_witness (p : G.Program X u D T U) :
    Witness (changeOf U) (2 * internalWeight G D * T) := by
  classical
  induction p with
  | nil =>
    rw [mul_zero, show changeOf (ι := ι) (fun _ ↦ (1 : Matrix (Config X) (Config X) ℂ)) = 0 by
      ext b c : 2
      simp [changeOf]]
    exact Witness.zero
  | @cons t τ W H hτ _ ih =>
    have ha := fun b ↦ (H.admissible b).hermitian
    have hs := (((slice_chords H).witness ha).mono (slice_variation H)).exponentiate ha hτ
    rw [mul_add]
    exact hs.comp ih (fun b ↦ Matrix.mem_unitaryGroup_iff.mpr
      (Matrix.hermitianUnitaryPath_mul_conjTranspose _ (ha b) τ))

/-- Cost of an anisotropic box, truncated in space but with no restriction
on how often controls change or how many records are present at a site. -/
theorem internalWeight_box (g : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r) (hjr : j ≤ r)
    (D : Finset (Vertex Y n)) :
    internalWeight (F.graph n (fun _ ↦ hj.le) hr) D ≤
      (2 * (ds.length + 1 : ℝ) * r) * D.card := by
  refine internalWeight_le.trans ?_
  rw [mul_comm _ (D.card : ℝ)]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun z _ ↦ ?_)).trans (by rw [nsmul_eq_mul])
  refine (g.toNetBound.regular.incident (fun _ ↦ hj.le) hr z).trans ?_
  push_cast
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem norm_slice (H : G.Slice X u D) (b : ι → Bool) :
    ‖H.ham b‖ ≤ internalWeight G D := by
  refine (norm_sum_le _ _).trans ?_
  rw [internalWeight, Finset.sum_filter]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split
  · exact (H.allowed b e).2.2
  next he => rw [H.inactive b e he, norm_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem norm_program (p : G.Program X u D T U) (b : ι → Bool) :
    ‖U b - 1‖ ≤ internalWeight G D * T := by
  induction p with
  | nil => simp
  | @cons t τ W H hτ rest ih =>
    let A := (H.ham b).hermitianUnitaryPath τ
    have hu := (rest.schedule b).unitary
    have he : ‖A - 1‖ ≤ internalWeight G D * τ := by
      have h := norm_hermitianUnitaryPath_sub_le
        (H.admissible b).hermitian Matrix.isHermitian_zero τ
      have hz : (0 : Matrix (Config X) (Config X) ℂ).hermitianUnitaryPath τ = 1 := by
        simp [hermitianUnitaryPath]
      rw [hz, sub_zero, abs_of_nonneg hτ] at h
      exact h.trans (mul_le_mul_of_nonneg_right (norm_slice H b) hτ)
    rw [mul_add]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (W b) _).trans (add_le_add ?_ ih)
    rw [show W b * A - W b = W b * (A - 1) by rw [Matrix.mul_sub, Matrix.mul_one],
      CStarRing.norm_mem_unitary_mul _ hu]
    exact he

omit [Fintype ι] [DecidableEq ι] in
private theorem frozen (p : G.Program X u D T U)
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) (hB : ‖B‖ ≤ 1) (b : ι → Bool) :
    ‖(ρ * B).trace - (ρ * ((U b)ᴴ * B * U b)).trace‖ ≤ 2 * internalWeight G D * T := by
  have hu := (p.schedule b).unitary
  have hd : B - (U b)ᴴ * B * U b = B * (1 - U b) + (1 - U b)ᴴ * B * U b := by
    rw [Matrix.mul_sub, Matrix.mul_one, conjTranspose_sub, conjTranspose_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
    abel
  rw [← trace_sub, ← Matrix.mul_sub]
  refine (hρ.norm_trace_mul_le _).trans ?_
  rw [h₁, Complex.one_re, one_mul, hd, mul_assoc (2 : ℝ), two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hB).trans ?_)
    rw [norm_sub_rev]
    exact norm_program p b
  rw [CStarRing.norm_mul_mem_unitary _ hu]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hB).trans ?_)
  rw [l2_opNorm_conjTranspose, norm_sub_rev]
  exact norm_program p b

/-- **Finite programs.** The better of reading all records and charging
only the integrated internal weight. In the small-action regime the
initial mean suffices with zero calls. -/
theorem program_query (p : G.Program X u D T U)
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) (hb : B.IsHermitian) (hB : ‖B‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    QueryUpperBound (fun b ↦ (ρ * ((U b)ᴴ * B * U b)).trace)
      (min ((LayeredGraph.addresses u D).card : ℝ) (10 * internalWeight G D * T / δ)) δ := by
  let C := 2 * internalWeight G D * T
  have ht := (p.schedule (fun _ ↦ false)).nonneg
  have hi : 0 ≤ internalWeight G D := internalWeight_nonneg
  rcases le_total ((LayeredGraph.addresses u D).card : ℝ) (10 * internalWeight G D * T / δ)
    with h | h
  · rw [min_eq_left h]
    refine (readout_of_program p hρ h₁ hb hB).query.approx le_rfl fun _ ↦ ?_
    simpa using hδ.le
  rw [min_eq_right h]
  have hn : Nonempty ι ∨ (LayeredGraph.addresses u D).card = 0 := by
    cases isEmpty_or_nonempty ι with
    | inr h => exact .inl h
    | inl h => exact .inr (Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _))
  by_cases hl : C ≤ δ
  · have hr : Readout (∅ : Finset ι) (fun _ ↦ (ρ * B).trace) := by
      refine ⟨fun _ ↦ ⟨?_,?_⟩, fun _ _ _ ↦ rfl⟩
      · rw [← trace_conjTranspose, conjTranspose_mul, hb.eq, hρ.isHermitian.eq, trace_mul_comm]
      refine (hρ.norm_trace_mul_le B).trans ?_
      rwa [h₁, Complex.one_re, one_mul]
    refine hr.query.approx (by simp only [Finset.card_empty, Nat.cast_zero]; positivity)
      fun b ↦ ?_
    rw [zero_add]
    exact (frozen p hρ h₁ hB b).trans hl
  have hC : 0 < C := hδ.trans (lt_of_not_ge hl)
  have hq : 1 ≤ C / δ := (one_le_div hδ).mpr (lt_of_not_ge hl).le
  have hq' : 10 * internalWeight G D * T / δ = 5 * (C / δ) := by unfold C; ring
  have : Nonempty ι := hn.resolve_right (fun h' ↦ by rw [h', Nat.cast_zero, hq'] at h; linarith)
  let k := ⌈4 * C / δ⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  refine ((program_witness p).query k hk hρ h₁ hb hB).approx ?_ (fun b ↦ ?_)
  · rw [hq']
    have hk' : (k : ℝ) < 4 * C / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [mul_div_assoc] at hk'
    linarith
  rw [sub_self, norm_zero, add_zero]
  change 4 * C / (k + C) ≤ δ
  exact (div_le_iff₀ (by positivity)).mpr (by
    have hlow : 4 * C ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
    nlinarith)

/-- **Uniform in the number of input records.** Spatial truncation
costs exp(-s) in error, and the bit-query procedure costs another δ.
The spatial budget multiplies the smaller of the record count per site
and a term proportional to the physical time. -/
theorem LocalMean.query_saturation {u : ι → Vertex Y n} {x : Vertex Y n}
    {X : Vertex Y n → Type} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    (g : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r) (hjr : j ≤ r)
    (hb : Balanced ds j r v) (hs : 0 ≤ s) {δ : ℝ} (hδ : 0 < δ)
    (p : LocalMean (F.graph n (fun _ ↦ hj.le) hr) X u x T f) (hm : LoadAtMost u m) :
    QueryUpperBound f (min (m : ℝ) (20 * (ds.length + 1 : ℝ) * (r*T) / δ) *
      (enlargement ds.length s * coneVolume ds n v r T)) (δ + Real.exp (-s)) := by
  have : Nonempty Y := ⟨x.2⟩
  obtain ⟨U,ρ,B,hp,hρ,h₁,hsup,hbase,hB,he⟩ := p
  have ht := (hp.schedule (fun _ ↦ false)).nonneg
  obtain ⟨W,hw,herr⟩ := g.simulate hj hr hjr hb hs x hp
  have hc := g.lightBox_card x (hj.le.trans hb.1) hr.le ht hs
  have hv := le_trans (Nat.cast_nonneg _) hc
  refine (program_query hw hρ h₁ hbase hB hδ).approx ?_ (fun b ↦ ?_)
  · rw [min_mul_of_nonneg _ _ hv]
    refine min_le_min (g.card_addresses x (hj.le.trans hb.1) hr.le ht hs hm) ?_
    have hi := internalWeight_box g hj hr hjr (F.lightBox x ds.length v r T s)
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
        (by norm_num : (0:ℝ) ≤ 10)) ht) hδ.le) ?_
    exact le_of_eq (by ring)
  rw [← he b, ← trace_sub, ← mul_sub]
  refine add_le_add_right ((hρ.norm_trace_mul_le _).trans ?_) _
  rw [h₁, Complex.one_re, one_mul]
  exact (herr B hsup b).trans (mul_le_of_le_one_left (Real.exp_pos _).le hB)

/-- Uniform cost for one output site and the full register of m records
at each vertex. The circuit, input state and observable may be chosen
separately for each response function. -/
def SimulationBound (G : LayeredGraph V E) (x : V) (m : ℕ) (T δ : ℝ) (Q : ℕ) : Prop :=
  ∀ (X : V → Type) [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    (f : (Fin m × V → Bool) → ℂ), LocalMean G X Prod.snd x T f → QueryUpperBound f Q δ

/-- Worst-case number of ordinary bit calls for any known program,
density matrix and local Hermitian contraction at x. Used for δ ≥ 0. -/
noncomputable def simulationCost (G : LayeredGraph V E) (x : V) (m : ℕ) (T δ : ℝ) : ℕ :=
  sInf {Q | SimulationBound G x m T δ Q}

variable {δ : ℝ}

/-- Exact readout of the whole finite register. -/
theorem simulationBound_register (G : LayeredGraph V E) (x : V) (m : ℕ) (T : ℝ) (hδ : 0 ≤ δ) :
    SimulationBound G x m T δ (m * Fintype.card V) := by
  intro X _ _ f p
  obtain ⟨U,ρ,B,hp,hρ,h₁,_,hb,hB,he⟩ := p
  refine (readout_of_program hp hρ h₁ hb hB).query.approx ?_ (fun b ↦ ?_)
  · simp [LayeredGraph.addresses]
  simpa [he] using hδ

/-- There is a least uniform integer bound at every nonnegative accuracy. -/
theorem simulationCost_bound (G : LayeredGraph V E) (x : V) (m : ℕ) (T : ℝ) (hδ : 0 ≤ δ) :
    SimulationBound G x m T δ (simulationCost G x m T δ) := by
  change simulationCost G x m T δ ∈ {Q | SimulationBound G x m T δ Q}
  apply Nat.sInf_mem
  exact ⟨_, simulationBound_register G x m T hδ⟩

/-- The scale governing the query count. -/
noncomputable def queryScale (ds : List ℕ) (n m : ℕ) (v r T : ℝ) : ℝ :=
  min (m : ℝ) (r * T) * coneVolume ds n v r T

private theorem floor_le_scale {a : ℝ} (ha : 2 * Real.pi ≤ a) (m : ℕ) :
    let k := min m ⌊a / (2 * Real.pi)⌋₊
    k ≤ m ∧ 2 * Real.pi * k ≤ a ∧ min (m : ℝ) a ≤ 4 * Real.pi * k := by
  have hp := Real.pi_pos
  have h₁ : 1 ≤ a / (2 * Real.pi) := (one_le_div (by positivity)).mpr ha
  have hf := Nat.floor_le (zero_le_one.trans h₁)
  have ht := Nat.lt_floor_add_one (a / (2 * Real.pi))
  have hj := Nat.floor_pos.mpr h₁
  have hk : (1 : ℝ) ≤ ⌊a / (2 * Real.pi)⌋₊ := by exact_mod_cast hj
  have hp' : 1 ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
  refine ⟨min_le_left _ _, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans hf)
  rw [Nat.cast_min, mul_min_of_nonneg _ _ (by positivity)]
  refine min_le_min (le_mul_of_one_le_left (by positivity) hp') ?_
  have h := (div_le_iff₀ (show 0 < 2 * Real.pi by positivity)).mp
    (show a / (2 * Real.pi) ≤ 2 * (⌊a / (2 * Real.pi)⌋₊ : ℝ) by linarith)
  exact h.trans_eq (by ring)

private theorem simulationCost_le {x : V} {Q : ℝ} (hq : 0 ≤ Q)
    (h : ∀ (X : V → Type) [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
      (f : (Fin m × V → Bool) → ℂ), LocalMean G X Prod.snd x T f → QueryUpperBound f Q δ) :
    (simulationCost G x m T δ : ℝ) ≤ Q := by
  refine le_trans (Nat.cast_le.mpr ?_) (Nat.floor_le hq)
  apply Nat.sInf_le
  intro X _ _ f p
  obtain ⟨S,_,_,Γ,Z,_,_,c,ρ,A,hc,hρ,h₁,ha,hA,hv⟩ := h X f p
  exact ⟨S,_,_,Γ,Z,_,_,c,ρ,A,Nat.cast_le.mpr (Nat.le_floor hc),hρ,h₁,ha,hA,hv⟩

private theorem volume_nn (ds : List ℕ) (n : ℕ)
    (hv : 0 ≤ v) (hr : 0 ≤ r) (ht : 0 ≤ T) : 0 ≤ coneVolume ds n v r T :=
  mul_nonneg (le_min (by positivity) (by positivity)) (volume_nonneg _ (by positivity))

/-- A single response of a qubit program is hard at the capped scale.
The lower bound includes arbitrary adaptive circuits. -/
theorem queryScale_hard [Nontrivial Y] (g : F.BoxGrowth ds) (n m : ℕ) (y : Y)
    (hj : 0 < j) (hr : 0 < r) (hb : Balanced ds j r v) (ht : 0 ≤ T)
    (hl : 2 * Real.pi ≤ r * T) :
    ∃ (f : (Fin m × Vertex Y n → Bool) → ℂ) (N : ℕ),
      LocalMean (F.graph n (fun _ ↦ hj.le) hr) (fun _ ↦ Fin 2) Prod.snd
        (line n y 0) T f ∧ QueryLowerBound f N ∧
      queryScale ds n m v r T ≤
        8 * Real.pi * (1 + probeScale ds.length) ^ (ds.length + 1) * N := by
  obtain ⟨hk,hk',ha⟩ := floor_le_scale hl m
  obtain ⟨f,N,hf,hN,hv⟩ := LocalMean.query_lower g n y hj hr hb ht hk hk'
  refine ⟨f,N,hf,hN,(mul_le_mul_of_nonneg_right ha
    (volume_nn ds n (hj.le.trans hb.1) hr.le ht)).trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)

/-- Uniform upper bound for all placements with at most m records per site. -/
theorem LocalMean.query_scale {u : ι → Vertex Y n} {x : Vertex Y n}
    {X : Vertex Y n → Type} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    (g : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r) (hjr : j ≤ r)
    (hb : Balanced ds j r v) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (p : LocalMean (F.graph n (fun _ ↦ hj.le) hr) X u x T f) (hm : LoadAtMost u m) :
    QueryUpperBound f (40 * (ds.length + 1 : ℝ) / δ *
      enlargement ds.length (Real.log (2 / δ)) * queryScale ds n m v r T) δ := by
  let s := Real.log (2 / δ)
  have hs : 0 ≤ s := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have he : Real.exp (-s) = δ / 2 := by
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 2 / δ), inv_div]
  have ht : 0 ≤ T := by
    obtain ⟨U,_,_,hp,_⟩ := p
    exact (hp.schedule (fun _ ↦ false)).nonneg
  have hg := g.lightBox_card x (hj.le.trans hb.1) hr.le ht hs
  have hn := le_trans (Nat.cast_nonneg _) hg
  have hd : 1 ≤ 40 * (ds.length + 1 : ℝ) / δ := (one_le_div hδ).mpr (by linarith)
  refine (p.query_saturation g hj hr hjr hb hs (half_pos hδ) hm).approx ?_ (fun b ↦ ?_)
  · unfold queryScale
    rw [show 40 * (ds.length + 1 : ℝ) / δ * enlargement ds.length s *
        (min (m : ℝ) (r * T) * coneVolume ds n v r T) =
        (40 * (ds.length + 1 : ℝ) / δ * min (m : ℝ) (r * T)) *
          (enlargement ds.length s * coneVolume ds n v r T) by ring]
    refine mul_le_mul_of_nonneg_right ?_ hn
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hd)]
    exact min_le_min (le_mul_of_one_le_left (by positivity) hd) (le_of_eq (by ring))
  rw [sub_self, norm_zero, add_zero, he, add_halves]

/-- **Query complexity of a local output in a finite box.** Once rT
reaches 2π, the exact worst-case cost is within factors depending only
on dimension and accuracy of min(m,rT) times the propagation volume.
The transverse space has at least two sites. -/
theorem simulationCost_box [Nontrivial Y] (g : F.BoxGrowth ds) (n m : ℕ) (y : Y)
    (hj : 0 < j) (hr : 0 < r) (hjr : j ≤ r) (hb : Balanced ds j r v)
    (ht : 0 ≤ T) (hl : 2 * Real.pi ≤ r * T) (hδ : 0 < δ) (h₁ : δ < 1) :
    let Q := simulationCost (F.graph n (fun _ ↦ hj.le) hr) (line n y 0) m T δ
    queryScale ds n m v r T ≤
        8 * Real.pi * (1 + probeScale ds.length) ^ (ds.length + 1) * Q ∧
      (Q : ℝ) ≤ 40 * (ds.length + 1 : ℝ) / δ * enlargement ds.length (Real.log (2 / δ)) *
        queryScale ds n m v r T := by
  intro Q
  constructor
  · obtain ⟨f,N,hf,hN,hq⟩ := queryScale_hard g n m y hj hr hb ht hl
    have hu : QueryUpperBound f Q δ := simulationCost_bound _ _ _ _ hδ.le _ _ hf
    have : 0 ≤ probeScale ds.length := by unfold probeScale; positivity
    exact hq.trans (mul_le_mul_of_nonneg_left (hN.le hu h₁) (by positivity))
  refine simulationCost_le ?_ fun _ _ _ _ p ↦
    p.query_scale g hj hr hjr hb hδ h₁.le (load_snd _ _)
  have hg := g.lightBox_card (line n y 0) (hj.le.trans hb.1) hr.le ht
    (Real.log_nonneg ((one_le_div hδ).mpr (by linarith : δ ≤ 2)))
  have hn := le_trans (Nat.cast_nonneg _) hg
  rw [queryScale, mul_mul_mul_comm]
  exact mul_nonneg (by positivity) hn

end QuantumCircuit
