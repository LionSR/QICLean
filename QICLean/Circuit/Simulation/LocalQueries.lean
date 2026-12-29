/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.BitQueries
public import QICLean.ManyBody.Dynamics.BoxSimulation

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
  Above this threshold the upper bound here still reads all retained bits.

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

end QuantumCircuit
