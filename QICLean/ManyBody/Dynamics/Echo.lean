/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Cylinder
public import QICLean.ManyBody.Dynamics.LocalProgram

/-!
# Parity from a local echo

A bit switches on a bounded one-site field for one time window. After a
coherent broadcast and its inverse, the mean of a fixed one-site Pauli
on a product input is exactly the sign of the parity. The construction
charges for the entire experiment, including preparation and decoding.

* `exists_field_slice` charges each site to an incident edge.
* `program_echo` gives the resulting time under individual edge budgets.
* `Fanout.parity_echo` proves exact readout uniformly over the number of
  windows and the string of bits.
* `Fibre.fanout_segment` permits measurements on an interior region.

The phase accumulation is the same as for a network of quantum sensors.
See Z. Eldredge et al., arXiv:1607.04646, Eq. (35).
-/

@[expose] public section

open Matrix QuantumCircuit
open scoped Matrix.Norms.L2Operator

namespace ManyBody.WeakLink

namespace LayeredGraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    {G : LayeredGraph V E} {v : ℕ → V} {x : V} {S : Finset V}
    {a b : ℕ} {t s r : ℝ}

local notation "Q" => (fun _ : V ↦ Fin 2)
local notation "Op" => Matrix (Config Q) (Config Q) ℂ
local notation "QubitOp" => Matrix (Fin 2) (Fin 2) ℂ

/-- Coherent copying of an axis at x to all sites in S. -/
def Fanout (G : LayeredGraph V E) (x : V) (S : Finset V) (t : ℝ) : Prop :=
  ∀ X Z : QubitOp, Frame X Z → ∃ W : Op, Schedule G.Allowed t W ∧
    ∀ φ, Initialized x X Z φ → ∀ y ∈ S,
      placeAt y Z *ᵥ (W *ᵥ φ) = W *ᵥ (placeAt x Z *ᵥ φ)

/-- Extend a coherent line broadcast in parallel within each layer. -/
theorem Copies.extend {D : Finset V} (h : G.Copies v a b t) (hg : G.Grow v S s)
    (hs : ∀ y ∈ D, y ∈ S ∧ G.col y ∈ Finset.Icc a b) : G.Fanout (v a) D (t + s) := by
  intro X Z f
  obtain ⟨W, hW, he⟩ := h X Z f
  obtain ⟨F, hF, hf⟩ := hg.copy f
  refine ⟨_, hW.trans hF, fun φ hφ y hy ↦ ?_⟩
  rw [← mulVec_mulVec, hf _ (he _ hφ).1 y (hs y hy).1, (he _ hφ).2 _ (hs y hy).2,
    mulVec_mulVec]

variable {X Z : QubitOp} {ι : Type*} [Fintype ι] {u : ι → V}

/-- One window of local fields. The value of each unknown bit specifies
whether the corresponding site sees a field of strength r/2 or zero. -/
noncomputable def field (u : ι → V) (Z : QubitOp) (r : ℝ) (b : ι → Bool) : Op :=
  ∑ i with b i, (r / 2) • placeAt (X := Q) (u i) Z

/-- A site may draw from an incident edge, even when the other endpoint
also draws from that edge. This works for any injective placement of the bits. -/
theorem exists_field_slice (hu : Function.Injective u)
    (he : ∀ i, ∃ e, u i ∈ G.pair e ∧ r ≤ G.weight e) (hr : 0 < r) (f : Frame X Z) :
    ∃ H : G.Slice Q u Finset.univ, ∀ b, H.ham b = field u Z r b := by
  classical
  choose d hd using he
  let T (e : E) := Finset.univ.filter fun i ↦ d i = e
  let A (b : ι → Bool) (i : ι) : Op := if b i then (r / 2) • placeAt (u i) Z else 0
  have hT {e : E} {i} (hi : i ∈ T e) : u i ∈ G.pair e ∧ r ≤ G.weight e := by
    rw [← (Finset.mem_filter.mp hi).2]
    exact hd i
  have hc (e) : (T e).card ≤ 2 := by
    rw [← Finset.card_image_of_injective _ hu]
    refine (Finset.card_le_card (t := G.pair e) ?_).trans ?_
    · exact Finset.image_subset_iff.mpr fun _ hj ↦ (hT hj).1
    exact (Finset.card_insert_le _ _).trans (by simp)
  refine ⟨⟨fun b e ↦ ∑ i ∈ T e, A b i, ?_, fun _ e hn ↦ (hn (Finset.subset_univ _)).elim,
    ?_⟩, fun b ↦ ?_⟩
  · intro b e
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold A
      split
      · exact ((isHermitian_placeAt (X := Q) (v := u i) f.hz).smul
          (IsSelfAdjoint.all (r / 2))).eq
      exact conjTranspose_zero
    · refine sum_mem fun i hi ↦ ?_
      unfold A
      split
      · rw [← Complex.coe_smul]
        exact (supportedOperators Q _).smul_mem (supportedOperators_mono
          (Finset.singleton_subset_iff.mpr (hT hi).1) (placeAt_mem_supportedOperators _ _)) _
      exact zero_mem _
    · rcases (T e).eq_empty_or_nonempty with h|⟨i,hi⟩
      · simpa [h] using G.nonneg e
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ r / 2) ?_).trans ?_)
      · intro j _
        have hz : placeAt (X := Q) (u j) Z ∈ unitary Op := placeAt_mem_unitaryGroup f.uz
        unfold A
        split
        · rw [norm_smul, CStarRing.norm_of_mem_unitary hz, mul_one,
            Real.norm_of_nonneg (by positivity)]
        rw [norm_zero]
        positivity
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc' : ((T e).card : ℝ) ≤ 2 := by exact_mod_cast hc e
      exact (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ r / 2)).trans
        (by linarith [(hT hi).2])
  · refine fun e ↦ ⟨T e, hc e, fun _ hi ↦ (hT hi).1, fun b b' hb ↦ ?_⟩
    exact Finset.sum_congr rfl fun i hi ↦ by simp only [A, hb i hi]
  rw [field, Finset.sum_filter]
  exact Finset.sum_fiberwise Finset.univ d (A b)

/-- The middle of the echo. There is one unknown bit per address in
each of m consecutive windows of duration π/r. -/
noncomputable def phases (u : ι → V) (Z : QubitOp) (r : ℝ) :
    (m : ℕ) → (Fin m × ι → Bool) → Op
  | 0, _ => 1
  | m + 1, b => phases u Z r m (fun i ↦ b (i.1.succ, i.2)) *
      (field u Z r (fun i ↦ b (0,i))).hermitianUnitaryPath (Real.pi / r)

variable {m : ℕ}

/-- These phases are attainable within the simultaneous edge budgets. -/
theorem program_phases (hu : Function.Injective u)
    (he : ∀ i, ∃ e, u i ∈ G.pair e ∧ r ≤ G.weight e) (hr : 0 < r)
    (f : Frame X Z) (m : ℕ) :
    G.Program Q (fun i : Fin m × ι ↦ u i.2) Finset.univ (m * (Real.pi / r))
      (phases u Z r m) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact .nil
  | succ m ih =>
    obtain ⟨H,hH⟩ := exists_field_slice hu he hr f
    let v := fun i : Fin (m + 1) × ι ↦ u i.2
    have h₁ := (Program.single H (by positivity : 0 ≤ Real.pi / r)).reindex (v := v)
      (fun i ↦ (0,i)) (fun _ ↦ rfl)
    have h₂ := ih.reindex (v := v) (fun i ↦ (i.1.succ,i.2)) (fun _ ↦ rfl)
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ (Real.pi / r)]
    simp only [hH] at h₁
    exact h₁.trans h₂

/-- Evolve by a known schedule, apply the unknown fields and reverse the
schedule. The only dependence on the input is through the local fields. -/
noncomputable def echo (W : Op) (u : ι → V) (Z : QubitOp) (r : ℝ)
    (b : Fin m × ι → Bool) : Op :=
  Wᴴ * phases u Z r m b * W

variable {W A B : Matrix (Config fun _ : V ↦ Fin 2) (Config fun _ : V ↦ Fin 2) ℂ}

/-- Full physical cost including both preparation and decoding. -/
theorem program_echo (hW : Schedule G.Allowed t W) (hu : Function.Injective u)
    (he : ∀ i, ∃ e, u i ∈ G.pair e ∧ r ≤ G.weight e) (hr : 0 < r)
    (f : Frame X Z) (m : ℕ) :
    G.Program Q (fun i : Fin m × ι ↦ u i.2) Finset.univ
      (2 * t + m * (Real.pi / r)) (echo W u Z r) := by
  let v := fun i : Fin m × ι ↦ u i.2
  have h := (Program.constant v hW).trans ((program_phases hu he hr f m).trans
    (Program.constant v (hW.adjoint fun _ hh ↦ hh.neg)))
  rw [show 2 * t + m * (Real.pi / r) = t + (m * (Real.pi / r) + t) by ring]
  exact h

private def Acts (W : Op) (x : V) (X Z : QubitOp) (A : Op) (p : ℂ) : Prop :=
  ∀ φ, Initialized x X Z φ → ∃ ψ, Initialized x X Z ψ ∧
    A *ᵥ (W *ᵥ φ) = W *ᵥ ψ ∧ meanIn (placeAt x X) ψ = p * meanIn (placeAt x X) φ

private theorem Acts.one : Acts W x X Z 1 1 := by
  exact fun φ h ↦ ⟨φ, h, one_mulVec _, (one_mul _).symm⟩

private theorem Acts.mul {p q : ℂ} (h : Acts W x X Z A p) (h' : Acts W x X Z B q) :
    Acts W x X Z (A * B) (p * q) := by
  intro φ hφ
  obtain ⟨ψ, hp, he, hm⟩ := h' _ hφ
  obtain ⟨χ, hc, he', hm'⟩ := h _ hp
  exact ⟨χ, hc, by rw [← mulVec_mulVec, he, he'], by rw [hm', hm, mul_assoc]⟩

private theorem Acts.site (f : Frame X Z) {y : V}
    (h : ∀ φ, Initialized x X Z φ →
      placeAt y Z *ᵥ (W *ᵥ φ) = W *ᵥ (placeAt x Z *ᵥ φ)) :
    Acts W x X Z (Complex.I • placeAt y Z) (-1) := by
  intro φ hφ
  refine ⟨Complex.I • (placeAt x Z *ᵥ φ), fun z hz ↦ ?_, ?_, ?_⟩
  · have hc := commute_of_mem_supportedOperators_of_disjoint
      (placeAt_mem_supportedOperators (X := Q) z (Complex.I • (Z * X)))
      (placeAt_mem_supportedOperators x Z) (Finset.disjoint_singleton.mpr hz)
    rw [mulVec_smul, mulVec_mulVec, hc.eq, ← mulVec_mulVec, hφ _ hz]
  · rw [smul_mulVec, h _ hφ, mulVec_smul]
  have he : placeAt (X := Q) x Z * placeAt x X = -(placeAt x X * placeAt x Z) := by
    rw [← placeAt_mul, ← placeAt_mul, f.anti, placeAt_neg]
  have hu : placeAt (X := Q) x Z ∈ unitary Op := placeAt_mem_unitaryGroup f.uz
  have hs : (placeAt (X := Q) x Z)ᴴ * placeAt x Z = 1 :=
    Unitary.star_mul_self_of_mem hu
  rw [meanIn, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc,
    ← neg_eq_iff_eq_neg.mpr he, mul_neg, ← mul_assoc, hs, one_mul, neg_mulVec,
    dotProduct_neg, neg_one_mul]
  rfl

private theorem site_comm (y z : V) (Z : QubitOp) :
    Commute (placeAt (X := Q) y Z) (placeAt z Z) := by
  by_cases h : y = z
  · subst z; exact Commute.refl _
  exact commute_of_mem_supportedOperators_of_disjoint
    (placeAt_mem_supportedOperators _ _) (placeAt_mem_supportedOperators _ _)
    (Finset.disjoint_singleton.mpr h)

private theorem field_induction (f : Frame X Z) (hr : 0 < r) (R : Op → ℂ → Prop)
    (h1 : R 1 1) (hm : ∀ {A B : Op} {p q}, R A p → R B q → R (A * B) (p * q))
    (h : ∀ i, R (Complex.I • placeAt (u i) Z) (-1)) (b : ι → Bool) :
    R ((field u Z r b).hermitianUnitaryPath (Real.pi / r))
      (∏ i, if b i then -1 else 1) := by
  classical
  rw [field, ← Finset.prod_filter (f := fun _ ↦ (-1 : ℂ)) (fun i ↦ b i = true)]
  generalize Finset.univ.filter (fun i ↦ b i = true) = T
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, hermitianUnitaryPath, smul_zero,
      NormedSpace.exp_zero]
    exact h1
  | @insert i T hi ih =>
    have hc : Commute ((r / 2) • placeAt (X := Q) (u i) Z)
        (∑ j ∈ T, (r / 2) • placeAt (u j) Z) :=
      Commute.sum_right _ _ _ fun j _ ↦
        ((site_comm _ _ _).smul_left _).smul_right _
    have hu : placeAt (X := Q) (u i) Z ∈ unitary Op := placeAt_mem_unitaryGroup f.uz
    have hs : placeAt (X := Q) (u i) Z * placeAt (u i) Z = 1 := by
      simpa only [star_eq_conjTranspose, (isHermitian_placeAt
        (X := Q) (v := u i) f.hz).eq] using Unitary.star_mul_self_of_mem hu
    rw [Finset.sum_insert hi, Finset.prod_insert hi, hermitianUnitaryPath_add_of_commute _ _ hc,
      path_involution hs, involutionPulse, show r / 2 * (Real.pi / r) = Real.pi / 2 by
        field_simp, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
    exact hm (h i) ih

/-- Induction over the local phase factors of a sequence of windows.
The same decomposition applies to a code subspace and to conjugation
of any operator odd at the addressed sites. -/
theorem phases_induction (f : Frame X Z) (hr : 0 < r) (R : Op → ℂ → Prop)
    (h1 : R 1 1) (hm : ∀ {A B : Op} {p q}, R A p → R B q → R (A * B) (p * q))
    (h : ∀ i, R (Complex.I • placeAt (u i) Z) (-1))
    (b : Fin m × ι → Bool) :
    R (LayeredGraph.phases u Z r m b) (∏ i, if b i then -1 else 1) := by
  induction m with
  | zero =>
    rw [LayeredGraph.phases, Fintype.prod_prod_type, Fin.prod_univ_zero]
    exact h1
  | succ m ih =>
    rw [LayeredGraph.phases, Fintype.prod_prod_type, Fin.prod_univ_succ, mul_comm
      (∏ i, if b (0,i) then (-1 : ℂ) else 1)]
    have ht := ih (fun i ↦ b (i.1.succ, i.2))
    rw [Fintype.prod_prod_type] at ht
    exact hm ht (field_induction f hr R h1 hm h (fun i ↦ b (0,i)))

/-- **Exact parity in one local mean.** A single fixed product input
and known schedule work for every number of windows and every string.
Both halves of the echo obey the physical edge budgets. -/
theorem Fanout.parity_echo (h : G.Fanout x S t) (hs : ∀ i, u i ∈ S)
    (hu : Function.Injective u) (he : ∀ i, ∃ e, u i ∈ G.pair e ∧ r ≤ G.weight e)
    (hr : 0 < r) (f : Frame X Z) :
    ∃ (W : Op) (g : V → Fin 2 → ℂ), Schedule G.Allowed t W ∧
      (∀ y, star (g y) ⬝ᵥ g y = 1) ∧ ∀ m : ℕ,
        G.Program Q (fun i : Fin m × ι ↦ u i.2) Finset.univ
          (2 * t + m * (Real.pi / r)) (echo W u Z r) ∧
        ∀ b : Fin m × ι → Bool, meanIn (placeAt x X) (echo W u Z r b *ᵥ productVector g) =
          ∏ i, if b i then -1 else 1 := by
  obtain ⟨W, hW, hc⟩ := h X Z f
  have hn : -Z ∈ unitaryGroup (Fin 2) ℂ :=
    (-(⟨Z, f.uz⟩ : unitary QubitOp)).property
  have ha : X * -Z = -(-Z * X) := by rw [mul_neg, neg_mul, neg_neg, f.anti]
  obtain ⟨g,hg,_,_,hm,_,hi⟩ := exists_product_inputs x hn f.ux f.hz.neg f.hx ha
  have hφ : Initialized x X Z (productVector g) := by
    intro y hy
    rw [f.anti, ← mul_neg]
    exact (hi y hy).1
  have hw : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hW.unitary
  refine ⟨W, g, hW, hg, fun m ↦ ⟨program_echo hW hu he hr f m, fun b ↦ ?_⟩⟩
  obtain ⟨ψ, _, he', hm'⟩ := phases_induction f hr (Acts W x X Z) Acts.one
    (fun h g ↦ h.mul g) (fun i ↦ Acts.site f fun φ hφ ↦ hc φ hφ _ (hs i)) b _ hφ
  rw [echo, ← mulVec_mulVec, ← mulVec_mulVec, he', mulVec_mulVec, hw, one_mulVec, hm', hm,
    mul_one]

end LayeredGraph

namespace Fibre

variable {Y E : Type*} [Fintype Y] [DecidableEq Y] [Fintype E]
    (F : Fibre Y E) {n a b k : ℕ} {y : Y} {h : Y → ℝ} {t r : ℝ}

/-- A single transverse preparation after reaching a line. All probes
may lie in a strict subregion of a larger cylinder. -/
theorem fanout_segment {hh : ∀ z, 0 ≤ h z} {hr : 0 < r} {S : Finset (Vertex Y n)}
    (hc : (F.graph n hh hr).Connects (line n y) a b t)
    (hs : ∀ z ∈ S, z.1.val ∈ Finset.Icc a b ∧ F.depth y z.2 ≤ k) :
    (F.graph n hh hr).Fanout (line n y a) S (t + k * (Real.pi / 4 * r⁻¹)) := by
  refine hc.copies.extend (F.grow n hh hr y k) fun z hz ↦ ?_
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs z hz).2⟩, (hs z hz).1⟩

omit [Fintype E] [Fintype Y] in
/-- Every site has an incident transverse edge if there is more than one row. -/
theorem transverse_edge [Nontrivial Y] (hh : ∀ z, 0 ≤ h z) (hr : 0 < r) (x : Vertex Y n) :
    ∃ e, x ∈ (F.graph n hh hr).pair e ∧ r ≤ (F.graph n hh hr).weight e := by
  obtain ⟨y,hy⟩ := exists_ne x.2
  obtain ⟨e, he⟩ := F.parent y x.2 hy.symm
  refine ⟨Sum.inr (x.1,e), ?_, le_rfl⟩
  rcases he with ⟨hs,_⟩|⟨hd,_⟩
  · exact Finset.mem_insert.mpr (Or.inl (Prod.ext rfl hs.symm))
  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext rfl hd.symm)))

end Fibre

end ManyBody.WeakLink
