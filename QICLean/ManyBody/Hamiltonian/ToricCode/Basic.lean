/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Hamiltonian.Stability.CommutingCSS
public import QICLean.ManyBody.Hamiltonian.ToricCode.Homology
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection

/-!
# The toric code

Kitaev's toric code has a qubit on every edge of the `L × L` square lattice with periodic boundary
conditions. The star operator `A_s` flips the four qubits at the vertex `s`, and the plaquette
operator `B_p` is the product of the four signs around the plaquette `p`. The Hamiltonian is `∑_s (1
- A_s) / 2 + ∑_p (1 - B_p) / 2`. Its terms are commuting projections, and its ground space has
dimension four: the only relations among the generators are that the product of all stars and the
product of all plaquettes are the identity. Every operator on a box that is small compared to the
torus acts as a scalar between ground states of the next larger box.

## Main definitions

* `ManyBody.ToricCode.starOperator`, `ManyBody.ToricCode.plaquetteOperator`
* `ManyBody.ToricCode.hamiltonian` — the Hamiltonian.
* `ManyBody.ToricCode.interaction` — its terms with their supports.

## Main results

* `ManyBody.ToricCode.trace_regionGroundProjection` — the ground space has dimension four.
* `ManyBody.ToricCode.isUniformlyLocal_interaction` — the constants do not depend on `L`.
* `ManyBody.ToricCode.exists_compression` — local topological quantum order.

## References

* Bravyi, Hastings and Michalakis, arXiv:1001.0344, Sections `subs:stabilizer` and `subs:unstable`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody.ToricCode

variable {L : ℕ} [NeZero L]

/-- **The star operator** `A_s`, the product of the flips `σˣ` of the four qubits at the vertex `s`.
Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section `subs:unstable`. -/
def starOperator (s : ZMod L × ZMod L) : Matrix (Qubit L → ZMod 2) (Qubit L → ZMod 2) ℂ :=
  pauliString (star s) 0

/-- **The plaquette operator** `B_p`, the product of the signs `σᶻ` of the four qubits around the
plaquette `p`. Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section `subs:unstable`. -/
def plaquetteOperator (p : ZMod L × ZMod L) : Matrix (Qubit L → ZMod 2) (Qubit L → ZMod 2) ℂ :=
  pauliString 0 (plaquette p)

variable (L) in
/-- **The toric code Hamiltonian** `∑_s (1 - A_s) / 2 + ∑_p (1 - B_p) / 2` on the `L × L` torus. -/
noncomputable def hamiltonian : Matrix (Qubit L → ZMod 2) (Qubit L → ZMod 2) ℂ :=
  ∑ s, (1 / 2 : ℂ) • (1 - starOperator s) + ∑ p, (1 / 2 : ℂ) • (1 - plaquetteOperator p)

variable (L) in
/-- The terms of the toric code Hamiltonian, each supported on the edges of its star or
plaquette. -/
noncomputable abbrev interaction :
    Interaction (fun _ : Qubit L ↦ ZMod 2)
      (Sum.elim (fun s ↦ bitSupport (star (L := L) s)) fun p ↦ bitSupport (plaquette p)) :=
  cssInteraction star plaquette

theorem hamiltonian_interaction : (interaction L).hamiltonian = hamiltonian L := by
  simp [LocalInteraction.hamiltonian, hamiltonian, starOperator, plaquetteOperator]

/-- The terms of the toric code commute. -/
theorem commute_interaction_term (i j) :
    Commute ((interaction L).term i) ((interaction L).term j) :=
  commute_cssInteraction_term star_dotProduct_plaquette i j

/-! ### The ground space -/

omit [NeZero L] in
private theorem eq_of_forall_add_one (hL : L ≠ 0) {c : ZMod L × ZMod L → ZMod 2}
    (h1 : ∀ y, c (y.1 + 1, y.2) = c y) (h2 : ∀ y, c (y.1, y.2 + 1) = c y) (y : ZMod L × ZMod L) :
    c y = c 0 := by
  have : NeZero L := ⟨hL⟩
  have h3 (k : ℕ) (t : ZMod L) : c (k, t) = c (0, t) := by
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, ← h1 (k, t)]; push_cast; rfl
  have h4 (k : ℕ) (t : ZMod L) : c (t, k) = c (t, 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, ← h2 (t, k)]; push_cast; rfl
  have h5 := h3 y.1.val y.2
  have h6 := h4 y.2.val 0
  rw [ZMod.natCast_zmod_val] at h5 h6
  exact h5.trans h6

private theorem card_relations {g : ZMod L × ZMod L → Qubit L → ZMod 2}
    (h : ∀ c : ZMod L × ZMod L → ZMod 2, ∑ s, c s • g s = 0 ↔ ∀ y, c y = c 0) :
    Nat.card {c : ZMod L × ZMod L → ZMod 2 // ∑ s, c s • g s = 0} = 2 := by
  let e : {c : ZMod L × ZMod L → ZMod 2 // ∑ s, c s • g s = 0} ≃ ZMod 2 :=
    { toFun c := c.val 0
      invFun t := ⟨fun _ ↦ t, (h _).mpr fun _ ↦ rfl⟩
      left_inv c := Subtype.ext (funext fun y ↦ ((h c.val).mp c.property y).symm)
      right_inv t := rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

/-- The only relation among the stars is that the sum of all of them vanishes. -/
theorem sum_smul_star_eq_zero_iff (c : ZMod L × ZMod L → ZMod 2) :
    ∑ s, c s • star s = 0 ↔ ∀ y, c y = c 0 := by
  refine ⟨fun h ↦ eq_of_forall_add_one (NeZero.ne L) (fun y ↦ ?_) fun y ↦ ?_, fun h ↦ ?_⟩
  · have h1 := (sum_smul_star_apply c y).1
    rw [h, Pi.zero_apply] at h1
    exact (CharTwo.add_eq_zero.mp h1.symm).symm
  · have h1 := (sum_smul_star_apply c y).2
    rw [h, Pi.zero_apply] at h1
    exact (CharTwo.add_eq_zero.mp h1.symm).symm
  · funext ⟨y, d⟩
    obtain rfl | rfl : d = 0 ∨ d = 1 := by revert d; decide
    · rw [(sum_smul_star_apply c y).1, h y, h (y.1 + 1, y.2)]
      exact CharTwo.add_self_eq_zero (c 0)
    · rw [(sum_smul_star_apply c y).2, h y, h (y.1, y.2 + 1)]
      exact CharTwo.add_self_eq_zero (c 0)

/-- The only relation among the plaquettes is that the sum of all of them vanishes. -/
theorem sum_smul_plaquette_eq_zero_iff (c : ZMod L × ZMod L → ZMod 2) :
    ∑ p, c p • plaquette p = 0 ↔ ∀ y, c y = c 0 := by
  refine ⟨fun h ↦ eq_of_forall_add_one (NeZero.ne L) (fun y ↦ ?_) fun y ↦ ?_, fun h ↦ ?_⟩
  · have h1 := (sum_smul_plaquette_apply c (y.1 + 1, y.2)).2
    rw [h, Pi.zero_apply, add_sub_cancel_right] at h1
    exact CharTwo.add_eq_zero.mp h1.symm
  · have h1 := (sum_smul_plaquette_apply c (y.1, y.2 + 1)).1
    rw [h, Pi.zero_apply, add_sub_cancel_right] at h1
    exact CharTwo.add_eq_zero.mp h1.symm
  · funext ⟨y, d⟩
    obtain rfl | rfl : d = 0 ∨ d = 1 := by revert d; decide
    · rw [(sum_smul_plaquette_apply c y).1, h y, h (y.1, y.2 - 1)]
      exact CharTwo.add_self_eq_zero (c 0)
    · rw [(sum_smul_plaquette_apply c y).2, h y, h (y.1 - 1, y.2)]
      exact CharTwo.add_self_eq_zero (c 0)

variable (L) in
/-- **The ground space of the toric code has dimension four.** -/
theorem trace_regionGroundProjection :
    ((interaction L).regionGroundProjection Finset.univ).trace = 4 := by
  have h := trace_regionGroundProjection_cssInteraction (star_dotProduct_plaquette (L := L))
  rw [card_relations sum_smul_star_eq_zero_iff, card_relations sum_smul_plaquette_eq_zero_iff] at h
  have h1 : Fintype.card (Qubit L) =
      Fintype.card (ZMod L × ZMod L) + Fintype.card (ZMod L × ZMod L) := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_two]
  rw [h1, mul_assoc] at h
  have h2 := mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) h
  rw [h2]; norm_num

variable (L) in
/-- The toric code has a ground state that minimizes every term. -/
theorem zeroSpace_interaction_ne_bot : (interaction L).zeroSpace ≠ ⊥ := by
  have hpos (i) : ((interaction L).term i).PosSemidef := by
    open scoped MatrixOrder in
    exact nonneg_iff_posSemidef.mp (isStarProjection_cssInteraction_term i).nonneg
  intro h0
  set K := (interaction L).regionGroundProjection Finset.univ with hK
  have h1 : K = 0 := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    have h2 := (Interaction.regionGroundProjection_univ_mulVec_eq_self_iff hpos
      (ψ := WithLp.toLp 2 (K *ᵥ Pi.single j 1))).mp (by
        rw [mulVec_mulVec, ((interaction L).isStarProjection_regionGroundProjection
          _).isIdempotentElem.eq])
    rw [h0, Submodule.mem_bot] at h2
    rw [zero_mulVec]
    exact (WithLp.toLp_eq_zero 2).mp h2
  have h2 := trace_regionGroundProjection L
  rw [← hK, h1, trace_zero] at h2
  norm_num at h2

/-! ### Locality -/

private theorem card_star_plaquette_le (e : Qubit L) :
    (Finset.univ.filter fun i : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L) ↦
      e ∈ Sum.elim (fun s ↦ bitSupport (star (L := L) s)) (fun p ↦ bitSupport (plaquette p)) i).card
        ≤ 18 := by
  have hinj : Function.Injective fun i : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L) ↦
      (Sum.elim (fun s ↦ (s, 0)) (fun p ↦ (p, 1)) i : Qubit L) := by
    rintro (s | s) (t | t) h <;> simp_all
  refine (Finset.card_le_card_of_injOn _ (fun i hi ↦ ?_) hinj.injOn).trans
    (card_box_le e.1 1)
  have hi' := (Finset.mem_filter.mp hi).2
  have hsym (a b : ZMod L) (h : IsNear 1 (a - b)) : IsNear 1 (b - a) := by
    rwa [← isNear_neg, neg_sub]
  obtain s | p := i
  · have h1 := isNear_of_star_ne_zero (mem_bitSupport.mp hi')
    exact mem_torusBox.mpr ⟨hsym _ _ h1.1, hsym _ _ h1.2⟩
  · have h1 := isNear_of_plaquette_ne_zero (mem_bitSupport.mp hi')
    exact mem_torusBox.mpr ⟨hsym _ _ h1.1, hsym _ _ h1.2⟩

/-- **The toric codes on all tori are local with the same constants.** -/
theorem isUniformlyLocal_interaction (hL : 2 ≤ L) :
    IsUniformlyLocal (edgeGraph L) (interaction L) 1 18 18 50 2 where
  nonempty i := by
    have : Fact (1 < L) := ⟨hL⟩
    obtain s | p := i
    · refine ⟨(s, 0), mem_bitSupport.mpr ?_⟩
      simp [star, Prod.ext_iff]
    · refine ⟨(p, 0), mem_bitSupport.mpr ?_⟩
      simp [plaquette, Prod.ext_iff]
  edist_le i e he f hf := by
    have h (h1 : IsNear 1 (f.1.1 - e.1.1) ∧ IsNear 1 (f.1.2 - e.1.2)) :
        (edgeGraph L).edist e f ≤ (1 : ℕ) :=
      mem_graphBall.mp (box_subset_graphBall e le_rfl (mem_torusBox.mpr h1))
    obtain s | p := i
    · exact h (isNear_sub_of_star_ne_zero (mem_bitSupport.mp he) (mem_bitSupport.mp hf))
    · exact h (isNear_sub_of_plaquette_ne_zero (mem_bitSupport.mp he) (mem_bitSupport.mp hf))
  card_le i := by
    obtain s | p := i
    · exact (Finset.card_le_card fun e he ↦ mem_torusBox.mpr
        (isNear_of_star_ne_zero (mem_bitSupport.mp he))).trans (card_box_le s 1)
    · exact (Finset.card_le_card fun e he ↦ mem_torusBox.mpr
        (isNear_of_plaquette_ne_zero (mem_bitSupport.mp he))).trans (card_box_le p 1)
  sum_norm_le e := by
    calc _ ≤ ∑ i with e ∈ Sum.elim (fun s ↦ bitSupport (star (L := L) s))
            (fun p ↦ bitSupport (plaquette p)) i, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (isStarProjection_cssInteraction_term i).norm_le
      _ ≤ 18 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_star_plaquette_le e
  card_sphere_le e d := by
    have h1 : (Finset.univ.filter fun f ↦ (edgeGraph L).edist e f = d).card ≤
        2 * (2 * d + 1) ^ 2 :=
      (Finset.card_le_card fun f hf ↦ graphBall_torusBoxGraph_subset e d
        (mem_graphBall.mpr (Finset.mem_filter.mp hf).2.le)).trans (card_box_le e.1 d)
    calc _ ≤ ((2 * (2 * d + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := by push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-! ### Local topological quantum order -/

/-- **Local topological quantum order of the toric code.** On the `L × L` torus let `2 r + 3 ≤ L`
and `1 ≤ l`. The compression of an operator on the ball of radius `r` about an edge to the ground
space of the ball of radius `r + l` is a multiple of the identity. Bravyi, Hastings and Michalakis,
arXiv:1001.0344, Section `subs:stabilizer`, leave this to the reader. -/
theorem exists_compression {r l : ℕ} (hr : 2 * r + 3 ≤ L) (hl : 1 ≤ l) (u : Qubit L)
    {O : Matrix (Qubit L → ZMod 2) (Qubit L → ZMod 2) ℂ}
    (hO : O ∈ supportedOperators (fun _ : Qubit L ↦ ZMod 2) (graphBall (edgeGraph L) u r)) :
    ∃ w : ℂ, (interaction L).regionGroundProjection (graphBall (edgeGraph L) u (r + l)) * O *
      (interaction L).regionGroundProjection (graphBall (edgeGraph L) u (r + l)) =
        w • (interaction L).regionGroundProjection (graphBall (edgeGraph L) u (r + l)) := by
  have hbox : box u.1 (r + 1) ⊆ graphBall (edgeGraph L) u (r + l) :=
    (torusBox_mono _ _ (by omega)).trans (box_subset_graphBall u (by omega))
  have hball : graphBall (edgeGraph L) u r ⊆ box u.1 r := graphBall_torusBoxGraph_subset u r
  refine exists_compression_cssInteraction (fun a ha h ↦ ?_) (fun b hb h ↦ ?_) hO
  · obtain ⟨c, hc, rfl⟩ := exists_eq_sum_star hr (fun e he ↦ ha e fun h' ↦ he (hball h'))
      fun p hp ↦ h p fun e he ↦ hbox (hp e (mem_bitSupport.mp he))
    refine Submodule.sum_mem _ fun s _ ↦ ?_
    by_cases h0 : c s = 0
    · rw [h0, zero_smul]; exact zero_mem _
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, fun e he ↦ hbox ?_, rfl⟩)
    exact torusBox_subset_torusBox (e := (s, 0)) (mem_torusBox.mpr (hc s h0))
      (mem_torusBox.mpr (isNear_of_star_ne_zero (mem_bitSupport.mp he)))
  · obtain ⟨c, hc, rfl⟩ := exists_eq_sum_plaquette hr (fun e he ↦ hb e fun h' ↦ he (hball h'))
      fun s hs ↦ h s fun e he ↦ hbox (hs e (mem_bitSupport.mp he))
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases h0 : c p = 0
    · rw [h0, zero_smul]; exact zero_mem _
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, fun e he ↦ hbox ?_, rfl⟩)
    exact torusBox_subset_torusBox (e := (p, 0)) (mem_torusBox.mpr (hc p h0))
      (mem_torusBox.mpr (isNear_of_plaquette_ne_zero (mem_bitSupport.mp he)))

end ManyBody.ToricCode
