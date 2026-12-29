/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CooperativeSignal
public import QICLean.Algebra.SpinCover.Basic

/-!
# Coherent exchange at collective speed

On a finite graph with edge budgets, the product of three collective Pauli
rotations realizes a partial exchange at the sum of the cut strengths.
The full exchange then transfers a qubit without requiring any preparation
of the other distinguished sites. A remote two-body gate can also be
implemented while returning every intermediate qubit.

## Main results

* `Covers.partial_exchange` implements an exchange of arbitrary angle.
* `implements_slide` transports an unknown register along a route.
* `implements_remote_swap` and `implements_remote_pulse` implement gates
  between two distant endpoints.
* `Implements.sends` subjects any permutation to single-use signal bounds.

## References

* G. Vidal, K. Hammerer and J. I. Cirac, arXiv:quant-ph/0112168, for the
  Pauli coordinates of SWAP. No free rotations are needed in this model.
* A. Bapat et al., arXiv:2206.01766, §4.1, for routing with local ancillas.
-/

@[expose] public section

open Matrix Set SpinCover
open scoped Matrix.Norms.L2Operator

namespace ManyBody.WeakLink

namespace LayeredGraph

universe l

variable {V : Type l} {E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  {G : LayeredGraph V E} {a b i : ℕ} {v : ℕ → V} {x y : V} {t : ℝ}

local notation "Q" => (fun _ : V ↦ Fin 2)
local notation "Op" => Matrix (Config Q) (Config Q) ℂ
local notation "QubitOp" => Matrix (Fin 2) (Fin 2) ℂ

private noncomputable def rest (x y : V) (σ τ : Config Q) : ℂ :=
  ∏ z ∈ (Finset.univ.erase x).erase y, (1 : QubitOp) (σ z) (τ z)

private theorem pair_entry (hne : x ≠ y) (A B : QubitOp) (σ τ : Config Q) :
    directedCoupling B A x y σ τ = A (σ x) (τ x) * B (σ y) (τ y) * rest x y σ τ := by
  rw [directedCoupling, placeAt_eq_piKronecker, placeAt_eq_piKronecker, piKronecker_mul,
    piKronecker_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩)]
  simp only [Function.update_self, Function.update_of_ne hne, Function.update_of_ne hne.symm,
    mul_one, one_mul, ← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun z hz ↦ ?_
  simp only [Finset.mem_erase] at hz
  rw [Function.update_of_ne hz.1, Function.update_of_ne hz.2.1, mul_one]

private theorem swap_entry (hne : x ≠ y) (σ τ : Config Q) :
    sitePermOp (Equiv.swap x y) σ τ =
      (1 : QubitOp) (σ y) (τ x) * (1 : QubitOp) (σ x) (τ y) * rest x y σ τ := by
  have h : sitePermOp (Equiv.swap x y) σ τ =
      directedCoupling 1 1 x y (σ ∘ Equiv.swap x y) τ := by
    simp only [sitePermOp_apply, directedCoupling, placeAt_one, one_mul, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  rw [h, pair_entry hne, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  congr 1
  refine Finset.prod_congr rfl fun z hz ↦ ?_
  simp only [Finset.mem_erase] at hz
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hz.2.1 hz.1]

private theorem pauli_exchange (a b c d : Fin 2) :
    pauli 2 a b * pauli 2 c d + pauli 1 a b * pauli 1 c d +
      pauli 0 a b * pauli 0 c d + (1 : QubitOp) a b * (1 : QubitOp) c d =
        (1 : QubitOp) c b * (1 : QubitOp) a d + (1 : QubitOp) c b * (1 : QubitOp) a d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp

/-- The operator exchanging two qubits as a sum of four product interactions,
including the identity. All spectator sites are arbitrary. -/
theorem exchange_pauli (hne : x ≠ y) :
    directedCoupling (pauli 2) (pauli 2) x y + directedCoupling (pauli 1) (pauli 1) x y +
      directedCoupling (pauli 0) (pauli 0) x y + 1 =
      (2 : ℝ) • sitePermOp (α := Fin 2) (Equiv.swap x y) := by
  have ho : (1 : Op) = directedCoupling 1 1 x y := by
    rw [directedCoupling, placeAt_one, placeAt_one, one_mul]
  rw [ho, two_smul]
  ext σ τ
  simp only [Matrix.add_apply, pair_entry hne, swap_entry hne, ← add_mul, pauli_exchange]

private theorem pauli_gate (m : Fin 3) :
    (pauli m).IsHermitian ∧ pauli m ∈ unitaryGroup (Fin 2) ℂ := by
  have h : (pauli m).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    fin_cases m <;> fin_cases i <;> fin_cases j <;> simp
  refine ⟨h, mem_unitaryGroup_iff.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, h.eq, pauli_mul_eq]
  fin_cases m <;> rfl

private theorem pauli_anti (i k : Fin 3) (h : i ≠ k) :
    pauli i * pauli k = -(pauli k * pauli i) := by
  rw [pauli_mul_eq, pauli_mul_eq]
  fin_cases i <;> fin_cases k <;> try contradiction
  all_goals ext u v; fin_cases u <;> fin_cases v <;> simp

private theorem coupling_mul (hne : x ≠ y) (A B : QubitOp) :
    directedCoupling A A x y * directedCoupling B B x y =
      directedCoupling (A * B) (A * B) x y := by
  have h := commute_of_mem_supportedOperators_of_disjoint
    (placeAt_mem_supportedOperators (X := Q) y A) (placeAt_mem_supportedOperators x B)
    (Finset.disjoint_singleton.mpr hne.symm)
  unfold directedCoupling
  rw [placeAt_mul, placeAt_mul, mul_assoc, ← mul_assoc (placeAt (X := Q) y A), h.eq,
    mul_assoc, mul_assoc]

private noncomputable def parallel (x y : V) (m : Fin 3) : Op :=
  directedCoupling (pauli m) (pauli m) x y

private theorem parallel_sq (hne : x ≠ y) (m : Fin 3) :
    parallel x y m * parallel x y m = 1 := by
  have hs : pauli m * pauli m = 1 := by rw [pauli_mul_eq]; fin_cases m <;> rfl
  rw [parallel, coupling_mul hne, hs, directedCoupling, placeAt_one, placeAt_one, one_mul]

private theorem parallel_comm (hne : x ≠ y) (m n : Fin 3) :
    Commute (parallel x y m) (parallel x y n) := by
  by_cases h : m = n
  · rw [h]
  rw [Commute, SemiconjBy, parallel, parallel, coupling_mul hne, coupling_mul hne,
    pauli_anti m n h, directedCoupling, directedCoupling, placeAt_neg, placeAt_neg, neg_mul_neg]

private theorem exchange_path (hne : x ≠ y) (j t : ℝ) :
    let P := fun m ↦ involutionPulse (parallel x y m) j t
    P 2 * (P 1 * P 0) = Complex.exp ((↑(-t * j) : ℂ) * Complex.I) •
      involutionPulse (sitePermOp (α := Fin 2) (Equiv.swap x y)) (2 * j) t := by
  let S : Op := sitePermOp (Equiv.swap x y)
  have hs : S * S = 1 := by
    unfold S
    rw [sitePermOp_mul, Equiv.swap_mul_self, sitePermOp_one]
  have ha : parallel x y 2 + parallel x y 1 + parallel x y 0 = (2 : ℝ) • S - 1 :=
    eq_sub_of_add_eq (exchange_pauli hne)
  have hc (m n : Fin 3) : Commute (j • parallel x y m) (j • parallel x y n) :=
    ((parallel_comm hne m n).smul_left j).smul_right j
  have hk : j • ((2 : ℝ) • S - 1) = (2 * j) • S + (↑(-j) : ℂ) • (1 : Op) := by
    rw [smul_sub, smul_smul, mul_comm, Complex.coe_smul, neg_smul, sub_eq_add_neg]
  dsimp only
  rw [← path_involution (parallel_sq hne 2), ← path_involution (parallel_sq hne 1),
    ← path_involution (parallel_sq hne 0), ← mul_assoc,
    ← hermitianUnitaryPath_add_of_commute _ _ (hc 2 1),
    ← hermitianUnitaryPath_add_of_commute _ _ ((hc 2 0).add_left (hc 1 0)),
    ← smul_add, ← smul_add, ha, hk, hermitianUnitaryPath_add_smul_one, path_involution hs,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_neg,
    show (t : ℂ) * Complex.I * -↑j = -↑t * ↑j * Complex.I by ring]

variable {X Z : QubitOp} {C : ℝ}

/-- An edge-constrained schedule implements a specified linear map on the
ready subspace, up to a common phase, and returns the auxiliary sites to
their initial state. All distinguished sites may be entangled. -/
def Implements (G : LayeredGraph V E) (v : ℕ → V) (X Z : QubitOp) (t : ℝ) (M : Op) : Prop :=
  ∃ (W : Op) (c : ℂ), Schedule G.Allowed t W ∧ ‖c‖ = 1 ∧
    ∀ φ, G.Ready v X Z φ → W *ᵥ φ = c • (M *ᵥ φ) ∧ G.Ready v X Z (W *ᵥ φ)

variable {M N : Matrix (Config fun _ : V ↦ Fin 2) (Config fun _ : V ↦ Fin 2) ℂ} {s : ℝ}

/-- The empty schedule implements the identity. -/
theorem Implements.one : G.Implements v X Z 0 1 :=
  ⟨1, 1, .nil, norm_one, fun _ hr ↦ ⟨(one_smul _ _).symm, by rwa [one_mulVec]⟩⟩

/-- Composition adds times and multiplies the common phases. -/
theorem Implements.trans (h : G.Implements v X Z t M) (h' : G.Implements v X Z s N) :
    G.Implements v X Z (t + s) (N * M) := by
  obtain ⟨W, c, hw, hc, he⟩ := h
  obtain ⟨R, d, hr, hd, hf⟩ := h'
  refine ⟨_, d * c, hw.trans hr, by rw [norm_mul, hd, hc, one_mul], fun φ hφ ↦ ?_⟩
  obtain ⟨he', hu⟩ := he φ hφ
  obtain ⟨hf', hv⟩ := hf _ hu
  rw [← mulVec_mulVec]
  exact ⟨by rw [hf', he', mulVec_smul, smul_smul, mulVec_mulVec], hv⟩

/-- A schedule yields a Lipschitz unitary path with an allowed generator
almost everywhere and the same action at the terminal time. -/
theorem Implements.exists_control (h : G.Implements v X Z t M) :
    0 ≤ t ∧ ∃ (U : ℝ → Op) (c : ℂ), PulseControl G.Allowed t U ∧ ‖c‖ = 1 ∧
      ∀ φ, G.Ready v X Z φ → U t *ᵥ φ = c • (M *ᵥ φ) ∧ G.Ready v X Z (U t *ᵥ φ) := by
  obtain ⟨W, c, hw, hc, he⟩ := h
  obtain ⟨U, hu, hU⟩ := hw.exists_control
  exact ⟨hw.nonneg, U, c, hu, hc, by rwa [hU]⟩

/-- A physical implementation is still valid with stronger edges. -/
theorem Implements.mono {G' : LayeredGraph V E} (h : G.Implements v X Z t M)
    (hp : ∀ e, G.pair e = G'.pair e) (hw : ∀ e, G.weight e ≤ G'.weight e)
    (hcol : G.col = G'.col) : G'.Implements v X Z t M := by
  obtain ⟨W, c, hs, hc, he⟩ := h
  have hm (t : ℝ) (W : Op) (h : Schedule G.Allowed t W) : Schedule G'.Allowed t W := by
    induction h with
    | nil => exact .nil
    | step _ hA hh ht ih =>
      refine ih.step ?_ hh ht
      obtain ⟨A, rfl, ha⟩ := hA
      exact ⟨A, rfl, fun e ↦ ⟨(ha e).1, hp e ▸ (ha e).2.1, (ha e).2.2.trans (hw e)⟩⟩
  refine ⟨_, _, hm t W hs, hc, ?_⟩
  unfold Ready roots at he ⊢
  rwa [hcol] at he

/-- Every partial exchange, including SWAP up to a global phase. Each of
the three pulses uses the full cut budget. The same auxiliary preparation
works for all axes and for all input states on the distinguished sites. -/
theorem Covers.partial_exchange (h : G.Covers v (i + 1) C) (f : Frame X Z)
    (hx : G.col (v i) = i) (hy : G.col (v (i + 1)) = i + 1) (ht : 0 ≤ t) :
    let S : Op := sitePermOp (Equiv.swap (v i) (v (i + 1)))
    G.Implements v X Z (3 * (t + 2 * C)) (involutionPulse S (2 * G.capacity (i + 1)) t) := by
  have hn : v i ≠ v (i + 1) := by
    intro h
    rw [h] at hx
    omega
  have hp (m : Fin 3) := h.simulate_product f (pauli_gate m) (pauli_gate m) hx hy ht
  obtain ⟨F, hF, hf⟩ := hp 0
  obtain ⟨H, hH, hh⟩ := hp 1
  obtain ⟨K, hK, hk⟩ := hp 2
  have hW := (hF.trans hH).trans hK
  rw [show t + 2 * C + (t + 2 * C) + (t + 2 * C) = 3 * (t + 2 * C) by ring] at hW
  refine ⟨_, _, hW, Complex.norm_exp_ofReal_mul_I (-t * G.capacity (i + 1)), fun φ hφ ↦ ?_⟩
  obtain ⟨he₀, hr₀⟩ := hf φ hφ
  obtain ⟨he₁, hr₁⟩ := hh _ hr₀
  obtain ⟨he₂, hr₂⟩ := hk _ hr₁
  rw [← mulVec_mulVec, ← mulVec_mulVec, he₀, he₁, he₂]
  refine ⟨?_, hr₂⟩
  rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, ← smul_mulVec, ← exchange_path hn]
  rfl

/-- Charge the three commuting Pauli products for an exact exchange. -/
theorem Covers.swap (h : G.Covers v (i + 1) C) (f : Frame X Z)
    (hx : G.col (v i) = i) (hy : G.col (v (i + 1)) = i + 1)
    (hj : 0 < G.capacity (i + 1)) :
    G.Implements v X Z (3 * (Real.pi / 4 * (G.capacity (i + 1))⁻¹ + 2 * C))
      (sitePermOp (Equiv.swap (v i) (v (i + 1)))) := by
  let τ := Real.pi / 4 * (G.capacity (i + 1))⁻¹
  obtain ⟨W, c, hw, hc, he⟩ := h.partial_exchange f hx hy (by unfold τ; positivity : 0 ≤ τ)
  refine ⟨W, c * Complex.I, hw, by rw [norm_mul, hc, Complex.norm_I, one_mul], fun φ hφ ↦ ?_⟩
  obtain ⟨he', hu⟩ := he φ hφ
  refine ⟨?_, hu⟩
  have ht : τ = Real.pi / 2 * (2 * G.capacity (i + 1))⁻¹ := by unfold τ; ring
  rw [he', ht, involutionPulse_quarter _ (by positivity), smul_mulVec, smul_smul]

/-- The permutation obtained by swapping consecutive distinguished sites
in increasing order of the column. -/
def slide (v : ℕ → V) (a : ℕ) : ℕ → Equiv.Perm V
  | 0 => 1
  | b + 1 => if a ≤ b then Equiv.swap (v b) (v (b + 1)) * slide v a b else 1

omit [Fintype V] in
private theorem slide_self (v : ℕ → V) (a : ℕ) : slide v a a = 1 := by
  cases a with
  | zero => rfl
  | succ a => rw [slide, ite_eq_right (by omega)]

omit [Fintype V] in
/-- The source register ends up at the destination. -/
theorem slide_apply (v : ℕ → V) (hab : a ≤ b) : slide v a b (v a) = v b := by
  induction b, hab using Nat.le_induction with
  | base => rw [slide_self]; rfl
  | succ b hab ih =>
    rw [slide, ite_eq_left hab, Equiv.Perm.mul_apply, ih, Equiv.swap_apply_left]

omit [Fintype V] in
/-- Registers outside the route are unchanged. -/
theorem slide_fixed (hab : a ≤ b) (hx : ∀ i ∈ Finset.Icc a b, x ≠ v i) :
    slide v a b x = x := by
  induction b, hab using Nat.le_induction with
  | base => rw [slide_self]; rfl
  | succ b hab ih =>
    have h (k : ℕ) (hk : k ∈ Finset.Icc a b) : x ≠ v k :=
      hx k (Finset.Icc_subset_Icc_right (Nat.le_succ b) hk)
    rw [slide, ite_eq_left hab, Equiv.Perm.mul_apply, ih h,
      Equiv.swap_apply_of_ne_of_ne (hx b (Finset.mem_Icc.mpr ⟨hab, by omega⟩))
        (hx _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))]

variable {cost : ℕ → ℝ}

/-- Time for the sequence of collective exchanges on the open-closed
interval of cuts from a to b. -/
noncomputable def slideTime (G : LayeredGraph V E) (cost : ℕ → ℝ) (a b : ℕ) : ℝ :=
  3 * (Real.pi / 4 * (∑ k ∈ Finset.Ioc a b, (G.capacity k)⁻¹) +
    2 * ∑ k ∈ Finset.Ioc a b, cost k)

/-- Exact transfer of an arbitrary qubit, including all its external
correlations. No preparation of the other distinguished qubits is required.
All auxiliary sites are reset. -/
theorem implements_slide (hab : a ≤ b)
    (hv : ∀ k ∈ Finset.Icc a b, G.col (v k) = k)
    (hc : ∀ k ∈ Finset.Ioc a b, G.Covers v k (cost k))
    (hj : ∀ k ∈ Finset.Ioc a b, 0 < G.capacity k) (f : Frame X Z) :
    G.Implements v X Z (G.slideTime cost a b) (sitePermOp (slide v a b)) := by
  unfold slideTime
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [slide_self, sitePermOp_one, Finset.Ioc_self, Finset.sum_empty, mul_zero, add_zero]
    exact .one
  | succ b hab ih =>
    have hi : b + 1 ∈ Finset.Ioc a (b + 1) :=
      Finset.mem_Ioc.mpr ⟨Nat.lt_succ_of_le hab, le_rfl⟩
    have hsub : Finset.Ioc a b ⊆ Finset.Ioc a (b + 1) :=
      Finset.Ioc_subset_Ioc_right (Nat.le_succ _)
    have h := ih (fun k hk ↦ hv k (Finset.Icc_subset_Icc_right (Nat.le_succ _) hk))
      (fun k hk ↦ hc k (hsub hk)) (fun k hk ↦ hj k (hsub hk))
    have h' := (hc _ hi).swap f (hv b (Finset.mem_Icc.mpr ⟨hab, by omega⟩))
      (hv _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) (hj _ hi)
    rw [slide, ite_eq_left hab, ← sitePermOp_mul, Finset.sum_Ioc_succ_top hab,
      Finset.sum_Ioc_succ_top hab]
    convert h.trans h' using 1
    ring

open QuantumCircuit

private theorem phase_mean {c : ℂ} (hc : ‖c‖ = 1) (A : Op) (φ : Config Q → ℂ) :
    meanIn A (c • φ) = meanIn A φ := by
  unfold meanIn
  rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, mul_comm (star c),
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow,
    Complex.ofReal_one, one_smul]

private theorem perm_local (π : Equiv.Perm V) (x : V) (P : QubitOp) :
    (sitePermOp π)ᴴ * placeAt (X := Q) (π x) P * sitePermOp π = placeAt x P := by
  let M := sitePermOp (α := Fin 2) π
  have hM : Mᴴ * M = 1 := Unitary.star_mul_self_of_mem (sitePermOp_mem_unitary π)
  have hp : M * placeAt (X := Q) x P * Mᴴ = placeAt (π x) P := by
    unfold M placeAt
    rw [sitePermOp_mul_placeAlong_mul_conjTranspose]
    have he : (Function.Embedding.punit x : Unit ↪ V).trans π.toEmbedding =
        Function.Embedding.punit (π x) := by ext; rfl
    rw [he]
  rw [← hp, ← mul_assoc, ← mul_assoc, hM, one_mul, mul_assoc, hM, mul_one]

private theorem perm_mean (π : Equiv.Perm V) (x : V) (P : QubitOp) (φ : Config Q → ℂ) :
    meanIn (placeAt (π x) P) (sitePermOp π *ᵥ φ) = meanIn (placeAt x P) φ := by
  unfold meanIn
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, perm_local]

variable {π : Equiv.Perm V}

/-- An implementation of a permutation exactly transports every local
observable on every ready input, under one common physical control. -/
theorem Implements.permutation_mean (h : G.Implements v X Z t (sitePermOp π)) :
    0 ≤ t ∧ ∃ U : ℝ → Op, PulseControl G.Allowed t U ∧
      ∀ φ, G.Ready v X Z φ → ∀ (x : V) (P : QubitOp),
        meanIn (placeAt (π x) P) (U t *ᵥ φ) = meanIn (placeAt x P) φ := by
  obtain ⟨ht, U, c, hu, hc, he⟩ := h.exists_control
  refine ⟨ht, U, hu, fun φ hφ x P ↦ ?_⟩
  rw [(he φ hφ).1, phase_mean hc, perm_mean]

/-- Moving the source register requires at least the time to send a
perfectly distinguishable bit to its destination. -/
theorem Implements.sends (h : G.Implements v X Z t (sitePermOp π))
    (f : Frame X Z) (hx : x ∈ G.roots v) : G.Sends x (π x) t 1 := by
  obtain ⟨ht, U, hu, he⟩ := h.permutation_mean
  obtain ⟨u, _, hφ, _, h₁, h₂, hr⟩ := exists_product_inputs x f.ux f.uz f.hx f.hz f.anti
  have hφ' : G.Ready v X Z (productVector (X := Q) u) :=
    fun z hz ↦ (hr z (fun h ↦ hz (h.symm ▸ hx))).1
  have hψ' : G.Ready v X Z (placeAt x X *ᵥ productVector (X := Q) u) :=
    fun z hz ↦ (hr z (fun h ↦ hz (h.symm ▸ hx))).2
  have hz : placeAt (X := Q) (π x) Z ∈ unitary Op := placeAt_mem_unitaryGroup f.uz
  refine ⟨ht, U, placeAt x X, placeAt (π x) Z, _, hu, placeAt_mem_unitaryGroup f.ux,
    placeAt_mem_supportedOperators _ _, isHermitian_placeAt f.hz,
    CStarRing.norm_of_mem_unitary hz, placeAt_mem_supportedOperators _ _, hφ, ?_⟩
  rw [he _ hψ', he _ hφ', h₁, h₂, neg_sub_left, norm_neg, one_add_one_eq_two,
    Complex.norm_two, mul_one]

/-- Run a physical implementation backwards. The specified logical
unitary and its inverse act within the space of distinguished sites. -/
theorem Implements.adjoint (h : G.Implements v X Z t M)
    (hu : M ∈ unitary Op) (hm : M ∈ supportedOperators Q (G.roots v)) :
    G.Implements v X Z t Mᴴ := by
  obtain ⟨W, c, hw, hc, he⟩ := h
  refine ⟨_, c⁻¹, hw.adjoint (fun _ ha ↦ ha.neg), by rw [norm_inv, hc, inv_one], fun φ hφ ↦ ?_⟩
  have hr : G.Ready v X Z (Mᴴ *ᵥ φ) := hφ.apply (star_mem hm)
  have h' := (he _ hr).1
  have h₁ : M * Mᴴ = 1 := Unitary.mul_star_self_of_mem hu
  have h₂ : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hw.unitary
  have hc' : c ≠ 0 := norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero)
  have h₃ : Wᴴ *ᵥ φ = c⁻¹ • (Mᴴ *ᵥ φ) := by
    rw [mulVec_mulVec φ M Mᴴ, h₁, one_mulVec] at h'
    calc
      _ = Wᴴ *ᵥ (c⁻¹ • (c • φ)) := by rw [inv_smul_smul₀ hc']
      _ = _ := by rw [← h', mulVec_smul, mulVec_mulVec, h₂, one_mulVec]
  refine ⟨h₃, fun z hz ↦ ?_⟩
  rw [h₃, mulVec_smul, hr z hz]

/-- Products of Hermitian unitary axes with arbitrary duration on one cut. -/
theorem Covers.product (h : G.Covers v (i + 1) C) (f : Frame X Z)
    {L R : QubitOp} (hl : L.IsHermitian ∧ L ∈ unitaryGroup (Fin 2) ℂ)
    (hr : R.IsHermitian ∧ R ∈ unitaryGroup (Fin 2) ℂ)
    (hx : G.col (v i) = i) (hy : G.col (v (i + 1)) = i + 1) (ht : 0 ≤ t) :
    G.Implements v X Z (t + 2 * C)
      (involutionPulse (directedCoupling R L (v i) (v (i + 1))) (G.capacity (i + 1)) t) := by
  obtain ⟨W, hw, he⟩ := h.simulate_product f hl hr hx hy ht
  refine ⟨W, 1, hw, norm_one, fun φ hφ ↦ ?_⟩
  rw [(he _ hφ).1, one_smul]
  exact ⟨rfl, (he _ hφ).2⟩

private theorem perm_inverse (h : G.Implements v X Z t (sitePermOp π))
    (hp : ∀ z ∉ G.roots v, π z = z) : G.Implements v X Z t (sitePermOp π⁻¹) := by
  rw [← conjTranspose_sitePermOp]
  exact h.adjoint (sitePermOp_mem_unitary π) (sitePermOp_mem_supportedOperators hp)

private theorem perm_product {ρ : Equiv.Perm V}
    (h : G.Implements v X Z t (sitePermOp π)) (h' : G.Implements v X Z s (sitePermOp ρ)) :
    G.Implements v X Z (t + s) (sitePermOp (ρ * π)) := by
  rw [← sitePermOp_mul]
  exact h.trans h'

omit [Fintype V] in
private theorem conjugate_swap (π : Equiv.Perm V) (x y : V) :
    π⁻¹ * (Equiv.swap (π x) (π y) * π) = Equiv.swap x y := by
  ext z
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, π.symm_apply_eq, Equiv.Perm.mul_apply]
  simp [Equiv.swap_apply_def, apply_ite π]

private theorem conjugate_pulse (π : Equiv.Perm V) (x y : V) (L R : QubitOp) (j τ : ℝ) :
    sitePermOp π⁻¹ * (involutionPulse (directedCoupling R L (π x) (π y)) j τ *
      sitePermOp π) = involutionPulse (directedCoupling R L x y) j τ := by
  let M := sitePermOp (α := Fin 2) π
  have hl : Mᴴ * M = 1 := Unitary.star_mul_self_of_mem (sitePermOp_mem_unitary π)
  have hr : M * Mᴴ = 1 := Unitary.mul_star_self_of_mem (sitePermOp_mem_unitary π)
  have h : Mᴴ * (directedCoupling R L (π x) (π y) * M) = directedCoupling R L x y := by
    rw [directedCoupling, directedCoupling, ← perm_local π x, ← perm_local π y]
    simp only [mul_assoc]
    rw [← mul_assoc M, hr, one_mul]
  rw [← conjTranspose_sitePermOp]
  unfold M at hl h
  simp only [involutionPulse, add_mul, smul_mul_assoc, mul_add, mul_smul_comm, one_mul, hl, h]

private theorem gather (hai : a ≤ i) (hib : i < b)
    (hv : ∀ k ∈ Finset.Icc a b, G.col (v k) = k)
    (hc : ∀ k ∈ Finset.Ioc a b, G.Covers v k (cost k))
    (hj : ∀ k ∈ Finset.Ioc a b, 0 < G.capacity k) (f : Frame X Z) :
    let τ := G.slideTime cost a i + G.slideTime cost (i + 1) b
    ∃ π : Equiv.Perm V, π (v a) = v i ∧ π (v b) = v (i + 1) ∧
      G.Implements v X Z τ (sitePermOp π) ∧ G.Implements v X Z τ (sitePermOp π⁻¹) := by
  have hA : a ≤ i + 1 := by omega
  have hB : i + 1 ≤ b := hib
  have hu (k : ℕ) (hk : k ∈ Finset.Icc a b) : v k ∈ G.roots v := by simp [roots, hv k hk]
  have hL := implements_slide hai
    (fun k hk ↦ hv k (Finset.Icc_subset_Icc_right hib.le hk))
    (fun k hk ↦ hc k (Finset.Ioc_subset_Ioc_right hib.le hk))
    (fun k hk ↦ hj k (Finset.Ioc_subset_Ioc_right hib.le hk)) f
  have hR := implements_slide hB
    (fun k hk ↦ hv k (Finset.Icc_subset_Icc_left hA hk))
    (fun k hk ↦ hc k (Finset.Ioc_subset_Ioc_left hA hk))
    (fun k hk ↦ hj k (Finset.Ioc_subset_Ioc_left hA hk)) f
  have hl := perm_inverse hL (fun z hz ↦ slide_fixed hai fun k hk he ↦ hz
    (he.symm ▸ hu k (Finset.Icc_subset_Icc_right hib.le hk)))
  have hr := perm_inverse hR (fun z hz ↦ slide_fixed hB fun k hk he ↦ hz
    (he.symm ▸ hu k (Finset.Icc_subset_Icc_left hA hk)))
  have hi : G.col (v i) = i := hv _ (Finset.mem_Icc.mpr ⟨hai, hib.le⟩)
  have hb : G.col (v b) = b := hv _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  refine ⟨_, ?_, ?_, perm_product hL hr, ?_⟩
  · rw [Equiv.Perm.mul_apply, slide_apply _ hai, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    symm
    apply slide_fixed hB
    intro k hk h
    rw [h, hv k (Finset.Icc_subset_Icc_left hA hk)] at hi
    have hk' := (Finset.mem_Icc.mp hk).1
    omega
  · have he : slide v a i (v b) = v b := by
      apply slide_fixed hai
      intro k hk h
      rw [h, hv k (Finset.Icc_subset_Icc_right hib.le hk)] at hb
      have hk' := (Finset.mem_Icc.mp hk).2
      omega
    rw [Equiv.Perm.mul_apply, he, Equiv.Perm.inv_def, Equiv.symm_apply_eq, slide_apply _ hB]
  · rw [_root_.mul_inv_rev, inv_inv, add_comm]
    exact perm_product hR hl

private theorem slideTime_split (hai : a ≤ i) (hib : i < b) :
    G.slideTime cost a b = G.slideTime cost a i + G.slideTime cost (i + 1) b +
      3 * (Real.pi / 4 * (G.capacity (i + 1))⁻¹ + 2 * cost (i + 1)) := by
  have h (z : ℕ → ℝ) : ∑ k ∈ Finset.Ioc a b, z k =
      (∑ k ∈ Finset.Ioc a i, z k) + z (i + 1) + ∑ k ∈ Finset.Ioc (i + 1) b, z k := by
    rw [← Finset.sum_Ioc_consecutive z (Nat.le_succ_of_le hai) hib, Finset.sum_Ioc_succ_top hai]
  unfold slideTime
  rw [h (fun k ↦ (G.capacity k)⁻¹), h cost]
  ring

/-- Remote two-qubit pulse. Choose any cut to accumulate the phase.
Bring the endpoints to this cut and undo both permutations. No interior
distinguished qubit needs to be initialized or is changed at the end. -/
theorem implements_remote_pulse (hai : a ≤ i) (hib : i < b)
    (hv : ∀ k ∈ Finset.Icc a b, G.col (v k) = k)
    (hc : ∀ k ∈ Finset.Ioc a b, G.Covers v k (cost k))
    (hj : ∀ k ∈ Finset.Ioc a b, 0 < G.capacity k) (f : Frame X Z)
    {L R : QubitOp} (hl : L.IsHermitian ∧ L ∈ unitaryGroup (Fin 2) ℂ)
    (hr : R.IsHermitian ∧ R ∈ unitaryGroup (Fin 2) ℂ) (ht : 0 ≤ t) :
    G.Implements v X Z
      (2 * (G.slideTime cost a i + G.slideTime cost (i + 1) b) + t + 2 * cost (i + 1))
      (involutionPulse (directedCoupling R L (v a) (v b)) (G.capacity (i + 1)) t) := by
  obtain ⟨π, hx, hy, hp, hq⟩ := gather hai hib hv hc hj f
  have hc' := hc (i + 1) (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_of_le hai, hib⟩)
  have h := hc'.product f hl hr (hv i (Finset.mem_Icc.mpr ⟨hai, hib.le⟩))
    (hv _ (Finset.mem_Icc.mpr ⟨by omega, hib⟩)) ht
  have he := (hp.trans h).trans hq
  rw [← hx, ← hy, conjugate_pulse] at he
  convert he using 1
  ring

/-- Swap just the two endpoints with all other registers restored.
The exchange at a chosen bottleneck cut is charged only once. -/
theorem implements_remote_swap (hai : a ≤ i) (hib : i < b)
    (hv : ∀ k ∈ Finset.Icc a b, G.col (v k) = k)
    (hc : ∀ k ∈ Finset.Ioc a b, G.Covers v k (cost k))
    (hj : ∀ k ∈ Finset.Ioc a b, 0 < G.capacity k) (f : Frame X Z) :
    G.Implements v X Z
      (2 * G.slideTime cost a b - 3 * (Real.pi / 4 * (G.capacity (i + 1))⁻¹ + 2 * cost (i + 1)))
      (sitePermOp (Equiv.swap (v a) (v b))) := by
  obtain ⟨π, hx, hy, hp, hq⟩ := gather hai hib hv hc hj f
  have hi : i + 1 ∈ Finset.Ioc a b := Finset.mem_Ioc.mpr ⟨Nat.lt_succ_of_le hai, hib⟩
  have h := (hc _ hi).swap f (hv i (Finset.mem_Icc.mpr ⟨hai, hib.le⟩))
    (hv _ (Finset.mem_Icc.mpr ⟨by omega, hib⟩)) (hj _ hi)
  have he := perm_product (perm_product hp h) hq
  rw [← hx, ← hy, conjugate_swap] at he
  rw [slideTime_split hai hib]
  convert he using 1
  ring

/-- Three different uses of the same network. The time t is for a
classical broadcast. Transporting an arbitrary qubit by shifting the
other registers takes 3t, and interchanging two registers while restoring
the others takes at most 6t. These are separate experiments. -/
structure Connects (G : LayeredGraph V E) (v : ℕ → V) (a b : ℕ) (t : ℝ) : Prop where
  /-- Perfect readout on every prefix. -/
  broadcast : G.Broadcast v a b t (fun _ ↦ 1)
  /-- Send the first register to the end. -/
  transfer : ∀ {X Z : QubitOp}, Frame X Z →
    G.Implements v X Z (3 * t) (sitePermOp (slide v a b))
  /-- Exchange just the first and last registers. -/
  exchange : ∀ {X Z : QubitOp}, Frame X Z → ∃ s ≤ 6 * t,
    G.Implements v X Z s (sitePermOp (Equiv.swap (v a) (v b)))

/-- Increasing the edge budgets preserves all three protocols. -/
theorem Connects.mono {G' : LayeredGraph V E} (h : G.Connects v a b t)
    (hp : ∀ e, G.pair e = G'.pair e) (hw : ∀ e, G.weight e ≤ G'.weight e)
    (hcol : G.col = G'.col) : G'.Connects v a b t := by
  refine ⟨h.broadcast.mono hp hw, fun {_ _} f ↦ (h.transfer f).mono hp hw hcol, ?_⟩
  intro X Z f
  obtain ⟨s, hs, he⟩ := h.exchange f
  exact ⟨s, hs, he.mono hp hw hcol⟩

/-- Convert the sum of inverse cut strengths and the cover times into
simultaneous bounds on broadcast, quantum transfer and remote SWAP. -/
theorem connects_of_covers (hab : a ≤ b)
    (hv : ∀ k ∈ Finset.Icc a b, G.col (v k) = k)
    (hc : ∀ k ∈ Finset.Ioc a b, G.Covers v k (cost k))
    (hj : ∀ k ∈ Finset.Ioc a b, 0 < G.capacity k) :
    G.Connects v a b (Real.pi / 4 * (∑ k ∈ Finset.Ioc a b, (G.capacity k)⁻¹) +
      2 * ∑ k ∈ Finset.Ioc a b, cost k) := by
  refine ⟨broadcast_one hab hv hc hj, fun {_ _} f ↦ implements_slide hab hv hc hj f, ?_⟩
  intro X Z f
  rcases hab.eq_or_lt with h | h
  · subst b
    have he : Equiv.swap (v a) (v a) = 1 := Equiv.swap_self _
    simp only [Finset.Ioc_self, Finset.sum_empty, mul_zero, add_zero, he, sitePermOp_one]
    exact ⟨0, le_rfl, .one⟩
  have hi : a + 1 ∈ Finset.Ioc a b := Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self _, h⟩
  obtain ⟨_, hd, _⟩ := hc _ hi
  have ht := hd.nonneg
  have ha := hj _ hi
  refine ⟨_, ?_, implements_remote_swap le_rfl h hv hc hj f⟩
  unfold slideTime
  apply (sub_le_self _ (by positivity)).trans
  linarith

end LayeredGraph

end ManyBody.WeakLink
