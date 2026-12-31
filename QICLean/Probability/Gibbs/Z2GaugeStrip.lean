/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.Gibbs.Z2GaugeBootstrap
public import QICLean.Probability.Gibbs.PlaquetteChain
import Mathlib.Algebra.BigOperators.Fin

/-!
# The two-dimensional `ℤ₂` bootstrap: a bound uniform in the volume

On the square-lattice torus `(ℤ/L)²`, take the strip of `n < L` plaquettes `P_k` with lower left
corner `(k, 0)`, `k < n`. For a subset `B` of the strip, the character `∏_{k ∈ B} σ_{P_k}` is the
Wilson loop of a closed path of length at most `6n` (`Z2Gauge.wilson_stripLoop`). Flipping the
vertical link shared by `P_k` and `P_{k+1}` flips exactly these two plaquette signs, and the
factor `exp (-2J σ_ℓ w_ℓ)` of the link-flip equation is `exp (-2J (σ_{P_k} + σ_{P_{k+1}}))`.
So a feasible point of the Wilson-loop bootstrap of arXiv:2404.17071 at cutoff `m ≥ 12n` (the
link-flip equations, eq. `flipeq`, tex line 381, and square positivity, eq. `sqmatrix`, tex
line 459) restricts to a functional on the strip that satisfies the hypotheses of
`PlaquetteChain.abs_sub_tanh_pow_le`.

`Z2Gauge.abs_bootstrap_strip_sub_le`: every feasible point at cutoff `m ≥ 12n` has
`|W[∏_{k ∈ A} P_k] - tanh(J)^{|A|}| ≤ |tanh J|^{n-|A|} / (1 - |tanh J|^n)` for every subset `A`
of the strip; in particular `|W[P] - tanh J| ≤ |tanh J|^{n-1} / (1 - |tanh J|^n)` for one
plaquette. The bound does not depend on `L`.

**Content and limits.** The source does not bootstrap the two-dimensional `ℤ₂` theory (tex
line 650: it "can be directly solved so no need to use bootstrap"; its `ℤ₂` bootstrap numerics are
three-dimensional, `L_max = 12, 16`), so this theorem has no numerical counterpart there. At those
cutoffs it is empty: `m = 12, 16` allow only `n = 1`, where the bound `1/(1 - |tanh J|)` exceeds
`1`; it first says something at `m = 24`. Its content is that `⟨σ_P⟩ = tanh J` follows from the
flip equations and positivity in the limit, without the factorization `⟨σ_P σ_{P'}⟩ = w_1²` the
source assumes in two dimensions (tex lines 430–436). For the constraints the proof uses, the
bound is sharp up to the factor `1 - tanh(J)^{2|A|}`: the conditional state of odd strip parity
attains it. The printed flip equation (tex line 381) carries both `1/Z_J` and `⟨…⟩`, one
normalization too many; the equation used here has one.

**Scope (`ℤ₂`, square lattice):** the source's numerics are on the infinite lattice; this
statement is on the torus `(ℤ/L)²` for every `L > n`, uniformly in `L`. The infinite plane is not
formalized. Recorded in `docs/conjectures/lattice_bootstrap.md`.
-/

@[expose] public section

open Finset

namespace Z2Gauge

variable {L : ℕ}

/-! ### The strip -/

/-- The lower left corner `(k, 0)` of the `k`-th plaquette of the strip. -/
def stripSite (k : ℕ) : Site 2 L := Pi.single 0 (k : ZMod L)

theorem stripSite_succ (k : ℕ) : (stripSite (k + 1) : Site 2 L) = stripSite k + e 0 := by
  simp [stripSite, e, Nat.cast_succ, Pi.single_add]

theorem stripSite_injective {a b : ℕ} (ha : a < L) (hb : b < L)
    (h : (stripSite a : Site 2 L) = stripSite b) : a = b := by
  have h0 := congrFun h 0
  simp only [stripSite, Pi.single_eq_same] at h0
  have := (ZMod.natCast_eq_natCast_iff' a b L).mp h0
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- The plaquette sign `σ_P ∈ {±1}` at the corner `x`. -/
def plaqUnit (σ : Config 2 L) (x : Site 2 L) : ℤˣ :=
  σ (x, 0) * σ (x + e 0, 1) * σ (x + e 1, 0) * σ (x, 1)

theorem signReal_plaqUnit (σ : Config 2 L) (x : Site 2 L) :
    FlipEquations.signReal (plaqUnit σ x) = plaq σ x 0 1 := by
  simp [FlipEquations.signReal, plaqUnit, plaq, sv]

/-- The plaquette signs of the strip of length `n`. -/
def stripPlaq (n : ℕ) (σ : Config 2 L) : Fin n → ℤˣ := fun k ↦ plaqUnit σ (stripSite k)

/-! ### Wilson loops of the strip characters -/

/-- The boundary of the plaquette at the current site, counterclockwise. -/
def square : List (Step 2) := [(0, true), (1, true), (0, false), (1, false)]

theorem endpoint_square (x : Site 2 L) : endpoint x square = x := by
  simp only [square, endpoint_cons, endpoint_nil, step, ite_true, Bool.false_eq_true, ite_false]
  abel

theorem wilson_square (σ : Config 2 L) (x : Site 2 L) : wilson σ x square = plaq σ x 0 1 := by
  have h1 : x + e 0 + e 1 - e 0 = x + e 1 := by abel
  simp [square, step, stepLink, plaq, h1]
  ring

/-- The path that runs along the bottom of the strip and goes around `P_k` for `k < j` in `B`. -/
def stripPath (b : ℕ → Bool) : ℕ → List (Step 2)
  | 0 => []
  | j + 1 => stripPath b j ++ ((if b j then square else []) ++ [(0, true)])

theorem endpoint_stripPath (b : ℕ → Bool) (j : ℕ) :
    endpoint (0 : Site 2 L) (stripPath b j) = stripSite j := by
  induction j with
  | zero => simp [stripPath, stripSite]
  | succ j ih =>
    rw [stripPath, endpoint_append, ih, endpoint_append]
    split_ifs <;> simp [endpoint_square, step, stripSite_succ]

theorem wilson_stripPath (σ : Config 2 L) (b : ℕ → Bool) (j : ℕ) :
    wilson σ 0 (stripPath b j) =
      (∏ k ∈ range j, if b k then plaq σ (stripSite k) 0 1 else 1) *
        ∏ k ∈ range j, sv σ (stripSite k, 0) := by
  induction j with
  | zero => simp [stripPath]
  | succ j ih =>
    rw [stripPath, wilson_append, ih, endpoint_stripPath, wilson_append, prod_range_succ,
      prod_range_succ]
    split_ifs with h
    · simp [wilson_square, endpoint_square, stepLink]; ring
    · simp [stepLink]; ring

theorem length_stripPath_le (b : ℕ → Bool) (j : ℕ) : (stripPath b j).length ≤ 5 * j := by
  induction j with
  | zero => simp [stripPath]
  | succ j ih =>
    simp only [stripPath, List.length_append]
    split_ifs <;> simp [square] <;> omega

theorem wilson_replicate (σ : Config 2 L) (j m : ℕ) :
    wilson σ (stripSite j) (List.replicate m (0, true)) =
      ∏ k ∈ range m, sv σ (stripSite (j + k), 0) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, wilson_cons, prod_range_succ']
    simp only [stepLink, step, ite_true, add_zero, ← stripSite_succ, ih]
    rw [mul_comm]
    congr 1
    refine prod_congr rfl fun k _ ↦ ?_
    congr 3; omega

/-- The membership of `k` in `B ⊆ Fin n`, as a predicate on `ℕ`. -/
def memB {n : ℕ} (B : Finset (Fin n)) (k : ℕ) : Bool :=
  if h : k < n then decide ((⟨k, h⟩ : Fin n) ∈ B) else false

/-- The closed path at the origin whose Wilson loop is the strip character of `B`. -/
def stripLoop {n : ℕ} (B : Finset (Fin n)) : List (Step 2) :=
  stripPath (memB B) n ++ revPath (List.replicate n (0, true))

theorem endpoint_replicate_zero (n : ℕ) :
    endpoint (0 : Site 2 L) (List.replicate n (0, true)) = stripSite n := by
  rw [endpoint_replicate]; simp [stripSite]

theorem endpoint_stripLoop {n : ℕ} (B : Finset (Fin n)) :
    endpoint (0 : Site 2 L) (stripLoop B) = 0 := by
  rw [stripLoop, endpoint_append, endpoint_stripPath, ← endpoint_replicate_zero,
    endpoint_revPath]

theorem length_stripLoop_le {n : ℕ} (B : Finset (Fin n)) : (stripLoop B).length ≤ 6 * n := by
  have := length_stripPath_le (memB B) n
  simp only [stripLoop, List.length_append, length_revPath, List.length_replicate]
  omega

/-- **The strip characters are Wilson loops.** -/
theorem wilson_stripLoop {n : ℕ} (B : Finset (Fin n)) (σ : Config 2 L) :
    wilson σ 0 (stripLoop B) = PlaquetteChain.chi B (stripPlaq n σ) := by
  rw [stripLoop, wilson_append, endpoint_stripPath, ← endpoint_replicate_zero, wilson_revPath,
    wilson_stripPath]
  have hrep : wilson σ 0 (List.replicate n ((0 : Fin 2), true)) =
      ∏ k ∈ range n, sv σ (stripSite k, 0) := by
    have := wilson_replicate σ 0 n
    simpa [stripSite] using this
  rw [hrep, mul_assoc, ← prod_mul_distrib]
  simp only [sv_mul_self, prod_const_one, mul_one]
  rw [← Fin.prod_univ_eq_prod_range (fun k ↦ if memB B k then plaq σ (stripSite k) 0 1 else 1) n]
  have hB : PlaquetteChain.chi B (stripPlaq n σ) =
      ∏ k : Fin n, if k ∈ B then FlipEquations.signReal (stripPlaq n σ k) else 1 := by
    rw [PlaquetteChain.chi, ← Finset.prod_filter, Finset.filter_mem_eq_inter, univ_inter]
  rw [hB]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [memB, i.isLt, stripPlaq, signReal_plaqUnit]

/-! ### Link flips inside the strip -/

/-- The vertical link shared by `P_k` and `P_{k+1}`. -/
def stripLink (k : ℕ) : Link 2 L := (stripSite (k + 1), 1)

theorem flip_apply_unit (ℓ ℓ' : Link 2 L) (σ : Config 2 L) :
    flip ℓ σ ℓ' = if ℓ' = ℓ then -σ ℓ' else σ ℓ' := by
  unfold flip
  rw [FlipEquations.mulUpdate_apply, Function.update_apply]
  split_ifs with h
  · subst h; simp
  · rfl

theorem stripPlaq_flip {n k : ℕ} (hnL : n < L) (hk : k + 1 < n) (σ : Config 2 L) :
    stripPlaq n (flip (stripLink k) σ) = PlaquetteChain.pairFlip k (stripPlaq n σ) := by
  funext j
  have hj := j.isLt
  have h2 : ((stripSite j + e 0, (1 : Fin 2)) = stripLink (L := L) k) ↔ (j : ℕ) = k := by
    rw [← stripSite_succ, stripLink, Prod.mk.injEq]
    constructor
    · rintro ⟨h, -⟩
      have := stripSite_injective (L := L) (by omega) (by omega) h
      omega
    · intro h; exact ⟨by rw [h], rfl⟩
  have h4 : ((stripSite j, (1 : Fin 2)) = stripLink (L := L) k) ↔ (j : ℕ) = k + 1 := by
    rw [stripLink, Prod.mk.injEq]
    constructor
    · rintro ⟨h, -⟩
      exact stripSite_injective (L := L) (by omega) (by omega) h
    · intro h; exact ⟨by rw [h], rfl⟩
  have h1 : ((stripSite j, (0 : Fin 2)) = stripLink (L := L) k) ↔ False := by simp [stripLink]
  have h3 : ((stripSite j + e 1, (0 : Fin 2)) = stripLink (L := L) k) ↔ False := by simp [stripLink]
  simp only [stripPlaq, plaqUnit, PlaquetteChain.pairFlip_apply, flip_apply_unit, h1, h2, h3, h4,
    ite_false]
  split_ifs <;> first | omega | simp [mul_neg, neg_mul]

/-- In two dimensions `σ_ℓ w_ℓ = σ_{P_k} + σ_{P_{k+1}}` for the link shared by `P_k` and
`P_{k+1}`. -/
theorem sv_mul_staple_stripLink (σ : Config 2 L) (k : ℕ) :
    sv σ (stripLink k) * staple σ (stripLink k) =
      plaq σ (stripSite k) 0 1 + plaq σ (stripSite (k + 1)) 0 1 := by
  simp only [staple, stripLink, Fin.sum_univ_two, show (0 : Fin 2) ≠ 1 by decide, ite_false,
    ite_true, stripSite_succ]
  have e1 : stripSite k + e 0 + e 1 - e 0 = (stripSite k : Site 2 L) + e 1 := by abel
  have e2 : (stripSite k : Site 2 L) + e 0 - e 0 = stripSite k := by abel
  simp only [e1, e2, plaq]
  ring

theorem flipFactor_stripLink (J : ℝ) {n k : ℕ} (hk : k + 1 < n) (σ : Config 2 L) :
    flipFactor J (stripLink k) σ =
      Real.exp (-2 * J * (FlipEquations.signReal (stripPlaq n σ ⟨k, by omega⟩) +
        FlipEquations.signReal (stripPlaq n σ ⟨k + 1, hk⟩))) := by
  rw [flipFactor, mul_assoc, sv_mul_staple_stripLink]
  simp only [stripPlaq, signReal_plaqUnit]

/-! ### The bootstrap restricted to the strip -/

theorem comp_stripPlaq_mem {n m : ℕ} (hm : 6 * n ≤ m) (G : (Fin n → ℤˣ) → ℝ) :
    (G ∘ stripPlaq n : Config 2 L → ℝ) ∈ LoopSpace 2 L m := by
  have hG : (G ∘ stripPlaq n : Config 2 L → ℝ) =
      ∑ B, PlaquetteChain.coeff G B • fun σ ↦ wilson σ 0 (stripLoop B) := by
    funext σ
    conv_lhs => rw [Function.comp_apply, PlaquetteChain.eq_sum_coeff_smul_chi G]
    simp [Finset.sum_apply, wilson_stripLoop]
  rw [hG]
  exact Submodule.sum_mem _ fun B _ ↦ Submodule.smul_mem _ _
    (wilson_mem_loopSpace (endpoint_stripLoop B) ((length_stripLoop_le B).trans hm))

/-- The functional `G ↦ ω(G ∘ (plaquette signs of the strip))`. -/
noncomputable def stripRestrict {n m : ℕ} (hm : 6 * n ≤ m) (ω : LoopSpace 2 L m →ₗ[ℝ] ℝ) :
    ((Fin n → ℤˣ) → ℝ) →ₗ[ℝ] ℝ :=
  ω.comp (LinearMap.codRestrict _ (LinearMap.funLeft ℝ ℝ (stripPlaq n))
    fun G ↦ comp_stripPlaq_mem hm G)

theorem stripRestrict_apply {n m : ℕ} (hm : 6 * n ≤ m) (ω : LoopSpace 2 L m →ₗ[ℝ] ℝ)
    (G : (Fin n → ℤˣ) → ℝ) :
    stripRestrict hm ω G = ω ⟨G ∘ stripPlaq n, comp_stripPlaq_mem hm G⟩ := rfl

/-- The flip equations of the bootstrap give the pair-flip equations on the strip. -/
theorem satisfiesFlip_stripRestrict [NeZero L] {n m : ℕ} (hnL : n < L) (hm : 6 * n ≤ m)
    {J : ℝ} {ω : LoopSpace 2 L m →ₗ[ℝ] ℝ} (hω : IsLoopSolution J m ω) {k : ℕ} (hk : k + 1 < n) :
    FlipEquations.SatisfiesFlip (PlaquetteChain.weight J) (PlaquetteChain.pairFlip k)
      (stripRestrict hm ω) := by
  let T : ((Fin n → ℤˣ) → ℝ) →ₗ[ℝ] ((Fin n → ℤˣ) → ℝ) :=
    { toFun := fun G q ↦ G (PlaquetteChain.pairFlip k q) *
        (PlaquetteChain.weight J (PlaquetteChain.pairFlip k q) / PlaquetteChain.weight J q)
      map_add' := fun G H ↦ by funext q; simp [add_mul]
      map_smul' := fun c G ↦ by funext q; simp [mul_assoc] }
  suffices h : stripRestrict hm ω = (stripRestrict hm ω).comp T from
    fun G ↦ LinearMap.congr_fun h G
  have hchi : ∀ B, stripRestrict hm ω (PlaquetteChain.chi B) =
      stripRestrict hm ω (T (PlaquetteChain.chi B)) := by
    intro B
    have hfun : ((T (PlaquetteChain.chi B)) ∘ stripPlaq n : Config 2 L → ℝ) =
        flipSide J (stripLink k) 0 (stripLoop B) := by
      funext σ
      simp only [Function.comp_apply, T, LinearMap.coe_mk, AddHom.coe_mk, flipSide,
        wilson_stripLoop, stripPlaq_flip hnL hk, flipFactor_stripLink J hk,
        PlaquetteChain.weight_pairFlip J hk]
    have hloop : (PlaquetteChain.chi B ∘ stripPlaq n : Config 2 L → ℝ) =
        fun σ ↦ wilson σ 0 (stripLoop B) := by
      funext σ; simp [wilson_stripLoop]
    have hR : flipSide J (stripLink k) 0 (stripLoop B) ∈ LoopSpace 2 L m :=
      hfun ▸ comp_stripPlaq_mem hm _
    have := hω.flip 0 (stripLoop B) (stripLink k) (endpoint_stripLoop B)
      ((length_stripLoop_le B).trans hm) hR
    rw [stripRestrict_apply, stripRestrict_apply]
    convert this using 2
    · exact Subtype.ext hloop
    · exact Subtype.ext hfun
  refine LinearMap.ext fun G ↦ ?_
  rw [PlaquetteChain.eq_sum_coeff_smul_chi G]
  simp only [map_sum, map_smul, LinearMap.comp_apply, hchi]

/-- Square positivity bounds the strip loop: `|W[∂(strip)]| ≤ 1`. -/
theorem abs_stripRestrict_parity_le [NeZero L] {n m : ℕ} (hm : 12 * n ≤ m)
    {ω : LoopSpace 2 L m →ₗ[ℝ] ℝ} (hone : ω ⟨1, one_mem_loopSpace m 0⟩ = 1)
    (hpos : IsSquarePositive m ω) :
    |stripRestrict (n := n) (show 6 * n ≤ m by omega) ω
      fun q ↦ FlipEquations.signReal (PlaquetteChain.parity q)| ≤ 1 := by
  set W := stripLoop (n := n) univ
  have hW : (fun q ↦ FlipEquations.signReal (PlaquetteChain.parity q)) ∘ stripPlaq n =
      fun σ : Config 2 L ↦ wilson σ 0 W := by
    funext σ
    simp only [Function.comp_apply, W, wilson_stripLoop, PlaquetteChain.signReal_parity,
      PlaquetteChain.chi]
  set t := stripRestrict (n := n) (show 6 * n ≤ m by omega) ω
    fun q ↦ FlipEquations.signReal (PlaquetteChain.parity q)
  let p : Fin 2 → List (Step 2) := ![[], W]
  have hend : ∀ i j, endpoint (0 : Site 2 L) (p i) = endpoint 0 (p j) := by
    intro i j
    have : ∀ i, endpoint (0 : Site 2 L) (p i) = 0 := fun i ↦ by
      fin_cases i
      · rfl
      · exact endpoint_stripLoop _
    rw [this, this]
  have hlen : ∀ i j, (p i).length + (p j).length ≤ m := by
    have : ∀ i, (p i).length ≤ 6 * n := fun i ↦ by
      fin_cases i
      · simp [p]
      · exact length_stripLoop_le _
    intro i j; have hi := this i; have hj := this j; omega
  have entry : ∀ i j : Fin 2, ω ⟨fun σ ↦ wilson σ 0 (p i) * wilson σ 0 (p j),
      wilsonLine_mul_mem_loopSpace (hend i j) (hlen i j)⟩ =
      if i = j then 1 else t := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [p]; rw [← hone]; congr 1; apply Subtype.ext; funext σ; simp
    · simp only [p, t, stripRestrict_apply]; congr 1; apply Subtype.ext; dsimp only; rw [hW]
      funext σ; simp
    · simp only [p, t, stripRestrict_apply]; congr 1; apply Subtype.ext; dsimp only; rw [hW]
      funext σ; simp
    · simp only [p]; rw [← hone]; congr 1; apply Subtype.ext; funext σ
      simp [wilson_mul_self]
  have hc : ∀ s : ℝ, 0 ≤ 1 + 2 * s * t + s ^ 2 := by
    intro s
    have h := hpos 2 0 p hend hlen ![1, s]
    simp only [Fin.sum_univ_two, entry] at h
    simp at h
    linarith [h]
  have h1 := hc 1
  have h2 := hc (-1)
  norm_num at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **The two-dimensional `ℤ₂` bootstrap, uniformly in the volume.** On the torus `(ℤ/L)²`,
for a strip of `1 ≤ n < L` plaquettes and a feasible point `ω` of the Wilson-loop bootstrap at
cutoff `m ≥ 12n` (the link-flip equations, arXiv:2404.17071 eq. `flipeq`, tex line 381, and
square positivity, eq. `sqmatrix`, tex line 459), every product `∏_{k ∈ A} σ_{P_k}` of strip
plaquettes satisfies
`|ω(∏_{k ∈ A} σ_{P_k}) - tanh(J)^{|A|}| ≤ |tanh J|^{n-|A|} / (1 - |tanh J|^n)`.
The bound does not depend on `L`. -/
theorem abs_bootstrap_strip_sub_le [NeZero L] {n m : ℕ} (hn : 1 ≤ n) (hnL : n < L)
    (hm : 12 * n ≤ m) {J : ℝ} {ω : LoopSpace 2 L m →ₗ[ℝ] ℝ} (hω : IsBootstrapFeasible J m ω)
    (A : Finset (Fin n)) :
    |ω ⟨PlaquetteChain.chi A ∘ stripPlaq n, comp_stripPlaq_mem (by omega) _⟩ -
        Real.tanh J ^ A.card| ≤
      |Real.tanh J| ^ (n - A.card) / (1 - |Real.tanh J| ^ n) := by
  have hm6 : 6 * n ≤ m := by omega
  have h := PlaquetteChain.abs_sub_tanh_pow_le hn J (stripRestrict hm6 ω)
    (by rw [stripRestrict_apply, ← hω.1.one]; rfl)
    (fun k hk ↦ satisfiesFlip_stripRestrict hnL hm6 hω.1 hk)
    (abs_stripRestrict_parity_le hm hω.1.one hω.2) A
  exact h

end Z2Gauge
