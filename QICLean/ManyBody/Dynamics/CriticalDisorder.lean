/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.WeakLink
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A logarithmic slowdown in chains with independent weak bonds

Suppose independent bond strengths satisfy `P(Jᵢ ≤ u) ≥ c u` uniformly for small `u > 0`.
For each column, test disjoint windows for a sufficiently weak bond. Failures are
independent across scales at a fixed column and direction. A union bound and the
first Borel–Cantelli lemma give control at every sufficiently large length, uniformly
over polynomially many starting positions. The deterministic propagation estimate
then applies simultaneously to every admissible time-dependent evolution.

## Main results

* `ManyBody.WeakLink.IndependentWeakBonds.ae_logarithmic` gives an operator-norm
  Lieb–Robinson bound with a delay of order `m log m` for distance `m-1`.
* `ManyBody.WeakLink.IndependentWeakBonds.ae_signal` allows any inverse power of the
  distance as error, at the cost of a smaller positive time constant.
* `ManyBody.WeakLink.IndependentWeakBonds.ae_no_ballistic` excludes a ballistic
  subsequence, including for controls chosen after observing the bonds.

## References

* C. L. Baldwin, A. Ehrenberg, A. Y. Guo and A. V. Gorshkov, *Disordered Lieb-Robinson
  bounds in one dimension*, arXiv:2208.05509, Section II and the question after (78).
-/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace ManyBody.WeakLink

section Scales

/-! ## Weak bonds at several scales -/

/-- A window of bond positions near `x` on scale `2^k`. For a fixed direction the
windows are disjoint. A left window can be shortened by the end of the chain. -/
def window (x : ℕ) (right : Bool) (k : ℕ) : Finset ℕ :=
  if right then Finset.Ico (x + 2 * 2 ^ k) (x + 3 * 2 ^ k)
  else Finset.Ico (x - 3 * 2 ^ k) (x - 2 * 2 ^ k)

/-- Scales below `N` at which a full window contains no bond of strength at most
`K / 2^k`. -/
noncomputable def misses (J : ℕ → ℝ) (K : ℝ) (N x : ℕ) (right : Bool) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun k ↦
    2 ^ k ≤ (window x right k).card ∧ ∀ c ∈ window x right k, K / 2 ^ k < J c

variable {J : ℕ → ℝ} {K : ℝ} {a b c k N x m n : ℕ} {right : Bool}

theorem mem_misses : k ∈ misses J K N x right ↔ k < N ∧
    2 ^ k ≤ (window x right k).card ∧ ∀ c ∈ window x right k, K / 2 ^ k < J c := by
  classical
  simp [misses]

/-- A scale can be encountered several times as the interval shrinks. Its contribution
decreases by at least one each time the construction has to use a strong bond. -/
private def penalty (F : Finset ℕ) (m : ℕ) := ∑ k ∈ F, min 16 (m / 2 ^ k)

private theorem penalty_le (F : Finset ℕ) (m : ℕ) : penalty F m ≤ 16 * F.card := by
  calc
    _ ≤ ∑ _k ∈ F, 16 := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
    _ = _ := by simp [mul_comm]

private theorem penalty_mono (F : Finset ℕ) (h : n ≤ m) : penalty F n ≤ penalty F m :=
  Finset.sum_le_sum fun _ _ ↦ min_le_min_left _ (Nat.div_le_div_right h)

private theorem penalty_step {F : Finset ℕ} (hk : k ∈ F)
    (hm : m < 16 * 2 ^ k) (hn : n + 2 ^ k ≤ m) :
    penalty F n + 1 ≤ penalty F m := by
  have hs : 0 < 2 ^ k := by positivity
  have ha := Nat.div_le_div_right (c := 2 ^ k) hn
  rw [Nat.add_div_right _ hs] at ha
  have hb := (Nat.div_lt_iff_lt_mul hs).mpr hm
  have hc := penalty_mono (F.erase k) (by omega : n ≤ m)
  unfold penalty at *
  rw [← Finset.sum_erase_add _ _ hk, ← Finset.sum_erase_add F (fun j ↦ min 16 (m / 2 ^ j)) hk]
  omega

private theorem scale_exists (hm : 8 ≤ m) (hN : m < 2 ^ N) :
    ∃ k < N, 8 * 2 ^ k ≤ m ∧ m < 16 * 2 ^ k := by
  let k := Nat.log 2 (m / 8)
  have hl : 2 ^ k ≤ m / 8 := Nat.pow_log_le_self 2 (by omega)
  have hh : m / 8 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hh
  exact ⟨k, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2 ^ k < 2 ^ N),
    by omega, by omega⟩

private def balanced (a b c : ℕ) : Prop :=
  a < c ∧ c < b ∧ b - a ≤ 8 * (c - a) ∧ b - a ≤ 8 * (b - c)

private theorem missed_scale (hk : k < N) (hl : 8 * 2 ^ k ≤ b - a)
    (hh : b - a < 16 * 2 ^ k) (h : ¬∃ c, balanced a b c ∧ J c ≤ K / 2 ^ k)
    (hax : a ≤ x) (hxb : x < b) :
    k ∈ misses J K N x true ∪ misses J K N x false := by
  have hJ (c : ℕ) (hc : balanced a b c) : K / 2 ^ k < J c :=
    lt_of_not_ge fun h' ↦ h ⟨c, hc, h'⟩
  have hs : 0 < 2 ^ k := by positivity
  rw [Finset.mem_union, mem_misses, mem_misses]
  by_cases hx : 2 * x ≤ a + b
  · left
    refine ⟨hk, ?_, fun c hc ↦ hJ c ?_⟩
    · simp only [window, ite_true, Nat.card_Ico]
      omega
    · simp only [window, ite_true, Finset.mem_Ico] at hc
      unfold balanced
      omega
  · right
    refine ⟨hk, ?_, fun c hc ↦ hJ c ?_⟩
    · simp only [window, Bool.false_eq_true, ite_false, Nat.card_Ico]
      omega
    · simp only [window, Bool.false_eq_true, ite_false, Finset.mem_Ico] at hc
      unfold balanced
      omega

variable {τ D : ℝ}

private theorem gain_of_weak {j : ℝ} (hτ : 0 < τ) (hj : 0 ≤ j)
    (hj' : j ≤ K / 2 ^ k) (hs : m < 16 * 2 ^ k)
    (hK : 32 * K * τ ≤ Real.exp (-D)) :
    2 * j * (τ * m) ≤ Real.exp (-D) := by
  have hm : (m : ℝ) ≤ 16 * 2 ^ k := by exact_mod_cast hs.le
  have h := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mp hj'
  calc
    _ ≤ 2 * j * (τ * (16 * 2 ^ k)) := by gcongr
    _ = 32 * (j * 2 ^ k) * τ := by ring
    _ ≤ 32 * K * τ := by gcongr
    _ ≤ _ := hK

private theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  exact (show (4 : ℝ) = 2 * 2 by norm_num).le.trans (by gcongr)

private theorem choose_cut {W : ℕ} (hJ : ∀ i, 0 ≤ J i) (hτ : 0 < τ)
    (hK : 32 * K * τ ≤ Real.exp (-D))
    (hk : k < N) (hl : 8 * 2 ^ k ≤ b - a) (hh : b - a < 16 * 2 ^ k)
    (hW : ∀ x ∈ Finset.Ico a b, penalty (misses J K N x true ∪ misses J K N x false)
      (b - a) ≤ W) :
    ∃ (c W' : ℕ) (g : ℝ), balanced a b c ∧
      (2 * J c * (τ * (b - a : ℕ)) ≤ Real.exp (-g) ∨ 4 ≤ Real.exp (-g)) ∧
      D - (D + 2) * W = g - (D + 2) * W' ∧
      ∀ x ∈ Finset.Ico a b, ∀ n, n + 2 ^ k ≤ b - a →
        penalty (misses J K N x true ∪ misses J K N x false) n ≤ W' := by
  by_cases h : ∃ c, balanced a b c ∧ J c ≤ K / 2 ^ k
  · obtain ⟨c, hc, hj⟩ := h
    refine ⟨c, W, D, hc, .inl (gain_of_weak hτ (hJ c) hj hh hK), rfl, ?_⟩
    exact fun x hx n hn ↦ (penalty_mono _ (by omega : n ≤ b - a)).trans (hW x hx)
  have hs : 0 < 2 ^ k := by positivity
  have hstep (x : ℕ) (hx : x ∈ Finset.Ico a b) (n : ℕ) (hn : n + 2 ^ k ≤ b - a) :
      penalty (misses J K N x true ∪ misses J K N x false) n + 1 ≤ W := by
    obtain ⟨hax, hxb⟩ := Finset.mem_Ico.mp hx
    exact (penalty_step (missed_scale hk hl hh h hax hxb) hh hn).trans (hW x hx)
  have hp := hstep a (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) 0 (by omega)
  refine ⟨(a + b) / 2, W - 1, -2, ?_, .inr ?_, ?_, fun x hx n hn ↦ ?_⟩
  · unfold balanced
    omega
  · rw [neg_neg]
    exact four_le_exp_two
  · rw [Nat.cast_sub (by omega : 1 ≤ W), Nat.cast_one]
    ring
  · have := hstep x hx n hn
    omega

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p : V → ℕ} {U : ℝ → Matrix (Config X) (Config X) ℂ} {T : ℝ}

private theorem bounds_on_scales (hu : IsEvolution p J T U)
    (hJ : ∀ i, 0 ≤ J i) (hτ : 0 < τ) (hD : 0 ≤ D)
    (hK : 32 * K * τ ≤ Real.exp (-D))
    {d W : ℕ} (hl : 8 ^ d ≤ b - a) (hh : b - a < 2 ^ N)
    (hW : ∀ x ∈ Finset.Ico a b, penalty (misses J K N x true ∪ misses J K N x false)
      (b - a) ≤ W) :
    Bounds p U T a b (τ * (b - a : ℕ)) (D * d - (D + 2) * W) := by
  induction d generalizing a b W with
  | zero =>
    have : 0 < b - a := (by simpa using hl : 1 ≤ b - a)
    refine bounds_of_nonpos (by positivity) ?_
    simp only [Nat.cast_zero, mul_zero, zero_sub, neg_nonpos]
    positivity
  | succ d ih =>
    rw [pow_succ] at hl
    have hpow : 0 < 8 ^ d := by positivity
    obtain ⟨k, hk, hs, hs'⟩ := scale_exists (by omega : 8 ≤ b - a) hh
    obtain ⟨c, W', g, ⟨hac, hcb, h₁, h₂⟩, hg, he, hw⟩ :=
      choose_cut hJ hτ hK hk hs hs' hW
    have hL := ih (a := a) (b := c) (W := W') (by omega) (by omega)
      (fun x hx ↦ hw x (Finset.Ico_subset_Ico le_rfl hcb.le hx) _ (by omega))
    have hR := ih (a := c) (b := b) (W := W') (by omega) (by omega)
      (fun x hx ↦ hw x (Finset.Ico_subset_Ico hac.le le_rfl hx) _ (by omega))
    have hc₁ : 0 < c - a := by omega
    have hc₂ : 0 < b - c := by omega
    have hadd : τ * (b - a : ℕ) = τ * (c - a : ℕ) + τ * (b - c : ℕ) := by
      rw [← mul_add, ← Nat.cast_add, show c - a + (b - c) = b - a by omega]
    rw [hadd, Nat.cast_succ, show D * (d + 1 : ℝ) - (D + 2) * W =
      D * d - (D + 2) * W' + g by linarith only [he]]
    refine hL.join hR hu hac hcb (by positivity) (by positivity) (hJ c) (by rw [add_mul]) ?_
    rcases hg with hg | hg
    · rw [hadd, mul_add] at hg
      exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans hg
    · exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans
        ((show (2 : ℝ) + 2 ≤ 4 by norm_num).trans hg)

/-- Propagation through an interval of at least `8^d` columns. If each column sees at
most `W / 16` scales with an empty search for a weak bond, the exponential delay grows
by `D` per level up to a loss `(D+2)W`. No upper bound on the strong bonds is needed. -/
theorem bounds_of_few_misses (hu : IsEvolution p J T U)
    (hJ : ∀ i, 0 ≤ J i) (hτ : 0 < τ) (hD : 0 ≤ D)
    (hK : 32 * K * τ ≤ Real.exp (-D))
    {d W : ℕ} (hl : 8 ^ d ≤ b - a) (hh : b - a < 2 ^ N)
    (hW : ∀ x ∈ Finset.Ico a b,
      16 * (misses J K N x true ∪ misses J K N x false).card ≤ W) :
    Bounds p U T a b (τ * (b - a : ℕ)) (D * d - (D + 2) * W) :=
  bounds_on_scales hu hJ hτ hD hK hl hh fun x hx ↦ (penalty_le _ _).trans (hW x hx)

end Scales

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {J : ℕ → Ω → ℝ} {K R : ℝ} {k₀ N : ℕ}

private theorem disjoint_window (x : ℕ) (dir : Bool) {k l : ℕ} (h : k ≠ l) :
    Disjoint (window x dir k) (window x dir l) := by
  wlog hkl : k < l generalizing k l
  · exact (this h.symm (by omega)).symm
  have h2 : 2 * 2 ^ k ≤ 2 ^ l := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hkl
  refine Finset.disjoint_left.mpr fun c hc hd ↦ ?_
  cases dir <;> simp [window] at hc hd <;> omega

private theorem strong_prob (hm : ∀ i, Measurable (J i))
    {i : ℕ} {u v : ℝ} (h : v ≤ μ.real {ω | J i ω ≤ u}) :
    μ.real (J i ⁻¹' Ioi u) ≤ Real.exp (-v) := by
  have he : J i ⁻¹' Ioi u = {ω | J i ω ≤ u}ᶜ := by ext ω; simp
  rw [he, measureReal_compl (measurableSet_le (hm i) measurable_const), probReal_univ]
  linarith only [h, Real.add_one_le_exp (-v)]

omit [IsProbabilityMeasure μ] in
private theorem prob_disjoint_strong {ι : Type*} (hi : iIndepFun J μ)
    (S : Finset ι) (A : ι → Finset ℕ) (u : ι → ℝ)
    (hA : (S : Set ι).PairwiseDisjoint A) :
    μ.real {ω | ∀ k ∈ S, ∀ i ∈ A k, u k < J i ω} =
      ∏ k ∈ S, ∏ i ∈ A k, μ.real (J i ⁻¹' Ioi (u k)) := by
  classical
  let v (i : ℕ) := if h : ∃ k ∈ S, i ∈ A k then u h.choose else 0
  have hv {k i} (hk : k ∈ S) (hi' : i ∈ A k) : v i = u k := by
    have h : ∃ k ∈ S, i ∈ A k := ⟨k, hk, hi'⟩
    unfold v
    rw [dite_eq_left h]
    congr 1
    exact by_contra fun hn ↦ Finset.disjoint_left.mp
      (hA h.choose_spec.1 hk hn) h.choose_spec.2 hi'
  have he : {ω | ∀ k ∈ S, ∀ i ∈ A k, u k < J i ω} =
      ⋂ i ∈ S.biUnion A, J i ⁻¹' Ioi (v i) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioi]
    constructor
    · intro h i hi'
      obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hi'
      rw [hv hk hik]
      exact h k hk i hik
    · intro h k hk i hik
      rw [← hv hk hik]
      exact h i (Finset.mem_biUnion.mpr ⟨k, hk, hik⟩)
  rw [he, Measure.real, hi.measure_inter_preimage_eq_mul (S.biUnion A)
    (sets := fun i ↦ Ioi (v i)) (fun _ _ ↦ measurableSet_Ioi), ENNReal.toReal_prod,
    Finset.prod_biUnion hA]
  exact Finset.prod_congr rfl fun k hk ↦ Finset.prod_congr rfl fun i hi' ↦ by rw [hv hk hi']; rfl

private theorem prob_all_misses (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    (hR : 0 ≤ R) (ht : ∀ i k : ℕ, k₀ ≤ k → R / 2 ^ k ≤ μ.real {ω | J i ω ≤ K / 2 ^ k})
    (x : ℕ) (dir : Bool) {S : Finset ℕ} (hS : ∀ k ∈ S, k₀ ≤ k) :
    μ.real {ω | S ⊆ misses (fun i ↦ J i ω) K N x dir} ≤ Real.exp (-R * S.card) := by
  by_cases h : ∀ k ∈ S, 2 ^ k ≤ (window x dir k).card
  swap
  · have he : {ω | S ⊆ misses (fun i ↦ J i ω) K N x dir} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h' ↦ h fun k hk ↦ (mem_misses.mp (h' hk)).2.1
    rw [he, measureReal_empty]
    positivity
  refine (measureReal_mono (μ := μ)
    (s₁ := {ω | S ⊆ misses (fun i ↦ J i ω) K N x dir})
    (s₂ := {ω | ∀ k ∈ S, ∀ i ∈ window x dir k,
    K / 2 ^ k < J i ω}) (fun _ hw k hk ↦ (mem_misses.mp (hw hk)).2.2)).trans ?_
  rw [prob_disjoint_strong hi S (window x dir) (fun k ↦ K / 2 ^ k)
    (fun _ _ _ _ hkl ↦ disjoint_window x dir hkl), mul_comm, Real.exp_natCast_mul,
    ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ measureReal_nonneg))
    fun k hk ↦ ?_
  calc
    _ ≤ ∏ _i ∈ window x dir k, Real.exp (-(R / 2 ^ k)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg)
        fun i _ ↦ strong_prob hm (ht i k (hS k hk))
    _ ≤ Real.exp (-R) := by
      rw [Finset.prod_const, ← Real.exp_natCast_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff,
        ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm R]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h k hk) hR

private theorem prob_many_misses (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    {q d : ℕ} (ht : ∀ i k : ℕ, k₀ ≤ k →
      128 * (q + 5 : ℝ) / 2 ^ k ≤ μ.real {ω | J i ω ≤ K / 2 ^ k})
    (hd : 128 * k₀ ≤ d) (x : ℕ) (dir : Bool) :
    μ.real {ω | d < 64 * (misses (fun i ↦ J i ω) K N x dir).card} ≤
      2 ^ N * ((2 : ℝ) ^ ((q + 5) * d))⁻¹ := by
  classical
  let P := (Finset.range N).powerset.filter fun S ↦ (∀ k ∈ S, k₀ ≤ k) ∧ d < 128 * S.card
  let E (S : Finset ℕ) := {ω | S ⊆ misses (fun i ↦ J i ω) K N x dir}
  have hsub : {ω | d < 64 * (misses (fun i ↦ J i ω) K N x dir).card} ⊆ ⋃ S ∈ P, E S := by
    intro ω hω
    let F := misses (fun i ↦ J i ω) K N x dir
    change d < 64 * F.card at hω
    refine mem_iUnion₂.mpr ⟨F \ Finset.range k₀, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩,
      Finset.sdiff_subset⟩
    · exact Finset.mem_powerset.mpr fun k hk ↦
        Finset.mem_range.mpr (mem_misses.mp (Finset.mem_sdiff.mp hk).1).1
    · exact fun k hk ↦ le_of_not_gt fun h ↦ (Finset.mem_sdiff.mp hk).2 (Finset.mem_range.mpr h)
    · have := Finset.card_sdiff_add_card_inter F (Finset.range k₀)
      have hle := Finset.card_le_card
        (Finset.inter_subset_right : F ∩ Finset.range k₀ ⊆ Finset.range k₀)
      rw [Finset.card_range] at hle
      omega
  have hP : (P.card : ℝ) ≤ 2 ^ N := by
    have h := Finset.card_filter_le (Finset.range N).powerset
      (fun S ↦ (∀ k ∈ S, k₀ ≤ k) ∧ d < 128 * S.card)
    rw [Finset.card_powerset, Finset.card_range] at h
    exact_mod_cast h
  refine (measureReal_mono (μ := μ) hsub (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le P E).trans ?_)
  calc
    _ ≤ ∑ _S ∈ P, ((2 : ℝ) ^ ((q + 5) * d))⁻¹ := by
      refine Finset.sum_le_sum fun S hS ↦ ?_
      obtain ⟨_, hS₀, hS₁⟩ := Finset.mem_filter.mp hS
      refine (prob_all_misses (N := N) hi hm (by positivity : 0 ≤ 128 * (q + 5 : ℝ))
        ht x dir hS₀).trans ?_
      rw [neg_mul, Real.exp_neg]
      apply inv_anti₀ (by positivity)
      calc
        _ ≤ Real.exp 1 ^ ((q + 5) * d) := by
          gcongr
          linarith only [Real.add_one_le_exp 1]
        _ ≤ _ := by
          rw [← Real.exp_natCast_mul, mul_one, Real.exp_le_exp]
          push_cast
          have h : (d : ℝ) ≤ 128 * S.card := by exact_mod_cast hS₁.le
          exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (q : ℝ) + 5)).trans_eq (by ring)
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr

private def manyMisses (J : ℕ → Ω → ℝ) (K : ℝ) (q d : ℕ) : Set Ω :=
  ⋃ x ∈ Finset.range (2 ^ (q * (d + 1))), ⋃ dir : Bool,
    {ω | d < 64 * (misses (fun i ↦ J i ω) K (3 * (d + 1)) x dir).card}

private theorem prob_manyMisses (hi : iIndepFun J μ) (hm : ∀ i, Measurable (J i))
    {q d : ℕ} (ht : ∀ i k : ℕ, k₀ ≤ k →
      128 * (q + 5 : ℝ) / 2 ^ k ≤ μ.real {ω | J i ω ≤ K / 2 ^ k})
    (hd : 128 * k₀ ≤ d) :
    μ.real (manyMisses J K q d) ≤ 2 ^ (q + 4) * (1 / 4 : ℝ) ^ d := by
  unfold manyMisses
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ Finset.range (2 ^ (q * (d + 1))),
        ∑ _dir : Bool, (2 : ℝ) ^ (3 * (d + 1)) * ((2 : ℝ) ^ ((q + 5) * d))⁻¹ := by
      refine Finset.sum_le_sum fun x _ ↦ (measureReal_iUnion_fintype_le _).trans ?_
      exact Finset.sum_le_sum fun dir _ ↦ prob_many_misses hi hm ht hd x dir
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Finset.card_range,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [show q * (d + 1) = q * d + q by ring, show 3 * (d + 1) = 3 * d + 3 by ring,
        show (q + 5) * d = q * d + 3 * d + 2 * d by ring,
        pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul 2 2, one_div, inv_pow]
      field_simp
      ring
/-- Independent nonnegative bond strengths with a uniform lower bound on their
distribution functions near zero. The laws may differ and need not have densities. -/
structure IndependentWeakBonds (μ : Measure Ω) (J : ℕ → Ω → ℝ) (c δ : ℝ) : Prop where
  /-- The bonds are independent. -/
  indep : iIndepFun J μ
  /-- Every bond strength is measurable. -/
  measurable : ∀ i, Measurable (J i)
  /-- Almost surely all bond strengths are nonnegative. -/
  nonneg : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ J i ω
  /-- Positive slope of the lower bound. -/
  slope : 0 < c
  /-- Positive upper limit of the range on which it holds. -/
  scale : 0 < δ
  /-- The probability of a weak bond is at least linear in the threshold. -/
  lower : ∀ i, ∀ u : ℝ, 0 < u → u ≤ δ → c * u ≤ μ.real {ω | J i ω ≤ u}

variable {c δ τ D : ℝ}

/-- The window threshold for a spatial range of `2^(q*(d+1))` columns at depth `d`. -/
noncomputable def threshold (c : ℝ) (q : ℕ) := 128 * (q + 5 : ℝ) / c

omit [IsProbabilityMeasure μ] in
private theorem IndependentWeakBonds.threshold_estimate (h : IndependentWeakBonds μ J c δ)
    (q : ℕ) :
    ∃ k₀ : ℕ, ∀ i k : ℕ, k₀ ≤ k →
      128 * (q + 5 : ℝ) / 2 ^ k ≤ μ.real {ω | J i ω ≤ threshold c q / 2 ^ k} := by
  have hc := h.slope
  have hδ := h.scale
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (threshold c q / δ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k₀, fun i k hk ↦ ?_⟩
  have hpos : 0 < threshold c q / 2 ^ k := by unfold threshold; positivity
  have hle : threshold c q / 2 ^ k ≤ δ := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hδ]
    exact hk₀.le.trans (pow_le_pow_right₀ (by norm_num) hk)
  refine le_trans (le_of_eq ?_) (h.lower i _ hpos hle)
  unfold threshold
  rw [← mul_div_assoc, mul_div_cancel₀ _ hc.ne']

/-- Almost surely, at every sufficiently large depth, the number of missed scales
is small simultaneously at all columns in an exponentially growing interval. -/
theorem IndependentWeakBonds.ae_few_misses (h : IndependentWeakBonds μ J c δ) (q : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ d : ℕ in atTop, ∀ x < 2 ^ (q * (d + 1)),
      16 * (misses (fun i ↦ J i ω) (threshold c q) (3 * (d + 1)) x true ∪
        misses (fun i ↦ J i ω) (threshold c q) (3 * (d + 1)) x false).card ≤ d / 2 := by
  obtain ⟨k₀, ht⟩ := h.threshold_estimate q
  let E := manyMisses J (threshold c q) q
  have hs : Summable (fun d ↦ μ.real (E d)) := by
    refine Summable.of_norm_bounded_eventually
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).mul_left (2 ^ (q + 4))) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (128 * k₀)] with d hd
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact prob_manyMisses h.indep h.measurable ht hd
  have hsum : (∑' d : ℕ, μ (E d)) ≠ ∞ := by
    have he (i : ℕ) : ENNReal.ofReal (μ.real (E i)) = μ (E i) :=
      ofReal_measureReal (measure_ne_top μ _)
    simpa only [he] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with d hd x hx
  have hu (dir : Bool) : 64 * (misses (fun i ↦ J i ω) (threshold c q)
      (3 * (d + 1)) x dir).card ≤ d := by
    exact le_of_not_gt fun hh ↦ hd (mem_iUnion₂.mpr
      ⟨x, Finset.mem_range.mpr hx, mem_iUnion.mpr ⟨dir, hh⟩⟩)
  exact (Nat.mul_le_mul_left 16 (Finset.card_union_le _ _)).trans (by
    have := hu true
    have := hu false
    omega)

universe u v

/-- The same estimate holds for every finite system, time horizon and choice of
controls satisfying the prescribed bond strengths. -/
def UniformBound (J : ℕ → ℝ) (a b : ℕ) (L d : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {X : V → Type v}
    [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] {p : V → ℕ}
    {U : ℝ → Matrix (Config X) (Config X) ℂ} {T : ℝ},
    IsEvolution p J T U → Bounds p U T a b L d

/-- At depth `d`, the bound holds on all intervals of length in `[8^d,8^(d+1))`
contained in the first `2^(q*(d+1))` columns. Only the lower cutoff for the depth
depends on the sample. -/
theorem IndependentWeakBonds.ae_interval_bounds (h : IndependentWeakBonds μ J c δ) (q : ℕ)
    (hτ : 0 < τ) (hD : 0 ≤ D) (hK : 32 * threshold c q * τ ≤ Real.exp (-D)) :
    ∀ᵐ ω ∂μ, ∀ᶠ d : ℕ in atTop, ∀ a b : ℕ, 8 ^ d ≤ b - a → b - a < 8 ^ (d + 1) →
      b ≤ 2 ^ (q * (d + 1)) →
      UniformBound.{u, v} (fun i ↦ J i ω) a b (τ * (b - a : ℕ)) ((D / 2 - 1) * d) := by
  filter_upwards [h.ae_few_misses q, h.nonneg] with ω hω hj
  filter_upwards [hω] with d hd a b hl hh hb
  intro V _ _ X _ _ p U T hu
  have hh' : b - a < 2 ^ (3 * (d + 1)) := by rw [pow_mul]; exact hh
  have hW := bounds_of_few_misses hu hj hτ hD hK hl hh'
    (W := d / 2) (fun x hx ↦ hd x ((Finset.mem_Ico.mp hx).2.trans_le hb))
  apply hW.mono
  have hf : 2 * ((d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : 2 * (d / 2) ≤ d)
  linarith only [mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ D + 2)]

private theorem tendsto_log_eight : Tendsto (Nat.log 8) atTop atTop := by
  refine tendsto_atTop.mpr fun d ↦ ?_
  filter_upwards [eventually_ge_atTop (8 ^ d)] with m hm
  exact Nat.le_log_of_pow_le (by decide) hm

private theorem log_le_depth {m : ℕ} (hm : 8 ≤ m) :
    Real.log m ≤ 2 * Real.log 8 * (Nat.log 8 m : ℝ) := by
  let d := Nat.log 8 m
  have hd : 1 ≤ d := Nat.le_log_of_pow_le (by decide) (by simpa using hm)
  have hp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hl : (m : ℝ) ≤ (8 : ℝ) ^ (d + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 8) m).le
  have h' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine (Real.log_le_log hp hl).trans ?_
  rw [Real.log_pow, Nat.cast_succ]
  change ((d : ℝ) + 1) * Real.log 8 ≤ 2 * Real.log 8 * d
  linarith only [mul_le_mul_of_nonneg_right h' (Real.log_pos (by norm_num : (1 : ℝ) < 8)).le]

/-- A logarithmic time delay per column, almost surely at every sufficiently large
length. The rate `γ` and the polynomial range of positions are arbitrary. The time
constant is deterministic and may decrease as either exponent increases. -/
theorem IndependentWeakBonds.ae_logarithmic (h : IndependentWeakBonds μ J c δ) (q : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      UniformBound.{u, v} (fun i ↦ J i ω) a (a + m) (τ * m) (γ * Real.log m) := by
  let D := 2 + 4 * γ * Real.log 8
  have h8 := Real.log_pos (by norm_num : (1 : ℝ) < 8)
  have hD : 0 ≤ D := by unfold D; positivity
  let K := threshold c (3 * q)
  have hK : 0 < K := by have := h.slope; unfold K threshold; positivity
  let τ := Real.exp (-D) / (32 * K)
  have hτ : 0 < τ := by unfold τ; positivity
  have he : 32 * threshold c (3 * q) * τ ≤ Real.exp (-D) :=
    (mul_div_cancel₀ _ (by positivity : (32 : ℝ) * K ≠ 0)).le
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [h.ae_interval_bounds (3 * q) hτ hD he] with ω hω
  filter_upwards [tendsto_log_eight.eventually hω, eventually_ge_atTop 8] with m hd hm a ha
  let d := Nat.log 8 m
  have hl : 8 ^ d ≤ m := Nat.pow_log_le_self 8 (by omega)
  have hh : m < 8 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hb : a + m ≤ 2 ^ (3 * q * (d + 1)) := by
    rw [show 3 * q * (d + 1) = 3 * (d + 1) * q by ring, pow_mul, pow_mul]
    exact ha.trans (Nat.pow_le_pow_left hh.le q)
  intro V _ _ X _ _ p U T hu
  have hB := hd a (a + m) (by rwa [Nat.add_sub_cancel_left]) (by rwa [Nat.add_sub_cancel_left])
    hb hu
  rw [Nat.add_sub_cancel_left] at hB
  apply hB.mono
  unfold D
  linarith only [mul_le_mul_of_nonneg_left (log_le_depth hm) hγ]

/-- The normalized operator-norm commutator between columns at the ends of
`[a,b)` is at most `ε` up to time `t`, uniformly over admissible controls. -/
def SignalBound (J : ℕ → ℝ) (a b : ℕ) (t ε : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {X : V → Type v}
    [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] {p : V → ℕ}
    {U : ℝ → Matrix (Config X) (Config X) ℂ} {T : ℝ},
    IsEvolution p J T U → U 0 = 1 →
    ∀ s ∈ Icc (0 : ℝ) T, s ≤ t → ∀ A B : Matrix (Config X) (Config X) ℂ,
      A ∈ supportedOperators X (left p (a + 1)) →
      B ∈ supportedOperators X (left p (b - 1))ᶜ →
      ‖evolve U A s * B - B * evolve U A s‖ ≤ 2 * ‖A‖ * ‖B‖ * ε

/-- Evaluate a uniform exponential bound at the last permitted time. -/
theorem UniformBound.signal {J : ℕ → ℝ} {a b : ℕ} {L d t ε : ℝ}
    (h : UniformBound.{u, v} J a b L d) (hL : 0 < L) (hε : Real.exp (t / L - d) ≤ ε) :
    SignalBound.{u, v} J a b t ε := by
  intro V _ _ X _ _ p U T hu h0 s hs hst A B hA hB
  refine ((h hu).comm_le hu h0 hs hA hB).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact le_trans (by gcongr) hε

/-- For every power `r`, almost surely the signal is at most `m^(-r)` up to a
positive constant times `m log m` for every sufficiently large `m`. This holds
simultaneously on all intervals of length `m` in the first `m^q` columns. -/
theorem IndependentWeakBonds.ae_signal (h : IndependentWeakBonds μ J c δ) (q r : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      SignalBound.{u, v} (fun i ↦ J i ω) a (a + m) (τ * m * Real.log m) ((m : ℝ) ^ r)⁻¹ := by
  obtain ⟨τ, hτ, hω⟩ := h.ae_logarithmic q (by positivity : 0 ≤ (r : ℝ) + 1)
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hω] with ω hw
  filter_upwards [hw, eventually_gt_atTop 0] with m hm hp a ha
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hp
  apply UniformBound.signal (L := τ * m) (d := (r + 1 : ℝ) * Real.log m)
  · exact @hm a ha
  · positivity
  rw [mul_comm (τ * m), mul_div_cancel_right₀ _ (by positivity),
    show Real.log m - ((r : ℝ) + 1) * Real.log m = -(r * Real.log m) by ring,
    Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hm']

/-- No fixed positive velocity, however small, allows even a subsequence of
order-one signals. The full-measure set works for every linear time budget and
every inverse power at once. -/
theorem IndependentWeakBonds.ae_no_ballistic (h : IndependentWeakBonds μ J c δ) (q : ℕ) :
    ∀ᵐ ω ∂μ, ∀ (C : ℝ) (r : ℕ), ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      SignalBound.{u, v} (fun i ↦ J i ω) a (a + m) (C * m) ((m : ℝ) ^ r)⁻¹ := by
  have hi : ∀ᵐ ω ∂μ, ∀ r : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a + m ≤ m ^ q →
      SignalBound.{u, v} (fun i ↦ J i ω) a (a + m) (τ * m * Real.log m) ((m : ℝ) ^ r)⁻¹ := by
    refine ae_all_iff.mpr fun r ↦ ?_
    obtain ⟨τ, ht, hw⟩ := h.ae_signal q r
    filter_upwards [hw] with ω hω
    exact ⟨τ, ht, hω⟩
  filter_upwards [hi] with ω hω C r
  obtain ⟨τ, ht, hm⟩ := hω r
  have hl : Tendsto (fun m : ℕ ↦ Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hm, hl.eventually (eventually_ge_atTop (C / τ))] with m hf hlog a ha
  have hc : C * m ≤ τ * m * Real.log m := by
    rw [mul_right_comm τ, mul_comm τ]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hlog) (by positivity)
  intro V _ _ X _ _ p U T hu h0 s hs hst
  exact hf a ha hu h0 s hs (hst.trans hc)

end ManyBody.WeakLink
