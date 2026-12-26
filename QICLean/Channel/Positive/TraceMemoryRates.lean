/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.TraceMemoryPullback

/-!
# Deterministic trace-memory rates

Individual contraction estimates multiply along chronological products.
A block with small trace-memory coefficient controls every larger window
that contains it. If each interval of length `M` contains such a block,
the full intervals give a power bound with exponent `n / M`.

See Pathirana, *Asymptotic Replacement for Quantum Channel Products*,
Propositions 3.7 and 3.9 and Equation (3.2).
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

noncomputable section

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- State preservation alone gives the unit bound on the state-pair
coefficient, by its exact half-diameter formula. -/
theorem traceMemoryCoefficient_le_one_of_mapsTo {T : Mat →ₗ[ℂ] Mat}
    (hT : Set.MapsTo T (densityMatrices d) (densityMatrices d)) :
    traceMemoryCoefficient T ≤ 1 := by
  have h : sSup (outputStateTraceNorms T) ≤ 2 := by
    by_cases hV : (outputStateTraceNorms T).Nonempty
    · apply csSup_le hV
      rintro r ⟨P, hP, Q, hQ, rfl⟩
      exact traceNorm_sub_le_two_of_density (hT hP) (hT hQ)
    · rw [Set.not_nonempty_iff_eq_empty.mp hV, Real.sSup_empty]
      norm_num
  rw [sSup_outputStateTraceNorms] at h
  linarith

/-- Fixing two different density matrices forces the trace-memory
coefficient to attain its maximum value. -/
theorem traceMemoryCoefficient_eq_one_of_fixed_pair {T : Mat →ₗ[ℂ] Mat}
    (hT : Set.MapsTo T (densityMatrices d) (densityMatrices d))
    {P Q : Mat} (hP : P ∈ densityMatrices d)
    (hQ : Q ∈ densityMatrices d) (hne : P ≠ Q) (hTP : T P = P) (hTQ : T Q = Q) :
    traceMemoryCoefficient T = 1 := by
  have hp := traceNorm_map_sub_le_traceMemoryCoefficient T hP hQ
  rw [hTP, hTQ] at hp
  have hpos : 0 < traceNorm (P - Q) := (traceNorm_pos_iff _).2 (sub_ne_zero.mpr hne)
  exact le_antisymm (traceMemoryCoefficient_le_one_of_mapsTo hT)
    ((le_mul_iff_one_le_left hpos).1 hp)

variable (T : ℤ → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
variable (hT : ∀ t, Set.MapsTo (T t) (densityMatrices d) (densityMatrices d))
include hT

/-- The window after a split has coefficient bounded by the product of the
suffix and prefix coefficients. -/
theorem traceMemoryCoefficient_channelTimeWindow_add_le (s : ℤ) (m n : ℕ) :
    traceMemoryCoefficient (channelTimeWindow T s (m + n)) ≤
      traceMemoryCoefficient (channelTimeWindow T (s + (m : ℤ)) n) *
        traceMemoryCoefficient (channelTimeWindow T s m) := by
  rw [channelTimeWindow_add]
  exact traceMemoryCoefficient_comp_le _ _ (channelTimeWindow_mapsTo T hT s m)

/-- A state-preserving window cannot have coefficient greater than one,
including an empty window. -/
theorem traceMemoryCoefficient_channelTimeWindow_le_one (s : ℤ) (n : ℕ) :
    traceMemoryCoefficient (channelTimeWindow T s n) ≤ 1 :=
  traceMemoryCoefficient_le_one_of_mapsTo (channelTimeWindow_mapsTo T hT s n)

/-- Extending an interval on either side cannot increase its coefficient.
The offset and length specify the contained interval. -/
theorem traceMemoryCoefficient_channelTimeWindow_le_subwindow
    (s : ℤ) {n offset len : ℕ} (h : offset + len ≤ n) :
    traceMemoryCoefficient (channelTimeWindow T s n) ≤
      traceMemoryCoefficient (channelTimeWindow T (s + (offset : ℤ)) len) := by
  have hp : traceMemoryCoefficient (channelTimeWindow T s (offset + len)) ≤
      traceMemoryCoefficient (channelTimeWindow T (s + (offset : ℤ)) len) := by
    apply (traceMemoryCoefficient_channelTimeWindow_add_le T hT s offset len).trans
    exact mul_le_of_le_one_right (traceMemoryCoefficient_nonneg _)
      (traceMemoryCoefficient_channelTimeWindow_le_one T hT s offset)
  let rest := n - (offset + len)
  have heq : n = offset + len + rest := by dsimp [rest]; omega
  calc
    _ = traceMemoryCoefficient (channelTimeWindow T s (offset + len + rest)) :=
      congrArg (fun k => traceMemoryCoefficient (channelTimeWindow T s k)) heq
    _ ≤ _ := (traceMemoryCoefficient_channelTimeWindow_add_le T hT s (offset + len) rest).trans
      ((mul_le_of_le_one_left (traceMemoryCoefficient_nonneg _)
        (traceMemoryCoefficient_channelTimeWindow_le_one T hT _ rest)).trans hp)

/-- Products of one-step contraction bounds control an arbitrary time window.
The hypotheses are only on the steps inside that window. -/
theorem traceMemoryCoefficient_channelTimeWindow_le_prod
    (s : ℤ) (n : ℕ) (b : ℤ → ℝ)
    (hb : ∀ j < n, traceMemoryCoefficient (T (s + (j : ℤ))) ≤ b (s + (j : ℤ))) :
    traceMemoryCoefficient (channelTimeWindow T s n) ≤
      ∏ j ∈ Finset.range n, b (s + (j : ℤ)) := by
  induction n with
  | zero =>
    simpa using traceMemoryCoefficient_channelTimeWindow_le_one T hT s 0
  | succ n ih =>
    have hn := hb n (Nat.lt_succ_self n)
    rw [channelTimeWindow, Finset.prod_range_succ, mul_comm _ (b (s + (n : ℤ)))]
    exact (traceMemoryCoefficient_comp_le _ _ (channelTimeWindow_mapsTo T hT s n)).trans
      (mul_le_mul hn (ih fun j hj => hb j (Nat.lt_succ_of_lt hj))
        (traceMemoryCoefficient_nonneg _) ((traceMemoryCoefficient_nonneg _).trans hn))

/-- A nonnegative one-step contraction budget yields an exponential bound
with the sum of the budgets in the exponent (Pathirana, Proposition 3.7). -/
theorem traceMemoryCoefficient_channelTimeWindow_le_exp_sum
    (s : ℤ) (n : ℕ) (a : ℤ → ℝ)
    (ha : ∀ j < n, traceMemoryCoefficient (T (s + (j : ℤ))) ≤ 1 - a (s + (j : ℤ))) :
    traceMemoryCoefficient (channelTimeWindow T s n) ≤
      Real.exp (-(∑ j ∈ Finset.range n, a (s + (j : ℤ)))) := by
  apply (traceMemoryCoefficient_channelTimeWindow_le_prod T hT s n (fun u => 1 - a u) ha).trans
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro j hj
    exact (traceMemoryCoefficient_nonneg (T (s + j))).trans (ha j (Finset.mem_range.mp hj))
  · intro j _
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(a (s + (j : ℤ))))

/-- Counting only the steps whose budget reaches the threshold `r`
also gives a bound, with factor `1 - r` for each counted step. -/
theorem traceMemoryCoefficient_channelTimeWindow_le_pow_good_steps
    (s : ℤ) (n : ℕ) (a : ℤ → ℝ) {r : ℝ} (hr : r ≤ 1)
    (ha₀ : ∀ j < n, 0 ≤ a (s + (j : ℤ)))
    (ha : ∀ j < n, traceMemoryCoefficient (T (s + (j : ℤ))) ≤ 1 - a (s + (j : ℤ))) :
    traceMemoryCoefficient (channelTimeWindow T s n) ≤
      (1 - r) ^ ((Finset.range n).filter (fun j : ℕ => r ≤ a (s + (j : ℤ)))).card := by
  classical
  let J := Finset.range n
  let p := fun j : ℕ => r ≤ a (s + (j : ℤ))
  let f := fun j : ℕ => 1 - a (s + (j : ℤ))
  have hnonneg {j : ℕ} (hj : j ∈ J) : 0 ≤ f j :=
    (traceMemoryCoefficient_nonneg (T (s + j))).trans (ha j (Finset.mem_range.mp hj))
  have hgood : (∏ j ∈ J.filter p, f j) ≤ (1 - r) ^ (J.filter p).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro j hj
      exact hnonneg (Finset.mem_filter.mp hj).1
    · intro j hj
      exact sub_le_sub_left (Finset.mem_filter.mp hj).2 _
  have hother : (∏ j ∈ J.filter (fun j => ¬ p j), f j) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro j hj
      exact hnonneg (Finset.mem_filter.mp hj).1
    · intro j hj
      exact sub_le_self _ (ha₀ j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
  have heq := Finset.prod_filter_mul_prod_filter_not J p f
  calc
    _ ≤ ∏ j ∈ J, f j :=
      traceMemoryCoefficient_channelTimeWindow_le_prod T hT s n (fun u => 1 - a u) ha
    _ = (∏ j ∈ J.filter p, f j) * (∏ j ∈ J.filter (fun j => ¬ p j), f j) := heq.symm
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_right hgood
        (Finset.prod_nonneg fun j hj => hnonneg (Finset.mem_filter.mp hj).1)).trans
        (mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hr) _) hother)

/-- For ordered disjoint blocks, individual coefficient bounds multiply,
even when the blocks have different lengths and gaps. Endpoints are
offsets from `s`; the right endpoints are exclusive. -/
theorem traceMemoryCoefficient_channelTimeWindow_le_prod_disjoint
    (s : ℤ) (n k : ℕ) (u v : ℕ → ℕ) (b : ℕ → ℝ)
    (huv : ∀ i < k, u i ≤ v i ∧ v i ≤ n)
    (horder : ∀ i, i + 1 < k → v i ≤ u (i + 1))
    (hb : ∀ i < k,
      traceMemoryCoefficient (channelTimeWindow T (s + (u i : ℤ)) (v i - u i)) ≤ b i) :
    traceMemoryCoefficient (channelTimeWindow T s n) ≤ ∏ i ∈ Finset.range k, b i := by
  induction k generalizing n with
  | zero =>
    simpa using traceMemoryCoefficient_channelTimeWindow_le_one T hT s n
  | succ k ih =>
    have hk : k < k + 1 := Nat.lt_succ_self k
    obtain ⟨hu, hv⟩ := huv k hk
    have hprefix := ih (u k) (fun i hi => by
      have h := huv i (Nat.lt_succ_of_lt hi)
      refine ⟨h.1, ?_⟩
      have hmono (j : ℕ) (hij : i < j) (hjk : j ≤ k) : v i ≤ u j := by
        induction j with
        | zero => omega
        | succ j ihj =>
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hij'
          · exact horder i (by omega)
          · exact ((ihj hij' (by omega)).trans (huv j (by omega)).1).trans
              (horder j (by omega))
      exact hmono k hi le_rfl)
      (fun i hi => horder i (Nat.lt_succ_of_lt hi))
      (fun i hi => hb i (Nat.lt_succ_of_lt hi))
    have hlen : u k + (n - u k) = n := Nat.add_sub_of_le (hu.trans hv)
    have hlast : traceMemoryCoefficient (channelTimeWindow T (s + (u k : ℤ)) (n - u k)) ≤ b k := by
      have h : 0 + (v k - u k) ≤ n - u k := by omega
      have hsub := traceMemoryCoefficient_channelTimeWindow_le_subwindow T hT
        (s + (u k : ℤ)) h
      simpa only [Nat.cast_zero, add_zero] using hsub.trans (by
        simpa only [Nat.cast_zero, add_zero] using hb k hk)
    rw [Finset.prod_range_succ, mul_comm _ (b k), ← hlen]
    exact (traceMemoryCoefficient_channelTimeWindow_add_le T hT s (u k) (n - u k)).trans
      (mul_le_mul hlast hprefix (traceMemoryCoefficient_nonneg _)
        ((traceMemoryCoefficient_nonneg _).trans hlast))

omit hT in
/-- Every length-`M` window contains a length-`ell` block whose
trace-memory coefficient is at most `q`. -/
def HasUniformTraceMemoryBlocks (ell M : ℕ) (q : ℝ) : Prop :=
  ∀ s : ℤ, ∃ offset : ℕ, offset + ell ≤ M ∧
    traceMemoryCoefficient (channelTimeWindow T (s + (offset : ℤ)) ell) ≤ q

/-- A whole length-`M` window inherits the bound from its good block. -/
theorem HasUniformTraceMemoryBlocks.window_le {ell M : ℕ} {q : ℝ}
    (h : HasUniformTraceMemoryBlocks T ell M q) (s : ℤ) :
    traceMemoryCoefficient (channelTimeWindow T s M) ≤ q := by
  obtain ⟨offset, hlen, hq⟩ := h s
  exact (traceMemoryCoefficient_channelTimeWindow_le_subwindow T hT s hlen).trans hq

/-- Chopping the window into length-`M` chunks yields one factor of `q`
per full chunk. A final incomplete chunk costs at most one. -/
theorem traceMemoryCoefficient_channelTimeWindow_le_pow_div
    {M : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ s, traceMemoryCoefficient (channelTimeWindow T s M) ≤ q) (s : ℤ) (n : ℕ) :
    traceMemoryCoefficient (channelTimeWindow T s n) ≤ q ^ (n / M) := by
  have chunks (k : ℕ) : traceMemoryCoefficient (channelTimeWindow T s (M * k)) ≤ q ^ k := by
    induction k with
    | zero =>
      simpa using traceMemoryCoefficient_channelTimeWindow_le_one T hT s 0
    | succ k ih =>
      rw [Nat.mul_succ, pow_succ, mul_comm (q ^ k) q]
      exact (traceMemoryCoefficient_channelTimeWindow_add_le T hT s (M * k) M).trans
        (mul_le_mul (h _) ih (traceMemoryCoefficient_nonneg _) hq)
  have hn := Nat.mod_add_div n M
  have hlen : n = M * (n / M) + n % M := by omega
  calc
    _ = traceMemoryCoefficient (channelTimeWindow T s (M * (n / M) + n % M)) :=
      congrArg (fun k => traceMemoryCoefficient (channelTimeWindow T s k)) hlen
    _ ≤ _ := (traceMemoryCoefficient_channelTimeWindow_add_le T hT s (M * (n / M)) (n % M)).trans
      ((mul_le_of_le_one_left (traceMemoryCoefficient_nonneg _)
        (traceMemoryCoefficient_channelTimeWindow_le_one T hT _ (n % M))).trans (chunks _))

/-- Bounded gaps between good blocks give a geometric bound, even for
zero-coefficient blocks (Pathirana, Proposition 3.9). -/
theorem HasUniformTraceMemoryBlocks.coefficient_le {ell M : ℕ} {q : ℝ}
    (h : HasUniformTraceMemoryBlocks T ell M q) (hq : 0 ≤ q) (s : ℤ) (n : ℕ) :
    traceMemoryCoefficient (channelTimeWindow T s n) ≤ q ^ (n / M) :=
  traceMemoryCoefficient_channelTimeWindow_le_pow_div T hT hq (h.window_le T hT) s n

/-- For a positive contraction factor the discrete bound implies the
continuous exponential envelope. The prefactor compensates for flooring. -/
theorem HasUniformTraceMemoryBlocks.coefficient_le_exp {ell M : ℕ} {q : ℝ}
    (h : HasUniformTraceMemoryBlocks T ell M q) (hM : 0 < M) (hq : 0 < q) (hq₁ : q < 1)
    (s : ℤ) (n : ℕ) :
    traceMemoryCoefficient (channelTimeWindow T s n) ≤
      q⁻¹ * Real.exp (Real.log q * (n : ℝ) / (M : ℝ)) := by
  apply (h.coefficient_le T hT hq.le s n).trans
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hrem : (↑(n % M) : ℝ) < M := by exact_mod_cast Nat.mod_lt n hM
  have hadd : (↑(n % M) : ℝ) + (M : ℝ) * (↑(n / M) : ℝ) = n := by
    exact_mod_cast Nat.mod_add_div n M
  have hfloor : (n : ℝ) / M - 1 ≤ (↑(n / M) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hm]
    linarith
  calc
    q ^ (n / M) = Real.exp (Real.log q * (↑(n / M) : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq]
    _ ≤ Real.exp (Real.log q * ((n : ℝ) / M - 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hfloor (Real.log_neg hq hq₁).le)
    _ = _ := by
      rw [mul_sub, Real.exp_sub, mul_one, Real.exp_log hq, mul_div_assoc,
        div_eq_mul_inv, mul_comm _ q⁻¹]

/-- The good-block criterion bounds the exact trace diameter. -/
theorem HasUniformTraceMemoryBlocks.diameter_le {ell M : ℕ} {q : ℝ}
    (h : HasUniformTraceMemoryBlocks T ell M q) (hq : 0 ≤ q) (s : ℤ) (n : ℕ) :
    sSup (outputStateTraceNorms (channelTimeWindow T s n)) ≤ 2 * q ^ (n / M) := by
  rw [sSup_outputStateTraceNorms]
  exact mul_le_mul_of_nonneg_left (h.coefficient_le T hT hq s n) (by norm_num)

/-- A single reference-state output yields a replacement approximation
on the entire complex matrix space at the good-block rate. -/
theorem HasUniformTraceMemoryBlocks.replacement_error_le {ell M : ℕ} {q : ℝ}
    (h : HasUniformTraceMemoryBlocks T ell M q) (hq : 0 ≤ q)
    (s : ℤ) (n : ℕ) {τ : Mat} (hτ : τ ∈ densityMatrices d) :
    inducedTraceNorm (channelTimeWindow T s n -
      tracePrepareMap (α := Fin d) (channelTimeWindow T s n τ)) ≤ 4 * q ^ (n / M) :=
  (inducedTraceNorm_sub_tracePrepare_le_four_mul_traceMemoryCoefficient _ hτ).trans
    (mul_le_mul_of_nonneg_left (h.coefficient_le T hT hq s n) (by norm_num))

/-- The estimate is uniform in the starting time, so that time can vary
arbitrarily with the length. This covers both forward and pullback decay. -/
theorem HasUniformTraceMemoryBlocks.tendsto_coefficient_zero {ell M : ℕ} {q : ℝ}
    (h : HasUniformTraceMemoryBlocks T ell M q) (hM : 0 < M) (hq : 0 ≤ q) (hq₁ : q < 1)
    (start : ℕ → ℤ) :
    Tendsto (fun n => traceMemoryCoefficient (channelTimeWindow T (start n) n))
      atTop (nhds 0) := by
  have hdiv : Tendsto (fun n : ℕ => n / M) atTop atTop :=
    (map_div_atTop_eq_nat M hM).le
  exact squeeze_zero (fun _ => traceMemoryCoefficient_nonneg _)
    (fun n => h.coefficient_le T hT hq (start n) n)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).comp hdiv)

/-- Good blocks give a unique covariant pullback replacement family,
with geometric bounds for both backward and forward windows. -/
theorem HasUniformTraceMemoryBlocks.existsUnique_pullback_with_rates
    {ell M : ℕ} {q : ℝ} (h : HasUniformTraceMemoryBlocks T ell M q)
    (hM : 0 < M) (hq : 0 ≤ q) (hq₁ : q < 1) {τ : Mat} (hτ : τ ∈ densityMatrices d) :
    ∃! η : ℤ → Mat, IsChannelPullbackReplacement T η ∧
      (∀ t n, inducedTraceNorm (channelPullbackWindow T t n -
        tracePrepareMap (α := Fin d) (η t)) ≤ 4 * q ^ (n / M)) ∧
      (∀ s n, inducedTraceNorm (channelTimeWindow T s n -
        tracePrepareMap (α := Fin d) (η (s + (n : ℤ)))) ≤ 4 * q ^ (n / M)) := by
  obtain ⟨η, hη, unique⟩ :=
    (channelPullback_decay_iff_existsUnique_replacement T hT hτ).mp
      (fun t => h.tendsto_coefficient_zero T hT hM hq hq₁ (fun n => t - (n : ℤ)))
  refine ⟨η, ⟨hη, ?_, ?_⟩, fun ζ hζ => unique ζ hζ.1⟩
  · intro t n
    exact (hη.pullback_error_le t n).trans
      (mul_le_mul_of_nonneg_left (h.coefficient_le T hT hq (t - (n : ℤ)) n) (by norm_num))
  · intro s n
    exact (hη.forward_error_le s n).trans
      (mul_le_mul_of_nonneg_left (h.coefficient_le T hT hq s n) (by norm_num))

end Matrix
