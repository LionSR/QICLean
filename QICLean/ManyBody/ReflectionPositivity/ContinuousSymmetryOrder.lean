/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.LongRangeOrder
import QICLean.ManyBody.ReflectionPositivity.CorrelationInequality
import QICLean.ManyBody.ReflectionPositivity.LatticeGreenBound
import QICLean.ManyBody.ReflectionPositivity.LatticeSums
import QICLean.ManyBody.ReflectionPositivity.SpinRotation
import Mathlib.Algebra.Order.Star.Real

/-!
# Long-range order at low temperature in dimension at least three

For nearest-neighbour couplings `J³ = 1 ≥ J¹ ≥ -J² ≥ 0`, every spin `S ≥ 1/2` and every dimension
`d ≥ 3`, the order parameter `ℓ^{-d} ∑ₓ ⟨S³₀S³ₓ⟩` is bounded below by a positive constant at all
sufficiently low temperatures, uniformly in the even side length `ℓ`. This covers the XY model
`(1, 0, 1)` and, after a rotation of the spins of one sublattice, the Heisenberg antiferromagnet,
which has Néel order.

## Main definitions

* `ManyBody.staggeredOrderParameter`: `ℓ^{-d} ∑ₓ (-1)^{|x|} ⟨S³₀S³ₓ⟩`.

## Main results

* `ManyBody.exists_orderParameter_ge`: long-range order.
* `ManyBody.exists_orderParameter_xy_ge`: the XY model.
* `ManyBody.exists_staggeredOrderParameter_heisenberg_ge`: the Heisenberg antiferromagnet.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, Theorem `thm LRO nn` and the discussion after it.
* F. J. Dyson, E. H. Lieb and B. Simon, *Phase transitions in quantum spin systems with isotropic
  and nonisotropic interactions*, J. Stat. Phys. 18 (1978), 335–383.
-/

@[expose] public section

namespace ManyBody

section Order

variable {d m : ℕ} [NeZero m] [NeZero d]

omit [NeZero d] in
/-- The bound `ℓ^d ⟨order⟩ ≥ S(S+1)/3` from the nonnegativity of the correlations. -/
theorem orderParameter_ge_div (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) {c : Fin 3 → ℝ}
    (h1 : 0 ≤ -c 1) (h01 : -c 1 ≤ c 0) (h02 : c 0 ≤ c 2) :
    (n : ℝ) / 2 * ((n : ℝ) / 2 + 1) / 3 / ((2 * m : ℕ) : ℝ) ^ d ≤
      orderParameter n β (neighbourCoupling (d := d) (ℓ := 2 * m) c) := by
  have hL : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ d := by have := NeZero.pos m; positivity
  have hs : ∀ i (x y : Torus d (2 * m)), neighbourCoupling c i (x - y) =
      neighbourCoupling c i (y - x) := fun i x y ↦ by rw [← neighbourCoupling_neg, neg_sub]
  have h10 : ∀ x y : Torus d (2 * m), |neighbourCoupling c 1 (x - y)| ≤
      neighbourCoupling c 0 (x - y) := fun x y ↦ by
    rw [neighbourCoupling, neighbourCoupling, abs_mul, abs_of_nonpos (neg_nonneg.mp h1),
      abs_of_nonneg (nearestNeighbour_nonneg _)]
    exact mul_le_mul_of_nonneg_right h01 (nearestNeighbour_nonneg _)
  have h20 : ∀ x y : Torus d (2 * m), neighbourCoupling c 0 (x - y) ≤
      neighbourCoupling c 2 (x - y) := fun x y ↦
    mul_le_mul_of_nonneg_right h02 (nearestNeighbour_nonneg _)
  have h0 := casimir_div_three_le n hβ (J := fun i x y ↦ neighbourCoupling c i (x - y)) hs h10 h20
    (0 : Torus d (2 * m))
  have hnn : ∀ x : Torus d (2 * m), 0 ≤ spinCorrelation n β
      (fun i x y ↦ neighbourCoupling c i (x - y)) 0 2 0 x := fun x ↦
    (abs_nonneg _).trans (abs_spinCorrelation_zero_le_two n hβ hs (fun x y ↦ by
      rw [abs_of_nonneg ((abs_nonneg _).trans (h10 x y))]; exact h20 x y) 0 x)
  rw [orderParameter, div_eq_mul_one_div, mul_comm]
  gcongr
  exact h0.trans (Finset.single_le_sum (fun x _ ↦ hnn x) (Finset.mem_univ 0))

theorem casimir_ge {n : ℕ} (hn : 1 ≤ n) :
    1 / 4 ≤ (n : ℝ) / 2 * ((n : ℝ) / 2 + 1) / 3 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- The two lower bounds together, on a large torus. With `S(S+1)/3 ≥ κ`, `J²/J¹ ≥ -r`,
`I_ℓ ≤ a`, `Ĩ_ℓ ≤ b` and `√2/ℓ^d ≤ η`, the first bound is used for `√α ≤ t` and the second one for
`√α ≥ t`. -/
theorem orderParameter_ge_of_large (n : ℕ) {β : ℝ} (hβ : 0 < β)
    {c : Fin 3 → ℝ} (h2 : c 2 = 1) (h02 : c 0 ≤ 1) (h01 : -c 1 ≤ c 0) (h1 : 0 ≤ -c 1)
    {κ r a b η t γ δ : ℝ} (hκ : κ ≤ (n : ℝ) / 2 * ((n : ℝ) / 2 + 1) / 3) (hr : -r ≤ c 1 / c 0)
    (hI : latticeSum d m ≤ a) (hI' : latticeSumPos d m ≤ b)
    (hη : √2 / ((2 * m : ℕ) : ℝ) ^ d ≤ η)
    (ht1 : 1 / 2 * (a + η) * t ≤ κ - γ) (ht0 : 1 / 2 * b ≤ t / (1 + r))
    (ht2 : γ ≤ t * (t / (1 + r) - 1 / 2 * b))
    (hδ : 1 / (2 * β * ((2 * m : ℕ) : ℝ) ^ d) *
      ∑ k : Torus d (2 * m) with k ≠ 0, 1 / dispersion nearestNeighbour k ≤ δ) :
    γ - δ ≤ orderParameter n β (neighbourCoupling (d := d) (ℓ := 2 * m) c) := by
  have hA := orderParameter_neighbour_ge (d := d) (m := m) n hβ h2 h02 h01 h1
  have hB := orderParameter_neighbour_ge' (d := d) (m := m) n hβ h2 h02 h01 h1
  have hL : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ d := by have := NeZero.pos m; positivity
  set s := √(neighbourEnergy d (2 * m) n β c)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsum : ∑ k : Torus d (2 * m) with k ≠ 0,
      1 / dispersion nearestNeighbour k * max (meanCos k) 0 ≤
      ∑ k : Torus d (2 * m) with k ≠ 0, 1 / dispersion nearestNeighbour k := by
    refine Finset.sum_le_sum fun k hk ↦ mul_le_of_le_one_right ?_ ?_
    · have := meanCos_lt_one (Finset.mem_filter.mp hk).2
      rw [dispersion_nearestNeighbour]
      exact one_div_nonneg.mpr (mul_nonneg (by positivity) (by linarith))
    · exact max_le ((abs_le.mp (abs_meanCos_le_one k)).2) zero_le_one
  have hδ' := (mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ 1 / (2 * β * ((2 * m : ℕ) : ℝ) ^ d))).trans hδ
  rcases le_total s t with h | h
  · -- a small nearest-neighbour energy: the first bound
    have hI0 : 0 ≤ latticeSum d m := by unfold latticeSum; positivity
    have hη0 : 0 ≤ √2 / ((2 * m : ℕ) : ℝ) ^ d := by positivity
    have hq : 0 ≤ 1 / 2 * (a + η) := by linarith
    have h3 : 1 / 2 * (latticeSum d m + √2 / ((2 * m : ℕ) : ℝ) ^ d) * s ≤
        1 / 2 * (a + η) * t := by gcongr
    linarith
  · -- a large nearest-neighbour energy: the second bound
    have hratio' : c 1 / c 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp h1) (h1.trans h01)
    have h3 : t / (1 + r) ≤ s / (1 - c 1 / c 0) := by
      apply div_le_div₀ hs h <;> linarith
    have h5 : t * (t / (1 + r) - 1 / 2 * b) ≤
        s * (s / (1 - c 1 / c 0) - 1 / 2 * latticeSumPos d m) :=
      mul_le_mul h (by linarith) (by linarith) hs
    linarith

/-- `J²/J¹ ≥ -1`, where the quotient is `0` if `J¹ = 0`. -/
theorem neg_one_le_div {c : Fin 3 → ℝ} (h01 : -c 1 ≤ c 0) (h1 : 0 ≤ -c 1) : -1 ≤ c 1 / c 0 := by
  rcases (h1.trans h01).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; norm_num
  · rw [le_div_iff₀ h0]; linarith

end Order

/-- **Long-range order at low temperature.** In dimension `d ≥ 3` there are `β₀` and `c > 0` such
that, for every spin `S = n/2 ≥ 1/2`, all nearest-neighbour couplings `J³ = 1 ≥ J¹ ≥ -J² ≥ 0`, all
`β ≥ β₀` and all tori of even side length `ℓ = 2m`, `ℓ^{-d} ∑ₓ ⟨S³₀S³ₓ⟩ ≥ c`
(arXiv:2204.12896, Theorem `thm LRO nn` and the conclusion drawn after it; for the isotropic and
XY couplings, Dyson, Lieb and Simon). -/
theorem exists_orderParameter_ge {d : ℕ} (hd : 3 ≤ d) :
    ∃ β₀ > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ J : Fin 3 → ℝ, J 2 = 1 → J 0 ≤ 1 → -J 1 ≤ J 0 →
      0 ≤ -J 1 → ∀ (m : ℕ) [NeZero m] (β : ℝ), β₀ ≤ β →
        c ≤ orderParameter n β (neighbourCoupling (d := d) (ℓ := 2 * m) J) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  obtain ⟨C, hC0, hC⟩ := exists_sum_one_div_one_sub_meanCos_le hd
  obtain ⟨m₀, hm₀⟩ := exists_latticeSum_le hd
  set N : ℕ := max m₀ 100 with hN
  have hNpos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) ^ d := by
    have : 0 < N := by omega
    positivity
  set c : ℝ := min (1 / 2000) (1 / 4 / ((2 * N : ℕ) : ℝ) ^ d) with hc
  refine ⟨1000 * C / d, by positivity, c, lt_min (by norm_num) (by positivity), ?_⟩
  intro n hn J h2 h02 h01 h1 m _ β hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hL : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ d := by have := NeZero.pos m; positivity
  rcases le_total m N with hmN | hmN
  · -- finitely many tori
    refine (min_le_right _ _).trans (le_trans ?_
      (orderParameter_ge_div n hβ0.le h1 h01 (h2.symm ▸ h02)))
    have hle : ((2 * m : ℕ) : ℝ) ^ d ≤ ((2 * N : ℕ) : ℝ) ^ d := by gcongr
    exact div_le_div₀ (by positivity) (casimir_ge hn) hL hle
  · obtain ⟨hI, hI'⟩ := hm₀ m (le_trans (le_max_left _ _) hmN)
    have hbig : (200 : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ d := by
      have h200 : (200 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 200 ≤ 2 * m)
      exact h200.trans (le_self_pow₀ (by linarith) (by omega))
    have hL2 : √2 / ((2 * m : ℕ) : ℝ) ^ d ≤ 1 / 100 := by
      have : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [div_le_iff₀ hL]; linarith
    have hδ : 1 / (2 * β * ((2 * m : ℕ) : ℝ) ^ d) *
        ∑ k : Torus d (2 * m) with k ≠ 0, 1 / dispersion nearestNeighbour k ≤ 1 / 2000 := by
      have hsum : ∑ k : Torus d (2 * m) with k ≠ 0, 1 / dispersion nearestNeighbour k =
          1 / (2 * d) * ∑ k : Torus d (2 * m) with k ≠ 0, 1 / (1 - meanCos k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [dispersion_nearestNeighbour, div_mul_div_comm, one_mul]
      rw [div_le_iff₀ hd0] at hβ
      calc _ ≤ 1 / (2 * β * ((2 * m : ℕ) : ℝ) ^ d) *
            (1 / (2 * d) * (C * ((2 * m : ℕ) : ℝ) ^ d)) := by
            rw [hsum]; gcongr; exact hC (2 * m)
        _ = C / (4 * (β * d)) := by field_simp; ring
        _ ≤ 1 / 2000 := by
            rw [div_le_iff₀ (by positivity)]; linarith
    have h := orderParameter_ge_of_large (d := d) (m := m) n hβ0 h2 h02 h01 h1 (casimir_ge hn)
      (neg_one_le_div h01 h1) hI hI' hL2 (t := 42 / 100) (γ := 1 / 1000) (by norm_num)
      (by norm_num) (by norm_num) hδ
    exact (min_le_left _ _).trans (by linarith)

/-- **Long-range order of the XY model** in dimension `d ≥ 3`, for every spin: the couplings are
`(J¹, J², J³) = (1, 0, 1)`. -/
theorem exists_orderParameter_xy_ge {d : ℕ} (hd : 3 ≤ d) :
    ∃ β₀ > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ (m : ℕ) [NeZero m] (β : ℝ), β₀ ≤ β →
      c ≤ orderParameter n β (neighbourCoupling (d := d) (ℓ := 2 * m) ![1, 0, 1]) := by
  obtain ⟨β₀, hβ₀, c, hc, h⟩ := exists_orderParameter_ge hd
  exact ⟨β₀, hβ₀, c, hc, fun n hn m _ β hβ ↦
    h n hn _ (by simp) (by simp) (by simp) (by simp) m β hβ⟩

/-! ### Néel order -/

section Staggered

variable {d ℓ : ℕ}

/-- The sign `(-1)^{|x|}` of a site, where `|x|` is the sum of the coordinates. -/
def siteSign (x : Torus d ℓ) : ℝ := (-1) ^ ∑ j, (x j).val

/-- The staggered order parameter `ℓ^{-d} ∑ₓ (-1)^{|x|} ⟨S³₀S³ₓ⟩` of the spin system without
magnetic field on the torus. -/
noncomputable def staggeredOrderParameter [NeZero ℓ] (n : ℕ) (β : ℝ) (J : Fin 3 → Torus d ℓ → ℝ) :
    ℝ :=
  1 / (ℓ : ℝ) ^ d *
    ∑ x, siteSign x * spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 2 0 x

variable {m : ℕ} [NeZero m]

private theorem siteSign_add (x y : Torus d (2 * m)) :
    siteSign (x + y) = siteSign x * siteSign y := by
  simp only [siteSign, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← pow_add, Pi.add_apply, ZMod.val_add]
  exact neg_one_pow_congr (by
    simp only [Nat.even_iff, Nat.mod_mod_of_dvd _ (Dvd.intro m rfl : 2 ∣ 2 * m)])

omit [NeZero m] in
private theorem siteSign_mul_self (x : Torus d (2 * m)) : siteSign x * siteSign x = 1 := by
  rw [siteSign, ← mul_pow]; norm_num

omit [NeZero m] in
private theorem siteSign_zero : siteSign (0 : Torus d (2 * m)) = 1 := by simp [siteSign]

private theorem siteSign_sub (x y : Torus d (2 * m)) :
    siteSign (x - y) = siteSign x * siteSign y := by
  have h := siteSign_add (x - y) y
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, siteSign_mul_self, mul_one]

private theorem siteSign_single (j : Fin d) :
    siteSign (Pi.single j 1 : Torus d (2 * m)) = -1 := by
  have : Fact (1 < 2 * m) := ⟨by have := NeZero.pos m; omega⟩
  rw [siteSign, Finset.sum_eq_single j (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, ZMod.val_zero])
    (fun h ↦ (h (Finset.mem_univ j)).elim), Pi.single_eq_same, ZMod.val_one, pow_one]

/-- Nearest neighbours belong to different sublattices. -/
private theorem siteSign_mul_nearestNeighbour (z : Torus d (2 * m)) :
    siteSign z * nearestNeighbour z = -nearestNeighbour z := by
  rw [nearestNeighbour, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : siteSign (-Pi.single j 1 : Torus d (2 * m)) = -1 := by
    rw [← zero_sub, siteSign_sub, siteSign_zero, siteSign_single, one_mul]
  have h1 : siteSign z * (if z = Pi.single j 1 then (1 : ℝ) else 0) =
      -(if z = Pi.single j 1 then 1 else 0) := by
    split_ifs with h
    · rw [h, siteSign_single, mul_one]
    · simp
  have h2 : siteSign z * (if z = -Pi.single j 1 then (1 : ℝ) else 0) =
      -(if z = -Pi.single j 1 then 1 else 0) := by
    split_ifs with h
    · rw [h, hneg, mul_one]
    · simp
  rw [mul_add, h1, h2, neg_add]

/-- A rotation by `π` about the second axis on the odd sublattice changes the signs of `J¹` and
`J³` and exchanges the two order parameters (arXiv:2204.12896, Proposition
`prop corr rotations`). -/
theorem staggeredOrderParameter_eq (n : ℕ) (β : ℝ) (c : Fin 3 → ℝ) :
    staggeredOrderParameter n β (neighbourCoupling (d := d) (ℓ := 2 * m) c) =
      orderParameter n β (neighbourCoupling (d := d) (ℓ := 2 * m) ![-c 0, c 1, -c 2]) := by
  let T : Finset (Torus d (2 * m)) := Finset.univ.filter fun x ↦ siteSign x = -1
  have hT : ∀ x, (if x ∈ T then (-1 : ℝ) else 1) = siteSign x := fun x ↦ by
    have hx := siteSign_mul_self x
    by_cases h : siteSign x = -1
    · have hx' : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [ite_eq_left hx', h]
    · have hx' : x ∉ T := fun h' ↦ h (Finset.mem_filter.mp h').2
      rw [ite_eq_right hx']
      rcases mul_self_eq_one_iff.mp hx with h' | h'
      · exact h'.symm
      · exact (h h').elim
  have hJ : (fun (i : Fin 3) (x y : Torus d (2 * m)) ↦ (if i ≠ 1 ∧ x ∈ T then (-1 : ℝ) else 1) *
      (if i ≠ 1 ∧ y ∈ T then -1 else 1) * neighbourCoupling c i (x - y)) =
      fun i x y ↦ neighbourCoupling ![-c 0, c 1, -c 2] i (x - y) := by
    funext i x y
    have key : siteSign x * siteSign y * nearestNeighbour (x - y) = -nearestNeighbour (x - y) := by
      rw [← siteSign_sub, siteSign_mul_nearestNeighbour]
    fin_cases i
    · simp only [Fin.zero_eta, ne_eq, zero_ne_one, not_false_eq_true, true_and, hT,
        neighbourCoupling, Matrix.cons_val_zero]
      linear_combination c 0 * key
    · simp [neighbourCoupling]
    · have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [Fin.reduceFinMk, ne_eq, h21, not_false_eq_true, true_and, hT, neighbourCoupling,
        Matrix.cons_val]
      linear_combination c 2 * key
  rw [staggeredOrderParameter, orderParameter]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rw [spinCorrelation_sublattice n β _ 1 T 2 0 x, hJ]
  simp only [ne_eq, h21, not_false_eq_true, true_and, hT, siteSign_zero, one_mul]
  rw [← mul_assoc, siteSign_mul_self, one_mul]

/-- **Néel order of the Heisenberg antiferromagnet** in dimension `d ≥ 3`, for every spin
`S = n/2 ≥ 1/2` (Dyson, Lieb and Simon for `S ≥ 1`; arXiv:2204.12896, Section `sec LRO`): the
couplings are `J¹ = J² = J³ = -1` between nearest neighbours, the constants do not depend on the
torus, and `ℓ^{-d} ∑ₓ (-1)^{|x|} ⟨S³₀S³ₓ⟩ ≥ c` for `β ≥ β₀` and even `ℓ = 2m`. -/
theorem exists_staggeredOrderParameter_heisenberg_ge (hd : 3 ≤ d) :
    ∃ β₀ > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ (m : ℕ) [NeZero m] (β : ℝ), β₀ ≤ β →
      c ≤ staggeredOrderParameter n β (neighbourCoupling (d := d) (ℓ := 2 * m) fun _ ↦ -1) := by
  obtain ⟨β₀, hβ₀, c, hc, h⟩ := exists_orderParameter_ge hd
  refine ⟨β₀, hβ₀, c, hc, fun n hn m _ β hβ ↦ ?_⟩
  rw [staggeredOrderParameter_eq]
  exact h n hn _ (by simp) (by simp) (by simp) (by simp) m β hβ

end Staggered

end ManyBody
