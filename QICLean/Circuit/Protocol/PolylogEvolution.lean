/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.PolynomialGrowth
public import QICLean.Circuit.Protocol.SmoothEvolution

/-!
# Polylogarithmic cost of a smooth local evolution

The circuit of `QuantumCircuit.exists_evolution_circuit` for the error `e^{-ℓ}`. When the time and
the number of local terms grow polynomially in `ℓ`, and the changing term is in the Gevrey class
`1 + α`, the number of ancilla qubits and the number of gates grow polynomially in `ℓ`.

## Main results

* `QuantumCircuit.unitaryGateCount_union_le` — the synthesis cost on a region with qubits.
* `QuantumCircuit.exists_polylog_evolution_circuit` — the choice of all parameters.

## References

* Y. Ge, A. Molnár, J. I. Cirac, *Rapid adiabatic preparation of injective PEPS and Gibbs states*,
  arXiv:1508.00570v2: "its unitary evolution can be simulated with only `O(polylog(N/ε))` gates".
-/

@[expose] public section

open Matrix ManyBody
open Set (Icc)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Nat

namespace QuantumCircuit

/-- The Gevrey weights up to the order `P` are at most `k! (P^α)^k`. -/
theorem weight_le_factorial_mul_pow {α : ℝ} (hα : 0 ≤ α) {k P : ℕ} (hk : k ≤ P) :
    Gevrey.weight α k ≤ k ! * ((P : ℝ) ^ α) ^ k := by
  have h1 : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero
  have h2 : ((k ! : ℕ) : ℝ) ≤ (P : ℝ) ^ k := by
    exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hk k)
  calc Gevrey.weight α k ≤ (k ! : ℝ) ^ (1 + α) := by
        refine div_le_self (by positivity) (one_le_pow₀ ?_)
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        linarith
    _ = k ! * (k ! : ℝ) ^ α := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    _ ≤ k ! * ((P : ℝ) ^ k) ^ α := by gcongr
    _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity), mul_comm (k : ℝ)]

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

omit [Fintype S] [∀ s, DecidableEq (X s)] in
/-- The synthesis cost on at most `σ` sites of dimension at most `d` and `n` qubits. -/
theorem unitaryGateCount_union_le {D T : Finset S} {σ d n : ℕ} (hd : 1 ≤ d) (hσ : D.card ≤ σ)
    (hn : T.card ≤ n) (hD : ∀ s ∈ D, Fintype.card (X s) ≤ d)
    (hT : ∀ s ∈ T, Fintype.card (X s) = 2) :
    unitaryGateCount {s // s ∈ D ∪ T} (fun s ↦ X s.val) ≤ 6 * (2 * d) ^ (2 * σ) * (2 ^ n) ^ 4 := by
  have hc : Fintype.card {s // s ∈ D ∪ T} ≤ σ + n := by
    rw [Fintype.card_coe]; exact (Finset.card_union_le _ _).trans (by omega)
  have hp : ∏ s : {s // s ∈ D ∪ T}, Fintype.card (X s.val) ≤ d ^ σ * 2 ^ n := by
    rw [Finset.prod_coe_sort (D ∪ T) fun s ↦ Fintype.card (X s),
      ← Finset.sdiff_union_self_eq_union, Finset.prod_union Finset.sdiff_disjoint,
      Finset.prod_congr rfl hT, Finset.prod_const]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right two_pos hn)
    refine (Finset.prod_le_pow_card _ _ d fun s hs ↦ hD s (Finset.mem_sdiff.mp hs).1).trans
      (Nat.pow_le_pow_right hd ((Finset.card_le_card Finset.sdiff_subset).trans hσ))
  have h2 : Fintype.card {s // s ∈ D ∪ T} ≤ 2 ^ (σ + n) := hc.trans Nat.lt_two_pow_self.le
  have h3 : 2 ^ Fintype.card {s // s ∈ D ∪ T} ≤ 2 ^ (σ + n) := Nat.pow_le_pow_right two_pos hc
  calc unitaryGateCount {s // s ∈ D ∪ T} (fun s ↦ X s.val)
      ≤ 3 * (d ^ σ * 2 ^ n) * (d ^ σ * 2 ^ n) * ((2 * 2 ^ (σ + n)) * 2 ^ (σ + n)) := by
        dsimp only [unitaryGateCount]
        gcongr <;> omega
    _ = _ := by ring

/-- **Polylogarithmic simulation of a smooth local evolution.** Let the time `τ(ℓ)` and the number
`m(ℓ)` of constant terms have polynomial growth. There are numbers `p₁(ℓ)`, `p₂(ℓ)` of ancilla
qubits and a number `K(ℓ)` of gates, of polynomial growth, such that the evolution `x' = -i τ H x`
on `[0, 1]` with `H(s) = ∑_ℓ g_ℓ + v(s)` is simulated within `e^{-ℓ}` by `K(ℓ)` gates on pairs of
sites. The terms are on at most `σ` sites of dimension at most `d`, with `‖g_ℓ‖ ≤ t`, and `v` is in
the Gevrey class `1 + α` with constants `B`, `c`. -/
theorem exists_polylog_evolution_circuit {τ : ℝ → ℝ} (hτ : HasPolynomialGrowth τ) {m : ℝ → ℕ}
    (hm : HasPolynomialGrowth fun ℓ ↦ (m ℓ : ℝ)) {t B c α : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hc : 0 ≤ c) (hα : 0 ≤ α) (σ : ℕ) {d : ℕ} (hd : 1 ≤ d) : ∃ p₁ p₂ K : ℝ → ℕ,
    HasPolynomialGrowth (fun ℓ ↦ (p₁ ℓ : ℝ)) ∧ HasPolynomialGrowth (fun ℓ ↦ (p₂ ℓ : ℝ)) ∧
    HasPolynomialGrowth (fun ℓ ↦ (K ℓ : ℝ)) ∧ ∀ ℓ, 1 ≤ ℓ →
    ∀ {S : Type} [Fintype S] [DecidableEq S] {X : S → Type} [∀ s, Fintype (X s)]
      [∀ s, DecidableEq (X s)] {R E F : Finset S} (_ : Disjoint E F) (_ : E ⊆ R) (_ : F ⊆ R)
      (_ : E.card = p₁ ℓ) (_ : F.card = p₂ ℓ) (_ : ∀ s ∈ E ∪ F, Fintype.card (X s) = 2)
      (z : RegionConfig X E) (z' : RegionConfig X F) {Λ : Type*} {D : Λ → Finset S}
      {D₀ : Finset S} {L : List Λ} (_ : ∀ i, Disjoint (D i) E) (_ : ∀ i, Disjoint (D i) F)
      (_ : ∀ i, D i ⊆ R) (_ : Disjoint D₀ E) (_ : Disjoint D₀ F) (_ : D₀ ⊆ R)
      (_ : ∀ i, (D i).card ≤ σ) (_ : D₀.card ≤ σ) (_ : ∀ i, ∀ s ∈ D i, Fintype.card (X s) ≤ d)
      (_ : ∀ s ∈ D₀, Fintype.card (X s) ≤ d) (_ : L.length ≤ m ℓ)
      {g : Λ → Matrix (Config X) (Config X) ℂ} (_ : ∀ i, g i ∈ supportedOperators X (D i))
      (_ : ∀ i, ‖g i‖ ≤ t) {v : ℕ → ℝ → Matrix (Config X) (Config X) ℂ}
      (_ : Gevrey.IsJet (Icc 0 1) v)
      (_ : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, v k s ∈ supportedOperators X D₀)
      (_ : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖v k s‖ ≤ B * c ^ k * Gevrey.weight α k)
      (_ : ∀ s ∈ Icc (0 : ℝ) 1, ((L.map g).sum + v 0 s).IsHermitian),
      ∃ U, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R (K ℓ) (K ℓ) U ∧
        ∀ x : ℝ → EuclideanSpace ℂ (Config X),
          (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (-Complex.I •
            toEuclideanCLM (𝕜 := ℂ) ((τ ℓ : ℂ) • ((L.map g).sum + v 0 s)) (x s)) (Icc 0 1) s) →
          (∀ s ∈ Icc (0 : ℝ) 1, toEuclideanCLM (𝕜 := ℂ)
            (place E (Matrix.single z z 1) * place F (Matrix.single z' z' 1)) (x s) = x s) →
          ‖toEuclideanCLM (𝕜 := ℂ) U (x 0) - x 1‖ ≤ Real.exp (-ℓ) * ‖x 0‖ := by
  -- the parameters
  let a : ℝ → ℝ := fun ℓ ↦ τ ℓ * (B + m ℓ * t)
  have ha : HasPolynomialGrowth a := hτ.mul ((HasPolynomialGrowth.const hB).add
    (hm.mul (.const ht)))
  obtain ⟨P, hP, hPe⟩ := ((HasPolynomialGrowth.const (by norm_num : (0 : ℝ) ≤ 4)).mul
    ha).exists_order
  let M : ℝ → ℕ := fun ℓ ↦ ⌈4 * (c * (P ℓ : ℝ) ^ α) + 16 * (P ℓ * a ℓ) + 1⌉₊
  have hM : HasPolynomialGrowth fun ℓ ↦ (M ℓ : ℝ) :=
    (((HasPolynomialGrowth.const (by norm_num : (0 : ℝ) ≤ 4)).mul
      ((HasPolynomialGrowth.const hc).mul (hP.rpow hα))).add
      ((HasPolynomialGrowth.const (by norm_num : (0 : ℝ) ≤ 16)).mul (hP.mul ha))).add
      (.const zero_le_one) |>.natCeil
  let n₁ : ℝ → ℕ := fun ℓ ↦ P ℓ + 1
  let n₂ : ℝ → ℕ := fun ℓ ↦ P ℓ + P ℓ * P ℓ * (m ℓ + 1) + 2
  have hn₁ : HasPolynomialGrowth fun ℓ ↦ (n₁ ℓ : ℝ) :=
    (hP.add (.const zero_le_one)).mono (fun _ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by simp [n₁]
  have hn₂ : HasPolynomialGrowth fun ℓ ↦ (n₂ ℓ : ℝ) :=
    ((hP.add ((hP.mul hP).mul (hm.add (.const zero_le_one)))).add (.const zero_le_two)).mono
      (fun _ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by simp [n₂]
  have hclog : ∀ n : ℕ, 1 ≤ n → 2 ^ Nat.clog 2 n ≤ 2 * n := fun n hn ↦ by
    rcases hn.eq_or_lt with rfl | hn
    · simp
    · have h1 := Nat.pow_pred_clog_lt_self 2 hn
      have h2 : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two hn
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp h2)
      rw [hj, Nat.pred_succ] at h1
      rw [hj, pow_succ]; omega
  let k : ℝ → ℕ := fun ℓ ↦ 6 * (2 * d) ^ (2 * σ) * (2 * n₁ ℓ * (2 * n₂ ℓ)) ^ 4
  have hk : HasPolynomialGrowth fun ℓ ↦ (k ℓ : ℝ) :=
    ((HasPolynomialGrowth.const (Nat.cast_nonneg (6 * (2 * d) ^ (2 * σ)))).mul
      ((((HasPolynomialGrowth.const zero_le_two).mul hn₁).mul
        ((HasPolynomialGrowth.const zero_le_two).mul hn₂)).pow 4)).mono
      (fun _ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by simp [k]
  let K : ℝ → ℕ := fun ℓ ↦ M ℓ * ((3 * n₂ ℓ + 2) * k ℓ)
  have hK : HasPolynomialGrowth fun ℓ ↦ (K ℓ : ℝ) :=
    (hM.mul ((((HasPolynomialGrowth.const (by norm_num : (0 : ℝ) ≤ 3)).mul hn₂).add
      (.const zero_le_two)).mul hk)).mono (fun _ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by simp [K]
  have hlt : ∀ n : ℕ, Nat.clog 2 n ≤ n := fun n ↦
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  refine ⟨fun ℓ ↦ Nat.clog 2 (n₁ ℓ), fun ℓ ↦ Nat.clog 2 (n₂ ℓ), K,
    hn₁.mono (fun _ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by exact_mod_cast hlt _,
    hn₂.mono (fun _ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by exact_mod_cast hlt _, hK, ?_⟩
  intro ℓ hℓ S _ _ X _ _ R E F hEF hER hFR hEc hFc hX2 z z' Λ D D₀ L hDE hDF hDR h₀E h₀F h₀R hDσ
    h₀σ hDd h₀d hL g hg hgt v hv hvs hvb hH
  obtain ⟨hP1, hPℓ⟩ := hPe ℓ hℓ
  have hτ0 := hτ.nonneg hℓ
  have ha0 := ha.nonneg hℓ
  have hPa : (0 : ℝ) ≤ (P ℓ : ℝ) ^ α := by positivity
  have hMℓ : 4 * (c * (P ℓ : ℝ) ^ α) + 16 * (P ℓ * a ℓ) + 1 ≤ M ℓ := Nat.le_ceil _
  have hcard : ∀ T : Finset S, T ⊆ E ∪ F → Fintype.card (RegionConfig X T) = 2 ^ T.card :=
    fun T hT ↦ by
      rw [Fintype.card_pi, Finset.prod_congr rfl fun s _ ↦ hX2 s.val (hT s.property)]
      simp
  have hEFc : 2 ^ (E ∪ F).card ≤ 2 * n₁ ℓ * (2 * n₂ ℓ) := by
    rw [Finset.card_union_of_disjoint hEF, hEc, hFc, pow_add]
    exact Nat.mul_le_mul (hclog _ (by simp [n₁])) (hclog _ (by simp [n₂]))
  have hcost : ∀ T : Finset S, T.card ≤ σ → (∀ s ∈ T, Fintype.card (X s) ≤ d) →
      unitaryGateCount {s // s ∈ T ∪ (E ∪ F)} (fun s ↦ X s.val) ≤ k ℓ := fun T h1 h2 ↦
    (unitaryGateCount_union_le hd h1 le_rfl h2 hX2).trans (by simp only [k]; gcongr)
  have hsum : (L.map fun _ ↦ t).sum ≤ m ℓ * t := by
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    gcongr
  have hlen : P ℓ + P ℓ * P ℓ * (L.length + 1) + 2 ≤ n₂ ℓ := by simp only [n₂]; gcongr
  obtain ⟨U, hU, hUx⟩ := exists_evolution_circuit 1 1 hEF hER hFR z z' (Λ := Λ) (D := D) (D₀ := D₀)
    (L := L) hDE hDF hDR h₀E h₀F h₀R hg hv hvs (b := fun _ ↦ t) (B := B) (τ := τ ℓ) (α := a ℓ)
    (γ := c * (P ℓ : ℝ) ^ α) (P := P ℓ) (K := k ℓ) (M := M ℓ) hP1 hgt hB hτ0 (by positivity)
    (fun j hj s hs ↦ (hvb j s hs).trans (by
      calc B * c ^ j * Gevrey.weight α j ≤ B * c ^ j * (j ! * ((P ℓ : ℝ) ^ α) ^ j) := by
            gcongr; exact weight_le_factorial_mul_pow hα hj
        _ = _ := by rw [mul_pow]; ring))
    (by simp only [a]; gcongr)
    (by
      have : (0 : ℝ) < M ℓ := by
        have h1 : 0 ≤ P ℓ * a ℓ := by positivity
        have h2 : 0 ≤ c * (P ℓ : ℝ) ^ α := by positivity
        linarith
      exact_mod_cast this)
    (by have h1 : 0 ≤ P ℓ * a ℓ := by positivity
        linarith)
    (by have h2 : 0 ≤ c * (P ℓ : ℝ) ^ α := by positivity
        linarith)
    (by rw [hcard E Finset.subset_union_left, hEc]; exact Nat.le_pow_clog one_lt_two _)
    (by rw [hcard F Finset.subset_union_right, hFc]
        exact hlen.trans (Nat.le_pow_clog one_lt_two _))
    (fun i ↦ hcost _ (hDσ i) (hDd i)) (hcost _ h₀σ h₀d)
    (by rw [← Finset.empty_union (E ∪ F)]; exact hcost ∅ (by simp) (by simp)) hH
  have hKle : M ℓ * ((3 * (P ℓ + P ℓ * P ℓ * (L.length + 1) + 1) + 2) * (k ℓ * 1)) ≤ K ℓ := by
    simp only [K, mul_one]
    gcongr
    omega
  refine ⟨U, hU.mono subset_rfl hKle hKle, fun x hx hQx ↦ (hUx x hx hQx).trans ?_⟩
  gcongr
  calc _ = 4 * a ℓ * (2 + P ℓ * (P ℓ + 1)) * (1 / 2) ^ P ℓ := by ring
    _ ≤ _ := hPℓ

end QuantumCircuit
