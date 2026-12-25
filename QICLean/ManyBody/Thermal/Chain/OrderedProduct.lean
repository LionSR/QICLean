/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.SchattenNorm
public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.ManyBody.Sites.Lattice.Chain
public import QICLean.ManyBody.Thermal.Chain.Cut
import QICLean.Analysis.TraceInequality.TraceMulBound
import QICLean.Channel.Schmidt.NumericalRadiusTraceFunctional
import QICLean.ManyBody.Thermal.Chain.Blocks
import QICLean.ManyBody.Thermal.Chain.Mass

/-!
# The Gibbs state of a chain as an ordered product of local operators

The Gibbs state of a finite chain with interactions of finite range is, at every temperature,
approximated by a product `V₀ V₁ ⋯ V_{L-1}` in which `V_j` acts on an interval of length
`O(log (L/ε))` starting near the site `j`. The error `ε` is relative, in operator norm, and hence
also holds in trace norm.

## Main results

* `ManyBody.Interaction.exists_ordered_product_halfExp`: the approximation for interactions between
  neighbouring positions.
* `ManyBody.Interaction.exists_ordered_product_gibbsState`: the approximation for chains.

## References

* M. B. Hastings, *Solving gapped Hamiltonians locally*, Phys. Rev. B 73, 085115 (2006),
  arXiv:cond-mat/0508554.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexOrder
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody.Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
  {Φ : Interaction X S} {pos : V → ℕ} {J : ℝ}

/-- **Ordered product of local operators.** Let the terms be Hermitian and act on sites whose
positions differ by at most one, with norms summing to at most `J` over the terms meeting a
position. For every `N ≥ 1` there are operators `V_k`, with `V_k` supported on the positions
`k, …, k + N + 1`, such that `V₀ ⋯ V_{n-1} e^{-H_{[n,∞)}/2} = (1 + D) e^{-H/2}` with
`‖D‖ ≤ (1 + c θ^N)^n - 1` for every `n`, where `c` depends only on `J` and `0 < θ ≤ 1`. -/
theorem exists_ordered_product_halfExp [Nonempty (Config X)] (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hS : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, pos x ≤ pos y + 1)
    (hJ : ∀ j, ∑ i with ∃ x ∈ S i, pos x = j, ‖Φ.term i‖ ≤ J) {N : ℕ} (hN : 0 < N) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ Q : ℕ → Matrix (Config X) (Config X) ℂ,
      (∀ k, Q k ∈ supportedOperators X (betweenRegion pos k (k + N + 2))) ∧
      ∀ n : ℕ, ∃ D : Matrix (Config X) (Config X) ℂ,
        ‖D‖ ≤ (1 + cutBound J ^ 3 * cutTail J θ * θ ^ N) ^ n - 1 ∧
        ((List.range n).map Q).prod * halfExp (Φ.fromHam pos n) =
          (1 + D) * halfExp Φ.hamiltonian := by
  have hJ0 : 0 ≤ J := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hJ 0)
  have hu1 := one_le_cutBound hJ0
  have hκ := cutTail_nonneg hJ0 θ
  have hE (k : ℕ) := conjTranspose_halfExp (isHermitian_fromHam (pos := pos) hΦ k)
  have hB (k m : ℕ) : halfExp (Φ.betweenHam pos k m) ∈
    supportedOperators X (betweenRegion pos k m) := halfExp_mem (betweenHam_mem _ _)
  have hc (k m : ℕ) := commute_halfExp_between_from (Φ := Φ) (pos := pos) (k := k) (m := m)
  -- the cuts at consecutive positions, with their local approximations
  have h1 (k : ℕ) := exists_cut (Φ := Φ) hS hJ (Nat.le_succ k)
  choose U U' hEU hUU hUn hUn' hUm hW using h1
  choose W W' hWm _ _ _ hUW using fun k ↦ hW k N hN
  -- the cuts of the whole Hamiltonian
  have h2 (m : ℕ) := exists_cut (Φ := Φ) hS hJ (Nat.zero_le m)
  choose T T' hET hTT hTn hTn' _ _ using h2
  set u := cutBound J
  set a := u ^ 3 * cutTail J θ * θ ^ N
  have ha : 0 ≤ a := by positivity
  let P : ℕ → Matrix (Config X) (Config X) ℂ := fun k ↦ halfExp (Φ.betweenHam pos k (k + 1)) * W k
  have hP (k : ℕ) : P k ∈ supportedOperators X (betweenRegion pos k (k + N + 2)) :=
    mul_mem (supportedOperators_mono (betweenRegion_mono (by omega)) (hB k (k + 1)))
      (supportedOperators_mono (fun v hv ↦ by
        have h3 := mem_fromRegion.1 (mem_inter.1 hv).1
        have h4 := mem_betweenRegion.1 (mem_inter.1 hv).2
        exact mem_betweenRegion.2 (by omega)) (hWm k))
  let R : ℕ → Matrix (Config X) (Config X) ℂ := fun n ↦ n.rec 1 fun k M ↦ P k * M
  -- the induction from the right end of the product
  have key (n : ℕ) : ∃ D : Matrix (Config X) (Config X) ℂ, ‖D‖ ≤ (1 + a) ^ n - 1 ∧
      halfExp (Φ.fromHam pos n) * R n = halfExp (Φ.fromHam pos 0) * (1 + D) := by
    induction n with
    | zero => exact ⟨0, by simp, by simp [R]⟩
    | succ k ih =>
      obtain ⟨D, hD, hDe⟩ := ih
      set e := U' k * (W k - U k)
      have he : ‖e‖ ≤ u * (cutTail J θ * θ ^ N) := by
        refine (norm_mul_le _ _).trans ?_
        rw [norm_sub_rev]
        exact mul_le_mul (hUn' k) (hUW k θ hθ hθ1) (norm_nonneg _) (by positivity)
      have hWe : W k = U k * (1 + e) := by
        rw [mul_add, mul_one, ← mul_assoc, hUU, one_mul, add_sub_cancel]
      -- the error commutes with the exponential before the cut
      have hUc : Commute (U k) (halfExp (Φ.betweenHam pos 0 k)) :=
        commute_of_mem_supportedOperators_of_disjoint (hUm k) (hB 0 k)
          (disjoint_betweenRegion_fromRegion _ _ _).symm
      have hWc : Commute (W k) (halfExp (Φ.betweenHam pos 0 k)) :=
        commute_of_mem_supportedOperators_of_disjoint
          (supportedOperators_mono inter_subset_left (hWm k)) (hB 0 k)
          (disjoint_betweenRegion_fromRegion _ _ _).symm
      have hUU' : U' k * U k = 1 := mul_eq_one_comm.1 (hUU k)
      have hU'c : Commute (U' k) (halfExp (Φ.betweenHam pos 0 k)) := by
        set B := halfExp (Φ.betweenHam pos 0 k)
        calc U' k * B = U' k * (B * U k) * U' k := by
              rw [mul_assoc, mul_assoc B, hUU, mul_one]
          _ = U' k * U k * B * U' k := by rw [← hUc.eq]; simp only [mul_assoc]
          _ = B * U' k := by rw [hUU', one_mul]
      have hec : Commute e (halfExp (Φ.betweenHam pos 0 k)) := hU'c.mul_left (hWc.sub_left hUc)
      set e' := T' k * e * T k
      have he' : ‖e'‖ ≤ a := by
        calc ‖e'‖ ≤ ‖T' k‖ * ‖e‖ * ‖T k‖ :=
              (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
          _ ≤ u * (u * (cutTail J θ * θ ^ N)) * u := by
              gcongr
              exacts [hTn' k, hTn k]
          _ = a := by ring
      have hee : halfExp (Φ.fromHam pos k) * e * R k =
          halfExp (Φ.fromHam pos 0) * (e' * (1 + D)) := by
        have hcE := hc 0 k
        have hi := exp_mul_halfExp (Φ.fromHam pos k)
        rw [hET k] at hDe ⊢
        set B := halfExp (Φ.betweenHam pos 0 k)
        set E := halfExp (Φ.fromHam pos k)
        have hR : R k = B * T k * (1 + D) := by
          rw [← one_mul (R k), ← hi, mul_assoc, hDe, hcE.eq]
          simp only [← mul_assoc]
          rw [hi, one_mul]
        calc E * e * R k = E * (e * B) * T k * (1 + D) := by
              rw [hR]
              simp only [mul_assoc]
          _ = E * B * e * T k * (1 + D) := by
              rw [hec.eq]
              simp only [mul_assoc]
          _ = B * E * (T k * T' k) * e * T k * (1 + D) := by rw [hTT, mul_one, hcE.eq]
          _ = _ := by simp only [e', mul_assoc]
      refine ⟨e' + D + e' * D, ?_, ?_⟩
      · have hpow : 0 ≤ (1 + a) ^ k - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
        calc _ ≤ ‖e'‖ + ‖D‖ + ‖e'‖ * ‖D‖ :=
              norm_add₃_le.trans (by gcongr; exact norm_mul_le _ _)
          _ ≤ a + ((1 + a) ^ k - 1) + a * ((1 + a) ^ k - 1) := by gcongr
          _ = _ := by ring
      · change halfExp (Φ.fromHam pos (k + 1)) * (P k * R k) = _
        have h3 : halfExp (Φ.fromHam pos (k + 1)) * P k = halfExp (Φ.fromHam pos k) * (1 + e) := by
          change _ * (_ * W k) = _
          rw [hWe, hEU k, (hc k (k + 1)).eq]
          simp only [mul_assoc]
        rw [← mul_assoc, h3, mul_add, mul_one, add_mul, hDe, hee]
        noncomm_ring
  refine ⟨fun k ↦ (P k)ᴴ, fun k ↦ star_mem (hP k), fun n ↦ ?_⟩
  obtain ⟨D, hD, hDe⟩ := key n
  refine ⟨Dᴴ, by rwa [l2_opNorm_conjTranspose], ?_⟩
  have hR (n : ℕ) : ((List.range n).map fun k ↦ (P k)ᴴ).prod = (R n)ᴴ := by
    induction n with
    | zero => simp [R]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp [R]
  have h3 := congrArg conjTranspose hDe
  rwa [conjTranspose_mul, conjTranspose_mul, hE, hE, ← hR, fromHam_zero, conjTranspose_add,
    conjTranspose_one] at h3

/-- Multiplying a density matrix by `D` gives a matrix of trace norm at most `‖D‖`. -/
private theorem traceNorm_mul_le_norm {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) (D : Matrix n n ℂ) : traceNorm (D * ρ) ≤ ‖D‖ := by
  obtain ⟨U, hU, h⟩ := exists_unitary_norm_trace_mul_eq_traceNorm (D * ρ)
  rw [← h, ← mul_assoc, trace_mul_comm]
  refine (hρ.norm_trace_mul_le _).trans ?_
  rw [h1, Complex.one_re, one_mul]
  refine (norm_mul_le _ _).trans ?_
  rcases isEmpty_or_nonempty n with h0 | h0
  · simp [Subsingleton.elim U 0]
  · rw [CStarRing.norm_of_mem_unitary hU, one_mul]

/-- **The Gibbs state of a chain is an ordered product of local operators.** For all `β`, `J` and
`r` there is a constant `C` such that the following holds for every length `L ≥ 1`. Let an
interaction on a chain of `L` sites have Hermitian terms of range `r` whose norms, at every site,
sum to at most `J`, let `ρ` be its Gibbs state at inverse temperature `β`, and let `0 < ε ≤ 1`.
There are a length `w ≤ C (1 + log (L/ε))` and operators `V_j`, with `V_j` supported on the sites
`[j r', j r' + w)` for `r' = max r 1`, such that `V₀ V₁ ⋯ V_{L-1} = (1 + D) ρ` with `‖D‖ ≤ ε`. In
particular `‖V₀ V₁ ⋯ V_{L-1} - ρ‖₁ ≤ ε`. The product need not be Hermitian. The local dimensions
are arbitrary.

Hastings, arXiv:cond-mat/0508554, approximates thermal states by products of local operators. This
statement, for chains, and its proof are not taken from there. -/
theorem exists_ordered_product_gibbsState (β : ℝ) {J : ℝ} (hJ0 : 0 ≤ J) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ} {Y : Fin L → Type*} [∀ x, Fintype (Y x)] [∀ x, DecidableEq (Y x)]
        {κ : Type*} [Fintype κ] {T : κ → Finset (Fin L)} (Ψ : Interaction Y T), 0 < L →
        (∀ k, (Ψ.term k).IsHermitian) →
        (∀ k, ∀ x ∈ T k, ∀ y ∈ T k, y.val ≤ x.val + r) →
        (∀ x, ∑ k with x ∈ T k, ‖Ψ.term k‖ ≤ J) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ w : ℕ, (w : ℝ) ≤ C * (1 + Real.log (L / ε)) ∧
          ∃ Q : ℕ → Matrix (Config Y) (Config Y) ℂ,
            (∀ j, Q j ∈ supportedOperators Y (interval L (j * max r 1) (j * max r 1 + w))) ∧
            (∃ D : Matrix (Config Y) (Config Y) ℂ, ‖D‖ ≤ ε ∧
              ((List.range L).map Q).prod = (1 + D) * gibbsState β Ψ.hamiltonian) ∧
            traceNorm (((List.range L).map Q).prod - gibbsState β Ψ.hamiltonian) ≤ ε := by
  classical
  set r' := max r 1
  have hr' : 0 < r' := by omega
  set J' := |2 * β| * (r' * J)
  have hJ' : 0 ≤ J' := by positivity
  set A := cutBound J' ^ 3 * cutTail J' (Real.exp (-1)) + 1
  have hA0 : 0 ≤ cutBound J' ^ 3 * cutTail J' (Real.exp (-1)) := by
    have h1 := one_le_cutBound hJ'
    have h2 := cutTail_nonneg hJ' (Real.exp (-1))
    positivity
  have hA : 1 ≤ A := by linarith
  have hlogA : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have hr'' : (0 : ℝ) < r' := Nat.cast_pos.2 hr'
  refine ⟨r' * (Real.log (2 * A) + 4), by positivity, ?_⟩
  intro L Y _ _ κ _ T Ψ hL hΨ hT hJ ε hε hε1
  have hL' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hLε : 1 ≤ L / ε := (one_le_div hε).2 (hε1.trans hL')
  have hlog : 0 ≤ Real.log (L / ε) := Real.log_nonneg hLε
  -- the length of the intervals
  set N := ⌈Real.log (2 * A * (L / ε))⌉₊ + 1
  have hlogs : Real.log (2 * A * (L / ε)) = Real.log (2 * A) + Real.log (L / ε) :=
    Real.log_mul (by positivity) (by positivity)
  have hN1 : (N : ℝ) ≤ Real.log (2 * A) + Real.log (L / ε) + 2 := by
    have h1 := Nat.ceil_lt_add_one (hlogs ▸ add_nonneg hlogA hlog)
    push_cast [N]
    linarith
  have hN2 : L * (A * Real.exp (-1) ^ N) ≤ ε / 2 := by
    have h1 : Real.log (2 * A * (L / ε)) ≤ N :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_succ _))
    have h2 : Real.exp (-1) ^ N ≤ (2 * A * (L / ε))⁻¹ := by
      rw [← Real.exp_natCast_mul, mul_neg_one, Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      rwa [← Real.log_le_iff_le_exp (by positivity)]
    calc L * (A * Real.exp (-1) ^ N) ≤ L * (A * (2 * A * (L / ε))⁻¹) := by gcongr
      _ = ε / 2 := by field_simp
  refine ⟨(N + 2) * r', ?_, ?_⟩
  · push_cast
    calc ((N : ℝ) + 2) * r' ≤ (Real.log (2 * A) + Real.log (L / ε) + 4) * r' :=
          mul_le_mul_of_nonneg_right (by linarith) hr''.le
      _ ≤ (Real.log (2 * A) + 4) * (1 + Real.log (L / ε)) * r' := by
          gcongr
          nlinarith [mul_nonneg hlogA hlog]
      _ = _ := by ring
  rcases isEmpty_or_nonempty (Config Y) with h0 | h0
  · refine ⟨fun _ ↦ 1, fun _ ↦ one_mem _, ⟨0, by simpa using hε.le, Subsingleton.elim _ _⟩, ?_⟩
    rw [Subsingleton.elim (_ - _) (0 : Matrix (Config Y) (Config Y) ℂ), traceNorm_zero]
    exact hε.le
  have hH := Ψ.isHermitian_hamiltonian hΨ
  let pos : Fin L → ℕ := fun x ↦ x.val / r'
  obtain ⟨Q, hQ, hprod⟩ := exists_ordered_product_halfExp (Φ := (2 * β) • Ψ) (pos := pos) (J := J')
    (fun k ↦ isHermitian_smul_term _ (hΨ k))
    (fun k x hx y hy ↦ div_le_div_add_one hr' ((hT k y hy x hx).trans (by omega)))
    (fun j ↦ by convert Ψ.sum_norm_smul_block_le hr' (2 * β) hJ0 hJ j)
    (N := N) (by omega) (Real.exp_pos (-1)) (Real.exp_le_one_iff.2 (by norm_num))
  obtain ⟨D, hD, hDe⟩ := hprod L
  have hDε : ‖D‖ ≤ ε := by
    refine hD.trans ?_
    set a := cutBound J' ^ 3 * cutTail J' (Real.exp (-1)) * Real.exp (-1) ^ N
    have ha0 : 0 ≤ a := by positivity
    have ha : L * a ≤ ε / 2 := by
      refine le_trans ?_ hN2
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h1 : (1 + a) ^ L ≤ Real.exp (L * a) := by
      rw [Real.exp_natCast_mul]
      gcongr
      linarith [Real.add_one_le_exp a]
    have h2 : |L * a| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_le h2)).2
    rw [abs_of_nonneg (by positivity : 0 ≤ L * a)] at h3
    linarith
  have hhalf : halfExp ((2 * β) • Ψ).hamiltonian = NormedSpace.exp (-β • Ψ.hamiltonian) := by
    rw [hamiltonian_smul, halfExp, ← Complex.coe_smul, smul_smul, neg_smul, ← Complex.coe_smul β]
    congr 3
    push_cast
    ring
  -- the exponential beyond the end of the chain and the normalization go into the last factor
  set E := halfExp (((2 * β) • Ψ).fromHam pos L)
  have hE : E ∈ supportedOperators Y ∅ := by
    have h1 : E ∈ supportedOperators Y (fromRegion pos L) := halfExp_mem (fromHam_mem L)
    refine supportedOperators_mono (fun x hx ↦ ?_) h1
    have h2 : x.val / r' ≤ x.val := Nat.div_le_self _ _
    have h3 : L ≤ pos x := mem_fromRegion.1 hx
    change L ≤ x.val / r' at h3
    omega
  set z : ℝ := (NormedSpace.exp (-β • Ψ.hamiltonian)).trace.re⁻¹
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  let Q' : ℕ → Matrix (Config Y) (Config Y) ℂ := Function.update Q m (Q m * ((z : ℂ) • E))
  have hQ' : ((List.range (m + 1)).map Q').prod = (1 + D) * gibbsState β Ψ.hamiltonian := by
    have h1 : (List.range m).map Q' = (List.range m).map Q :=
      List.map_congr_left fun j hj ↦
        Function.update_of_ne (List.mem_range.1 hj).ne _ _
    rw [List.range_succ, List.map_append, List.prod_append, h1]
    rw [List.range_succ, List.map_append, List.prod_append, hhalf] at hDe
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hDe ⊢
    simp only [Q', Function.update_self]
    rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, hDe, Complex.coe_smul, gibbsState,
      mul_smul_comm]
  refine ⟨Q', fun j ↦ ?_, ⟨D, hDε, hQ'⟩, ?_⟩
  · have h1 : Q' j ∈ supportedOperators Y (betweenRegion pos j (j + N + 2)) := by
      by_cases hj : j = m
      · subst hj
        simp only [Q', Function.update_self]
        exact mul_mem (hQ j) (supportedOperators_mono (empty_subset _)
          (Subalgebra.smul_mem (supportedOperators Y ∅).toSubalgebra hE _))
      · simp only [Q', Function.update_of_ne hj]
        exact hQ j
    refine supportedOperators_mono (fun x hx ↦ ?_) h1
    obtain ⟨h2, h3⟩ := mem_betweenRegion.1 hx
    have h4 : j * r' ≤ x.val := (Nat.le_div_iff_mul_le hr').1 h2
    have h5 : x.val < (j + N + 2) * r' := (Nat.div_lt_iff_lt_mul hr').1 h3
    exact mem_interval.2 ⟨h4, h5.trans_eq (by ring)⟩
  · rw [hQ', add_mul, one_mul, add_sub_cancel_left]
    exact (traceNorm_mul_le_norm (gibbsState_posSemidef β hH) (gibbsState_trace β hH) D).trans hDε

end ManyBody.Interaction
