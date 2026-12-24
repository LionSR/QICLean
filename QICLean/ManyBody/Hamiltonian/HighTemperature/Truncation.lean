/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.ConnectedSetCount
public import QICLean.ManyBody.Hamiltonian.HighTemperature.ParentTerm
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Local approximation of the high-temperature parent terms

Ge, Molnár and Cirac, arXiv:1508.00570v2, Supplemental Material, Theorem `thm:clusterLogLocal`.
Let `Δ` bound the degrees of the overlap graph of the supports of the terms `h_λ` and of the
projections `P_μ`, and let `y = Δ² (e^{4t} - 1) < 1`. At most `Δ^{2m}` sets `Ω` of `m` terms are
connected together with `μ`, so the clusters of at least `r` terms contribute at most
`y^r / (1 - y)` to `G_μ`. Truncation at `r = O(log N)` gives a Hamiltonian with polynomially many
terms, each supported on at most `r` interaction supports, and an error `N^{-a}` for any given `a`.

The source also states that the truncated terms can be computed in polynomial time; the present
file bounds the number and the supports of the terms and does not model their computation.

## Main results

* `ManyBody.HighTemperature.card_connected_cluster_le`
* `ManyBody.HighTemperature.norm_parentTerm_sub_truncatedTerm_le` — eq. `eq:clustertrunc_error`.
* `ManyBody.HighTemperature.exists_log_local_approximation` — Theorem `thm:clusterLogLocal`.
-/

@[expose] public section

open Matrix Finset ClusterExpansion SimpleGraph
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody.HighTemperature

variable {V κ M : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {T : κ → Finset V} {B : M → Finset V}
  [Fintype κ] [DecidableEq κ] [Fintype M] [DecidableEq M]
  (Φ : Interaction X T) (P : Interaction X B) (t : ℝ)

/-- The parent term `G_μ = e^{tH} P_μ e^{-2tH} P_μ e^{tH}`, arXiv:1508.00570v2, eq. `eq:Gnl`. -/
noncomputable abbrev parentTerm (μ : M) : Matrix (Config X) (Config X) ℂ :=
  partialTerm Φ P t μ univ

/-- The parent Hamiltonian `G^{nl} = ∑_μ G_μ`, arXiv:1508.00570v2, eq. `eq:Gnl`. -/
noncomputable def parentHamiltonian : Matrix (Config X) (Config X) ℂ :=
  ∑ μ, parentTerm Φ P t μ

/-- The parent term with the clusters of fewer than `r` terms. -/
noncomputable def truncatedTerm (r : ℕ) (μ : M) : Matrix (Config X) (Config X) ℂ :=
  ∑ Ω : Finset κ with #Ω < r, mobius (partialTerm Φ P t μ) Ω

/-- The truncated parent Hamiltonian `G^r`. -/
noncomputable def truncatedHamiltonian (r : ℕ) : Matrix (Config X) (Config X) ℂ :=
  ∑ μ, truncatedTerm Φ P t r μ

omit [Fintype κ] [Fintype M] in
theorem card_cluster (μ : M) (Ω : Finset κ) : #(cluster μ Ω) = #Ω + 1 := by
  rw [cluster, card_insert_of_notMem (by simp), card_map]

omit [Fintype κ] [Fintype M] in
theorem cluster_injective (μ : M) : Function.Injective (cluster (κ := κ) μ) := by
  intro Ω Ω' h
  ext k
  have := Finset.ext_iff.mp h (.inl k)
  simpa [cluster] using this

omit [Fintype V] in
/-- At most `Δ^{2m}` sets of `m` terms are connected together with `μ`. -/
theorem card_connected_cluster_le {Δ : ℕ} (hΔ : ∀ v, (graph T B).degree v ≤ Δ) (μ : M) (m : ℕ) :
    #{Ω : Finset κ | #Ω = m ∧ ((graph T B).induce (cluster μ Ω : Set (κ ⊕ M))).Connected} ≤
      (Δ ^ 2) ^ m := by
  classical
  have h := card_connected_induce_mem_le (graph T B) hΔ (.inr μ) (m + 1)
  rw [Nat.add_sub_cancel, pow_mul] at h
  refine le_trans (card_le_card_of_injOn (cluster μ) (fun Ω hΩ ↦ ?_)
    (cluster_injective μ).injOn) h
  obtain ⟨h1, h2⟩ := (mem_filter.mp hΩ).2
  exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _,
    by rw [card_cluster, h1], h2⟩)

/-- The pairs of a projection `P_μ` and a set `Ω` of fewer than `r` terms which is connected
together with `μ`. -/
noncomputable def clusters (T : κ → Finset V) (B : M → Finset V) (r : ℕ) :
    Finset (M × Finset κ) :=
  open Classical in
  univ.filter fun z ↦ #z.2 < r ∧ ((graph T B).induce (cluster z.1 z.2 : Set (κ ⊕ M))).Connected

omit [Fintype V] in
theorem mem_clusters {r : ℕ} {z : M × Finset κ} : z ∈ clusters T B r ↔
    #z.2 < r ∧ ((graph T B).induce (cluster z.1 z.2 : Set (κ ⊕ M))).Connected := by
  simp [clusters]

omit [Fintype V] in
/-- The number of connected clusters of fewer than `r` terms. -/
theorem card_clusters_le {Δ : ℕ} (hΔ : ∀ v, (graph T B).degree v ≤ Δ) (r : ℕ) :
    #(clusters T B r) ≤ Fintype.card M * ∑ m ∈ range r, (Δ ^ 2) ^ m := by
  classical
  have h2 : clusters T B r ⊆ univ.biUnion fun μ : M ↦ (range r).biUnion fun m ↦
      ({Ω : Finset κ | #Ω = m ∧ ((graph T B).induce (cluster μ Ω : Set (κ ⊕ M))).Connected} :
        Finset (Finset κ)).map (Function.Embedding.sectR μ _) := by
    intro z hz
    obtain ⟨h3, h4⟩ := mem_clusters.mp hz
    simp only [mem_biUnion, mem_univ, true_and, mem_range, mem_map, mem_filter]
    exact ⟨z.1, #z.2, h3, z.2, ⟨rfl, h4⟩, rfl⟩
  calc _ ≤ ∑ _μ : M, ∑ m ∈ range r, (Δ ^ 2) ^ m := by
        refine (card_le_card h2).trans (card_biUnion_le.trans (sum_le_sum fun μ _ ↦
          card_biUnion_le.trans (sum_le_sum fun m _ ↦ ?_)))
        rw [card_map]
        exact card_connected_cluster_le hΔ μ m
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

/-- The truncated parent Hamiltonian is the sum over the connected clusters. -/
theorem sum_clusters (r : ℕ) :
    ∑ z ∈ clusters T B r, mobius (partialTerm Φ P t z.1) z.2 = truncatedHamiltonian Φ P t r := by
  classical
  have h2 : ∑ z ∈ clusters T B r, mobius (partialTerm Φ P t z.1) z.2 =
      ∑ z : M × Finset κ with #z.2 < r, mobius (partialTerm Φ P t z.1) z.2 := by
    refine sum_subset (fun z hz ↦ mem_filter.mpr ⟨mem_univ _, (mem_clusters.mp hz).1⟩)
      fun z hz hz' ↦ mobius_partialTerm_eq_zero Φ P t z.1 z.2 fun hc ↦ hz' ?_
    exact mem_clusters.mpr ⟨(mem_filter.mp hz).2, hc⟩
  rw [h2, truncatedHamiltonian, sum_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun μ _ ↦ by rw [truncatedTerm, sum_filter]

section Bounds

variable {Φ P t} (hΦ : ∀ k, ‖Φ.term k‖ ≤ 1) (hP : ∀ μ, ‖P.term μ‖ ≤ 1) (ht : 0 ≤ t)
  {Δ : ℕ} (hΔ : ∀ v, (graph T B).degree v ≤ Δ)
  (hy : (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1) < 1)

include hΦ hP ht hΔ hy

/-- The total norm of the clusters of at least `r` terms, arXiv:1508.00570v2, eq.
`eq:clustertrunc_error`. -/
theorem sum_norm_mobius_partialTerm_le (μ : M) (r : ℕ) :
    ∑ Ω : Finset κ with r ≤ #Ω, ‖mobius (partialTerm Φ P t μ) Ω‖ ≤
      ((Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1)) ^ r /
        (1 - (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1)) := by
  classical
  set x := Real.exp (4 * t) - 1
  have hx : 0 ≤ x := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  set y := (Δ : ℝ) ^ 2 * x
  have hy0 : 0 ≤ y := by positivity
  have hsize : ∀ m, ∑ Ω : Finset κ with #Ω = m, ‖mobius (partialTerm Φ P t μ) Ω‖ ≤ y ^ m := by
    intro m
    have h1 : ∑ Ω : Finset κ with #Ω = m, ‖mobius (partialTerm Φ P t μ) Ω‖ =
        ∑ Ω : Finset κ with #Ω = m ∧
          ((graph T B).induce (cluster μ Ω : Set (κ ⊕ M))).Connected,
            ‖mobius (partialTerm Φ P t μ) Ω‖ := by
      refine (sum_subset (fun Ω hΩ ↦ ?_) fun Ω hΩ hΩ' ↦ ?_).symm
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΩ).2.1⟩
      · rw [mobius_partialTerm_eq_zero Φ P t μ Ω fun hc ↦ hΩ' (mem_filter.mpr
          ⟨mem_univ _, (mem_filter.mp hΩ).2, hc⟩), norm_zero]
    rw [h1]
    calc _ ≤ ∑ Ω : Finset κ with #Ω = m ∧
          ((graph T B).induce (cluster μ Ω : Set (κ ⊕ M))).Connected, x ^ m := by
          refine sum_le_sum fun Ω hΩ ↦ ?_
          rw [← (mem_filter.mp hΩ).2.1]
          exact norm_mobius_partialTerm_le Φ P hΦ hP ht μ Ω
      _ ≤ ((Δ : ℝ) ^ 2) ^ m * x ^ m := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast card_connected_cluster_le hΔ μ m
      _ = y ^ m := (mul_pow _ _ _).symm
  calc ∑ Ω : Finset κ with r ≤ #Ω, ‖mobius (partialTerm Φ P t μ) Ω‖
      = ∑ m ∈ Ico r (Fintype.card κ + 1), ∑ Ω : Finset κ with #Ω = m,
          ‖mobius (partialTerm Φ P t μ) Ω‖ := by
        rw [← sum_fiberwise_of_maps_to (g := fun Ω : Finset κ ↦ #Ω)
          (t := Ico r (Fintype.card κ + 1)) fun Ω hΩ ↦ mem_Ico.mpr
            ⟨(mem_filter.mp hΩ).2, Nat.lt_succ_of_le (card_le_univ Ω)⟩]
        refine sum_congr rfl fun m hm ↦ sum_congr ?_ fun _ _ ↦ rfl
        ext Ω
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (mem_Ico.mp hm).1, h⟩⟩
    _ ≤ ∑ m ∈ Ico r (Fintype.card κ + 1), y ^ m := sum_le_sum fun m _ ↦ hsize m
    _ ≤ y ^ r / (1 - y) := geom_sum_Ico_le_of_lt_one hy0 hy

/-- **The error of the truncation**, arXiv:1508.00570v2, eq. `eq:clustertrunc_error`. -/
theorem norm_parentTerm_sub_truncatedTerm_le (μ : M) (r : ℕ) :
    ‖parentTerm Φ P t μ - truncatedTerm Φ P t r μ‖ ≤
      ((Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1)) ^ r /
        (1 - (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1)) := by
  classical
  have h1 : parentTerm Φ P t μ - truncatedTerm Φ P t r μ =
      ∑ Ω : Finset κ with r ≤ #Ω, mobius (partialTerm Φ P t μ) Ω := by
    rw [parentTerm, ← sum_mobius_partialTerm, powerset_univ, truncatedTerm,
      ← sum_filter_add_sum_filter_not univ fun Ω : Finset κ ↦ #Ω < r, add_sub_cancel_left]
    simp only [not_lt]
  rw [h1]
  exact (norm_sum_le _ _).trans (sum_norm_mobius_partialTerm_le hΦ hP ht hΔ hy μ r)

/-- The parent terms have norm `O(1)`. -/
theorem norm_parentTerm_le (μ : M) :
    ‖parentTerm Φ P t μ‖ ≤ 1 / (1 - (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1)) := by
  have h := norm_parentTerm_sub_truncatedTerm_le hΦ hP ht hΔ hy μ 0
  simpa [truncatedTerm] using h

/-- The parent Hamiltonian has norm `O(N)`. -/
theorem norm_parentHamiltonian_le :
    ‖parentHamiltonian Φ P t‖ ≤
      Fintype.card M * (1 / (1 - (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1))) := by
  refine (norm_sum_le_of_le _ fun μ _ ↦ norm_parentTerm_le hΦ hP ht hΔ hy μ).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

theorem norm_parentHamiltonian_sub_truncated_le (r : ℕ) :
    ‖parentHamiltonian Φ P t - truncatedHamiltonian Φ P t r‖ ≤
      Fintype.card M * (((Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1)) ^ r /
        (1 - (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1))) := by
  rw [parentHamiltonian, truncatedHamiltonian, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun μ _ ↦
    norm_parentTerm_sub_truncatedTerm_le hΦ hP ht hΔ hy μ r).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

end Bounds

/-- **Local approximation at high temperature**, arXiv:1508.00570v2, Supplemental Material,
Theorem `thm:clusterLogLocal`. Let `Δ² (e^{4t} - 1) ≤ 1/2` and let there be `N ≥ 1` projections.
For every `a` there is a sum of at most `C N^p` terms, each supported on the union of the support of
one projection and fewer than `r = O(log N)` interaction supports, within `N^{-a}` of the parent
Hamiltonian. The constants depend only on `Δ` and `a`. -/
theorem exists_log_local_approximation (Δ a : ℕ) : ∃ C p : ℕ,
    ∀ {V κ M : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
      [∀ v, DecidableEq (X v)] {T : κ → Finset V} {B : M → Finset V}
      [Fintype κ] [DecidableEq κ] [Fintype M] [DecidableEq M] [Nonempty M]
      (Φ : Interaction X T) (P : Interaction X B) {t : ℝ}
      (_ : ∀ k, ‖Φ.term k‖ ≤ 1) (_ : ∀ μ, ‖P.term μ‖ ≤ 1) (_ : 0 ≤ t)
      (_ : ∀ v, (graph T B).degree v ≤ Δ)
      (_ : (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1) ≤ 1 / 2),
      ∃ (Z : Finset (M × Finset κ)) (g : M × Finset κ → Matrix (Config X) (Config X) ℂ),
        #Z ≤ C * Fintype.card M ^ p ∧
        (∀ z ∈ Z, #z.2 ≤ (a + 1) * Nat.clog 2 (Fintype.card M) ∧
          g z ∈ supportedOperators X (B z.1 ∪ z.2.biUnion T)) ∧
        ‖parentHamiltonian Φ P t - ∑ z ∈ Z, g z‖ ≤ ((Fintype.card M : ℝ) ^ a)⁻¹ := by
  classical
  set j := Nat.clog 2 (Δ ^ 2 + 1)
  refine ⟨(a + 2) * (2 ^ j * 2 ^ (j * (a + 1))), 1 + (1 + j * (a + 1)), ?_⟩
  intro V κ M _ _ X _ _ T B _ _ _ _ _ Φ P t hΦ hP ht hΔ hy
  set N := Fintype.card M
  have hN : 1 ≤ N := Fintype.card_pos
  set l := Nat.clog 2 N
  have hl1 : N ≤ 2 ^ l := Nat.le_pow_clog one_lt_two N
  have hl2 : 2 ^ l ≤ 2 * N := by
    rcases hN.eq_or_lt with h | h
    · simp [l, ← h]
    · have h1 := Nat.pow_pred_clog_lt_self 2 h
      have h2 : 0 < l := Nat.clog_pos one_lt_two h
      obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
      have h3 : (Nat.clog 2 N).pred = l' := by change l.pred = l'; rw [hl']; rfl
      rw [h3] at h1
      rw [hl', pow_succ]; omega
  have hlN : l ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  set r := (a + 1) * l + 1 with hr
  set Z := clusters T B r
  refine ⟨Z, fun z ↦ mobius (partialTerm Φ P t z.1) z.2, ?_, fun z hz ↦ ⟨?_, ?_⟩, ?_⟩
  · -- the number of terms
    have h1 : #Z ≤ ∑ _μ : M, ∑ m ∈ range r, (Δ ^ 2) ^ m :=
      (card_clusters_le hΔ r).trans_eq (by rw [sum_const, card_univ, smul_eq_mul])
    have h3 : ∀ m ∈ range r, (Δ ^ 2) ^ m ≤ (2 ^ j) ^ ((a + 1) * l) := by
      intro m hm
      have h4 : Δ ^ 2 ≤ 2 ^ j := (Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)
      exact (Nat.pow_le_pow_left h4 m).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.lt_succ_iff.mp (mem_range.mp hm)))
    have h5 : (2 ^ j) ^ ((a + 1) * l) ≤ (2 * N) ^ (j * (a + 1)) := by
      calc (2 ^ j) ^ ((a + 1) * l) = (2 ^ l) ^ (j * (a + 1)) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ _ := Nat.pow_le_pow_left hl2 _
    calc #Z ≤ ∑ _μ : M, ∑ _m ∈ range r, (2 * N) ^ (j * (a + 1)) :=
          h1.trans (sum_le_sum fun μ _ ↦ sum_le_sum fun m hm ↦ (h3 m hm).trans h5)
      _ = N * (r * (2 * N) ^ (j * (a + 1))) := by simp [N]
      _ ≤ N * (((a + 2) * N) * (2 ^ (j * (a + 1)) * N ^ (j * (a + 1)))) := by
          rw [mul_pow]
          gcongr
          calc r ≤ (a + 1) * N + N := by rw [hr]; gcongr
            _ = _ := by ring
      _ ≤ N * (((a + 2) * N) * ((2 ^ j * 2 ^ (j * (a + 1))) * N ^ (j * (a + 1)))) := by
          gcongr
          exact Nat.le_mul_of_pos_left _ (by positivity)
      _ = _ := by ring
  · exact Nat.lt_succ_iff.mp (mem_clusters.mp hz).1
  · exact mobius_partialTerm_mem Φ P t z.1 z.2
  · -- the error
    rw [sum_clusters]
    refine (norm_parentHamiltonian_sub_truncated_le hΦ hP ht hΔ (by linarith) r).trans ?_
    set y := (Δ : ℝ) ^ 2 * (Real.exp (4 * t) - 1)
    have hy0 : 0 ≤ y := mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h3 : y ^ r / (1 - y) ≤ ((N : ℝ) ^ (a + 1))⁻¹ := by
      calc y ^ r / (1 - y) ≤ (1 / 2) ^ r / (1 / 2) := by gcongr; linarith
        _ = (((2 : ℝ) ^ l) ^ (a + 1))⁻¹ := by
            rw [hr, pow_succ, mul_div_assoc, div_self (by norm_num), mul_one, one_div, inv_pow,
              ← pow_mul, mul_comm]
        _ ≤ _ := by gcongr; exact_mod_cast hl1
    calc (N : ℝ) * (y ^ r / (1 - y)) ≤ N * ((N : ℝ) ^ (a + 1))⁻¹ := by gcongr
      _ = _ := by rw [pow_succ]; field_simp

end ManyBody.HighTemperature
