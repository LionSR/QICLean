/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.Analysis.Exponential.HermitianProductFormula
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Sites.Product.ProductForm
public import QICLean.ManyBody.Sites.PairSwap
public import QICLean.ManyBody.Sites.Cut
public import QICLean.ManyBody.Sites.ReplicaSwap

/-!
# The doubled interaction conjugated by the exchange of two copies

For an interaction `Φ` on the sites `V`, conjugate the doubled interaction `(hᵢ ⊗ 1 + 1 ⊗ hᵢ)ᵢ`
by the exchange `F_D = ManyBody.pairSwapOp D` of the two copies on a region `D`, and relabel the
result along a bijection `e` of the sites and bijections `f v` of the paired basis labels, for
instance `finProdFinEquiv : Fin q × Fin q ≃ Fin (q * q)`. Its Hamiltonian is `F_D K F_D*` in the
relabelled basis, for the doubled Hamiltonian `K = H ⊗ 1 + 1 ⊗ H` of `Φ`.

This is TNLean's `TNLean.Lattice.hamiltonian_relabel_conj_pairSwapOp_doubled`
(`Lattice/RegionalSwapSupport`, at commit `707a50e56c`), stated for any relabelling; there the
sites are relabelled by the identity and the paired labels along `finProdFinEquiv`.

## Main results

* `ManyBody.Interaction.hamiltonian_relabel_conj_pairSwapOp_doubled`.
* `ManyBody.Interaction.pairSwapOp_conj_doubled_hamiltonian_sub_eq_sum_crossing` — only the
  supports crossing `D` contribute to `F_D K F_D* - K`.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*, September 24,
  2026, `02-information.tex`, lines 416–424.

Also includes the merged declarations for: Product formulas for an interaction.
-/

@[expose] public section

section SwappedDoubledInteractionSection

open Matrix

namespace ManyBody

namespace Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
  {V' : Type*} [Fintype V'] [DecidableEq V'] {X' : V' → Type*} [∀ v, Fintype (X' v)]
  [∀ v, DecidableEq (X' v)]

/-- **The swapped doubled Hamiltonian.** Conjugate the doubled interaction of `Φ` by the
exchange `F_D` of the two copies on `D` and relabel it along `e` and `f`. Its Hamiltonian is
`F_D K F_D*`, for the doubled Hamiltonian `K` of `Φ`, in the relabelled basis. Polynomial PEPS
approximation, `02-information.tex`, lines 416–424. -/
theorem hamiltonian_relabel_conj_pairSwapOp_doubled (Φ : Interaction X S) (D : Finset V)
    (hP : ∀ i, pairSwapOp D * Φ.doubled.term i * (pairSwapOp D)ᴴ ∈
      supportedOperators (fun v ↦ X v × X v) (S i))
    (e : V ≃ V') (f : ∀ v, X v × X v ≃ X' (e v)) (T : ι → Finset V')
    (hT : ∀ i v, v ∈ S i ↔ e v ∈ T i) :
    ((Φ.doubled.conj (pairSwapOp D) hP).relabel e f T hT).hamiltonian =
      reindex (siteConfigurationEquiv e f) (siteConfigurationEquiv e f) (pairSwapOp D) *
        reindex ((Equiv.arrowProdEquivProdArrow V X X).symm.trans (siteConfigurationEquiv e f))
          ((Equiv.arrowProdEquivProdArrow V X X).symm.trans (siteConfigurationEquiv e f))
          (doubledHamiltonian Φ.hamiltonian) *
        (reindex (siteConfigurationEquiv e f) (siteConfigurationEquiv e f) (pairSwapOp D))ᴴ := by
  have hK : reindex ((Equiv.arrowProdEquivProdArrow V X X).symm.trans (siteConfigurationEquiv e f))
      ((Equiv.arrowProdEquivProdArrow V X X).symm.trans (siteConfigurationEquiv e f))
      (doubledHamiltonian Φ.hamiltonian) =
      reindex (siteConfigurationEquiv e f) (siteConfigurationEquiv e f)
        (reindex (Equiv.arrowProdEquivProdArrow V X X).symm
          (Equiv.arrowProdEquivProdArrow V X X).symm (doubledHamiltonian Φ.hamiltonian)) :=
    rfl
  rw [hamiltonian_relabel, hamiltonian_conj, hamiltonian_doubled, hK]
  simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]

/-- The doubling map is additive. -/
private theorem doubledHamiltonian_sum {n ι : Type*} [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) :
    doubledHamiltonian (∑ i ∈ s, f i) = ∑ i ∈ s, doubledHamiltonian (f i) := by
  let D : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
    (Matrix.kroneckerBilinear (R := ℂ)).flip (1 : Matrix n n ℂ) +
      Matrix.kroneckerBilinear (R := ℂ) (1 : Matrix n n ℂ)
  change D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i)
  exact map_sum D f s

/-- **Only the crossing supports contribute to the partial-swap perturbation.** The difference
between the doubled Hamiltonian and its conjugate by the swap on `D` is the sum of the
corresponding differences for the terms whose support crosses `D`.
Source: polynomial-PEPS `02-information.tex`, lines 416–424 and 513–524. -/
theorem pairSwapOp_conj_doubled_hamiltonian_sub_eq_sum_crossing {α : Type*} [Fintype α]
    [DecidableEq α] (Φ : Interaction (fun _ : V ↦ α) S) (D : Finset V) :
    let pr := Equiv.arrowProdEquivProdArrow V (fun _ ↦ α) fun _ ↦ α
    let F := reindex pr pr (pairSwapOp D)
    F * doubledHamiltonian Φ.hamiltonian * Fᴴ - doubledHamiltonian Φ.hamiltonian =
      ∑ i ∈ crossingTerms S D,
        (F * doubledHamiltonian (Φ.term i) * Fᴴ - doubledHamiltonian (Φ.term i)) := by
  classical
  intro pr F
  have hcancel (i : ι) (hi : i ∉ crossingTerms S D) :
      F * doubledHamiltonian (Φ.term i) * Fᴴ - doubledHamiltonian (Φ.term i) = 0 := by
    have hX : S i ⊆ D ∨ Disjoint (S i) D := by
      simp only [crossingTerms, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        not_exists, not_not] at hi
      by_cases hiD : ∃ v ∈ S i, v ∈ D
      · exact Or.inl fun v hv ↦ hi hiD v hv
      · push Not at hiD
        exact Or.inr (Finset.disjoint_left.mpr hiD)
    -- on paired sites the exchange on `D` fixes a doubled term supported inside or outside `D`
    have hfix : pairSwapOp D * reindex pr.symm pr.symm (doubledHamiltonian (Φ.term i)) *
        (pairSwapOp D)ᴴ = reindex pr.symm pr.symm (doubledHamiltonian (Φ.term i)) :=
      hX.elim (fun hs ↦ pairSwapOp_conj_doubled_of_subset hs (Φ.mem i))
        (fun hs ↦ pairSwapOp_mul_mul_conjTranspose_of_disjoint hs
          (reindex_doubledHamiltonian_mem_supportedOperators (Φ.mem i)))
    have hY : doubledHamiltonian (Φ.term i) =
        reindex pr pr (reindex pr.symm pr.symm (doubledHamiltonian (Φ.term i))) := by
      rw [← reindex_symm, Equiv.apply_symm_apply]
    rw [sub_eq_zero, hY]
    conv_rhs => rw [← hfix]
    simp only [F, reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  have hsum : F * doubledHamiltonian Φ.hamiltonian * Fᴴ - doubledHamiltonian Φ.hamiltonian =
      ∑ i, (F * doubledHamiltonian (Φ.term i) * Fᴴ - doubledHamiltonian (Φ.term i)) := by
    rw [LocalInteraction.hamiltonian, doubledHamiltonian_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
  rw [hsum]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hcancel i hi).symm

end Interaction

end ManyBody

end SwappedDoubledInteractionSection

section ProductFormulaSection

open Matrix ProductFormula
open scoped Matrix.Norms.L2Operator

namespace ManyBody

namespace Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} {T : κ → Finset V}

/-! ### Error bounds against the Hamiltonian -/

variable [Fintype κ] {Φ : Interaction X T}

/-- **First-order Trotter error.** For Hermitian terms and an order listing every index once,
`‖U_1 - e^{-itH}‖ ≤ t²/(2n) ∑_{i<j} ‖[h_i, h_j]‖`. -/
theorem norm_lieEvolution_sub_hamiltonian_le (hH : ∀ k, (Φ.term k).IsHermitian)
    {order : List κ} (ho : order.Perm Finset.univ.toList) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖lieEvolution Φ.term order t n - hermitianUnitaryPath Φ.hamiltonian (-t)‖ ≤
      t ^ 2 / (2 * n) * commSum Φ.term order := by
  rw [LocalInteraction.hamiltonian, ← gen_eq_sum _ ho]
  exact norm_lieEvolution_sub_le hH order t hn

/-- **Second-order Trotter error.** For Hermitian terms and an order listing every index once,
`‖U_2 - e^{-itH}‖ ≤ |t|³/(2n²) ∑_{i<j} ‖[h_i, h_j]‖ ∑_k ‖h_k‖`. -/
theorem norm_strangEvolution_sub_hamiltonian_le (hH : ∀ k, (Φ.term k).IsHermitian)
    {order : List κ} (ho : order.Perm Finset.univ.toList) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖strangEvolution Φ.term order t n - hermitianUnitaryPath Φ.hamiltonian (-t)‖ ≤
      |t| ^ 3 / (2 * n ^ 2) * commSum Φ.term order * normSum Φ.term order := by
  rw [LocalInteraction.hamiltonian, ← gen_eq_sum _ ho]
  exact norm_strangEvolution_sub_le hH order t hn

/-- **First-order Trotter error, Heisenberg picture.**
`‖U_1† A U_1 - e^{itH} A e^{-itH}‖ ≤ 2 ‖A‖ t²/(2n) ∑_{i<j} ‖[h_i, h_j]‖`. -/
theorem norm_lieEvolution_heisenberg_sub_le (hH : ∀ k, (Φ.term k).IsHermitian)
    {order : List κ} (ho : order.Perm Finset.univ.toList) (t : ℝ) {n : ℕ} (hn : 0 < n)
    (A : Matrix (Config X) (Config X) ℂ) :
    ‖(lieEvolution Φ.term order t n)ᴴ * A * lieEvolution Φ.term order t n -
        heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * ‖A‖ * (t ^ 2 / (2 * n) * commSum Φ.term order) := by
  rw [heisenbergEvolution, LocalInteraction.hamiltonian, ← gen_eq_sum _ ho]
  exact norm_lieEvolution_conj_sub_le hH order t hn A

/-- **Second-order Trotter error, Heisenberg picture.**
`‖U_2† A U_2 - e^{itH} A e^{-itH}‖ ≤ 2 ‖A‖ |t|³/(2n²) ∑_{i<j} ‖[h_i, h_j]‖ ∑_k ‖h_k‖`. -/
theorem norm_strangEvolution_heisenberg_sub_le (hH : ∀ k, (Φ.term k).IsHermitian)
    {order : List κ} (ho : order.Perm Finset.univ.toList) (t : ℝ) {n : ℕ} (hn : 0 < n)
    (A : Matrix (Config X) (Config X) ℂ) :
    ‖(strangEvolution Φ.term order t n)ᴴ * A * strangEvolution Φ.term order t n -
        heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * ‖A‖ * (|t| ^ 3 / (2 * n ^ 2) * commSum Φ.term order * normSum Φ.term order) := by
  rw [heisenbergEvolution, LocalInteraction.hamiltonian, ← gen_eq_sum _ ho]
  exact norm_strangEvolution_conj_sub_le hH order t hn A

/-! ### The matrix product form of the product formula -/

section ProductForm

variable {near : V → V → Prop}

omit [Fintype κ] in
/-- **The Trotter product in matrix product form.** Let every term `h_k` act on a region
near a centre `c k`. For every order of the indices, with repetitions allowed, every complex
`z` and every number of steps `n`, the product formula `lie Φ.term order z n` has a product
form whose index set at a site `j` has `|X j|^{2 n c_j}` values, where `c_j` counts the
entries of `order` whose support contains `j`. Real and imaginary time are the cases
`z = -it` and `z = -β`. Hastings, arXiv:cond-mat/0508554v3, eq. `mpf`, lines 1024–1077. -/
theorem exists_productForm_lie_card_index (Φ : Interaction X T) (c : κ → V)
    (hc : ∀ k j, j ∈ T k → near (c k) j) (order : List κ) (z : ℂ) (n : ℕ) :
    ∃ P : ProductForm X near (lie Φ.term order z n), ∀ j,
      Fintype.card (P.Index j) =
        Fintype.card (X j) ^ (2 * n * order.countP (fun k ↦ decide (j ∈ T k))) := by
  rw [lie, step, ← List.map_reverse]
  obtain ⟨P, hP⟩ := exists_productForm_list_prod_card_index
    (fun k ↦ NormedSpace.exp ((z / n) • Φ.term k)) T c hc
    (fun k ↦ exp_mem_supportedOperators (SMulMemClass.smul_mem _ (Φ.mem k))) order.reverse
  refine ⟨P.pow n, fun j ↦ ?_⟩
  rw [ProductForm.card_index_pow, hP, List.countP_reverse, ← pow_mul]
  ring_nf

/-- For an order listing every index once, the index set of the Trotter product at a site `j`
has `|X j|^{2 n c_j}` values, with `c_j` the number of terms whose support contains `j`.
Hastings, arXiv:cond-mat/0508554v3, lines 1069–1077. -/
theorem exists_productForm_lie_card_index_eq (Φ : Interaction X T) (c : κ → V)
    (hc : ∀ k j, j ∈ T k → near (c k) j) {order : List κ} (horder : order.Nodup)
    (hall : ∀ k, k ∈ order) (z : ℂ) (n : ℕ) :
    ∃ P : ProductForm X near (lie Φ.term order z n), ∀ j,
      Fintype.card (P.Index j) =
        Fintype.card (X j) ^ (2 * n * (Finset.univ.filter fun k ↦ j ∈ T k).card) := by
  classical
  obtain ⟨P, hP⟩ := exists_productForm_lie_card_index Φ c hc order z n
  refine ⟨P, fun j ↦ ?_⟩
  have huniv : order.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun k ↦ List.mem_toFinset.mpr (hall k)
  rw [hP, ← horder.card_eq_countP (P := fun k ↦ j ∈ T k), huniv]

omit [Fintype κ] in
/-- The Trotter product of an interaction whose terms act near their centres has a matrix
product form with those coefficient neighbourhoods.
Hastings, arXiv:cond-mat/0508554v3, lines 1053–1077. -/
theorem hasProductForm_lie (Φ : Interaction X T) (c : κ → V)
    (hc : ∀ k j, j ∈ T k → near (c k) j) (order : List κ) (z : ℂ) (n : ℕ) :
    HasProductForm X near (lie Φ.term order z n) :=
  ⟨(exists_productForm_lie_card_index Φ c hc order z n).choose⟩

end ProductForm

end Interaction

end ManyBody

end ProductFormulaSection
