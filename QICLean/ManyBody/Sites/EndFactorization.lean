/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionIndependence
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Norm.RootChannel
public import QICLean.Analysis.TraceInequality.ProductFactorization
import QICLean.Analysis.Exponential.ExpConjugation
import QICLean.Analysis.Order.DensityMatrix
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.ProductCorrelation
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Factorization of an operator supported near two far regions

Let `a`, `b` and `c` be three disjoint regions of a many-body system in a state with small
correlations. Suppose that on this state a unitary `W` of `a ∪ b` acts as a product `X Y`, where
`X` is supported on `a ∪ c` and `Y` on `c ∪ b`. The region `c` is then only an intermediary: `W`
acts on the state as a product `A B` of an operator of `a` and an operator of `b`. In the
application `a` and `b` surround the two ends of an arc of a ring, `c` lies in the middle of the
arc, and `W` implements a symmetry on the arc.

The squared error depends on the trace distances to product states at four cuts. When `a` and `c`
have dimension at most `D` and correlations are at most `η`, the dependence is `√(Dη)`. An effect
on `b` tests an input mass `p`. For a flat marginal and the corresponding output norm bound we can
take `p = 1`, independently of the dimension of `b`.

## Main definitions

* `ManyBody.HasCorrelationsLE`: the correlations of a vector between two regions are small.

## Main results

* `ManyBody.exists_contractions_norm_sub_sq_le_of_effect` allows four separate trace errors.
* `ManyBody.exists_contractions_norm_sub_sq_le_sqrt_dim` uses product correlations.
* `ManyBody.exists_contractions_norm_sub_sq_le_flat` covers a flat marginal.

## References

* N. Schuch, D. Pérez-García and I. Cirac, *Classifying quantum phases using matrix product states
  and projected entangled pair states*, arXiv:1010.3732, Section II.C, for the use of the operators
  at the ends of an arc.
-/

@[expose] public section

open Matrix Matrix.Grothendieck
open scoped Kronecker InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {P Q a b c : Finset V}

/-- The correlations of the vector `ψ` between operators of the region `P` and operators of the
region `Q` are at most `η`: `|⟨ψ, A B ψ⟩ - ⟨ψ, A ψ⟩ ⟨ψ, B ψ⟩| ≤ η ‖A‖ ‖B‖`. -/
def HasCorrelationsLE (ψ : EuclideanSpace ℂ (Config X)) (P Q : Finset V) (η : ℝ) : Prop :=
  ∀ A ∈ supportedOperators X P, ∀ B ∈ supportedOperators X Q,
    ‖⟪ψ, toEuclideanLin (A * B) ψ⟫_ℂ -
      ⟪ψ, toEuclideanLin A ψ⟫_ℂ * ⟪ψ, toEuclideanLin B ψ⟫_ℂ‖ ≤ η * ‖A‖ * ‖B‖

/-- The state of a vector on two disjoint regions, on the product of their configurations. -/
noncomputable def pairState (h : Disjoint P Q) (ψ : EuclideanSpace ℂ (Config X)) :
    Matrix (RegionConfig X P × RegionConfig X Q) (RegionConfig X P × RegionConfig X Q) ℂ :=
  (regionState ψ (P ∪ Q)).submatrix (regionUnionEquiv h).symm (regionUnionEquiv h).symm

theorem trace_pairState_mul (h : Disjoint P Q) (ψ : EuclideanSpace ℂ (Config X))
    (K : Matrix (RegionConfig X P × RegionConfig X Q) (RegionConfig X P × RegionConfig X Q) ℂ) :
    (pairState h ψ * K).trace = ⟪ψ, toEuclideanLin (placePair h K) ψ⟫_ℂ :=
  trace_regionState_submatrix_mul _ _ _

/-- Small correlations between two regions make the joint state close to the product of the two
states in trace norm, at a cost at most twice the smaller dimension. -/
theorem traceNorm_pairState_sub_le (h : Disjoint P Q) {ψ : EuclideanSpace ℂ (Config X)}
    {η : ℝ} (hη : 0 ≤ η) (hcorr : HasCorrelationsLE ψ P Q η) :
    traceNorm (pairState h ψ - regionState ψ P ⊗ₖ regionState ψ Q) ≤
      testCost (min (Fintype.card (RegionConfig X P)) (Fintype.card (RegionConfig X Q))) * η := by
  refine traceNorm_le_of_forall_kronecker_testCost (fun A B ↦ ?_) hη
  rw [Matrix.sub_mul, trace_sub, trace_pairState_mul, placePair_kronecker, ← mul_kronecker_mul,
    trace_kronecker, ← inner_place, ← inner_place]
  refine (hcorr _ (place_mem_supportedOperators _) _ (place_mem_supportedOperators _)).trans ?_
  gcongr <;> exact norm_place_le _

/-- An operator on the configurations of three disjoint regions, acting on the whole system. -/
private noncomputable def placeTriple (hab : Disjoint a b) (hc : Disjoint (a ∪ b) c)
    (K : Matrix ((RegionConfig X a × RegionConfig X b) × RegionConfig X c)
      ((RegionConfig X a × RegionConfig X b) × RegionConfig X c) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  placePair hc (K.submatrix ((regionUnionEquiv hab).prodCongr (Equiv.refl _))
    ((regionUnionEquiv hab).prodCongr (Equiv.refl _)))

/-- The restriction of a configuration to a region. -/
private abbrev res (D : Finset V) (σ : Config X) : RegionConfig X D := fun v ↦ σ v

omit [∀ v, Fintype (X v)] in
private theorem placeTriple_apply (hab : Disjoint a b) (hc : Disjoint (a ∪ b) c)
    (K : Matrix ((RegionConfig X a × RegionConfig X b) × RegionConfig X c)
      ((RegionConfig X a × RegionConfig X b) × RegionConfig X c) ℂ) (σ τ : Config X) :
    placeTriple hab hc K σ τ = if ∀ v ∉ a ∪ b ∪ c, σ v = τ v then
      K ((res a σ, res b σ), res c σ) ((res a τ, res b τ), res c τ) else 0 := by
  rw [placeTriple, placePair, place_apply]
  rfl

omit [∀ v, Fintype (X v)] in
private theorem placePair_apply (h : Disjoint P Q)
    (K : Matrix (RegionConfig X P × RegionConfig X Q) (RegionConfig X P × RegionConfig X Q) ℂ)
    (σ τ : Config X) :
    placePair h K σ τ = if ∀ v ∉ P ∪ Q, σ v = τ v then
      K (res P σ, res Q σ) (res P τ, res Q τ) else 0 := by
  rw [placePair, place_apply]
  rfl

omit [∀ v, Fintype (X v)] in
/-- Of two disjoint regions `P` and `Q` with an operator on `P` and the identity on `Q`. -/
private theorem ite_mul_one_apply {D : Finset V} (h : Disjoint P Q)
    (hD : ∀ v, v ∈ D ↔ v ∈ P ∨ v ∈ Q) (k : ℂ) (σ τ : Config X) :
    (if ∀ v ∉ D, σ v = τ v then
      k * (1 : Matrix (RegionConfig X Q) (RegionConfig X Q) ℂ) (res Q σ) (res Q τ) else 0) =
      if ∀ v ∉ P, σ v = τ v then k else 0 := by
  by_cases hP : ∀ v ∉ P, σ v = τ v
  · have h1 : res Q σ = res Q τ :=
      funext fun v ↦ hP v (Finset.disjoint_right.mp h v.property)
    rw [ite_eq_left hP, ite_eq_left fun v hv ↦ hP v fun h' ↦ hv ((hD v).mpr (.inl h')), h1,
      Matrix.one_apply_eq, mul_one]
  · rw [ite_eq_right hP]
    split_ifs with h'
    · have h1 : res Q σ ≠ res Q τ := fun h1 ↦ hP fun v hv ↦ by
        by_cases hvQ : v ∈ Q
        · exact congrFun h1 ⟨v, hvQ⟩
        · exact h' v fun hvD ↦ ((hD v).mp hvD).elim hv hvQ
      rw [Matrix.one_apply_ne h1, mul_zero]
    · rfl

omit [∀ v, Fintype (X v)] in
private theorem placeTriple_left (hab : Disjoint a b) (hc : Disjoint (a ∪ b) c)
    (K : Matrix (RegionConfig X a × RegionConfig X b) (RegionConfig X a × RegionConfig X b) ℂ) :
    placeTriple hab hc (K ⊗ₖ (1 : Matrix (RegionConfig X c) (RegionConfig X c) ℂ)) =
      placePair hab K := by
  ext σ τ
  rw [placeTriple_apply, placePair_apply]
  exact ite_mul_one_apply hc (fun v ↦ Finset.mem_union) _ σ τ

omit [∀ v, Fintype (X v)] in
private theorem placeTriple_outer (hab : Disjoint a b) (hc : Disjoint (a ∪ b) c)
    (hac : Disjoint a c)
    (K : Matrix (RegionConfig X a × RegionConfig X c) (RegionConfig X a × RegionConfig X c) ℂ) :
    placeTriple hab hc ((K ⊗ₖ (1 : Matrix (RegionConfig X b) (RegionConfig X b) ℂ)).submatrix
      (swapLast _ _ _) (swapLast _ _ _)) = placePair hac K := by
  ext σ τ
  rw [placeTriple_apply, placePair_apply]
  exact ite_mul_one_apply (Finset.disjoint_union_left.mpr
    ⟨hab, (Finset.disjoint_union_left.mp hc).2.symm⟩)
    (fun v ↦ by simp only [Finset.mem_union]; tauto) _ σ τ

omit [∀ v, Fintype (X v)] in
private theorem placeTriple_right (hab : Disjoint a b) (hc : Disjoint (a ∪ b) c)
    (hcb : Disjoint c b)
    (K : Matrix (RegionConfig X c × RegionConfig X b) (RegionConfig X c × RegionConfig X b) ℂ) :
    placeTriple hab hc (((1 : Matrix (RegionConfig X a) (RegionConfig X a) ℂ) ⊗ₖ K).submatrix
      (assocSwap _ _ _) (assocSwap _ _ _)) = placePair hcb K := by
  ext σ τ
  rw [placeTriple_apply, placePair_apply]
  refine Eq.trans ?_ (ite_mul_one_apply (D := a ∪ b ∪ c) (P := c ∪ b) (Q := a)
    (Finset.disjoint_union_left.mpr ⟨(Finset.disjoint_union_left.mp hc).1.symm, hab.symm⟩)
    (fun v ↦ by simp only [Finset.mem_union]; tauto) _ σ τ)
  exact ite_congr rfl (fun _ ↦ mul_comm _ _) fun _ ↦ rfl

private theorem placeTriple_mul (hab : Disjoint a b) (hc : Disjoint (a ∪ b) c)
    (K L : Matrix ((RegionConfig X a × RegionConfig X b) × RegionConfig X c)
      ((RegionConfig X a × RegionConfig X b) × RegionConfig X c) ℂ) :
    placeTriple hab hc (K * L) = placeTriple hab hc K * placeTriple hab hc L := by
  rw [placeTriple, placeTriple, placeTriple, ← placePair_mul, submatrix_mul_equiv]

omit [∀ v, Fintype (X v)] in
private theorem placePair_conjTranspose (h : Disjoint P Q)
    (K : Matrix (RegionConfig X P × RegionConfig X Q) (RegionConfig X P × RegionConfig X Q) ℂ) :
    placePair h Kᴴ = (placePair h K)ᴴ := by
  rw [placePair, placePair, ← place_conjTranspose, conjTranspose_submatrix]

omit [∀ v, Fintype (X v)] in
private theorem placePair_sub (h : Disjoint P Q)
    (K L : Matrix (RegionConfig X P × RegionConfig X Q) (RegionConfig X P × RegionConfig X Q) ℂ) :
    placePair h (K - L) = placePair h K - placePair h L :=
  place_sub _ _

omit [∀ v, Fintype (X v)] in
private theorem placePair_injective [∀ v, Nonempty (X v)] (h : Disjoint P Q) :
    Function.Injective (placePair (X := X) h) :=
  (place_injective _).comp
    (Matrix.reindex (regionUnionEquiv h).symm (regionUnionEquiv h).symm).injective

/-- The expectation of `Kᴴ K` is the square of the norm. -/
private theorem re_trace_pairState_mul_conjTranspose_mul (h : Disjoint P Q)
    (ψ : EuclideanSpace ℂ (Config X))
    (K : Matrix (RegionConfig X P × RegionConfig X Q) (RegionConfig X P × RegionConfig X Q) ℂ) :
    (pairState h ψ * (Kᴴ * K)).trace.re = ‖toEuclideanLin (placePair h K) ψ‖ ^ 2 := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (toEuclideanLin (placePair h K) ψ)
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    ← toEuclideanLin_mul_apply, ← placePair_conjTranspose, ← placePair_mul,
    ← trace_pairState_mul] at h1
  rw [h1]
  norm_cast

/-- Replacing a state by another one that is close in trace norm. -/
private theorem norm_trace_mul_sub_trace_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} {t : ℝ} (h : traceNorm (ρ - σ) ≤ t) (Z : Matrix n n ℂ) :
    ‖(ρ * Z).trace - (σ * Z).trace‖ ≤ t * ‖Z‖ := by
  rw [← trace_sub, ← Matrix.sub_mul, mul_comm t]
  exact (norm_trace_mul_le_l2_opNorm_mul_traceNorm _ _).trans (by gcongr)

/-- Centering `Fᴴ F` halves the error for equal-trace inputs. -/
private theorem abs_re_trace_conjTranspose_mul_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ F : Matrix n n ℂ} {t : ℝ} (h : traceNorm (ρ - σ) ≤ t) (ht : ρ.trace = σ.trace)
    (hF : ‖F‖ ≤ 2) :
    |(ρ * (Fᴴ * F)).trace.re - (σ * (Fᴴ * F)).trace.re| ≤ 2 * t := by
  let K := Fᴴ * F
  have hk := norm_sub_half_norm_le K (posSemidef_conjTranspose_mul_self F).nonneg
  have hk2 : ‖K‖ / 2 ≤ 2 := by
    unfold K
    rw [l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg F]
  have he := norm_trace_mul_sub_trace_mul_le h (K - (‖K‖ / 2 : ℝ) • 1)
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_one, trace_sub, trace_sub, trace_smul, trace_smul, ht,
    sub_sub_sub_cancel_right] at he
  rw [← Complex.sub_re, mul_comm]
  exact (Complex.abs_re_le_norm _).trans (he.trans
    (mul_le_mul_of_nonneg_left (hk.trans hk2) ((traceNorm_nonneg _).trans h)))

/-- The state of a vector on three disjoint regions, on the product of their configurations. -/
private noncomputable def tripleState (hab : Disjoint a b) (hc : Disjoint (a ∪ b) c)
    (ψ : EuclideanSpace ℂ (Config X)) :
    Matrix ((RegionConfig X a × RegionConfig X b) × RegionConfig X c)
      ((RegionConfig X a × RegionConfig X b) × RegionConfig X c) ℂ :=
  (pairState hc ψ).submatrix ((regionUnionEquiv hab).prodCongr (Equiv.refl _)).symm
    ((regionUnionEquiv hab).prodCongr (Equiv.refl _)).symm

/-- The expectation of `Kᴴ K` is the square of the norm. -/
private theorem re_trace_tripleState_mul_conjTranspose_mul (hab : Disjoint a b)
    (hc : Disjoint (a ∪ b) c) (ψ : EuclideanSpace ℂ (Config X))
    (K : Matrix ((RegionConfig X a × RegionConfig X b) × RegionConfig X c)
      ((RegionConfig X a × RegionConfig X b) × RegionConfig X c) ℂ) :
    (tripleState hab hc ψ * (Kᴴ * K)).trace.re = ‖toEuclideanLin (placeTriple hab hc K) ψ‖ ^ 2 := by
  let e := (regionUnionEquiv (β := X) hab).prodCongr (Equiv.refl (RegionConfig X c))
  rw [placeTriple, ← re_trace_pairState_mul_conjTranspose_mul, tripleState,
    conjTranspose_submatrix, submatrix_mul_equiv, ← trace_submatrix_equiv e,
    ← submatrix_mul_equiv _ _ _ e, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

/-- Two trace-norm bounds suffice for the joint state of three regions. -/
private theorem traceNorm_tripleState_sub_le (hab : Disjoint a b) (hc : Disjoint (a ∪ b) c)
    {ψ : EuclideanSpace ℂ (Config X)} (hψ : ‖ψ‖ = 1) {δ₁ δ₂ : ℝ}
    (h₁ : traceNorm (pairState hab ψ - regionState ψ a ⊗ₖ regionState ψ b) ≤ δ₁)
    (h₂ : traceNorm (pairState hc ψ - regionState ψ (a ∪ b) ⊗ₖ regionState ψ c) ≤ δ₂) :
    traceNorm (tripleState hab hc ψ -
      (regionState ψ a ⊗ₖ regionState ψ b) ⊗ₖ regionState ψ c) ≤ δ₂ + δ₁ := by
  have hsplit : tripleState hab hc ψ -
      (regionState ψ a ⊗ₖ regionState ψ b) ⊗ₖ regionState ψ c =
      (reindex ((regionUnionEquiv hab).prodCongr (Equiv.refl _))
        ((regionUnionEquiv hab).prodCongr (Equiv.refl _))
        (pairState hc ψ - regionState ψ (a ∪ b) ⊗ₖ regionState ψ c)) +
      (pairState hab ψ - regionState ψ a ⊗ₖ regionState ψ b) ⊗ₖ regionState ψ c := by
    ext i j
    simp only [tripleState, pairState, Matrix.sub_apply, Matrix.add_apply, reindex_apply,
      submatrix_apply, kroneckerMap_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_fst, Prod.map_snd, Equiv.refl_symm, Equiv.coe_refl, id_eq]
    ring
  have hc1 : traceNorm (regionState ψ c) = 1 := by
    rw [traceNorm_eq_re_trace_of_posSemidef (regionState_posSemidef _ _),
      trace_regionState_eq_one hψ, Complex.one_re]
  rw [hsplit]
  refine (traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [traceNorm_reindex]
    exact h₂
  · rw [traceNorm_kronecker, hc1, mul_one]
    exact h₁

/-- **End factorization with four trace-norm tolerances.** The effect
`E` on the second endpoint can have arbitrary rank. The test captures
mass at least `p - s`, and the product approximation is useful even
when the two endpoint spectra have a small mismatch. -/
theorem exists_contractions_norm_sub_sq_le_of_effect
    (hab : Disjoint a b) (hac : Disjoint a c)
    (hcb : Disjoint c b) {W K L : Matrix (Config X) (Config X) ℂ}
    (hW : W ∈ supportedOperators X (a ∪ b)) (hWu : Wᴴ * W = 1)
    (hK : K ∈ supportedOperators X (a ∪ c)) (hK1 : ‖K‖ ≤ 1)
    (hL : L ∈ supportedOperators X (c ∪ b)) (hL1 : ‖L‖ ≤ 1) {ψ φ : EuclideanSpace ℂ (Config X)}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hWKL : ‖toEuclideanLin W ψ - toEuclideanLin (K * L) ψ‖ ≤ ε)
    (hLφ : ‖toEuclideanLin L ψ - φ‖ ≤ ε)
    {δ₁ δ₂ δ₃ δ₄ : ℝ}
    (h₁ : traceNorm (pairState hab ψ - regionState ψ a ⊗ₖ regionState ψ b) ≤ δ₁)
    (h₂ : traceNorm (pairState (Finset.disjoint_union_left.mpr ⟨hac, hcb.symm⟩) ψ -
      regionState ψ (a ∪ b) ⊗ₖ regionState ψ c) ≤ δ₂)
    (h₃ : traceNorm (pairState hcb ψ - regionState ψ c ⊗ₖ regionState ψ b) ≤ δ₃)
    (h₄ : traceNorm (pairState hcb φ - regionState φ c ⊗ₖ regionState φ b) ≤ δ₄)
    {p s : ℝ} (hp : 0 < p) {E : Matrix (RegionConfig X b) (RegionConfig X b) ℂ}
    (hE : E.PosSemidef) (hE1 : ‖E‖ ≤ 1) (hσp : E.trace.re * ‖regionState φ b‖ ≤ p)
    (he : p - s ≤ (E * regionState ψ b).trace.re) :
    ∃ A ∈ supportedOperators X a, ∃ B ∈ supportedOperators X b, ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      ‖toEuclideanLin W ψ - toEuclideanLin (A * B) ψ‖ ^ 2 ≤
        rankOneError (((2 * √(ε ^ 2 + 2 * (δ₂ + δ₁)) + (2 * ε + δ₃ + δ₄)) *
          max 1 p + s) / p) + 2 * δ₁ := by
  have hc : Disjoint (a ∪ b) c := Finset.disjoint_union_left.mpr ⟨hac, hcb.symm⟩
  have hne := nonempty_config_of_norm_eq_one hψ
  have hX (v : V) : Nonempty (X v) := hne.map fun σ ↦ σ v
  obtain ⟨W', -, rfl⟩ := exists_eq_placePair hab hW
  obtain ⟨K', hK', rfl⟩ := exists_eq_placePair hac hK
  obtain ⟨L', hL', rfl⟩ := exists_eq_placePair hcb hL
  have hWu' : W'ᴴ * W' = 1 := placePair_injective hab (by
    rw [placePair_mul, placePair_conjTranspose, hWu, placePair, submatrix_one_equiv, place_one])
  have hW1 : ‖W'‖ ≤ 1 := IsIsometry.l2_opNorm_le_one hWu'
  have hρb := regionState_posSemidef b ψ
  have hρb1 : (regionState ψ b).trace = 1 := trace_regionState_eq_one hψ
  have hδ₁ := (traceNorm_nonneg _).trans h₁
  have hδ₂ := (traceNorm_nonneg _).trans h₂
  have hδ₃ := (traceNorm_nonneg _).trans h₃
  have hδ₄ := (traceNorm_nonneg _).trans h₄
  have ht3 := traceNorm_tripleState_sub_le hab hc hψ h₁ h₂
  set F := factorizationDefect W' K' L' with hF
  have hFplace : placeTriple hab hc F = placePair hab W' - placePair hac K' * placePair hcb L' := by
    rw [hF, factorizationDefect]
    change placeTriple hab hc (_ - _) = _
    rw [show ∀ M N, placeTriple (X := X) hab hc (M - N) =
      placeTriple hab hc M - placeTriple hab hc N from fun M N ↦ place_sub _ _,
      placeTriple_mul, placeTriple_left, placeTriple_outer hab hc hac,
      placeTriple_right hab hc hcb]
  have hFn : ‖F‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h1 := (l2_opNorm_kronecker_one_le (κ := RegionConfig X c) W').trans hW1
    have h2 := (norm_submatrix_equiv_le (K' ⊗ₖ (1 : Matrix (RegionConfig X b)
      (RegionConfig X b) ℂ)) (swapLast _ _ _)).trans
      ((l2_opNorm_kronecker_one_le (κ := RegionConfig X b) K').trans (hK'.trans hK1))
    have h3 := (norm_submatrix_equiv_le ((1 : Matrix (RegionConfig X a) (RegionConfig X a) ℂ) ⊗ₖ L')
      (assocSwap _ _ _)).trans ((l2_opNorm_one_kronecker_le (κ := RegionConfig X a) L').trans
        (hL'.trans hL1))
    linarith [l2_opNorm_mul_le_one _ _ h2 h3]
  have hT₁ : (((regionState ψ a ⊗ₖ regionState ψ b) ⊗ₖ regionState ψ c) * (Fᴴ * F)).trace.re ≤
      (√(ε ^ 2 + 2 * (δ₂ + δ₁))) ^ 2 := by
    have h1 := abs_re_trace_conjTranspose_mul_sub_le ht3 (by
      simp only [tripleState, pairState, trace_submatrix_equiv, trace_kronecker,
        trace_regionState_eq_one hψ, mul_one]) hFn
    have h2 : (tripleState hab hc ψ * (Fᴴ * F)).trace.re ≤ ε ^ 2 := by
      rw [re_trace_tripleState_mul_conjTranspose_mul, hFplace, map_sub, LinearMap.sub_apply]
      gcongr
    rw [Real.sq_sqrt (by positivity)]
    linarith [(abs_le.mp h1).1]
  have hT₂ (Z : Matrix (RegionConfig X c × RegionConfig X b)
      (RegionConfig X c × RegionConfig X b) ℂ) :
      ‖((regionState ψ c ⊗ₖ regionState ψ b) * (L'ᴴ * Z * L')).trace -
        ((regionState φ c ⊗ₖ regionState φ b) * Z).trace‖ ≤ (2 * ε + δ₃ + δ₄) * ‖Z‖ := by
    have h1 := norm_trace_mul_sub_trace_mul_le h₃ (L'ᴴ * Z * L')
    have h2 := norm_trace_mul_sub_trace_mul_le h₄ Z
    have h3 : ‖L'ᴴ * Z * L'‖ ≤ ‖Z‖ := by
      have h4 := hL'.trans hL1
      have h5 : ‖L'ᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
      refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h4).trans ?_)
      exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h5)
    have h4 : (pairState hcb ψ * (L'ᴴ * Z * L')).trace =
        ⟪toEuclideanLin (placePair hcb L') ψ,
          toEuclideanLin (placePair hcb Z) (toEuclideanLin (placePair hcb L') ψ)⟫_ℂ := by
      rw [trace_pairState_mul, placePair_mul, placePair_mul, placePair_conjTranspose,
        Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have h5 := norm_inner_toEuclideanLin_sub_le (placePair hcb Z)
      (toEuclideanLin (placePair hcb L') ψ) φ
    rw [← h4, ← trace_pairState_mul] at h5
    have h6 : ‖toEuclideanLin (placePair hcb L') ψ‖ ≤ 1 :=
      (Matrix.norm_toEuclideanLin_apply_le _ _).trans (by rw [hψ, mul_one]; exact hL1)
    have h7 : ‖placePair hcb Z‖ * ‖toEuclideanLin (placePair hcb L') ψ - φ‖ *
        (‖toEuclideanLin (placePair hcb L') ψ‖ + ‖φ‖) ≤ ‖Z‖ * ε * (1 + 1) := by
      rw [hφ]
      gcongr
      exact norm_placePair_le hcb Z
    have h8 : δ₃ * ‖L'ᴴ * Z * L'‖ ≤ δ₃ * ‖Z‖ := by gcongr
    rw [norm_sub_rev] at h1
    refine (norm_sub_le_norm_sub_add_norm_sub _ (pairState hcb ψ * (L'ᴴ * Z * L')).trace _).trans
      ((add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ (pairState hcb φ * Z).trace _)
        _).trans ?_)
    linarith
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_contractions_re_trace_sub_kronecker_le_of_effect hWu'
    (hK'.trans hK1) (hL'.trans hL1) (regionState_posSemidef a ψ) hρb (regionState_posSemidef c ψ)
    (regionState_posSemidef c φ) (trace_regionState_eq_one hψ) hρb1 (trace_regionState_eq_one hψ)
    (trace_regionState_eq_one hφ) hp (by positivity) (by positivity) hE hE1 hσp he hT₁ hT₂
  refine ⟨place a A, place_mem_supportedOperators _, place b B, place_mem_supportedOperators _,
    (norm_place_le _).trans hA, (norm_place_le _).trans hB, ?_⟩
  have h1 := abs_re_trace_conjTranspose_mul_sub_le h₁ (F := W' - A ⊗ₖ B)
    (by simp only [pairState, trace_submatrix_equiv, trace_kronecker, trace_regionState_eq_one hψ,
      mul_one])
    ((norm_sub_le _ _).trans (by linarith [l2_opNorm_kronecker_le_one hA hB]))
  rw [re_trace_pairState_mul_conjTranspose_mul, placePair_sub, placePair_kronecker,
    map_sub, LinearMap.sub_apply] at h1
  exact (sub_le_iff_le_add'.mp (abs_le.mp h1).2).trans (add_le_add_left hAB _)

private theorem factorization_error_le {ε x p : ℝ} (hε : 0 ≤ ε) (hx : 0 ≤ x)
    (hp : 0 < p) (hp1 : p ≤ 1) (hs : (22 / 5 * ε + 15 / 2 * √x) / p < 1) :
    rankOneError ((2 * √(ε ^ 2 + 2 * (2 * x + 2 * x)) + (2 * ε + 2 * x + 2 * x)) / p) +
        2 * (2 * x) ≤ (22 / 5 * ε + 15 / 2 * √x) / p := by
  have hsmall := (div_lt_iff₀ hp).mp hs
  have hroot : √(ε ^ 2 + 2 * (2 * x + 2 * x)) ≤ ε + 20 / 7 * √x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hx, mul_nonneg hε (Real.sqrt_nonneg x)]
  refine le_trans (add_le_add_left (rankOneError_le (by positivity)) _) ?_
  rw [le_div_iff₀ hp, add_mul, mul_assoc (11 / 10), div_mul_cancel₀ _ hp.ne']
  have ht : √x ≤ 2 / 15 := by linarith
  nlinarith [Real.sq_sqrt hx, mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg x),
    mul_le_of_le_one_right hx hp1]

/-- **Factorization from product correlations.** It suffices to bound
the dimensions of `a` and `c` by `D`. For an effect retaining mass `p`
the correlation cost is of order `√(D η) / p`. The second endpoint
can have arbitrary dimension, and `η` has no smallness restriction. -/
theorem exists_contractions_norm_sub_sq_le_of_mass
    (hab : Disjoint a b) (hac : Disjoint a c)
    (hcb : Disjoint c b) {W K L : Matrix (Config X) (Config X) ℂ}
    (hW : W ∈ supportedOperators X (a ∪ b)) (hWu : Wᴴ * W = 1)
    (hK : K ∈ supportedOperators X (a ∪ c)) (hK1 : ‖K‖ ≤ 1)
    (hL : L ∈ supportedOperators X (c ∪ b)) (hL1 : ‖L‖ ≤ 1) {ψ φ : EuclideanSpace ℂ (Config X)}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {ε η D : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hWKL : ‖toEuclideanLin W ψ - toEuclideanLin (K * L) ψ‖ ≤ ε)
    (hLφ : ‖toEuclideanLin L ψ - φ‖ ≤ ε)
    (h₁ : HasCorrelationsLE ψ a b η) (h₂ : HasCorrelationsLE ψ (a ∪ b) c η)
    (h₃ : HasCorrelationsLE ψ c b η) (h₄ : HasCorrelationsLE φ c b η)
    (hDa : (Fintype.card (RegionConfig X a) : ℝ) ≤ D)
    (hDc : (Fintype.card (RegionConfig X c) : ℝ) ≤ D)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {E : Matrix (RegionConfig X b) (RegionConfig X b) ℂ} (hE : E.PosSemidef)
    (hE1 : ‖E‖ ≤ 1) (hσp : E.trace.re * ‖regionState φ b‖ ≤ p)
    (he : p ≤ (E * regionState ψ b).trace.re) :
    ∃ A ∈ supportedOperators X a, ∃ B ∈ supportedOperators X b, ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      ‖toEuclideanLin W ψ - toEuclideanLin (A * B) ψ‖ ^ 2 ≤
        min 1 ((22 / 5 * ε + 15 / 2 * √(D * η)) / p) := by
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans hDa
  by_cases hlarge : 1 ≤ (22 / 5 * ε + 15 / 2 * √(D * η)) / p
  · refine ⟨0, zero_mem _, 0, zero_mem _, by simp, by simp, ?_⟩
    rw [min_eq_left hlarge]
    simp only [Matrix.zero_mul, map_zero, LinearMap.zero_apply, sub_zero]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mpr ((Matrix.norm_toEuclideanLin_apply_le _ _).trans
      (by rw [hψ, mul_one]; exact IsIsometry.l2_opNorm_le_one hWu))
  rw [min_eq_right (le_of_not_ge hlarge)]
  have hc : Disjoint (a ∪ b) c := Finset.disjoint_union_left.mpr ⟨hac, hcb.symm⟩
  have hpair {P Q : Finset V} (h : Disjoint P Q) {x : EuclideanSpace ℂ (Config X)}
      (hx : HasCorrelationsLE x P Q η)
      (hD' : (min (Fintype.card (RegionConfig X P)) (Fintype.card (RegionConfig X Q)) : ℕ) ≤ D) :
      traceNorm (pairState h x - regionState x P ⊗ₖ regionState x Q) ≤ 2 * D * η := by
    refine (traceNorm_pairState_sub_le h hη hx).trans (mul_le_mul_of_nonneg_right ?_ hη)
    exact (testCost_le_two_mul le_rfl).trans (by gcongr)
  have hcb' : (min (Fintype.card (RegionConfig X c)) (Fintype.card (RegionConfig X b)) : ℕ) ≤ D :=
    le_trans (Nat.cast_le.mpr (min_le_left _ _)) hDc
  obtain ⟨A, hA, B, hB, ha, hb, hAB⟩ := exists_contractions_norm_sub_sq_le_of_effect
    hab hac hcb hW hWu hK hK1 hL hL1 hψ hφ hε hWKL hLφ
    (hpair hab h₁ ((Nat.cast_le.mpr (min_le_left _ _)).trans hDa))
    (hpair hc h₂ ((Nat.cast_le.mpr (min_le_right _ _)).trans hDc))
    (hpair hcb h₃ hcb') (hpair hcb h₄ hcb') hp hE hE1 hσp (s := 0) (by rwa [sub_zero])
  refine ⟨A, hA, B, hB, ha, hb, hAB.trans ?_⟩
  rw [max_eq_left hp1, mul_one, add_zero]
  simp only [mul_assoc (2 : ℝ) D η]
  exact factorization_error_le hε (mul_nonneg hD hη) hp hp1 (lt_of_not_ge hlarge)

/-- **Linear dimension inside the square root.** Only `a` and `c`
need have at most `D` configurations. The former rank-one test yields
the estimate with `p` the largest eigenvalue of the input on `b`. -/
theorem exists_contractions_norm_sub_sq_le_sqrt_dim
    (hab : Disjoint a b) (hac : Disjoint a c)
    (hcb : Disjoint c b) {W K L : Matrix (Config X) (Config X) ℂ}
    (hW : W ∈ supportedOperators X (a ∪ b)) (hWu : Wᴴ * W = 1)
    (hK : K ∈ supportedOperators X (a ∪ c)) (hK1 : ‖K‖ ≤ 1)
    (hL : L ∈ supportedOperators X (c ∪ b)) (hL1 : ‖L‖ ≤ 1) {ψ φ : EuclideanSpace ℂ (Config X)}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {ε η D : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hWKL : ‖toEuclideanLin W ψ - toEuclideanLin (K * L) ψ‖ ≤ ε)
    (hLφ : ‖toEuclideanLin L ψ - φ‖ ≤ ε)
    (h₁ : HasCorrelationsLE ψ a b η) (h₂ : HasCorrelationsLE ψ (a ∪ b) c η)
    (h₃ : HasCorrelationsLE ψ c b η) (h₄ : HasCorrelationsLE φ c b η)
    (hDa : (Fintype.card (RegionConfig X a) : ℝ) ≤ D)
    (hDc : (Fintype.card (RegionConfig X c) : ℝ) ≤ D)
    (hb : ‖regionState φ b‖ ≤ ‖regionState ψ b‖) :
    ∃ A ∈ supportedOperators X a, ∃ B ∈ supportedOperators X b, ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      ‖toEuclideanLin W ψ - toEuclideanLin (A * B) ψ‖ ^ 2 ≤
        min 1 ((22 / 5 * ε + 15 / 2 * √(D * η)) / ‖regionState ψ b‖) := by
  have hne := nonempty_config_of_norm_eq_one hψ
  have hX (v : V) : Nonempty (X v) := hne.map fun σ ↦ σ v
  have hρb := regionState_posSemidef b ψ
  have ht : (regionState ψ b).trace = 1 := trace_regionState_eq_one hψ
  have hp : 0 < ‖regionState ψ b‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at ht
  have hp1 : ‖regionState ψ b‖ ≤ 1 := by simpa [ht] using hρb.l2_opNorm_le_trace_re
  obtain ⟨v, hv, hvp⟩ := hρb.exists_star_dotProduct_mulVec_eq_norm
  obtain ⟨E, hE, hE1, hEt, hEv⟩ := exists_effect_of_unit_vector hv (regionState ψ b)
  exact exists_contractions_norm_sub_sq_le_of_mass hab hac hcb hW hWu hK hK1 hL hL1
    hψ hφ hε hη hWKL hLφ h₁ h₂ h₃ h₄ hDa hDc hp hp1 hE hE1
    ((mul_le_of_le_one_left (norm_nonneg _) hEt.le).trans hb)
    (congrArg Complex.re (hEv.trans hvp)).symm.le

/-- **Flat marginal on the second endpoint.** If the purity equals
the largest eigenvalue, use the entire support as the effect. The
bound is then independent of both the support rank and the dimension
of `b`, including for a maximally mixed marginal. -/
theorem exists_contractions_norm_sub_sq_le_flat
    (hab : Disjoint a b) (hac : Disjoint a c)
    (hcb : Disjoint c b) {W K L : Matrix (Config X) (Config X) ℂ}
    (hW : W ∈ supportedOperators X (a ∪ b)) (hWu : Wᴴ * W = 1)
    (hK : K ∈ supportedOperators X (a ∪ c)) (hK1 : ‖K‖ ≤ 1)
    (hL : L ∈ supportedOperators X (c ∪ b)) (hL1 : ‖L‖ ≤ 1) {ψ φ : EuclideanSpace ℂ (Config X)}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {ε η D : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hWKL : ‖toEuclideanLin W ψ - toEuclideanLin (K * L) ψ‖ ≤ ε)
    (hLφ : ‖toEuclideanLin L ψ - φ‖ ≤ ε)
    (h₁ : HasCorrelationsLE ψ a b η) (h₂ : HasCorrelationsLE ψ (a ∪ b) c η)
    (h₃ : HasCorrelationsLE ψ c b η) (h₄ : HasCorrelationsLE φ c b η)
    (hDa : (Fintype.card (RegionConfig X a) : ℝ) ≤ D)
    (hDc : (Fintype.card (RegionConfig X c) : ℝ) ≤ D)
    (hb : ‖regionState φ b‖ ≤ ‖regionState ψ b‖)
    (hflat : (regionState ψ b * regionState ψ b).trace.re = ‖regionState ψ b‖) :
    ∃ A ∈ supportedOperators X a, ∃ B ∈ supportedOperators X b, ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      ‖toEuclideanLin W ψ - toEuclideanLin (A * B) ψ‖ ^ 2 ≤
        min 1 ((22 / 5 * ε + 15 / 2 * √(D * η))) := by
  let ρ := regionState ψ b
  have ht : ρ.trace = 1 := trace_regionState_eq_one hψ
  have hp : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at ht
  have hE : (‖ρ‖⁻¹ • ρ).PosSemidef := (regionState_posSemidef b ψ).smul (by positivity)
  have hE1 : ‖‖ρ‖⁻¹ • ρ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  have hσp : (‖ρ‖⁻¹ • ρ).trace.re * ‖regionState φ b‖ ≤ 1 := by
    rw [trace_smul, ht, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one,
      inv_mul_le_iff₀ hp, mul_one]
    exact hb
  have he : 1 ≤ ((‖ρ‖⁻¹ • ρ) * ρ).trace.re := by
    rw [Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul, hflat,
      inv_mul_cancel₀ hp.ne']
  simpa only [div_one] using exists_contractions_norm_sub_sq_le_of_mass hab hac hcb hW hWu
    hK hK1 hL hL1 hψ hφ hε hη hWKL hLφ h₁ h₂ h₃ h₄ hDa hDc zero_lt_one le_rfl hE hE1 hσp he

/-- **An operator on two far regions that factors through a third one is a product on the state.**
Let `a`, `b` and `c` be disjoint regions with at most `D` configurations each, and let `ψ` and `φ`
be unit vectors with correlations at most `η` between them. Let `W` be a unitary supported on
`a ∪ b`, and let `X` and `Y` be contractions supported on `a ∪ c` and on `c ∪ b` such that `W ψ` is
within `ε` of `X Y ψ` and `Y ψ` is within `ε` of `φ`. If the state of `φ` on `b` has at most the
norm of the state `ρ_b` of `ψ`, then there are contractions `A` supported on `a` and `B` supported
on `b` with `‖W ψ - A B ψ‖² ≤ (8 ε + 20 D² √η) (1 + 1 / ‖ρ_b‖)`. -/
theorem exists_contractions_norm_sub_sq_le (hab : Disjoint a b) (hac : Disjoint a c)
    (hcb : Disjoint c b) {W K L : Matrix (Config X) (Config X) ℂ}
    (hW : W ∈ supportedOperators X (a ∪ b)) (hWu : Wᴴ * W = 1)
    (hK : K ∈ supportedOperators X (a ∪ c)) (hK1 : ‖K‖ ≤ 1)
    (hL : L ∈ supportedOperators X (c ∪ b)) (hL1 : ‖L‖ ≤ 1) {ψ φ : EuclideanSpace ℂ (Config X)}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {ε η D : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hWKL : ‖toEuclideanLin W ψ - toEuclideanLin (K * L) ψ‖ ≤ ε)
    (hLφ : ‖toEuclideanLin L ψ - φ‖ ≤ ε)
    (h₁ : HasCorrelationsLE ψ a b η) (h₂ : HasCorrelationsLE ψ (a ∪ b) c η)
    (h₃ : HasCorrelationsLE ψ c b η) (h₄ : HasCorrelationsLE φ c b η)
    (hDa : (Fintype.card (RegionConfig X a) : ℝ) ≤ D)
    (hDb : (Fintype.card (RegionConfig X b) : ℝ) ≤ D)
    (hDc : (Fintype.card (RegionConfig X c) : ℝ) ≤ D)
    (hb : ‖regionState φ b‖ ≤ ‖regionState ψ b‖) :
    ∃ A ∈ supportedOperators X a, ∃ B ∈ supportedOperators X b, ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      ‖toEuclideanLin W ψ - toEuclideanLin (A * B) ψ‖ ^ 2 ≤
        (8 * ε + 20 * D ^ 2 * √η) * (1 + 1 / ‖regionState ψ b‖) := by
  -- This upper bound is retained only for compatibility with the original theorem.
  let _ := hη1
  obtain ⟨A, hA, B, hB, ha, hb', he⟩ := exists_contractions_norm_sub_sq_le_sqrt_dim
    hab hac hcb hW hWu hK hK1 hL hL1 hψ hφ hε hη hWKL hLφ h₁ h₂ h₃ h₄ hDa hDc hb
  refine ⟨A, hA, B, hB, ha, hb', he.trans ((min_le_right _ _).trans ?_)⟩
  have hne := nonempty_config_of_norm_eq_one hψ
  have hX (v : V) : Nonempty (X v) := hne.map fun σ ↦ σ v
  have hD1 : 1 ≤ D := le_trans (by exact_mod_cast Fintype.card_pos) hDb
  have hD : 0 ≤ D := zero_le_one.trans hD1
  have hs : √D ≤ D ^ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨sq_nonneg _, by nlinarith [one_le_pow₀ hD1 (n := 2)]⟩
  rw [Real.sqrt_mul hD, div_eq_mul_one_div _ ‖regionState ψ b‖, ← mul_assoc (15 / 2 : ℝ)]
  gcongr <;> linarith

end ManyBody
