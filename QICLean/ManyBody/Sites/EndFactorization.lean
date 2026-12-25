/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionIndependence
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Norm.RootChannel
import QICLean.Analysis.TraceInequality.ProductFactorization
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

The states on the regions enter only through their dimension and through the norm of the state on
`b`, and the error is the square root of the correlations times the square of the dimension.

## Main definitions

* `ManyBody.HasCorrelationsLE`: the correlations of a vector between two regions are small.

## Main results

* `ManyBody.exists_contractions_norm_sub_sq_le`: the factorization.

## References

* N. Schuch, D. Pérez-García and I. Cirac, *Classifying quantum phases using matrix product states
  and projected entangled pair states*, arXiv:1010.3732, Section II.C, for the use of the operators
  at the ends of an arc.
-/

@[expose] public section

open Matrix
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
private noncomputable def pairState (h : Disjoint P Q) (ψ : EuclideanSpace ℂ (Config X)) :
    Matrix (RegionConfig X P × RegionConfig X Q) (RegionConfig X P × RegionConfig X Q) ℂ :=
  (regionState ψ (P ∪ Q)).submatrix (regionUnionEquiv h).symm (regionUnionEquiv h).symm

private theorem trace_pairState_mul (h : Disjoint P Q) (ψ : EuclideanSpace ℂ (Config X))
    (K : Matrix (RegionConfig X P × RegionConfig X Q) (RegionConfig X P × RegionConfig X Q) ℂ) :
    (pairState h ψ * K).trace = ⟪ψ, toEuclideanLin (placePair h K) ψ⟫_ℂ :=
  trace_regionState_submatrix_mul _ _ _

/-- Small correlations between two regions make the joint state close to the product of the two
states in trace norm, at the cost of the square of the dimension of the first region. -/
private theorem traceNorm_pairState_sub_le (h : Disjoint P Q) {ψ : EuclideanSpace ℂ (Config X)}
    {η : ℝ} (hη : 0 ≤ η) (hcorr : HasCorrelationsLE ψ P Q η) :
    traceNorm (pairState h ψ - regionState ψ P ⊗ₖ regionState ψ Q) ≤
      (Fintype.card (RegionConfig X P) : ℝ) ^ 2 * η := by
  refine traceNorm_le_of_forall_kronecker (fun A B ↦ ?_) hη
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

/-- The state of a vector on three disjoint regions, on the product of their configurations. -/
private noncomputable def tripleState (hab : Disjoint a b) (hc : Disjoint (a ∪ b) c)
    (ψ : EuclideanSpace ℂ (Config X)) :
    Matrix ((RegionConfig X a × RegionConfig X b) × RegionConfig X c)
      ((RegionConfig X a × RegionConfig X b) × RegionConfig X c) ℂ :=
  (pairState hc ψ).submatrix ((regionUnionEquiv hab).prodCongr (Equiv.refl _)).symm
    ((regionUnionEquiv hab).prodCongr (Equiv.refl _)).symm

private theorem trace_tripleState_mul (hab : Disjoint a b) (hc : Disjoint (a ∪ b) c)
    (ψ : EuclideanSpace ℂ (Config X))
    (K : Matrix ((RegionConfig X a × RegionConfig X b) × RegionConfig X c)
      ((RegionConfig X a × RegionConfig X b) × RegionConfig X c) ℂ) :
    (tripleState hab hc ψ * K).trace = ⟪ψ, toEuclideanLin (placeTriple hab hc K) ψ⟫_ℂ := by
  rw [placeTriple, ← trace_pairState_mul, tripleState]
  set e := (regionUnionEquiv (β := X) hab).prodCongr (Equiv.refl (RegionConfig X c))
  have h : (pairState hc ψ).submatrix e.symm e.symm * K =
      (pairState hc ψ * K.submatrix e e).submatrix e.symm e.symm := by
    rw [← submatrix_mul_equiv _ _ _ e.symm, submatrix_submatrix]
    simp
  rw [h, trace_submatrix_equiv]

/-- Small correlations between three regions make the joint state close to the product of the three
states. -/
private theorem traceNorm_tripleState_sub_le (hab : Disjoint a b) (hc : Disjoint (a ∪ b) c)
    {ψ : EuclideanSpace ℂ (Config X)} (hψ : ‖ψ‖ = 1) {η : ℝ} (hη : 0 ≤ η)
    (h₁ : HasCorrelationsLE ψ a b η) (h₂ : HasCorrelationsLE ψ (a ∪ b) c η) :
    traceNorm (tripleState hab hc ψ -
      (regionState ψ a ⊗ₖ regionState ψ b) ⊗ₖ regionState ψ c) ≤
      ((Fintype.card (RegionConfig X (a ∪ b)) : ℝ) ^ 2 +
        (Fintype.card (RegionConfig X a) : ℝ) ^ 2) * η := by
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
  rw [hsplit, add_mul]
  refine (traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [traceNorm_reindex]
    exact traceNorm_pairState_sub_le hc hη h₂
  · rw [traceNorm_kronecker, hc1, mul_one]
    exact traceNorm_pairState_sub_le hab hη h₁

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
  have hc : Disjoint (a ∪ b) c := Finset.disjoint_union_left.mpr ⟨hac, hcb.symm⟩
  have hne : Nonempty (Config X) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact one_ne_zero (hψ.symm.trans (by rw [Subsingleton.elim ψ 0, norm_zero]))
  have hX (v : V) : Nonempty (X v) := hne.map fun σ ↦ σ v
  obtain ⟨W', -, rfl⟩ := exists_eq_placePair hab hW
  obtain ⟨K', hK', rfl⟩ := exists_eq_placePair hac hK
  obtain ⟨L', hL', rfl⟩ := exists_eq_placePair hcb hL
  have hWu' : W'ᴴ * W' = 1 := by
    rw [← placePair_conjTranspose, ← placePair_mul] at hWu
    have h : (W'ᴴ * W').submatrix (regionUnionEquiv hab) (regionUnionEquiv hab) = 1 :=
      place_injective (X := X) (a ∪ b) (by rw [place_one]; exact hWu)
    have h' := congrArg (fun M ↦ M.submatrix (regionUnionEquiv hab).symm
      (regionUnionEquiv hab).symm) h
    simpa [submatrix_submatrix] using h'
  have hW1 : ‖W'‖ ≤ 1 := IsIsometry.l2_opNorm_le_one hWu'
  have hρb := regionState_posSemidef b ψ
  have hρb1 : (regionState ψ b).trace = 1 := trace_regionState_eq_one hψ
  obtain ⟨v, hv, hvp⟩ := hρb.exists_star_dotProduct_mulVec_eq_norm
  have hp : 0 < ‖regionState ψ b‖ := by
    rw [norm_pos_iff]
    intro h
    rw [h, trace_zero] at hρb1
    exact zero_ne_one hρb1
  have hD1 : 1 ≤ D := le_trans (by exact_mod_cast Fintype.card_pos) hDa
  have hsq : √η * √η = η := Real.mul_self_sqrt hη
  have hs0 := Real.sqrt_nonneg η
  have hs1 : √η ≤ 1 := Real.sqrt_le_one.mpr hη1
  have hcab : (Fintype.card (RegionConfig X (a ∪ b)) : ℝ) ≤ D ^ 2 := by
    rw [Fintype.card_congr (regionUnionEquiv hab), Fintype.card_prod, Nat.cast_mul, sq]
    gcongr
  -- the product of the three states
  have ht3 : traceNorm (tripleState hab hc ψ -
      (regionState ψ a ⊗ₖ regionState ψ b) ⊗ₖ regionState ψ c) ≤ 2 * D ^ 4 * η := by
    refine (traceNorm_tripleState_sub_le hab hc hψ hη h₁ h₂).trans ?_
    gcongr
    have h1 : (Fintype.card (RegionConfig X (a ∪ b)) : ℝ) ^ 2 ≤ (D ^ 2) ^ 2 := by gcongr
    have h2 : (Fintype.card (RegionConfig X a) : ℝ) ^ 2 ≤ D ^ 2 := by gcongr
    have h3 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD1 (by norm_num)
    nlinarith
  have hpair {P Q : Finset V} (h : Disjoint P Q) {x : EuclideanSpace ℂ (Config X)}
      (hx : HasCorrelationsLE x P Q η) (hP : (Fintype.card (RegionConfig X P) : ℝ) ≤ D) :
      traceNorm (pairState h x - regionState x P ⊗ₖ regionState x Q) ≤ D ^ 2 * η :=
    (traceNorm_pairState_sub_le h hη hx).trans (by gcongr)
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
  have hsqn {n : Type _} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : ‖M‖ ≤ 2) :
      ‖Mᴴ * M‖ ≤ 4 := by
    rw [l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg M]
  have hT₁ : (((regionState ψ a ⊗ₖ regionState ψ b) ⊗ₖ regionState ψ c) * (Fᴴ * F)).trace.re ≤
      (ε + 3 * D ^ 2 * √η) ^ 2 := by
    have h1 := (Complex.abs_re_le_norm _).trans (norm_trace_mul_sub_trace_mul_le ht3 (Fᴴ * F))
    have h2 : (tripleState hab hc ψ * (Fᴴ * F)).trace.re ≤ ε ^ 2 := by
      have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (toEuclideanLin (placeTriple hab hc F) ψ)
      have h4 : placeTriple hab hc Fᴴ = (placeTriple hab hc F)ᴴ := by
        rw [placeTriple, placeTriple, ← placePair_conjTranspose, conjTranspose_submatrix]
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
        ← toEuclideanLin_mul_apply, ← h4, ← placeTriple_mul, ← trace_tripleState_mul] at h3
      have h5 : (tripleState hab hc ψ * (Fᴴ * F)).trace.re =
          ‖toEuclideanLin (placeTriple hab hc F) ψ‖ ^ 2 := by
        rw [h3]; norm_cast
      rw [h5, hFplace, map_sub, LinearMap.sub_apply]
      gcongr
    rw [Complex.sub_re] at h1
    have h6 : 2 * D ^ 4 * η * ‖Fᴴ * F‖ ≤ 2 * D ^ 4 * η * 4 := by gcongr; exact hsqn hFn
    have h7 : (ε + 3 * D ^ 2 * √η) ^ 2 =
        ε ^ 2 + 6 * (ε * (D ^ 2 * √η)) + 9 * (D ^ 4 * η) := by
      linear_combination 9 * D ^ 4 * hsq
    have h8 : 0 ≤ ε * (D ^ 2 * √η) := by positivity
    have h9 : 0 ≤ D ^ 4 * η := by positivity
    linarith [(abs_le.mp h1).1]
  have hT₂ (Z : Matrix (RegionConfig X c × RegionConfig X b)
      (RegionConfig X c × RegionConfig X b) ℂ) :
      ‖((regionState ψ c ⊗ₖ regionState ψ b) * (L'ᴴ * Z * L')).trace -
        ((regionState φ c ⊗ₖ regionState φ b) * Z).trace‖ ≤ (2 * ε + 2 * (D ^ 2 * η)) * ‖Z‖ := by
    have h1 := norm_trace_mul_sub_trace_mul_le (hpair hcb h₃ hDc) (L'ᴴ * Z * L')
    have h2 := norm_trace_mul_sub_trace_mul_le (hpair hcb h₄ hDc) Z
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
    have h8 : D ^ 2 * η * ‖L'ᴴ * Z * L'‖ ≤ D ^ 2 * η * ‖Z‖ := by gcongr
    rw [norm_sub_rev] at h1
    refine (norm_sub_le_norm_sub_add_norm_sub _ (pairState hcb ψ * (L'ᴴ * Z * L')).trace _).trans
      ((add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ (pairState hcb φ * Z).trace _)
        _).trans ?_)
    linarith
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_contractions_re_trace_sub_kronecker_le hWu'
    (hK'.trans hK1) (hL'.trans hL1) (regionState_posSemidef a ψ) hρb (regionState_posSemidef c ψ)
    (regionState_posSemidef c φ) (trace_regionState_eq_one hψ) hρb1 (trace_regionState_eq_one hψ)
    (trace_regionState_eq_one hφ) hp (by positivity) (by positivity) hb hv hvp hT₁ hT₂
  refine ⟨place a A, place_mem_supportedOperators _, place b B, place_mem_supportedOperators _,
    (norm_place_le _).trans hA, (norm_place_le _).trans hB, ?_⟩
  have h1 := (Complex.abs_re_le_norm _).trans (norm_trace_mul_sub_trace_mul_le
    (hpair hab h₁ hDa) ((W' - A ⊗ₖ B)ᴴ * (W' - A ⊗ₖ B)))
  rw [Complex.sub_re, re_trace_pairState_mul_conjTranspose_mul, placePair_sub, placePair_kronecker,
    map_sub, LinearMap.sub_apply] at h1
  have hABn : ‖A ⊗ₖ B‖ ≤ 1 := by
    have h2 : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix (RegionConfig X b) (RegionConfig X b) ℂ)) *
        ((1 : Matrix (RegionConfig X a) (RegionConfig X a) ℂ) ⊗ₖ B) := by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [h2]
    exact l2_opNorm_mul_le_one _ _ ((l2_opNorm_kronecker_one_le A).trans hA)
      ((l2_opNorm_one_kronecker_le B).trans hB)
  have h2 : ‖(W' - A ⊗ₖ B)ᴴ * (W' - A ⊗ₖ B)‖ ≤ 4 :=
    hsqn ((norm_sub_le _ _).trans (by linarith))
  have h3 : D ^ 2 * η * ‖(W' - A ⊗ₖ B)ᴴ * (W' - A ⊗ₖ B)‖ ≤ D ^ 2 * η * 4 := by gcongr
  have h4 : D ^ 2 * η ≤ D ^ 2 * √η := by
    gcongr
    nlinarith
  have h5 : 0 ≤ 1 / ‖regionState ψ b‖ := by positivity
  have h6 : D ^ 2 * η ≤ D ^ 2 * √η * (1 + 1 / ‖regionState ψ b‖) :=
    h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have h7 : D ^ 2 * η * (1 + 1 / ‖regionState ψ b‖) ≤
      D ^ 2 * √η * (1 + 1 / ‖regionState ψ b‖) := by gcongr
  linarith [(abs_le.mp h1).2]

end ManyBody
