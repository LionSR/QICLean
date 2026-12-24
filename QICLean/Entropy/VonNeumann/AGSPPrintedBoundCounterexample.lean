/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Schmidt.Rank
public import QICLean.Algebra.OperatorSchmidt.Basic
public import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Entropy.VonNeumann.EntropyDecomposition

/-!
# Counterexample to the printed small-shrinking AGSP entropy bound

Formalizes the two-qubit Bell-state counterexample refuting the printed uniform
parameter dependence in Lemma 2.3 (`lem:S`, equation `eq:Sb`) of Arad, Kitaev,
Landau, and Vazirani, arXiv:1301.1162v1.

On \(\mathbb C^2 \otimes \mathbb C^2\), take
\(\Gamma = (|00\rangle + |11\rangle) / \sqrt{2}\),
\(P = |\Gamma\rangle\langle\Gamma|\), \(H = I - P\), \(\phi = |00\rangle\),
and \(K_s = s I + (1 - s) P = I - (1 - s) H\) for \(0 < s \le 1 / \sqrt{8}\).
Then \(H\) is a positive contraction with unique ground vector \(\Gamma\) and
gap one; \(K_s\) is a positive contraction fixing \(\Gamma\), scaling
\(\Gamma^\perp\) by \(s\), and having operator-Schmidt rank \(4\), with
\(4 s^2 \le 1 / 2\), overlap \(1 / \sqrt{2}\), and reduced entropy \(\log 2\).
At \(s = 2^{-t}\) (\(t \ge 2\)) the printed quotient forces \(2 t \le C\).

## References

* AKLV, arXiv:1301.1162v1, Definition 2.1 (`def:AGSP`), Lemma 2.3 (`lem:S`,
  `eq:Sb`), lines 296–348; `docs/paper-gaps/aklv13_entropy_small_shrinking.tex`.
-/

@[expose] public section

open scoped BigOperators Matrix InnerProductSpace ComplexOrder

namespace Matrix

/-- The two-qubit Bell vector \((|00\rangle + |11\rangle) / \sqrt{2}\) on
`Fin 2 × Fin 2`. Source: `docs/paper-gaps/aklv13_entropy_small_shrinking.tex`,
equation `eq:aklv13_entropy_small_shrinking_bell_hamiltonian`. -/
noncomputable def agspBellVec : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p ↦ if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

/-- The unit product vector \(|00\rangle\) on `Fin 2 × Fin 2`.
Source: `docs/paper-gaps/aklv13_entropy_small_shrinking.tex`, lines 76–78. -/
def agspProductVec : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p ↦ if p.1 = 0 ∧ p.2 = 0 then 1 else 0

/-- The rank-one orthogonal projection \(|\Gamma\rangle\langle\Gamma|\). -/
noncomputable def agspBellProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  vecMulVec (WithLp.ofLp agspBellVec) (star (WithLp.ofLp agspBellVec))

/-- The two-site gapped Hamiltonian \(I - |\Gamma\rangle\langle\Gamma|\). -/
noncomputable def agspBellHamiltonian : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  1 - agspBellProj

/-- The approximate ground-space projection family
\(K_s = s I + (1 - s) |\Gamma\rangle\langle\Gamma|\).
Source: `docs/paper-gaps/aklv13_entropy_small_shrinking.tex`, equation
`eq:aklv13_entropy_small_shrinking_agsp_family`. -/
noncomputable def agspBellOperator (s : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (s : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
    ((1 - s : ℝ) : ℂ) • agspBellProj

/-- The Bell vector `agspBellVec` has unit Euclidean norm. -/
theorem agspBellVec_norm : ‖agspBellVec‖ = 1 := by
  have hsq : ‖agspBellVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, agspBellVec, WithLp.ofLp_toLp, ↓reduceIte,
      Fin.zero_ne_one, one_ne_zero, norm_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
    norm_num
  nlinarith [norm_nonneg agspBellVec]

/-- The product vector `agspProductVec` has unit Euclidean norm. -/
theorem agspProductVec_norm : ‖agspProductVec‖ = 1 := by
  have hsq : ‖agspProductVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp [Fin.sum_univ_two, agspProductVec]
  nlinarith [norm_nonneg agspProductVec]

/-- The product vector `agspProductVec` has Schmidt rank at most one. -/
theorem schmidtRank_agspProductVec_le_one :
    schmidtRank (WithLp.ofLp agspProductVec) ≤ 1 := by
  have hprod : WithLp.ofLp agspProductVec =
      fun p : Fin 2 × Fin 2 ↦
        (if p.1 = 0 then (1 : ℂ) else 0) * (if p.2 = 0 then (1 : ℂ) else 0) := by
    ext ⟨i, j⟩; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [agspProductVec, hi, hj]
  rw [hprod]
  exact schmidtRank_product_le_one
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0)
    (fun j : Fin 2 ↦ if j = 0 then (1 : ℂ) else 0)

/-- The overlap between `agspBellVec` and `agspProductVec` has modulus
\(1 / \sqrt{2}\). -/
theorem norm_inner_agspBellVec_agspProductVec :
    ‖⟪agspBellVec, agspProductVec⟫_ℂ‖ = (Real.sqrt 2)⁻¹ := by
  have hinner : ⟪agspBellVec, agspProductVec⟫_ℂ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, agspBellVec, agspProductVec]
  rw [hinner, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]

/-- The reduced density matrix of `agspBellVec` is \(\frac{1}{2} I_2\). -/
theorem agspBellReduced_eq :
    schmidtCoeffMatrix (WithLp.ofLp agspBellVec) *
        (schmidtCoeffMatrix (WithLp.ofLp agspBellVec))ᴴ =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hC : schmidtCoeffMatrix (WithLp.ofLp agspBellVec) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; by_cases h : i = j <;> simp [schmidtCoeffMatrix, agspBellVec, h]
  rw [hC, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    smul_mul_smul_comm, mul_one]
  congr 1
  rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The reduced von Neumann entropy of `agspBellVec` equals \(\log 2\). -/
theorem vonNeumannEntropy_agspBellReduced :
    let C := schmidtCoeffMatrix (WithLp.ofLp agspBellVec)
    vonNeumannEntropy (C * Cᴴ) (posSemidef_self_mul_conjTranspose C).isHermitian =
      Real.log 2 := by
  let C := schmidtCoeffMatrix (WithLp.ofLp agspBellVec)
  have heq : C * Cᴴ = (((2 : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa [one_div] using agspBellReduced_eq
  have hρ : ((((2 : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian :=
    heq ▸ (posSemidef_self_mul_conjTranspose C).isHermitian
  change vonNeumannEntropy (C * Cᴴ) (posSemidef_self_mul_conjTranspose C).isHermitian = Real.log 2
  rw [vonNeumannEntropy_congr heq (posSemidef_self_mul_conjTranspose C).isHermitian hρ,
    vonNeumannEntropy_inv_card_smul_one 2 (Fintype.card_fin 2) (by norm_num) hρ]
  norm_num

private theorem inner_agspBellVec_self : ⟪agspBellVec, agspBellVec⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, agspBellVec_norm]; norm_num

private theorem agspBellProj_toEuclideanLin (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    Matrix.toEuclideanLin agspBellProj ψ = ⟪agspBellVec, ψ⟫_ℂ • agspBellVec := by
  apply WithLp.ofLp_injective
  have hdot : star (WithLp.ofLp agspBellVec) ⬝ᵥ WithLp.ofLp ψ = ⟪agspBellVec, ψ⟫_ℂ := by
    rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  change agspBellProj *ᵥ WithLp.ofLp ψ = ⟪agspBellVec, ψ⟫_ℂ • WithLp.ofLp agspBellVec
  rw [agspBellProj, vecMulVec_mulVec, hdot]; ext p; simp [smul_eq_mul, mul_comm]

/-- The two-site Hamiltonian `agspBellHamiltonian` is a positive contraction
with ground energy zero, unique ground vector `agspBellVec` up to scalar
factor, and eigenvalue one on the orthogonal complement of `agspBellVec`. -/
theorem agspBellHamiltonian_spectral_spec :
    agspBellHamiltonian.PosSemidef ∧ (1 - agspBellHamiltonian).PosSemidef ∧
      Matrix.toEuclideanLin agspBellHamiltonian agspBellVec = 0 ∧
      (∀ ψ : EuclideanSpace ℂ (Fin 2 × Fin 2),
        ⟪agspBellVec, ψ⟫_ℂ = 0 → Matrix.toEuclideanLin agspBellHamiltonian ψ = ψ) ∧
      (∀ ψ : EuclideanSpace ℂ (Fin 2 × Fin 2),
        Matrix.toEuclideanLin agspBellHamiltonian ψ = 0 ↔
          ψ = ⟪agspBellVec, ψ⟫_ℂ • agspBellVec) := by
  have hP_psd : agspBellProj.PosSemidef := posSemidef_vecMulVec_self_star (WithLp.ofLp agspBellVec)
  have hP_idem : agspBellProj * agspBellProj = agspBellProj := by
    have hself : star (WithLp.ofLp agspBellVec) ⬝ᵥ WithLp.ofLp agspBellVec = 1 := by
      have h1 := inner_agspBellVec_self; rw [PiLp.inner_apply] at h1
      simpa only [dotProduct, Pi.star_apply, RCLike.inner_apply, Complex.star_def,
        mul_comm] using h1
    rw [agspBellProj, vecMulVec_mul_vecMulVec, hself, one_smul]
  have hH_sq : agspBellHamiltonianᴴ * agspBellHamiltonian = agspBellHamiltonian := by
    rw [agspBellHamiltonian, (isHermitian_one.sub hP_psd.isHermitian).eq, sub_mul, mul_sub,
      mul_sub]
    simp only [mul_one, one_mul, hP_idem]; abel
  have hact (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
      Matrix.toEuclideanLin agspBellHamiltonian ψ =
        ψ - ⟪agspBellVec, ψ⟫_ℂ • agspBellVec := by
    rw [agspBellHamiltonian, map_sub, LinearMap.sub_apply, agspBellProj_toEuclideanLin]
    congr 1; ext p; simp [toEuclideanLin]
  refine ⟨hH_sq ▸ posSemidef_conjTranspose_mul_self agspBellHamiltonian,
    by simpa [agspBellHamiltonian] using hP_psd,
    by rw [hact, inner_agspBellVec_self, one_smul, sub_self],
    fun ψ hψ ↦ by simp [hact, hψ], fun ψ ↦ by rw [hact, sub_eq_zero]⟩

/-- Identity \(K_s = I - (1 - s) H\). -/
theorem agspBellOperator_eq_one_sub_hamiltonian (s : ℝ) :
    agspBellOperator s = 1 - ((1 - s : ℝ) : ℂ) • agspBellHamiltonian := by
  ext i j
  by_cases h : i = j
  · simp [agspBellOperator, agspBellHamiltonian, h]; ring
  · simp [agspBellOperator, agspBellHamiltonian, h]

/-- Every operator `agspBellOperator s` is Hermitian. -/
theorem agspBellOperator_isHermitian (s : ℝ) : (agspBellOperator s).IsHermitian := by
  have hP := (posSemidef_vecMulVec_self_star (WithLp.ofLp agspBellVec)).isHermitian
  rw [agspBellOperator]
  exact (isHermitian_one.smul (isSelfAdjoint_iff.mpr (Complex.conj_ofReal s))).add
    (hP.smul (isSelfAdjoint_iff.mpr (Complex.conj_ofReal (1 - s))))

/-- For \(0 \le s \le 1\), `agspBellOperator s` is positive semidefinite. -/
theorem agspBellOperator_posSemidef {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (agspBellOperator s).PosSemidef := by
  have heq : agspBellOperator s =
      s • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        (1 - s : ℝ) • agspBellProj := by
    ext i j; simp [agspBellOperator, Complex.real_smul]
  rw [heq]
  exact (PosSemidef.one.smul hs0).add
    ((posSemidef_vecMulVec_self_star (WithLp.ofLp agspBellVec)).smul (sub_nonneg.mpr hs1))

/-- For \(s \le 1\), `agspBellOperator s` satisfies \(K_s \le I\). -/
theorem agspBellOperator_le_one {s : ℝ} (hs1 : s ≤ 1) :
    (1 - agspBellOperator s).PosSemidef := by
  have hsub : 1 - agspBellOperator s = (1 - s : ℝ) • agspBellHamiltonian := by
    rw [agspBellOperator_eq_one_sub_hamiltonian, sub_sub_cancel]
    ext i j; simp [Complex.real_smul]
  rw [hsub]
  exact agspBellHamiltonian_spectral_spec.1.smul (sub_nonneg.mpr hs1)

private theorem agspBellOperator_toEuclideanLin (s : ℝ)
    (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    Matrix.toEuclideanLin (agspBellOperator s) ψ =
      (s : ℂ) • ψ + ((1 - s : ℝ) : ℂ) • (⟪agspBellVec, ψ⟫_ℂ • agspBellVec) := by
  have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ψ = ψ := by
    ext p; simp [toEuclideanLin]
  rw [agspBellOperator, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, h1, agspBellProj_toEuclideanLin]

/-- The operator `agspBellOperator s` fixes `agspBellVec`. -/
theorem agspBellOperator_mulVec_bell (s : ℝ) :
    Matrix.toEuclideanLin (agspBellOperator s) agspBellVec = agspBellVec := by
  rw [agspBellOperator_toEuclideanLin, inner_agspBellVec_self, one_smul, ← add_smul]; norm_num

/-- On \(\Gamma^\perp\), `agspBellOperator s` scales vectors by \(s\). -/
theorem agspBellOperator_mulVec_of_ortho (s : ℝ)
    {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} (hψ : ⟪agspBellVec, ψ⟫_ℂ = 0) :
    Matrix.toEuclideanLin (agspBellOperator s) ψ = (s : ℂ) • ψ := by
  rw [agspBellOperator_toEuclideanLin, hψ, zero_smul, smul_zero, add_zero]

/-- On every vector orthogonal to `agspBellVec`, `agspBellOperator s` preserves
orthogonality and scales the squared norm by \(s^2\). -/
theorem agspBellOperator_perp_shrinking (s : ℝ)
    {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} (hψ : ⟪agspBellVec, ψ⟫_ℂ = 0) :
    ⟪agspBellVec, Matrix.toEuclideanLin (agspBellOperator s) ψ⟫_ℂ = 0 ∧
      ‖Matrix.toEuclideanLin (agspBellOperator s) ψ‖ ^ 2 = s ^ 2 * ‖ψ‖ ^ 2 := by
  rw [agspBellOperator_mulVec_of_ortho s hψ, inner_smul_right, hψ, mul_zero,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact ⟨rfl, rfl⟩

/-- For \(0 \le s < 1\), `agspBellOperator s` has operator-Schmidt rank four:
its realignment matrix \(\frac{1 - s}{2} I_4 + s v v^{\mathsf T}\) with
\(v = (1, 0, 0, 1)^{\mathsf T}\) is positive definite and invertible.

Source: `docs/paper-gaps/aklv13_entropy_small_shrinking.tex`, equation
`eq:aklv13_entropy_small_shrinking_coefficient_matrix`. -/
theorem operatorSchmidtRank_agspBellOperator {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Matrix.operatorSchmidtRank (agspBellOperator s) = 4 := by
  rw [operatorSchmidtRank_eq_rank_realignment]
  let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((1 - s) / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      s • vecMulVec v (star v)
  have hsqrt : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hR_eq :
      (fun (ij kl : Fin 2 × Fin 2) ↦ agspBellOperator s (ij.1, kl.1) (ij.2, kl.2)) = R := by
    ext ⟨i, j⟩ ⟨k, l⟩
    have h1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i, k) (j, l) =
        vecMulVec v (star v) (i, j) (k, l) := by
      by_cases hij : i = j <;> by_cases hkl : k = l <;>
        simp [Matrix.one_apply, v, vecMulVec_apply, hij, hkl]
    have h2 : agspBellProj (i, k) (j, l) =
        (2 : ℂ)⁻¹ * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i, j) (k, l) := by
      by_cases hik : i = k <;> by_cases hjl : j = l <;>
        simp [Matrix.one_apply, agspBellProj, agspBellVec, vecMulVec_apply, hik, hjl, hsqrt]
    simp only [R, agspBellOperator, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul, h1, h2]
    push_cast; ring
  have hR_pd : R.PosDef :=
    (PosDef.one.smul (by linarith : (0 : ℝ) < (1 - s) / 2)).add_posSemidef
      ((posSemidef_vecMulVec_self_star v).smul hs0)
  rw [hR_eq, Matrix.rank_of_isUnit R hR_pd.isUnit]; decide

private theorem printed_agsp_bound_at_inv_two_pow (C : ℝ) {t : ℕ} (ht : 2 ≤ t) :
    let s : ℝ := ((2 : ℝ) ^ t)⁻¹
    0 < s ∧ s ≤ (Real.sqrt 8)⁻¹ ∧
      C * (Real.log (‖⟪agspBellVec, agspProductVec⟫_ℂ‖)⁻¹ / Real.log (s ^ 2)⁻¹) *
        Real.log (Matrix.operatorSchmidtRank (agspBellOperator s) : ℝ) =
      (C / (2 * (t : ℝ))) * Real.log 2 := by
  let s : ℝ := ((2 : ℝ) ^ t)⁻¹
  have hs0 : 0 < s := by positivity
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ t := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
  have hs_le : s ≤ (Real.sqrt 8)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr (by norm_num))
    (((Real.sqrt_le_left (by norm_num)).mpr (by norm_num : (8 : ℝ) ≤ 4 ^ 2)).trans hpow)
  have hosr : Matrix.operatorSchmidtRank (agspBellOperator s) = 4 :=
    operatorSchmidtRank_agspBellOperator hs0.le ((inv_lt_one_iff₀).mpr (Or.inr (by linarith)))
  have hlog_overlap :
      Real.log (‖⟪agspBellVec, agspProductVec⟫_ℂ‖)⁻¹ = Real.log 2 / 2 := by
    rw [norm_inner_agspBellVec_agspProductVec, inv_inv, Real.log_sqrt (by norm_num)]
  have hlog_delta : Real.log (s ^ 2)⁻¹ = 2 * (t : ℝ) * Real.log 2 := by
    have hinv : (s ^ 2)⁻¹ = (2 : ℝ) ^ (2 * t) := by
      dsimp only [s]; rw [inv_pow, inv_inv, ← pow_mul, mul_comm]
    rw [hinv, Real.log_pow]; push_cast; ring
  have hlog_osr : Real.log (Matrix.operatorSchmidtRank (agspBellOperator s) : ℝ) =
      2 * Real.log 2 := by
    rw [hosr, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  refine ⟨hs0, hs_le, ?_⟩
  rw [hlog_overlap, hlog_delta, hlog_osr]; field_simp [hlog2, ht0]

/-- Bundled witness of the two-qubit Bell counterexample on
\(0 < s \le 1 / \sqrt{8}\): all AGSP hypotheses hold with attained shrinking
\(s^2\), exact operator-Schmidt rank \(4\), and \(4 s^2 \le 1 / 2\), whereas
for every constant \(C\) the printed Lemma 2.3 bound strictly fails at
\(s = 2^{-t}\) for some \(t \ge 2\).
Source: `docs/paper-gaps/aklv13_entropy_small_shrinking.tex`, lines 36–88. -/
theorem agspBellOperator_counterexample :
    (∀ s : ℝ, 0 < s → s ≤ (Real.sqrt 8)⁻¹ →
      ‖agspBellVec‖ = 1 ∧ ‖agspProductVec‖ = 1 ∧
      schmidtRank (WithLp.ofLp agspProductVec) ≤ 1 ∧
      Matrix.toEuclideanLin (agspBellOperator s) agspBellVec = agspBellVec ∧
      0 < s ^ 2 ∧ s ^ 2 < 1 ∧
      (∀ ψ : EuclideanSpace ℂ (Fin 2 × Fin 2), ⟪agspBellVec, ψ⟫_ℂ = 0 →
        ⟪agspBellVec, Matrix.toEuclideanLin (agspBellOperator s) ψ⟫_ℂ = 0 ∧
        ‖Matrix.toEuclideanLin (agspBellOperator s) ψ‖ ^ 2 = s ^ 2 * ‖ψ‖ ^ 2) ∧
      (∃ ψ : EuclideanSpace ℂ (Fin 2 × Fin 2),
        ‖ψ‖ = 1 ∧ ⟪agspBellVec, ψ⟫_ℂ = 0 ∧
        ‖Matrix.toEuclideanLin (agspBellOperator s) ψ‖ ^ 2 = s ^ 2) ∧
      Matrix.operatorSchmidtRank (agspBellOperator s) = 4 ∧
      (4 : ℝ) * s ^ 2 ≤ 1 / 2 ∧ 0 < ‖⟪agspBellVec, agspProductVec⟫_ℂ‖) ∧
    (∀ C : ℝ, ∃ t : ℕ, 2 ≤ t ∧
      let s : ℝ := ((2 : ℝ) ^ t)⁻¹
      let C_Γ := schmidtCoeffMatrix (WithLp.ofLp agspBellVec)
      0 < s ∧ s ≤ (Real.sqrt 8)⁻¹ ∧
      C * (Real.log (‖⟪agspBellVec, agspProductVec⟫_ℂ‖)⁻¹ / Real.log (s ^ 2)⁻¹) *
        Real.log (Matrix.operatorSchmidtRank (agspBellOperator s) : ℝ) <
      vonNeumannEntropy (C_Γ * C_Γᴴ)
        (posSemidef_self_mul_conjTranspose C_Γ).isHermitian) := by
  refine ⟨?_, ?_⟩
  · intro s hs0 hs_le
    have hsq_le : s ^ 2 ≤ 1 / 8 := by
      have hpos : (0 : ℝ) < (Real.sqrt 8)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
      have h1 : s ^ 2 ≤ ((Real.sqrt 8)⁻¹) ^ 2 := sq_le_sq' (by linarith) hs_le
      rwa [inv_pow, Real.sq_sqrt (by norm_num), ← one_div] at h1
    let ψ₀ : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
      WithLp.toLp 2 fun p ↦ if p.1 = 0 ∧ p.2 = 1 then 1 else 0
    have hψ₀_norm : ‖ψ₀‖ = 1 := by
      have hsq : ‖ψ₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp [Fin.sum_univ_two, ψ₀]
      nlinarith only [hsq, norm_nonneg ψ₀]
    have hψ₀_ortho : ⟪agspBellVec, ψ₀⟫_ℂ = 0 := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]; simp [Fin.sum_univ_two, agspBellVec, ψ₀]
    refine ⟨agspBellVec_norm, agspProductVec_norm, schmidtRank_agspProductVec_le_one,
      agspBellOperator_mulVec_bell s, sq_pos_of_pos hs0, by linarith,
      fun ψ hψ ↦ agspBellOperator_perp_shrinking s hψ,
      ⟨ψ₀, hψ₀_norm, hψ₀_ortho,
        by simpa [hψ₀_norm] using (agspBellOperator_perp_shrinking s hψ₀_ortho).2⟩,
      operatorSchmidtRank_agspBellOperator hs0.le (by nlinarith), by linarith,
      by rw [norm_inner_agspBellVec_agspProductVec]; positivity⟩
  · intro C
    obtain ⟨n, hn⟩ := exists_nat_gt (C / 2)
    let t : ℕ := max 2 n
    have ht2 : 2 ≤ t := le_max_left 2 n
    have htC : C < 2 * (t : ℝ) := by
      have : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_max_right 2 n
      linarith
    obtain ⟨hs0, hs_le, heval⟩ := printed_agsp_bound_at_inv_two_pow C ht2
    refine ⟨t, ht2, hs0, hs_le, ?_⟩
    rw [vonNeumannEntropy_agspBellReduced, heval]
    have h2t_pos : 0 < 2 * (t : ℝ) := by
      have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      positivity
    simpa [one_mul] using mul_lt_mul_of_pos_right ((div_lt_one h2t_pos).mpr htC)
      (Real.log_pos (by norm_num))

/-- No uniform constant \(C\) makes the printed AKLV13 Lemma 2.3 (`lem:S`,
equation `eq:Sb`) quotient bound hold on \(0 < s \le 1 / \sqrt{8}\).

Source: `docs/paper-gaps/aklv13_entropy_small_shrinking.tex`, equation
`eq:aklv13_entropy_small_shrinking_entropy_substitution`. -/
theorem not_exists_uniform_printed_agsp_entropy_bound :
    ¬ ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ (Real.sqrt 8)⁻¹ →
      let C_Γ := schmidtCoeffMatrix (WithLp.ofLp agspBellVec)
      vonNeumannEntropy (C_Γ * C_Γᴴ)
          (posSemidef_self_mul_conjTranspose C_Γ).isHermitian ≤
        C * (Real.log (‖⟪agspBellVec, agspProductVec⟫_ℂ‖)⁻¹ /
          Real.log (s ^ 2)⁻¹) *
          Real.log (Matrix.operatorSchmidtRank (agspBellOperator s) : ℝ) := by
  rintro ⟨C, hC⟩
  obtain ⟨t, _, hs0, hs_le, hlt⟩ := agspBellOperator_counterexample.2 C
  exact not_le_of_gt hlt (hC ((2 : ℝ) ^ t)⁻¹ hs0 hs_le)

end Matrix
