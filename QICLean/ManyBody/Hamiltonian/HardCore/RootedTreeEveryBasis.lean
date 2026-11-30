/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeMetric
import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeSpread

/-!
# The Hastings tree counterexample in every ground-space basis

The alternating Pauli fields cannot both have small off-diagonal entries in
any orthonormal basis. Summing the contributions on the last two levels of
the tree gives a lower bound exponential in depth. The final theorem combines
this bound with the graph, range, gap, spread, and actual Gaussian truncation.

Source: Sections 4–6 of `docs/paper-gaps/hastings05_tree_basis_counterexample.tex`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody.HardCore.RootedTree

/-- The lower left entry in the basis given by the columns of the unitary. -/
noncomputable def offDiagonalEntry (U : unitaryGroup (Fin 2) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ((U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * A * (U : Matrix (Fin 2) (Fin 2) ℂ)) 1 0

private theorem offDiagonalEntry_sub (U : unitaryGroup (Fin 2) ℂ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    offDiagonalEntry U (A - B) = offDiagonalEntry U A - offDiagonalEntry U B := by
  simp [offDiagonalEntry, Matrix.mul_sub, Matrix.sub_mul]

private theorem offDiagonalEntry_smul (U : unitaryGroup (Fin 2) ℂ) (c : ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    offDiagonalEntry U (c • A) = c * offDiagonalEntry U A := by
  simp [offDiagonalEntry]

private theorem unitary_column_sq (U : unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 i‖ ^ 2 +
      ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 i‖ ^ 2 = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  have h : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have h' := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A i i) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
    ite_true] at h'
  have hs (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, ← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _
  rw [hs, hs, ← Complex.ofReal_add, ← Complex.ofReal_one] at h'
  exact Complex.ofReal_injective h'

private theorem unitary_row_sq (U : unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    ‖(U : Matrix (Fin 2) (Fin 2) ℂ) i 0‖ ^ 2 +
      ‖(U : Matrix (Fin 2) (Fin 2) ℂ) i 1‖ ^ 2 = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  have h : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have h' := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A i i) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
    ite_true] at h'
  have hs (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _
  rw [hs, hs, ← Complex.ofReal_add, ← Complex.ofReal_one] at h'
  exact Complex.ofReal_injective h'

/-- No unitary change of basis makes both alternating Pauli matrices nearly diagonal. -/
theorem one_le_norm_offDiagonalEntry_paulis (U : unitaryGroup (Fin 2) ℂ) :
    1 ≤ ‖offDiagonalEntry U (depthPauli 0)‖ + ‖offDiagonalEntry U (depthPauli 1)‖ := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  let t : ℂ := star (M 0 1) * M 1 0
  let s : ℂ := star (M 1 1) * M 0 0
  have hx : offDiagonalEntry U (depthPauli 0) = t + s := by
    simp [offDiagonalEntry, depthPauli, t, s, M, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have hy : offDiagonalEntry U (depthPauli 1) = Complex.I * (s - t) := by
    simp [offDiagonalEntry, depthPauli, t, s, M, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hc₀ := unitary_column_sq U 0
  have hc₁ := unitary_column_sq U 1
  have hr₀ := unitary_row_sq U 0
  change ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 = 1 at hc₀
  change ‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2 = 1 at hc₁
  change ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 = 1 at hr₀
  have hct : ‖M 0 1‖ = ‖M 1 0‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    linarith)
  have hcs : ‖M 1 1‖ = ‖M 0 0‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    linarith)
  have hts : ‖t‖ + ‖s‖ = 1 := by
    simp only [t, s, norm_mul, norm_star, hct, hcs]
    nlinarith
  have ht : 2 * ‖t‖ ≤ ‖t + s‖ + ‖s - t‖ := by
    have h := norm_sub_le (t + s) (s - t)
    rw [show (t + s) - (s - t) = (2 : ℂ) * t by ring, norm_mul] at h
    norm_num at h ⊢
    exact h
  have hs : 2 * ‖s‖ ≤ ‖t + s‖ + ‖s - t‖ := by
    have h := norm_add_le (t + s) (s - t)
    rw [show (t + s) + (s - t) = (2 : ℂ) * s by ring, norm_mul] at h
    norm_num at h ⊢
    exact h
  rw [hx, hy, norm_mul, Complex.norm_I, one_mul]
  linarith

/-- The Pauli matrix at a given depth is determined by the parity of that depth. -/
private theorem depthPauli_pair (d : ℕ) :
    (depthPauli d = depthPauli 0 ∧ depthPauli (d + 1) = depthPauli 1) ∨
      (depthPauli d = depthPauli 1 ∧ depthPauli (d + 1) = depthPauli 0) := by
  by_cases h : d % 2 = 0
  · have h' : (d + 1) % 2 ≠ 0 := by omega
    exact Or.inl (by simp [depthPauli, h, h'])
  · have h' : (d + 1) % 2 = 0 := by omega
    exact Or.inr (by simp [depthPauli, h, h'])

/-- The last two levels contribute with weights one and two. Their normalized sum is at least
two thirds in every basis. -/
theorem two_thirds_le_last_two_coefficients (U : unitaryGroup (Fin 2) ℂ) (d : ℕ) :
    (2 / 3 : ℝ) ≤ 2 * ‖offDiagonalEntry U (depthPauli (d + 1))‖ +
      ‖offDiagonalEntry U (depthPauli d - (2 : ℂ) • depthPauli (d + 1))‖ := by
  have hp := one_le_norm_offDiagonalEntry_paulis U
  have hsum : 1 ≤ ‖offDiagonalEntry U (depthPauli d)‖ +
      ‖offDiagonalEntry U (depthPauli (d + 1))‖ := by
    rcases depthPauli_pair d with ⟨h, h'⟩ | ⟨h, h'⟩
    · rwa [h, h']
    · rwa [h, h', add_comm]
  let x := offDiagonalEntry U (depthPauli (d + 1))
  let y := offDiagonalEntry U (depthPauli d)
  rw [offDiagonalEntry_sub, offDiagonalEntry_smul]
  change (2 / 3 : ℝ) ≤ 2 * ‖x‖ + ‖y - 2 * x‖
  change 1 ≤ ‖y‖ + ‖x‖ at hsum
  have hy := norm_add_le (y - 2 * x) ((2 : ℂ) * x)
  rw [sub_add_cancel, norm_mul] at hy
  norm_num at hy
  linarith [norm_nonneg (y - 2 * x)]

private theorem hastingsMode_eq_root_mul_pow {L : ℕ} (v : Site 256 L) :
    hastingsMode v = hastingsMode (root : Site 256 L) * (1 / 128 : ℝ) ^ v.1.val := by
  rw [hastingsMode, hastingsMode, mode_root, mul_one]
  rfl

/-- The sum of the off-diagonal coefficients of the local ground compressions grows at least
as two to the depth minus two, in every unitary basis. -/
theorem pow_le_sum_norm_offDiagonalEntry_localTerm (n : ℕ) (U : unitaryGroup (Fin 2) ℂ) :
    (2 : ℝ) ^ n ≤ ∑ v : Site 256 (n + 2),
      ‖offDiagonalEntry U (compressGround (n + 2) (localTerm v))‖ := by
  let c := hastingsMode (root : Site 256 (n + 2))
  let x := ‖offDiagonalEntry U (depthPauli (n + 2))‖
  let z := ‖offDiagonalEntry U (depthPauli (n + 1) - (2 : ℂ) • depthPauli (n + 2))‖
  let g (d : Fin (n + 3)) : ℝ :=
    (c * (1 / 128 : ℝ) ^ d.val) *
      (if d.val = n + 2 then x else if d.val = n + 1 then z else 0)
  have hc := (hastingsMode_root_bounds (n + 2)).1
  change (3 / 4 : ℝ) ≤ c at hc
  have hcn : 0 ≤ c := by linarith
  have hgn (d : Fin (n + 3)) : 0 ≤ g d := by
    unfold g
    split_ifs <;> positivity
  have hterm (v : Site 256 (n + 2)) :
      g v.1 ≤ ‖offDiagonalEntry U (compressGround (n + 2) (localTerm v))‖ := by
    have hnorm : ‖hastingsComplexMode (n + 2) v‖ = c * (1 / 128 : ℝ) ^ v.1.val := by
      rw [hastingsComplexMode, Complex.norm_real, Real.norm_of_nonneg (hastingsMode_nonneg _),
        hastingsMode_eq_root_mul_pow]
    unfold g
    split_ifs with hd hd'
    · have hv : v ≠ root := by
        intro hv
        subst v
        change 0 = n + 2 at hd
        omega
      rw [compressGround_localTerm_leaf v hv hd, offDiagonalEntry_smul, norm_mul, hnorm]
      dsimp [x]
      rw [hd]
    · have hv : v ≠ root := by
        intro hv
        subst v
        change 0 = n + 1 at hd'
        omega
      have hl : v.1.val < n + 2 := by omega
      rw [compressGround_localTerm_internal v hv hl, offDiagonalEntry_smul, norm_mul, hnorm]
      dsimp [z]
      rw [hd']
    · simpa only [mul_zero] using
        (norm_nonneg (offDiagonalEntry U (compressGround (n + 2) (localTerm v))))
  have hweighted (d : ℕ) (a : ℝ) :
      (256 ^ d : ℕ) • ((c * (1 / 128 : ℝ) ^ d) * a) = c * 2 ^ d * a := by
    rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      (256 : ℝ) ^ d * (c * (1 / 128 : ℝ) ^ d * a) =
          c * ((256 : ℝ) ^ d * (1 / 128 : ℝ) ^ d) * a := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  have hg₁ : (256 ^ (n + 2) : ℕ) • g (Fin.last (n + 2)) = c * 2 ^ (n + 2) * x := by
    simpa only [g, Fin.val_last, ite_true, eq_self_iff_true] using hweighted (n + 2) x
  have hg₂ : (256 ^ (n + 1) : ℕ) • g (Fin.last (n + 1)).castSucc =
      c * 2 ^ (n + 1) * z := by
    have hne : n + 1 ≠ n + 2 := by omega
    simpa only [g, Fin.val_castSucc, Fin.val_last, ite_eq_right hne, ite_true,
      eq_self_iff_true] using
      hweighted (n + 1) z
  have hsum : c * 2 ^ (n + 1) * z + c * 2 ^ (n + 2) * x ≤
      ∑ v : Site 256 (n + 2), g v.1 := by
    rw [sum_depth (b := 256), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [hg₁, hg₂]
    have hnonneg : 0 ≤ ∑ j : Fin (n + 1), (256 ^ j.val : ℕ) • g j.castSucc.castSucc :=
      Finset.sum_nonneg fun j _ ↦ nsmul_nonneg (hgn _) _
    linarith
  have hcoeff := two_thirds_le_last_two_coefficients U (n + 1)
  change (2 / 3 : ℝ) ≤ 2 * x + z at hcoeff
  calc
    (2 : ℝ) ^ n ≤ c * 2 ^ (n + 1) * (2 * x + z) := by
      have hbase : 1 ≤ c * 2 * (2 / 3 : ℝ) := by linarith
      calc
        _ ≤ (2 : ℝ) ^ n * (c * 2 * (2 / 3 : ℝ)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ (2 : ℝ)^n)
        _ ≤ (2 : ℝ) ^ n * (c * 2 * (2 * x + z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoeff (by positivity))
            (by positivity)
        _ = _ := by rw [pow_succ]; ring
    _ = c * 2 ^ (n + 1) * z + c * 2 ^ (n + 2) * x := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
      ring
    _ ≤ ∑ v : Site 256 (n + 2), g v.1 := hsum
    _ ≤ _ := Finset.sum_le_sum fun v _ ↦ hterm v

/-- The off-diagonal part of the matrix in the columns of the chosen unitary. -/
noncomputable def offDiagonalInBasis (U : unitaryGroup (Fin 2) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let B := (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * A * (U : Matrix (Fin 2) (Fin 2) ℂ)
  B - diagonal B.diag

/-- The operator norm of the off-diagonal part bounds the modulus of its lower-left entry. -/
theorem norm_offDiagonalEntry_le_offDiagonalInBasis (U : unitaryGroup (Fin 2) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖offDiagonalEntry U A‖ ≤ ‖offDiagonalInBasis U A‖ := by
  let B := offDiagonalInBasis U A
  let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (B.mulVec x.ofLp)
  have hy : y 1 = offDiagonalEntry U A := by
    change (B.mulVec (Pi.single 0 1)) 1 = _
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    simp [B, offDiagonalInBasis, offDiagonalEntry]
  have hx : ‖x‖ = 1 := by simp [x, EuclideanSpace.single, PiLp.norm_single]
  calc
    ‖offDiagonalEntry U A‖ = ‖y 1‖ := by rw [hy]
    _ ≤ ‖y‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖B‖ := (B.l2_opNorm_mulVec x).trans_eq (by rw [hx, mul_one])

/-- The summed off-diagonal operator norm diverges in every basis of the two-dimensional
ground space of the tree. The tree depth here is the parameter plus two. -/
theorem pow_le_sum_norm_offDiagonalInBasis_localTerm (n : ℕ) (U : unitaryGroup (Fin 2) ℂ) :
    (2 : ℝ) ^ n ≤ ∑ v : Site 256 (n + 2),
      ‖offDiagonalInBasis U (compressGround (n + 2) (localTerm v))‖ := by
  refine (pow_le_sum_norm_offDiagonalEntry_localTerm n U).trans ?_
  exact Finset.sum_le_sum fun v _ ↦ norm_offDiagonalEntry_le_offDiagonalInBasis U _

/-- A family of qubit Hamiltonians with uniform range, ball size, local norm, gap, and
positive maximal ground-space spread, but an unbounded sum of the off-diagonal parts of
the actual truncated Gaussian terms in every basis. -/
theorem hastings_tree_counterexample (n : ℕ) :
    letI := graphMetric 256 (n + 2)
    let Φ := hastingsMetricInteraction (n + 2)
    let H := Φ.hamiltonian
    (siteGraph 256 (n + 2)).IsTree ∧
    (∀ v : Site 256 (n + 2), (metricRangeBall 1 v).card ≤ 258 ∧
      (Φ.term v).IsHermitian ∧ ‖Φ.term v‖ ≤ 769) ∧
    IsGapped H 0 (735 / 2048) ∧ Module.finrank ℂ (groundSpace H 0) = 2 ∧
    (groundColumns (n + 2))ᴴ * groundColumns (n + 2) = 1 ∧
    LinearMap.range (Matrix.toEuclideanLin (groundColumns (n + 2))) = groundSpace H 0 ∧
    (∀ v : Site 256 (n + 2), localTermSpectralSpread v ≤
      localTermSpectralSpread (root : Site 256 (n + 2))) ∧
    3 ≤ localTermSpectralSpread (root : Site 256 (n + 2)) ∧
    localTermSpectralSpread (root : Site 256 (n + 2)) ≤ 4 ∧
    (∀ (q Δ : ℝ) (v : Site 256 (n + 2)), gaussianFilteredTerm q Δ
      (∑ w ∈ metricRangeBall ((1 : ℝ) - 1) v, Φ.term w) (Φ.term v) = Φ.term v) ∧
    ∀ (U : unitaryGroup (Fin 2) ℂ) (q : ℝ), (2 : ℝ) ^ n ≤
      ∑ v : Site 256 (n + 2), ‖offDiagonalInBasis U
        (compressGround (n + 2) (gaussianFilteredTerm q (735 / 2048)
          (∑ w ∈ metricRangeBall ((1 : ℝ) - 1) v, Φ.term w) (Φ.term v)))‖ := by
  dsimp only
  have hH : (hastingsMetricInteraction (n + 2)).hamiltonian = hastingsHamiltonian (n + 2) :=
    hastingsInteraction_hamiltonian _
  rw [hH]
  obtain ⟨hmax, hlo, hhi⟩ := localTermSpectralSpread_max (L := n + 2) (by omega)
  refine ⟨siteGraph_isTree, ?_, hastingsHamiltonian_isGapped _, finrank_hastings_groundSpace _,
    groundColumns_isometry _, range_groundColumns _, hmax, hlo, hhi, ?_, ?_⟩
  · intro v
    exact ⟨card_metricRangeBall_one_le v, localTerm_isHermitian v, norm_localTerm_le v⟩
  · intro q Δ v
    rw [hastings_truncated_filter_eq q Δ v]
    rfl
  · intro U q
    simp_rw [hastings_truncated_filter_eq]
    exact pow_le_sum_norm_offDiagonalInBasis_localTerm n U

end ManyBody.HardCore.RootedTree
