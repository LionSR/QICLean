/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Row supports of orthogonal matrices and the coefficients of their column sums

Let `W` be a real matrix with orthonormal rows, `φ_i` the number of nonzero entries of row `i`, and
`K` the number of nonzero entries of the column-sum vector `c = Wᵀ 𝟙`. Then
`∑_i 2^{-φ_i} ≤ K/2` (`OrthogonalRowSupport.sum_two_pow_sub_le`). Consequently
`|rows| ≤ K · 2^{φ - 1}` with `φ = max_i φ_i` (`card_le_mul_two_pow`); for `K = 1`,
`φ ≥ ⌈log₂ N⌉ + 1` (`clog_add_one_le_of_numColSum_eq_one`); and the larger `D = max(φ, K)` of the two
satisfies `|rows| ≤ D · 2^{D-1}` (`card_le_max_mul_two_pow`).

The proof counts sign vectors `s ∈ {±1}^κ`. A row *survives* `s` if the signs of its nonzero
entries agree with `s`; a row survives `2^{|κ| - φ_i}` sign vectors. Two surviving rows have
`W_{ij} W_{i'j} ≥ 0` for every `j`, so orthogonality forces disjoint supports. Since
`(W c)_i = 1 > 0`, each surviving row has a `j` in its support with `W_{ij} c_j > 0`, hence with
`s_j = sign c_j ≠ 0`; these `j` are distinct, so at most
`#{j : c_j ≠ 0, s_j = sign c_j}` rows survive, and that set has `K · 2^{|κ|-1}` elements summed
over `s`.

**Relation to the source.** Grabowska, Kane, Nachman and Bauer (arXiv:2208.03333v2,
`NewMain_V2.tex`) simulate `H = ∑_i (f[Q_i] + g[P_i]) + F[∑_i Q_i] + G[∑_i P_i]` and change the
operators by an orthogonal `𝒲` (eq. `eq:CoB`, tex line 222). In the rotated Hamiltonian
(eq. `eq:HQRot`, tex line 268) the `i`-th local term is `f[∑_j 𝒲_{ij} Q_j]`, whose degree of
coupling (DoC, tex line 86) for non-polynomial `f` is the number `φ_i` of nonzero entries of row
`i` of `𝒲` (tex line 323), and the global term is `F[∑_j (∑_i 𝒲_{ij}) Q_j]`, whose DoC is the
number `K` of nonzero column sums. The source requires the maximal DoC to grow at most
logarithmically in `N` (tex line 246), builds `𝒲` with `K = N_S` blocks whose rows have at most
`⌈log₂ d⌉ + 1` nonzero entries (tex lines 360 and 590), notes that `N_S` "can be readily
optimized" (tex line 374), and illustrates `N = 16` with DoC `4` (figure caption, tex line 602).
It gives no lower bound. The bound here shows that, for orthogonal changes of operators, the
source's construction is optimal for `K = 1` and every `N`, and that the DoC `D` satisfies
`N ≤ D · 2^{D-1}`. It is a bound for orthogonal changes of operators only, not for all circuits.

The inequality and its proof by random signs are due to another session of this project. For
`K = 1`, that is for orthogonal matrices with a constant column, the least total number of nonzero
entries of an orthogonal matrix with a column without zeros is determined by G.-S. Cheon and
B. L. Shader, *Sparse orthogonal matrices and the Haar wavelet*, Discrete Appl. Math. 101 (2000)
63–76; that result counts all nonzero entries and does not bound the largest row directly.
-/

@[expose] public section

open Finset

namespace OrthogonalRowSupport

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The number `φ_i` of nonzero entries of row `i`. -/
noncomputable def rowSupport (W : Matrix ι κ ℝ) (i : ι) : ℕ := #{j | W i j ≠ 0}

/-- The column sums `c = Wᵀ 𝟙`. -/
def colSum (W : Matrix ι κ ℝ) (j : κ) : ℝ := ∑ i, W i j

/-- The number `K` of nonzero column sums. -/
noncomputable def numColSum (W : Matrix ι κ ℝ) : ℕ := #{j | colSum W j ≠ 0}

/-- The row `i` survives the sign vector `s` if every nonzero entry has the sign `s_j`. -/
def Survives (W : Matrix ι κ ℝ) (s : κ → Bool) (i : ι) : Prop :=
  ∀ j, W i j ≠ 0 → (0 < W i j ↔ s j = true)

noncomputable instance (W : Matrix ι κ ℝ) (s : κ → Bool) : DecidablePred (Survives W s) :=
  fun _ ↦ Classical.dec _

noncomputable instance (W : Matrix ι κ ℝ) : DecidablePred (Survives W · i) :=
  fun _ ↦ Classical.dec _

/-- Sign vectors with prescribed values on `S` number `2^{|κ| - |S|}`. -/
theorem card_filter_forall_eq (S : Finset κ) (b : κ → Bool) :
    #{s : κ → Bool | ∀ j ∈ S, s j = b j} = 2 ^ (Fintype.card κ - #S) := by
  classical
  have h : (univ.filter fun s : κ → Bool ↦ ∀ j ∈ S, s j = b j) =
      Fintype.piFinset fun j ↦ if j ∈ S then {b j} else univ := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      split_ifs with hj
      · simp [h j hj]
      · simp
    · intro h j hj; simpa [hj] using h j
  rw [h, Fintype.card_piFinset]
  have : ∀ j, #(if j ∈ S then ({b j} : Finset Bool) else univ) = if j ∈ S then 1 else 2 :=
    fun j ↦ by split_ifs <;> simp
  simp only [this, prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [show (univ.filter fun j ↦ j ∉ S) = Sᶜ by ext; simp, card_compl]

omit [Fintype ι] in
theorem card_survives (W : Matrix ι κ ℝ) (i : ι) :
    #{s | Survives W s i} = 2 ^ (Fintype.card κ - rowSupport W i) := by
  classical
  rw [rowSupport, ← card_filter_forall_eq _ fun j ↦ decide (0 < W i j)]
  congr 1
  ext s
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and]
  unfold Survives
  constructor
  · intro h j hj; have := h j (by simpa using hj); cases hs : s j <;> simp_all
  · intro h j hj; have := h j (by simpa using hj); cases hs : s j <;> simp_all

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq κ] in
/-- The rows of `W` are orthonormal. -/
theorem sum_mul_eq (W : Matrix ι κ ℝ) (hW : W * W.transpose = 1) (i i' : ι) :
    ∑ j, W i j * W i' j = if i = i' then 1 else 0 := by
  have := congrFun (congrFun hW i) i'
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

omit [DecidableEq κ] in
theorem sum_mul_colSum (W : Matrix ι κ ℝ) (hW : W * W.transpose = 1) (i : ι) :
    ∑ j, W i j * colSum W j = 1 := by
  simp only [colSum, mul_sum]
  rw [sum_comm]
  simp [sum_mul_eq W hW]

omit [DecidableEq κ] in
/-- **The surviving rows inject into the agreeing column sums.** -/
theorem card_survivors_le (W : Matrix ι κ ℝ) (hW : W * W.transpose = 1) (s : κ → Bool) :
    #{i | Survives W s i} ≤ #{j | colSum W j ≠ 0 ∧ (0 < colSum W j ↔ s j = true)} := by
  classical
  have hex : ∀ i, ∃ j, 0 < W i j * colSum W j := by
    intro i
    by_contra h
    simp only [not_exists, not_lt] at h
    have := sum_mul_colSum W hW i
    have : ∑ j, W i j * colSum W j ≤ 0 := sum_nonpos fun j _ ↦ h j
    linarith
  choose f hf using hex
  refine card_le_card_of_injOn f (fun i hi ↦ ?_) (fun i hi i' hi' hii' ↦ ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    have hW0 : W i (f i) ≠ 0 := fun h ↦ by simpa [h] using hf i
    have hc0 : colSum W (f i) ≠ 0 := fun h ↦ by simpa [h] using hf i
    refine ⟨hc0, ?_⟩
    rw [← hi (f i) hW0]
    constructor
    · intro hc; by_contra hw; rw [not_lt] at hw
      have : W i (f i) < 0 := lt_of_le_of_ne hw hW0
      nlinarith [hf i]
    · intro hw; by_contra hc; rw [not_lt] at hc
      have : colSum W (f i) < 0 := lt_of_le_of_ne hc hc0
      nlinarith [hf i]
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
    by_contra hne
    have horth := sum_mul_eq W hW i i'
    simp only [hne, ↓reduceIte] at horth
    have hnn : ∀ j, 0 ≤ W i j * W i' j := by
      intro j
      by_cases h1 : W i j = 0
      · simp [h1]
      by_cases h2 : W i' j = 0
      · simp [h2]
      have e1 := hi j h1; have e2 := hi' j h2
      rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b
      · nlinarith
      · exact absurd (e1.symm.mp (e2.mp b)) (not_lt.mpr a.le)
      · exact absurd (e2.symm.mp (e1.mp a)) (not_lt.mpr b.le)
      · positivity
    have hzero := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp horth (f i) (mem_univ _)
    have hW0 : W i (f i) ≠ 0 := fun h ↦ by simpa [h] using hf i
    have hW0' : W i' (f i) ≠ 0 := fun h ↦ by rw [hii'] at *; simpa [h] using hf i'
    exact mul_ne_zero hW0 hW0' hzero

omit [DecidableEq ι] in
theorem sum_card_agree (W : Matrix ι κ ℝ) :
    ∑ s : κ → Bool, #{j | colSum W j ≠ 0 ∧ (0 < colSum W j ↔ s j = true)} =
      numColSum W * 2 ^ (Fintype.card κ - 1) := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  rw [numColSum, card_eq_sum_ones, sum_mul, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hc : colSum W j = 0
  · simp [hc]
  · simp only [hc, ne_eq, not_false_eq_true, true_and, ite_true, one_mul]
    rw [← card_filter]
    have := card_filter_forall_eq {j} fun _ ↦ decide (0 < colSum W j)
    simp only [mem_singleton, forall_eq, card_singleton] at this
    rw [← this]
    congr 1; ext s; simp only [mem_filter, mem_univ, true_and]
    cases hs : s j <;> simp

omit [DecidableEq κ] in
/-- **The row-support inequality**, in integers:
`∑_i 2^{|κ| - φ_i} ≤ K · 2^{|κ| - 1}`, that is `∑_i 2^{-φ_i} ≤ K/2`. -/
theorem sum_two_pow_sub_le (W : Matrix ι κ ℝ) (hW : W * W.transpose = 1) :
    ∑ i, 2 ^ (Fintype.card κ - rowSupport W i) ≤ numColSum W * 2 ^ (Fintype.card κ - 1) := by
  classical
  classical
  rw [← sum_card_agree W]
  simp only [← card_survives W]
  calc ∑ i, #{s | Survives W s i} = ∑ s : κ → Bool, #{i | Survives W s i} := by
        simp only [card_filter]; rw [sum_comm]
    _ ≤ _ := sum_le_sum fun s _ ↦ card_survivors_le W hW s

omit [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
theorem rowSupport_le (W : Matrix ι κ ℝ) (i : ι) : rowSupport W i ≤ Fintype.card κ :=
  card_le_univ _

omit [Fintype ι] [DecidableEq κ] in
theorem one_le_rowSupport (W : Matrix ι κ ℝ) (hW : W * W.transpose = 1) (i : ι) :
    1 ≤ rowSupport W i := by
  rw [rowSupport, Nat.one_le_iff_ne_zero, Ne, card_eq_zero, filter_eq_empty_iff]
  intro h
  have := sum_mul_eq W hW i i
  simp only [ite_true] at this
  rw [sum_eq_zero fun j _ ↦ by simp [not_not.mp (h (mem_univ j))]] at this
  exact zero_ne_one this

omit [DecidableEq κ] in
/-- **Rows against the largest row support.** If every row has at most `φ ≥ 1` nonzero entries,
then `|rows| ≤ K · 2^{φ - 1}`. -/
theorem card_le_mul_two_pow (W : Matrix ι κ ℝ) (hW : W * W.transpose = 1) {φ : ℕ}
    (hφ : ∀ i, rowSupport W i ≤ φ) (hφ1 : 1 ≤ φ) (hφκ : φ ≤ Fintype.card κ) :
    Fintype.card ι ≤ numColSum W * 2 ^ (φ - 1) := by
  classical
  have h := sum_two_pow_sub_le W hW
  have hlow : Fintype.card ι * 2 ^ (Fintype.card κ - φ) ≤
      ∑ i, 2 ^ (Fintype.card κ - rowSupport W i) := by
    rw [← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun i _ ↦ Nat.pow_le_pow_right (by norm_num) (by have := hφ i; omega)
  have hsplit : 2 ^ (Fintype.card κ - 1) = 2 ^ (Fintype.card κ - φ) * 2 ^ (φ - 1) := by
    rw [← pow_add]; congr 1; omega
  have h2 : Fintype.card ι * 2 ^ (Fintype.card κ - φ) ≤
      (numColSum W * 2 ^ (φ - 1)) * 2 ^ (Fintype.card κ - φ) := by
    calc _ ≤ _ := hlow.trans h
      _ = _ := by rw [hsplit]; ring
  exact Nat.le_of_mul_le_mul_right h2 (by positivity)

omit [DecidableEq κ] in
/-- **One global coupling.** If the column sums have a single nonzero entry (equivalently, `W`
has a constant column), then every bound `φ` on the row supports has `N ≤ 2^{φ-1}`, that is
`φ ≥ ⌈log₂ N⌉ + 1`: the construction of arXiv:2208.03333 (tex line 590) is optimal. -/
theorem clog_add_one_le_of_numColSum_eq_one (W : Matrix ι κ ℝ) (hW : W * W.transpose = 1)
    (hK : numColSum W = 1) {φ : ℕ} (hφ : ∀ i, rowSupport W i ≤ φ) (hφ1 : 1 ≤ φ)
    (hφκ : φ ≤ Fintype.card κ) : Nat.clog 2 (Fintype.card ι) + 1 ≤ φ := by
  classical
  have h := card_le_mul_two_pow W hW hφ hφ1 hφκ
  rw [hK, one_mul] at h
  have := Nat.clog_le_of_le_pow h
  omega

omit [DecidableEq κ] in
/-- **The degree of coupling.** With `φ` a bound on the row supports and `K` the number of
nonzero column sums, `D = max(φ, K)` satisfies `|rows| ≤ D · 2^{D-1}`. -/
theorem card_le_max_mul_two_pow (W : Matrix ι κ ℝ) (hW : W * W.transpose = 1) {φ : ℕ}
    (hφ : ∀ i, rowSupport W i ≤ φ) (hφ1 : 1 ≤ φ) (hφκ : φ ≤ Fintype.card κ) :
    Fintype.card ι ≤ max φ (numColSum W) * 2 ^ (max φ (numColSum W) - 1) := by
  classical
  refine (card_le_mul_two_pow W hW hφ hφ1 hφκ).trans ?_
  exact Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (by norm_num)
    (Nat.sub_le_sub_right (le_max_left _ _) 1))

end OrthogonalRowSupport
