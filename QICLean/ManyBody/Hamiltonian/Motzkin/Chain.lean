/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.Words
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Sites.Lattice.Chain
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import QICLean.Algebra.Matrix.MatrixAux

/-!
# The area-weighted Motzkin chain with spectator labels

The chain has `N` sites, and the basis at each site is a letter of a two-coloured Motzkin word
together with a label from a finite set `E`. The term of the bond `{j, j + 1}` is
`s(e_j, e_{j+1}) h_j + β_j(e_j, e_{j+1})`, where `h_j` is the term of the area-weighted Motzkin
chain at `t = 2`, acting on the letters, and the labels are conserved.
With `s = 1` and `β = 0` this is the Motzkin chain tensored with the identity on the labels.

The Motzkin term is the sum of `|v⟩⟨v|` over the eight local relations
(`Motzkin.Move`), `v` being the vector with entry `1` at the pair of larger area and `-2` at the
pair of smaller area, or the mismatched pair alone, plus the projections onto a closing bracket at
the first site and onto an opening bracket at the last site, on the first and the last bond. The
vectors are not normalized, which changes the positive coefficients of the terms and not the
kernel.

## Main results

* `Motzkin.wordHamiltonian_mulVec_eq_zero_iff` — the kernel of the Motzkin chain is the line of the
  area-weighted Motzkin state.
* `Motzkin.hamiltonian_dressed_mulVec` — the action of the chain at fixed labels.
* `Motzkin.exists_norm_dressed_term_le` — the terms are bounded uniformly in the length and the
  bond.

## References

* Z. Zhang, A. Ahmadain and I. Klich, arXiv:1606.07795, Theorem `Main model`, equation `cHam`.
* R. Movassagh and P. W. Shor, arXiv:1408.1657, equation `eq:H`: the case `t = 1`.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Motzkin

open Letter

/-! ### The local terms -/

/-- The vector of a local relation. arXiv:1606.07795, the vectors `Φ`, `Ψ`, `Θ` after equation
`cHam`, at `t = 2` and without the normalization. -/
def Move.vec (μ : Move) (x : Fin 2 → Letter) : ℂ :=
  (if x = ![μ.hi.1, μ.hi.2] then 1 else 0) - μ.coef * if x = ![μ.lo.1, μ.lo.2] then 1 else 0

theorem Move.vec_hi (μ : Move) : μ.vec ![μ.hi.1, μ.hi.2] = 1 := by
  have hne : (![μ.hi.1, μ.hi.2] : Fin 2 → Letter) ≠ ![μ.lo.1, μ.lo.2] := by
    obtain ⟨k, c⟩ := μ
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases k <;> simp [Move.hi, Move.lo] at h0 h1
  rw [Move.vec, ite_eq_left rfl, ite_eq_right hne]
  simp

/-- Whether a letter is a closing bracket. -/
def Letter.isDown : Letter → Bool
  | down _ => true
  | _ => false

/-- Whether a letter is an opening bracket. -/
def Letter.isUp : Letter → Bool
  | up _ => true
  | _ => false

/-- The projection onto a closing bracket at the first of two sites, present when `l` holds. -/
def leftEdge (l : Bool) : Matrix (Fin 2 → Letter) (Fin 2 → Letter) ℂ :=
  diagonal fun x ↦ if l && (x 0).isDown then 1 else 0

/-- The projection onto an opening bracket at the second of two sites, present when `r` holds. -/
def rightEdge (r : Bool) : Matrix (Fin 2 → Letter) (Fin 2 → Letter) ℂ :=
  diagonal fun x ↦ if r && (x 1).isUp then 1 else 0

/-- The term of the Motzkin chain on one bond, with the boundary terms selected by `l` and `r`. -/
def bondMatrix (l r : Bool) : Matrix (Fin 2 → Letter) (Fin 2 → Letter) ℂ :=
  ∑ μ : Move, vecMulVec μ.vec (star μ.vec) + leftEdge l + rightEdge r

theorem posSemidef_leftEdge (l : Bool) : (leftEdge l).PosSemidef :=
  PosSemidef.diagonal fun x ↦ by dsimp only; split_ifs <;> simp

theorem posSemidef_rightEdge (r : Bool) : (rightEdge r).PosSemidef :=
  PosSemidef.diagonal fun x ↦ by dsimp only; split_ifs <;> simp

theorem posSemidef_sum_move :
    (∑ μ : Move, vecMulVec μ.vec (star μ.vec)).PosSemidef :=
  posSemidef_sum _ fun _ _ ↦ posSemidef_vecMulVec_self_star _

theorem posSemidef_bondMatrix (l r : Bool) : (bondMatrix l r).PosSemidef :=
  (posSemidef_sum_move.add (posSemidef_leftEdge l)).add (posSemidef_rightEdge r)

/-- The inclusion of the two sites of the bond `{j, j + 1}`. -/
def bondEmb (N : ℕ) (j : Fin (N - 1)) : Fin 2 ↪ Fin N where
  toFun u := ⟨j.val + u.val, by omega⟩
  inj' u v h := by simpa [Fin.ext_iff] using h

@[simp]
theorem val_bondEmb {N : ℕ} (j : Fin (N - 1)) (u : Fin 2) :
    (bondEmb N j u).val = j.val + u.val :=
  rfl

/-- The term of the Motzkin chain of `N` sites on the bond `{j, j + 1}`, as an operator on the
words. -/
noncomputable def wordTerm (N : ℕ) (j : Fin (N - 1)) :
    Matrix (Fin N → Letter) (Fin N → Letter) ℂ :=
  placeAlong (X := fun _ : Fin N ↦ Letter) (bondEmb N j)
    (bondMatrix (decide (j.val = 0)) (decide (j.val + 2 = N)))

theorem posSemidef_wordTerm (N : ℕ) (j : Fin (N - 1)) : (wordTerm N j).PosSemidef :=
  posSemidef_placeAlong (X := fun _ : Fin N ↦ Letter) _ (posSemidef_bondMatrix _ _)

/-! ### Words as lists -/

/-- The word of the length `N` spelled by a list, by its letters. -/
def wordOf {N : ℕ} (l : List Letter) (h : l.length = N) : Fin N → Letter :=
  fun i ↦ l[i.val]'(by omega)

/-- A function of the words of length `N`, as a function of lists. -/
noncomputable def onLists {N : ℕ} (f : (Fin N → Letter) → ℂ) (l : List Letter) : ℂ :=
  if h : l.length = N then f (wordOf l h) else 0

theorem onLists_ofFn {N : ℕ} (f : (Fin N → Letter) → ℂ) (σ : Fin N → Letter) :
    onLists f (List.ofFn σ) = f σ := by
  rw [onLists, dite_eq_left (by simp)]
  congr 1
  funext i
  simp [wordOf]

/-- The action of the term of one local relation on a function of words, at a word that agrees
with the list `a`, two free letters and the list `b` outside the bond. -/
theorem placeAlong_move_mulVec {N : ℕ} (j : Fin (N - 1)) (μ : Move) (f : (Fin N → Letter) → ℂ)
    (a b : List Letter) (ha : a.length = j.val) (hN : a.length + 2 + b.length = N)
    (σ : Fin N → Letter)
    (hσ : ∀ v : Fin N, v.val ≠ j.val → v.val ≠ j.val + 1 →
      σ v = (a ++ flat :: flat :: b)[v.val]'(by simp; omega)) :
    (placeAlong (X := fun _ : Fin N ↦ Letter) (bondEmb N j)
      (vecMulVec μ.vec (star μ.vec)) *ᵥ f) σ =
      μ.vec (fun u ↦ σ (bondEmb N j u)) * (onLists f (a ++ μ.hi.1 :: μ.hi.2 :: b) -
        μ.coef * onLists f (a ++ μ.lo.1 :: μ.lo.2 :: b)) := by
  have hl (x : Fin 2 → Letter) : (a ++ x 0 :: x 1 :: b).length = N := by simp; omega
  rw [placeAlong_mulVec_apply_of (X := fun _ : Fin N ↦ Letter) (bondEmb N j) _ f σ
    (fun x ↦ wordOf (a ++ x 0 :: x 1 :: b) (hl x))]
  · simp only [vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp only [Pi.star_apply, Move.vec, star_sub, apply_ite (star : ℂ → ℂ), star_one,
      star_zero, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero,
      Complex.star_def, Complex.conj_ofReal]
    rw [onLists, onLists, dite_eq_left (by simp; omega), dite_eq_left (by simp; omega)]
    rfl
  · intro x u
    fin_cases u <;> simp [wordOf, ← ha]
  · intro x v hv
    have h0 : v.val ≠ j.val := fun h ↦ hv 0 (Fin.ext (by simp [h]))
    have h1 : v.val ≠ j.val + 1 := fun h ↦ hv 1 (Fin.ext (by simp [h]))
    rw [hσ v h0 h1]
    simp only [wordOf, List.getElem_append]
    split_ifs with h
    · rfl
    · obtain ⟨k, hk⟩ : ∃ k, v.val - a.length = k + 2 := ⟨v.val - a.length - 2, by omega⟩
      simp [hk]

/-! ### The kernel of the Motzkin chain -/

/-- A vector in the kernel of every term satisfies the local relations. -/
theorem isZeroMode_of_wordTerm {N : ℕ} (hN : 2 ≤ N) {f : (Fin N → Letter) → ℂ}
    (h : ∀ j, wordTerm N j *ᵥ f = 0) : IsZeroMode N (onLists f) := by
  have hsplit (j : Fin (N - 1)) :
      (∀ μ : Move, placeAlong (X := fun _ : Fin N ↦ Letter) (bondEmb N j)
        (vecMulVec μ.vec (star μ.vec)) *ᵥ f = 0) ∧
      placeAlong (X := fun _ : Fin N ↦ Letter) (bondEmb N j)
        (leftEdge (decide (j.val = 0))) *ᵥ f = 0 ∧
      placeAlong (X := fun _ : Fin N ↦ Letter) (bondEmb N j)
        (rightEdge (decide (j.val + 2 = N))) *ᵥ f = 0 := by
    have hj := h j
    rw [wordTerm, bondMatrix, placeAlong_add, placeAlong_add] at hj
    have p1 := posSemidef_placeAlong (X := fun _ : Fin N ↦ Letter) (bondEmb N j)
      posSemidef_sum_move
    have p2 := posSemidef_placeAlong (X := fun _ : Fin N ↦ Letter) (bondEmb N j)
      (posSemidef_leftEdge (decide (j.val = 0)))
    have p3 := posSemidef_placeAlong (X := fun _ : Fin N ↦ Letter) (bondEmb N j)
      (posSemidef_rightEdge (decide (j.val + 2 = N)))
    have h12 := PosSemidef.mulVec_eq_zero_left (p1.add p2) p3 _ hj
    have h1 := PosSemidef.mulVec_eq_zero_left p1 p2 _ h12
    rw [placeAlong_sum] at h1
    exact ⟨fun μ ↦ PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero_of_mem
      (fun μ _ ↦ posSemidef_placeAlong (X := fun _ : Fin N ↦ Letter) (bondEmb N j)
        (posSemidef_vecMulVec_self_star _)) h1 (Finset.mem_univ μ),
      PosSemidef.mulVec_eq_zero_left p2 p1 _ (by rw [add_comm]; exact h12),
      PosSemidef.mulVec_eq_zero_left p3 (p1.add p2) _ (by rw [add_comm]; exact hj)⟩
  refine ⟨fun a b μ hab ↦ ?_, fun c b hb ↦ ?_, fun c a ha ↦ ?_⟩
  · have hl : (a ++ μ.hi.1 :: μ.hi.2 :: b).length = N := by simp; omega
    have h1 := congrFun ((hsplit ⟨a.length, by omega⟩).1 μ) (wordOf _ hl)
    rw [placeAlong_move_mulVec _ μ f a b rfl hab _ fun v h0 h1 ↦ ?_] at h1
    · have hv : μ.vec (fun u ↦ wordOf _ hl (bondEmb N ⟨a.length, by omega⟩ u)) = 1 := by
        have hx : (fun u ↦ wordOf _ hl (bondEmb N ⟨a.length, by omega⟩ u)) =
            ![μ.hi.1, μ.hi.2] := by
          funext u
          fin_cases u <;> simp [wordOf]
        rw [hx, Move.vec_hi]
      rw [hv, one_mul, Pi.zero_apply] at h1
      exact sub_eq_zero.mp h1
    · simp only [wordOf, List.getElem_append] at h0 h1 ⊢
      split_ifs with h
      · rfl
      · obtain ⟨k, hk⟩ : ∃ k, v.val - a.length = k + 2 := ⟨v.val - a.length - 2, by omega⟩
        simp [hk]
  · have h1 := congrFun (hsplit ⟨0, by omega⟩).2.1 (wordOf (down c :: b) hb)
    rw [leftEdge, placeAlong_diagonal (X := fun _ : Fin N ↦ Letter), mulVec_diagonal] at h1
    rw [onLists, dite_eq_left (show (down c :: b).length = N from hb)]
    simpa [wordOf, Letter.isDown] using h1
  · have hl : (a ++ [up c]).length = N := by simpa using ha
    have h1 := congrFun (hsplit ⟨N - 2, by omega⟩).2.2 (wordOf _ hl)
    rw [rightEdge, placeAlong_diagonal (X := fun _ : Fin N ↦ Letter), mulVec_diagonal] at h1
    rw [onLists, dite_eq_left hl]
    have h2 : N - 2 + 2 = N := by omega
    have h3 : N - 2 + 1 = a.length := by omega
    simpa [wordOf, Letter.isUp, h2, h3] using h1

/-- The multiples of the area-weighted Motzkin amplitudes are in the kernel of every term. -/
theorem wordTerm_mulVec_amp {N : ℕ} (j : Fin (N - 1)) (z : ℂ) :
    wordTerm N j *ᵥ (fun σ ↦ z * amp [] (List.ofFn σ)) = 0 := by
  have hz := isZeroMode_amp N z
  set f : (Fin N → Letter) → ℂ := fun σ ↦ z * amp [] (List.ofFn σ) with hf
  have hon (l : List Letter) (hl : l.length = N) : onLists f l = z * amp [] l := by
    have hw : List.ofFn (wordOf l hl) = l :=
      List.ext_getElem (by simp [hl]) fun i h h' ↦ by simp [wordOf]
    rw [onLists, dite_eq_left hl, hf]
    dsimp only
    rw [hw]
  rw [wordTerm, bondMatrix, placeAlong_add, placeAlong_add, placeAlong_sum, add_mulVec,
    add_mulVec, sum_mulVec, Finset.sum_eq_zero, zero_add]
  · rw [leftEdge, rightEdge, placeAlong_diagonal (X := fun _ : Fin N ↦ Letter),
      placeAlong_diagonal (X := fun _ : Fin N ↦ Letter)]
    funext σ
    rw [Pi.add_apply, mulVec_diagonal, mulVec_diagonal]
    have h1 : (if (decide (j.val = 0)) && (σ (bondEmb N j 0)).isDown then (1 : ℂ) else 0) *
        f σ = 0 := by
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        have h0 : bondEmb (M + 1) j 0 = 0 := Fin.ext (by simp [h.1])
        rw [h0] at h
        cases hc : σ 0 with
        | down c => simp [hf, List.ofFn_succ, hc, amp, step]
        | _ => simp [hc, Letter.isDown] at h
      · simp
    have h2 : (if (decide (j.val + 2 = N)) && (σ (bondEmb N j 1)).isUp then (1 : ℂ) else 0) *
        f σ = 0 := by
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        have h0 : bondEmb (M + 1) j 1 = Fin.last M :=
          Fin.ext (by rw [val_bondEmb, Fin.val_last]; simp; omega)
        rw [h0] at h
        cases hc : σ (Fin.last M) with
        | up c => rw [hf]; dsimp only; rw [List.ofFn_succ', List.concat_eq_append, hc,
            amp_append_up, Complex.ofReal_zero, mul_zero, mul_zero]
        | _ => simp [hc, Letter.isUp] at h
      · simp
    simpa using congrArg₂ (· + ·) h1 h2
  · intro μ _
    funext σ
    have hl : (List.ofFn σ).length = N := by simp
    rw [placeAlong_move_mulVec j μ f ((List.ofFn σ).take j.val) ((List.ofFn σ).drop (j.val + 2))
      (by simp; omega) (by simp; omega) σ, hon _ (by simp; omega), hon _ (by simp; omega),
      hz.move _ _ μ (by simp; omega), sub_self, mul_zero, Pi.zero_apply]
    intro v h0 h1
    simp only [List.getElem_append, List.length_take, hl]
    split_ifs with h
    · simp
    · obtain ⟨k, hk⟩ : ∃ k, v.val - min j.val N = k + 2 := ⟨v.val - j.val - 2, by omega⟩
      have hk' : j.val + 2 + k = v.val := by omega
      simp [hk, hk']

/-- **The kernel of the Motzkin chain is a line.** On `N ≥ 2` sites, the Hamiltonian annihilates a
vector exactly when it is a multiple of the area-weighted Motzkin state. arXiv:1606.07795,
Theorem `Main model`, for two colours and `t = 2`. -/
theorem wordHamiltonian_mulVec_eq_zero_iff {N : ℕ} (hN : 2 ≤ N) (f : (Fin N → Letter) → ℂ) :
    (∑ j, wordTerm N j) *ᵥ f = 0 ↔
      ∀ σ, f σ = f (fun _ ↦ flat) * amp [] (List.ofFn σ) := by
  constructor
  · intro h σ
    have h1 := isZeroMode_of_wordTerm hN fun j ↦
      PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero_of_mem
        (fun j _ ↦ posSemidef_wordTerm N j) h (Finset.mem_univ j)
    have h2 := h1.eq_amp (List.ofFn σ) (by simp)
    rw [onLists_ofFn, ← List.ofFn_const, onLists_ofFn] at h2
    exact h2
  · intro h
    rw [sum_mulVec]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show f = fun σ ↦ f (fun _ ↦ flat) * amp [] (List.ofFn σ) from funext h]
    exact wordTerm_mulVec_amp j _

/-! ### Labels -/

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The Motzkin term on one bond, multiplied by a function `sgn` of the two labels, and the
identity on the labels. -/
def signedBondMatrix (sgn : E → E → ℝ) (l r : Bool) :
    Matrix (Fin 2 → Letter × E) (Fin 2 → Letter × E) ℂ :=
  fun x y ↦ if (fun u ↦ (x u).2) = fun u ↦ (y u).2 then
    sgn (x 0).2 (x 1).2 * bondMatrix l r (fun u ↦ (x u).1) (fun u ↦ (y u).1) else 0

omit [Fintype E] in
theorem isHermitian_signedBondMatrix (sgn : E → E → ℝ) (l r : Bool) :
    (signedBondMatrix sgn l r).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, signedBondMatrix]
  by_cases h : (fun u ↦ (x u).2) = fun u ↦ (y u).2
  · rw [ite_eq_left h, ite_eq_left h.symm, star_mul', (posSemidef_bondMatrix l r).isHermitian.apply,
      show (y 0).2 = (x 0).2 from (congrFun h 0).symm,
      show (y 1).2 = (x 1).2 from (congrFun h 1).symm]
    simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

/-- **The Motzkin chain with labels.** The site `v` has the basis `Letter × E`, and the term of the
bond `{j, j + 1}` is `sgn(e_j, e_{j+1}) h_j + β_j(e_j, e_{j+1})`, with `h_j` the Motzkin term on the
letters
and `e` the labels. -/
noncomputable def dressed (N : ℕ) (sgn : E → E → ℝ) (β : Fin (N - 1) → E → E → ℝ) :
    Interaction (fun _ : Fin N ↦ Letter × E)
      (fun j : Fin (N - 1) ↦ interval N j.val (j.val + 2)) where
  term j := placeAlong (X := fun _ : Fin N ↦ Letter × E) (bondEmb N j)
    (signedBondMatrix sgn (decide (j.val = 0)) (decide (j.val + 2 = N)) +
      diagonal fun x ↦ (β j (x 0).2 (x 1).2 : ℂ))
  mem j := supportedOperators_mono (fun v hv ↦ by
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
      rw [mem_interval]
      have := u.isLt
      rw [val_bondEmb]
      omega)
    (placeAlong_mem_supportedOperators (X := fun _ : Fin N ↦ Letter × E) _ _)

variable {N : ℕ} {sgn : E → E → ℝ} {β : Fin (N - 1) → E → E → ℝ}

theorem dressed_term (j : Fin (N - 1)) : (dressed N sgn β).term j =
    placeAlong (X := fun _ : Fin N ↦ Letter × E) (bondEmb N j)
      (signedBondMatrix sgn (decide (j.val = 0)) (decide (j.val + 2 = N)) +
        diagonal fun x ↦ (β j (x 0).2 (x 1).2 : ℂ)) :=
  rfl

theorem isHermitian_dressed_term (j : Fin (N - 1)) : ((dressed N sgn β).term j).IsHermitian :=
  isHermitian_placeAlong (X := fun _ : Fin N ↦ Letter × E) _
    ((isHermitian_signedBondMatrix _ _ _).add (isHermitian_diagonal_of_self_adjoint _ (by
      ext x; simp)))

/-- The terms are bounded by a constant that depends only on the signs, when the couplings `β` are
at most one. -/
theorem exists_norm_dressed_term_le (sgn : E → E → ℝ) : ∃ J : ℝ, ∀ (N : ℕ)
    (β : Fin (N - 1) → E → E → ℝ), (∀ j e e', |β j e e'| ≤ 1) →
      ∀ j, ‖(dressed N sgn β).term j‖ ≤ J := by
  refine ⟨∑ l, ∑ r, ‖signedBondMatrix sgn l r‖ + 1, fun N β hβ j ↦ ?_⟩
  refine (norm_placeAlong_le (X := fun _ : Fin N ↦ Letter × E) _ _).trans
    ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · exact (Finset.single_le_sum (f := fun r ↦ ‖signedBondMatrix sgn _ r‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)).trans
      (Finset.single_le_sum (f := fun l ↦ ∑ r, ‖signedBondMatrix sgn l r‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _))
  · rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun x ↦ by simpa using hβ j _ _

/-- The component of a vector at fixed labels, as a function of the letters. -/
def slice (Ψ : (Fin N → Letter × E) → ℂ) (e : Fin N → E) : (Fin N → Letter) → ℂ :=
  fun w ↦ Ψ fun v ↦ (w v, e v)

theorem dressed_term_apply (j : Fin (N - 1)) (w w' : Fin N → Letter) (e e' : Fin N → E) :
    (dressed N sgn β).term j (fun v ↦ (w v, e v)) (fun v ↦ (w' v, e' v)) =
      if e = e' then sgn (e (bondEmb N j 0)) (e (bondEmb N j 1)) * wordTerm N j w w' +
        (if w = w' then (β j (e (bondEmb N j 0)) (e (bondEmb N j 1)) : ℂ) else 0) else 0 := by
  rw [dressed_term, placeAlong_add, Matrix.add_apply,
    placeAlong_diagonal (X := fun _ : Fin N ↦ Letter × E), diagonal_apply,
    placeAlong_apply (X := fun _ : Fin N ↦ Letter × E), wordTerm,
    placeAlong_apply (X := fun _ : Fin N ↦ Letter)]
  have hpair : ((fun v ↦ (w v, e v)) = fun v ↦ (w' v, e' v)) ↔ w = w' ∧ e = e' := by
    simp only [funext_iff, Prod.mk.injEq, forall_and]
  simp only [hpair, signedBondMatrix, Prod.mk.injEq]
  by_cases he : e = e'
  · subst he
    simp only [and_true, ite_true]
    split_ifs <;> simp
  · have hne : ¬(w = w' ∧ e = e') := fun h ↦ he h.2
    rw [ite_eq_right he, ite_eq_right hne, add_zero]
    split_ifs with h1 h2
    · refine absurd (funext fun v ↦ ?_) he
      by_cases hv : ∃ u, bondEmb N j u = v
      · obtain ⟨u, rfl⟩ := hv
        exact congrFun h2 u
      · exact (h1 v (not_exists.mp hv)).2
    · rfl
    · rfl

/-- **The chain at fixed labels.** The labels are conserved, and at the labels `e` the Hamiltonian
is `∑ⱼ sgn(e_j, e_{j+1}) h_j + ∑ⱼ β_j(e_j, e_{j+1})`. -/
theorem hamiltonian_dressed_mulVec (Ψ : (Fin N → Letter × E) → ℂ) (w : Fin N → Letter)
    (e : Fin N → E) :
    ((dressed N sgn β).hamiltonian *ᵥ Ψ) (fun v ↦ (w v, e v)) =
      ((∑ j, (sgn (e (bondEmb N j 0)) (e (bondEmb N j 1)) : ℂ) • wordTerm N j) *ᵥ slice Ψ e) w +
        (∑ j, β j (e (bondEmb N j 0)) (e (bondEmb N j 1)) : ℝ) * slice Ψ e w := by
  have hj (j : Fin (N - 1)) : ((dressed N sgn β).term j *ᵥ Ψ) (fun v ↦ (w v, e v)) =
      sgn (e (bondEmb N j 0)) (e (bondEmb N j 1)) * (wordTerm N j *ᵥ slice Ψ e) w +
        (β j (e (bondEmb N j 0)) (e (bondEmb N j 1)) : ℂ) * slice Ψ e w := by
    simp only [mulVec, dotProduct]
    rw [← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ Letter) (fun _ ↦ E)).symm.sum_comp,
      Fintype.sum_prod_type]
    have h1 (w' : Fin N → Letter) (e' : Fin N → E) :
        (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ Letter) (fun _ ↦ E)).symm (w', e') =
          fun v ↦ (w' v, e' v) := rfl
    simp only [h1, dressed_term_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rfl
  rw [LocalInteraction.hamiltonian, sum_mulVec, Finset.sum_apply, sum_mulVec, Finset.sum_apply]
  simp only [hj, Finset.sum_add_distrib, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Finset.sum_mul]

end Motzkin
