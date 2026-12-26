/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.Chain
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases

/-!
# The Motzkin chain with sign labels

Each site of a chain of `2 n` sites carries, besides its Motzkin letter, a sign `s`, a second bit
`r` and a free qubit. The Motzkin term on a bond is multiplied by the common sign of the two sites,
and by zero when the signs differ. A diagonal coupling on the bonds depends on the pairs `(s, r)`
of the two sites and vanishes when they are equal. Its strength at the distance `d` from the centre
is a power of a parameter `t`, with a different exponent for each `d`.

Both parts are odd under the flip of all signs, and invariant under the reflection of the chain
combined with a bijection at each site: the brackets are flipped, and so is `r` where `s` is
negative. If the pairs `(s, r)` are not all equal, the coupling energy is a nonconstant polynomial
in `t`. For all but finitely many `t` it is therefore not minus an eigenvalue of the signed sum of
the Motzkin terms, and there is no zero mode with these labels. If the pairs are all equal, the
Hamiltonian is plus or minus the Motzkin chain, whose kernel is the Motzkin state. Every zero mode
is then the Motzkin state times a state of the labels.

## Main results

* `Motzkin.signedChain_apply_reflect`, `Motzkin.signedChain_apply_flip` — the reflection symmetry
  and the chiral symmetry.
* `Motzkin.exists_signedChain_zeroMode` — for some `t ∈ (0, 1/3)`, every zero mode is the Motzkin
  state times a state of the labels.

## References

* V. Karle, M. Serbyn and A. A. Michailidis, arXiv:2102.13633, Section "Exponentially degenerate
  nullspace": the two symmetries. The construction is new here.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder

namespace Motzkin

open Letter

/-! ### Reflection of the Motzkin terms -/

/-- The exchange of opening and closing brackets. -/
def Letter.flip : Letter → Letter
  | flat => flat
  | up c => down c
  | down c => up c

@[simp]
theorem Letter.flip_flip (a : Letter) : a.flip.flip = a := by cases a <;> rfl

/-- The local relation obtained by reflection. -/
def Move.reflect : Move → Move
  | (0, c) => (1, c)
  | (1, c) => (0, c)
  | (2, c) => (2, c)
  | (3, c) => (3, !c)

theorem Move.reflect_reflect (μ : Move) : μ.reflect.reflect = μ := by revert μ; decide

theorem Move.coef_reflect (μ : Move) : μ.reflect.coef = μ.coef := by
  obtain ⟨k, c⟩ := μ
  fin_cases k <;> rfl

/-- The reflection of a word of two letters. -/
def reflectPair (x : Fin 2 → Letter) : Fin 2 → Letter := ![(x 1).flip, (x 0).flip]

theorem reflectPair_eq_iff (x : Fin 2 → Letter) (a b : Letter) :
    reflectPair x = ![b.flip, a.flip] ↔ x = ![a, b] := by
  have hf {a b : Letter} : a.flip = b.flip ↔ a = b :=
    ⟨fun h ↦ by rw [← a.flip_flip, h, b.flip_flip], fun h ↦ by rw [h]⟩
  simp only [reflectPair, funext_iff, Fin.forall_fin_two, cons_val_zero, cons_val_one, hf]
  exact and_comm

theorem Move.vec_reflect (μ : Move) (x : Fin 2 → Letter) :
    μ.reflect.vec (reflectPair x) = μ.vec x := by
  have h1 : μ.reflect.hi = (μ.hi.2.flip, μ.hi.1.flip) := by
    obtain ⟨k, c⟩ := μ
    fin_cases k <;> simp [Move.reflect, Move.hi, Letter.flip]
  have h2 : (![μ.reflect.lo.1, μ.reflect.lo.2] : Fin 2 → Letter) =
      ![μ.lo.2.flip, μ.lo.1.flip] := by
    obtain ⟨k, c⟩ := μ
    fin_cases k <;> simp [Move.reflect, Move.lo, Letter.flip]
  simp only [Move.vec, h1, h2, reflectPair_eq_iff, Move.coef_reflect]

theorem bondMatrix_reflect (l r : Bool) (x y : Fin 2 → Letter) :
    bondMatrix r l (reflectPair x) (reflectPair y) = bondMatrix l r x y := by
  have hinj : reflectPair x = reflectPair y ↔ x = y := by
    have := reflectPair_eq_iff x (y 0) (y 1)
    rw [show (![(y 1).flip, (y 0).flip] : Fin 2 → Letter) = reflectPair y from rfl] at this
    rw [this]
    simp [funext_iff, Fin.forall_fin_two]
  have hdu (a : Letter) : a.flip.isDown = a.isUp ∧ a.flip.isUp = a.isDown := by
    cases a <;> simp [Letter.flip, Letter.isDown, Letter.isUp]
  simp only [bondMatrix, Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    leftEdge, rightEdge, diagonal_apply, hinj]
  rw [add_assoc, add_assoc]
  congr 1
  · refine Fintype.sum_equiv ⟨Move.reflect, Move.reflect, Move.reflect_reflect,
      Move.reflect_reflect⟩ _ _ fun μ ↦ ?_
    change _ = μ.reflect.vec x * star (μ.reflect.vec y)
    rw [← Move.vec_reflect μ.reflect, ← Move.vec_reflect μ.reflect,
      Move.reflect_reflect]
  · rw [add_comm]
    simp [reflectPair, hdu]

/-- The word read from right to left, with the brackets flipped. -/
def reflectWord {N : ℕ} (w : Fin N → Letter) : Fin N → Letter := fun v ↦ (w v.rev).flip

theorem bondEmb_rev_zero {N : ℕ} (j : Fin (N - 1)) :
    (bondEmb N j.rev 0).rev = bondEmb N j 1 := by
  have := j.isLt
  refine Fin.ext ?_
  simp only [Fin.val_rev, val_bondEmb, Fin.val_zero, Fin.val_one]
  omega

theorem bondEmb_rev_one {N : ℕ} (j : Fin (N - 1)) :
    (bondEmb N j.rev 1).rev = bondEmb N j 0 := by
  have := j.isLt
  refine Fin.ext ?_
  simp only [Fin.val_rev, val_bondEmb, Fin.val_zero, Fin.val_one]
  omega

theorem wordTerm_reflect {N : ℕ} (j : Fin (N - 1)) (w w' : Fin N → Letter) :
    wordTerm N j.rev (reflectWord w) (reflectWord w') = wordTerm N j w w' := by
  have hj := j.isLt
  have hl : decide (j.rev.val = 0) = decide (j.val + 2 = N) :=
    decide_eq_decide.mpr (by rw [Fin.val_rev]; omega)
  have hr : decide (j.rev.val + 2 = N) = decide (j.val = 0) :=
    decide_eq_decide.mpr (by rw [Fin.val_rev]; omega)
  have hx (w : Fin N → Letter) : (fun u ↦ reflectWord w (bondEmb N j.rev u)) =
      reflectPair fun u ↦ w (bondEmb N j u) := by
    funext u
    fin_cases u
    · exact congrArg (fun v ↦ (w v).flip) (bondEmb_rev_zero j)
    · exact congrArg (fun v ↦ (w v).flip) (bondEmb_rev_one j)
  rw [wordTerm, wordTerm, placeAlong_apply (X := fun _ : Fin N ↦ Letter),
    placeAlong_apply (X := fun _ : Fin N ↦ Letter), hx, hx, hl, hr, bondMatrix_reflect]
  have hiff : (∀ v, (∀ u, bondEmb N j.rev u ≠ v) → reflectWord w v = reflectWord w' v) ↔
      ∀ v, (∀ u, bondEmb N j u ≠ v) → w v = w' v := by
    refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
    · have h1 := h v.rev fun u hu ↦ ?_
      · simpa [reflectWord] using congrArg Letter.flip h1
      · fin_cases u
        · exact hv 1 ((bondEmb_rev_zero j).symm.trans (Fin.rev_eq_iff.mpr hu))
        · exact hv 0 ((bondEmb_rev_one j).symm.trans (Fin.rev_eq_iff.mpr hu))
    · refine congrArg Letter.flip (h v.rev fun u hu ↦ ?_)
      fin_cases u
      · exact hv 1 (Fin.rev_injective ((bondEmb_rev_one j).trans hu))
      · exact hv 0 (Fin.rev_injective ((bondEmb_rev_zero j).trans hu))
  by_cases h : ∀ v, (∀ u, bondEmb N j u ≠ v) → w v = w' v
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hiff.mp h')]

/-! ### Labels and couplings -/

/-- The pair of a sign and a second bit. -/
abbrev Tag := Bool × Bool

/-- The labels of a site: a pair of a sign and a second bit, and a free qubit. -/
abbrev Label := Tag × Bool

/-- The sign `±1` of a bit. -/
def sg (s : Bool) : ℤ := if s then 1 else -1

/-- The position of a bond with respect to the centre of the chain. -/
inductive Side
  /-- The bond lies in the left half. -/
  | left
  /-- The bond joins the two halves. -/
  | centre
  /-- The bond lies in the right half. -/
  | right
  deriving DecidableEq, Fintype

/-- The integer coefficient of the coupling of two tags. It vanishes when they agree. -/
def coup : Side → Tag → Tag → ℤ
  | i, (s, r), (s', r') =>
    if s = s' then if r = r' then 0 else 3 * sg s
    else match i with
      | .left => sg s
      | .centre => if r = r' then sg s else -sg s
      | .right => -sg s

/-- The factor of the Motzkin term: the common sign of the two sites, or zero. -/
def commonSign (a b : Label) : ℝ := if a.1.1 = b.1.1 then (sg a.1.1 : ℝ) else 0

/-- The flip of the sign. -/
def Label.flip (a : Label) : Label := ((!a.1.1, a.1.2), a.2)

/-- The action of the reflection on the label of a site: the second bit is flipped where the sign
is negative. -/
def Label.reflect (a : Label) : Label := ((a.1.1, if a.1.1 then a.1.2 else !a.1.2), a.2)

/-- The side of the reflected bond. -/
def Side.reflect : Side → Side
  | .left => .right
  | .centre => .centre
  | .right => .left

theorem Label.flip_flip (a : Label) : a.flip.flip = a := by revert a; decide

theorem Label.reflect_reflect (a : Label) : a.reflect.reflect = a := by revert a; decide

theorem coup_self (i : Side) (a : Tag) : coup i a a = 0 := by revert i a; decide

theorem coup_flip (i : Side) (a b : Label) : coup i a.flip.1 b.flip.1 = -coup i a.1 b.1 := by
  revert i a b; decide

theorem coup_reflect (i : Side) (a b : Label) :
    coup i.reflect b.reflect.1 a.reflect.1 = coup i a.1 b.1 := by
  revert i a b; decide

theorem abs_coup_le (i : Side) (a b : Tag) : |coup i a b| ≤ 3 := by revert i a b; decide

theorem eq_of_coup_centre {a b : Tag} (h : coup .centre a b = 0) : a = b := by
  revert a b; decide

theorem eq_of_coup_add {a b c : Tag} (h : coup .left a b + coup .right b c = 0) :
    a = b ∧ c = b := by
  revert a b c; decide

theorem commonSign_flip (a b : Label) : commonSign a.flip b.flip = -commonSign a b := by
  obtain ⟨⟨s, r⟩, q⟩ := a
  obtain ⟨⟨s', r'⟩, q'⟩ := b
  cases s <;> cases s' <;> simp [commonSign, Label.flip, sg]

theorem commonSign_reflect (a b : Label) :
    commonSign b.reflect a.reflect = commonSign a b := by
  obtain ⟨⟨s, r⟩, q⟩ := a
  obtain ⟨⟨s', r'⟩, q'⟩ := b
  cases s <;> cases s' <;> simp [commonSign, Label.reflect, sg]

variable {n : ℕ}

/-- The side of the bond `{j, j + 1}` of the chain of `2 n` sites. -/
def side (j : Fin (n + n - 1)) : Side :=
  if j.val + 1 < n then .left else if j.val + 1 = n then .centre else .right

/-- The number of the bond counted from the nearer end of the chain. -/
def level (j : Fin (n + n - 1)) : ℕ := min j.val j.rev.val

theorem side_rev (j : Fin (n + n - 1)) : side j.rev = (side j).reflect := by
  have := j.isLt
  simp only [side, Fin.val_rev]
  split_ifs <;> first | rfl | omega

theorem level_rev (j : Fin (n + n - 1)) : level j.rev = level j := by
  rw [level, level, Fin.rev_rev, min_comm]

/-- The coupling on a bond: the integer coefficient times a power of `t` that depends on the
distance from the centre. -/
def coupling (t : ℝ) (j : Fin (n + n - 1)) (a b : Label) : ℝ :=
  coup (side j) a.1 b.1 * t ^ (level j + 1)

/-- The Motzkin chain with sign labels, at the coupling parameter `t`. -/
noncomputable def signedChain (n : ℕ) (t : ℝ) :
    Interaction (fun _ : Fin (n + n) ↦ Letter × Label)
      (fun j : Fin (n + n - 1) ↦ interval (n + n) j.val (j.val + 2)) :=
  dressed (n + n) commonSign (coupling t)

theorem abs_coupling_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 3) (j : Fin (n + n - 1))
    (a b : Label) : |coupling t j a b| ≤ 1 := by
  have h2 : |(coup (side j) a.1 b.1 : ℝ)| ≤ 3 := by exact_mod_cast abs_coup_le _ _ _
  have h3 : t ^ (level j + 1) ≤ 1 / 3 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_left h0 (pow_le_one₀ h0 (by linarith))).trans h1
  rw [coupling, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
  calc _ ≤ 3 * (1 / 3 : ℝ) := mul_le_mul h2 h3 (pow_nonneg h0 _) (by norm_num)
    _ = 1 := by norm_num

/-! ### The two symmetries -/

/-- The entries of the Hamiltonian, by letters and labels. -/
theorem signedChain_apply (t : ℝ) (w w' : Fin (n + n) → Letter) (e e' : Fin (n + n) → Label) :
    (signedChain n t).hamiltonian (fun v ↦ (w v, e v)) (fun v ↦ (w' v, e' v)) =
      ∑ j, if e = e' then
        commonSign (e (bondEmb _ j 0)) (e (bondEmb _ j 1)) * wordTerm (n + n) j w w' +
        (if w = w' then (coupling t j (e (bondEmb _ j 0)) (e (bondEmb _ j 1)) : ℂ) else 0)
        else 0 := by
  rw [LocalInteraction.hamiltonian, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ dressed_term_apply j w w' e e'

/-- **Chiral symmetry.** The flip of all signs reverses the Hamiltonian. -/
theorem signedChain_apply_flip (t : ℝ) (σ τ : Fin (n + n) → Letter × Label) :
    (signedChain n t).hamiltonian (fun v ↦ ((σ v).1, (σ v).2.flip))
        (fun v ↦ ((τ v).1, (τ v).2.flip)) = -(signedChain n t).hamiltonian σ τ := by
  have h := signedChain_apply t (fun v ↦ (σ v).1) (fun v ↦ (τ v).1) (fun v ↦ (σ v).2)
    fun v ↦ (τ v).2
  refine (signedChain_apply t _ _ _ _).trans (Eq.trans ?_ (congrArg Neg.neg h).symm)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : ((fun v ↦ (σ v).2.flip) = fun v ↦ (τ v).2.flip) ↔
      (fun v ↦ (σ v).2) = fun v ↦ (τ v).2 := by
    simp only [funext_iff]
    exact forall_congr' fun v ↦ (Function.Involutive.injective Label.flip_flip).eq_iff
  simp only [he, commonSign_flip, coupling, coup_flip]
  split_ifs <;> push_cast <;> ring

/-- **Reflection symmetry.** The Hamiltonian is invariant under the reflection of the chain
combined with the exchange of opening and closing brackets and the action on the labels. -/
theorem signedChain_apply_reflect (t : ℝ) (σ τ : Fin (n + n) → Letter × Label) :
    (signedChain n t).hamiltonian (fun v ↦ ((σ v.rev).1.flip, (σ v.rev).2.reflect))
        (fun v ↦ ((τ v.rev).1.flip, (τ v.rev).2.reflect)) =
      (signedChain n t).hamiltonian σ τ := by
  have h := signedChain_apply t (fun v ↦ (σ v).1) (fun v ↦ (τ v).1) (fun v ↦ (σ v).2)
    fun v ↦ (τ v).2
  refine (signedChain_apply t _ _ _ _).trans (Eq.trans ?_ h.symm)
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  have he : ((fun v : Fin (n + n) ↦ (σ v.rev).2.reflect) = fun v ↦ (τ v.rev).2.reflect) ↔
      (fun v ↦ (σ v).2) = fun v ↦ (τ v).2 := by
    simp only [funext_iff, (Function.Involutive.injective Label.reflect_reflect).eq_iff]
    exact ⟨fun h v ↦ by simpa using h v.rev, fun h v ↦ h v.rev⟩
  have hw : ((fun v : Fin (n + n) ↦ (σ v.rev).1.flip) = fun v ↦ (τ v.rev).1.flip) ↔
      (fun v ↦ (σ v).1) = fun v ↦ (τ v).1 := by
    simp only [funext_iff, (Function.Involutive.injective Letter.flip_flip).eq_iff]
    exact ⟨fun h v ↦ by simpa using h v.rev, fun h v ↦ h v.rev⟩
  have h0 := bondEmb_rev_zero j.rev
  have h1 := bondEmb_rev_one j.rev
  rw [Fin.rev_rev] at h0 h1
  have hwt : wordTerm (n + n) j (fun v ↦ (σ v.rev).1.flip) (fun v ↦ (τ v.rev).1.flip) =
      wordTerm (n + n) j.rev (fun v ↦ (σ v).1) fun v ↦ (τ v).1 := by
    have h2 := wordTerm_reflect j.rev (fun v ↦ (σ v).1) fun v ↦ (τ v).1
    rw [Fin.rev_rev] at h2
    exact h2
  simp only [he, hw, h0, h1, commonSign_reflect, coupling, hwt, Fin.revPerm_apply]
  have hc (a b : Label) : coup (side j) b.reflect.1 a.reflect.1 = coup (side j.rev) a.1 b.1 := by
    have h2 := coup_reflect (side j.rev) a b
    rwa [← side_rev, Fin.rev_rev] at h2
  simp only [hc, level_rev]

/-! ### Zero modes -/

/-- The coupling energy of a configuration of labels, as a polynomial in `t`. -/
noncomputable def energyPoly (e : Fin (n + n) → Label) : Polynomial ℂ :=
  ∑ j : Fin (n + n - 1), Polynomial.C
    (coup (side j) (e (bondEmb _ j 0)).1 (e (bondEmb _ j 1)).1 : ℂ) * Polynomial.X ^ (level j + 1)

theorem eval_energyPoly (e : Fin (n + n) → Label) (t : ℝ) :
    (energyPoly e).eval (t : ℂ) =
      (∑ j, coupling t j (e (bondEmb _ j 0)) (e (bondEmb _ j 1)) : ℝ) := by
  simp [energyPoly, Polynomial.eval_finsetSum, coupling]

theorem coeff_energyPoly (e : Fin (n + n) → Label) (l : ℕ) :
    (energyPoly e).coeff (l + 1) = ∑ j : Fin (n + n - 1), if level j = l then
      (coup (side j) (e (bondEmb _ j 0)).1 (e (bondEmb _ j 1)).1 : ℂ) else 0 := by
  rw [energyPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hl : level j = l
  · simp [hl]
  · simp [hl, Ne.symm hl]

/-- If the coupling energy is constant in `t`, then all tags are equal: starting from the centre,
the two bonds at each distance force the next two tags. -/
theorem tag_eq_of_coeff_eq_zero (e : Fin (n + n) → Label)
    (h : ∀ l, (energyPoly e).coeff (l + 1) = 0) (u v : Fin (n + n)) : (e u).1 = (e v).1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact u.elim0
  set x : ℕ → Tag := fun i ↦ if hi : i < n + n then (e ⟨i, hi⟩).1 else default with hx
  have hxe (v : Fin (n + n)) : (e v).1 = x v.val := by simp [hx]
  -- the coefficient at the centre
  have hc : x n = x (n - 1) := by
    have h1 := h (n - 1)
    rw [coeff_energyPoly, Finset.sum_eq_single ⟨n - 1, by omega⟩] at h1
    · rw [ite_eq_left (by simp only [level, Fin.val_rev]; omega), hxe, hxe] at h1
      have h2 : side (n := n) ⟨n - 1, by omega⟩ = .centre := by
        simp only [side]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h2] at h1
      have h3 := eq_of_coup_centre (by exact_mod_cast h1)
      simp only [val_bondEmb, Fin.val_zero, Fin.val_one, add_zero,
        Nat.sub_add_cancel hn] at h3
      exact h3.symm
    · intro j _ hj
      refine ite_eq_right fun hl ↦ hj (Fin.ext ?_)
      simp only [level, Fin.val_rev] at hl ⊢
      omega
    · simp
  have key (d : ℕ) (hd : d < n) : x (n - 1 - d) = x (n - 1) ∧ x (n + d) = x (n - 1) := by
    induction d with
    | zero => exact ⟨rfl, hc⟩
    | succ d ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have h1 := h (n - 2 - d)
      rw [coeff_energyPoly, Finset.sum_eq_add (⟨n - 2 - d, by omega⟩ : Fin (n + n - 1))
        (⟨n + d, by omega⟩ : Fin (n + n - 1))] at h1
      · rw [ite_eq_left (by simp only [level, Fin.val_rev]; omega),
          ite_eq_left (by simp only [level, Fin.val_rev]; omega), hxe, hxe, hxe, hxe] at h1
        have h2 : side (n := n) ⟨n - 2 - d, by omega⟩ = .left := by
          simp only [side]; rw [ite_eq_left (by omega)]
        have h3 : side (n := n) ⟨n + d, by omega⟩ = .right := by
          simp only [side]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [h2, h3] at h1
        simp only [val_bondEmb, Fin.val_zero, Fin.val_one, add_zero] at h1
        rw [show n - 2 - d + 1 = n - 1 - d by omega, ih1, ih2] at h1
        have h4 := eq_of_coup_add (by exact_mod_cast h1)
        rw [show n - 1 - (d + 1) = n - 2 - d by omega, ← add_assoc]
        exact h4
      · intro hj; simp only [Fin.mk.injEq] at hj; omega
      · intro j _ hj
        refine ite_eq_right fun hl ↦ ?_
        have := j.isLt
        simp only [level, Fin.val_rev, ne_eq, Fin.ext_iff] at hl hj
        omega
      · simp
      · simp
  have hall (v : Fin (n + n)) : (e v).1 = x (n - 1) := by
    rw [hxe]
    rcases lt_or_ge v.val n with hv | hv
    · have := (key (n - 1 - v.val) (by omega)).1
      rwa [show n - 1 - (n - 1 - v.val) = v.val by omega] at this
    · have := (key (v.val - n) (by omega)).2
      rwa [show n + (v.val - n) = v.val by omega] at this
  rw [hall, hall]

/-- The signed sum of the Motzkin terms at fixed labels. -/
noncomputable def signedSum (e : Fin (n + n) → Label) :
    Matrix (Fin (n + n) → Letter) (Fin (n + n) → Letter) ℂ :=
  ∑ j, (commonSign (e (bondEmb _ j 0)) (e (bondEmb _ j 1)) : ℂ) • wordTerm (n + n) j

/-- For a suitable `t`, the Hamiltonian at any labels with two different tags is invertible: its
determinant is a nonzero polynomial in `t`. -/
theorem exists_coupling (n : ℕ) : ∃ t : ℝ, 0 < t ∧ t < 1 / 3 ∧
    ∀ e : Fin (n + n) → Label, (∃ u v, (e u).1 ≠ (e v).1) →
      (Matrix.scalar _ ((energyPoly e).eval (t : ℂ)) - -signedSum e).det ≠ 0 := by
  classical
  set Q : (Fin (n + n) → Label) → Polynomial ℂ := fun e ↦
    if ∃ u v, (e u).1 ≠ (e v).1 then (-signedSum e).charpoly.comp (energyPoly e) else 1 with hQ
  have hne (e) : Q e ≠ 0 := by
    simp only [hQ]
    split_ifs with he
    · intro h0
      rcases Polynomial.comp_eq_zero_iff.mp h0 with h1 | h1
      · exact (Matrix.charpoly_monic _).ne_zero h1
      · obtain ⟨u, v, huv⟩ := he
        refine huv (tag_eq_of_coeff_eq_zero e (fun l ↦ ?_) u v)
        rw [h1.2, Polynomial.coeff_C_succ]
    · exact one_ne_zero
  have hprod : ∏ e, Q e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ ↦ hne e
  have hinf : ((fun t : ℝ ↦ (t : ℂ)) '' Set.Ioo 0 (1 / 3)).Infinite :=
    (Set.Ioo_infinite (by norm_num)).image Complex.ofReal_injective.injOn
  obtain ⟨_, ⟨t, ht, rfl⟩, hroot⟩ := hinf.exists_notMem_finset (∏ e, Q e).roots.toFinset
  refine ⟨t, ht.1, ht.2, fun e he h0 ↦ hroot ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hprod, Polynomial.IsRoot.def,
    Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
  simp only [hQ]
  rw [ite_eq_left he, Polynomial.eval_comp, Matrix.eval_charpoly, h0]

/-- **The zero modes of the signed chain.** For some `t` between `0` and `1/3`, every vector in the
kernel of the signed chain on `2 n ≥ 2` sites is the area-weighted Motzkin state of the letters
times a function of the labels. -/
theorem exists_signedChain_zeroMode (n : ℕ) : ∃ t : ℝ, 0 < t ∧ t < 1 / 3 ∧ (1 ≤ n →
    ∀ Ψ : (Fin (n + n) → Letter × Label) → ℂ, (signedChain n t).hamiltonian *ᵥ Ψ = 0 →
      ∀ (w : Fin (n + n) → Letter) (e : Fin (n + n) → Label),
        Ψ (fun v ↦ (w v, e v)) = amp [] (List.ofFn w) * Ψ fun v ↦ (flat, e v)) := by
  obtain ⟨t, h0, h1, hdet⟩ := exists_coupling n
  refine ⟨t, h0, h1, fun hn Ψ hΨ w e ↦ ?_⟩
  have hker : signedSum e *ᵥ slice Ψ e + (energyPoly e).eval (t : ℂ) • slice Ψ e = 0 := by
    funext w
    have h2 := hamiltonian_dressed_mulVec (sgn := commonSign) (β := coupling t) Ψ w e
    rw [← eval_energyPoly] at h2
    exact h2.symm.trans (congrFun hΨ _)
  by_cases he : ∃ u v, (e u).1 ≠ (e v).1
  · have hz : slice Ψ e = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero (hdet e he) ?_
      rw [sub_neg_eq_add, add_mulVec, ← hker, add_comm (signedSum e *ᵥ slice Ψ e)]
      congr 1
      funext w
      rw [Matrix.scalar_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    have h2 (w : Fin (n + n) → Letter) : Ψ (fun v ↦ (w v, e v)) = 0 := congrFun hz w
    rw [h2, h2 fun _ ↦ flat, mul_zero]
  · push Not at he
    set v₀ : Fin (n + n) := ⟨0, by omega⟩
    have hs : signedSum e = (sg (e v₀).1.1 : ℂ) • ∑ j, wordTerm (n + n) j := by
      rw [signedSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [commonSign, he _ v₀, he (bondEmb _ j 1) v₀, ite_eq_left rfl]
      push_cast
      rfl
    have hp : energyPoly e = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [he (bondEmb _ j 0) (bondEmb _ j 1), coup_self]
      simp
    have hsg : (sg (e v₀).1.1 : ℂ) ≠ 0 := by
      cases (e v₀).1.1 <;> simp [sg]
    rw [hs, hp, Polynomial.eval_zero, zero_smul, add_zero, smul_mulVec, smul_eq_zero] at hker
    exact ((wordHamiltonian_mulVec_eq_zero_iff (by omega) _).mp (hker.resolve_left hsg) w).trans
      (mul_comm _ _)

end Motzkin
