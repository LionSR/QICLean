/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.FermionNet
public import QICLean.ManyBody.Sites.LocalExpectation

/-!
# Localizing expectations for lattice fermions

The even algebras of a lattice of fermionic modes have no partial trace onto a region as a tensor
factor. Their localizing expectations are averages of conjugations: for a self-adjoint unitary `g`
the map `B ↦ (B + g B g) / 2` projects onto the matrices commuting with `g`, and the expectation
onto a region `D` is the composition of these maps over the Majorana operators `c_a + c_a†` and
`i (c_a - c_a†)` of all modes `a` outside `D`.

* **Error bound.** The average over the Majorana operators of one site lies in the closed convex
  hull of the conjugates of `B` by the unitaries of that site, so it changes `B` by at most the
  largest commutator with these unitaries. The contractions of different sites are telescoped.
* **Values.** The result commutes with every mode outside `D` and is even. If an even `A` in the
  algebra of `D ∪ {b}` commutes with `c_b` and `c_b†`, it lies in the algebra of `D`: write
  `A = X + Y c_b + Z c_b† + W (c_b c_b† - c_b† c_b)` with `X, Y, Z, W` in the algebra of `D`, and
  compare the two expressions `A = c_b A c_b† + c_b† A c_b` and `A = P A P` for `A`.

The odd Majorana operators are needed. An average over even unitaries leaves the parity of the
modes outside `D` unchanged, which is even and not in the algebra of `D`.

## Main definitions

* `ManyBody.siteFermionAlgebra` — all operators of the modes at the sites of a region.
* `ManyBody.fermionExpectation` — the expectation onto the even algebra of a region.

## Main results

* `ManyBody.isObservableNet_siteEvenAlgebra` — the even algebras are an observable net for the full
  algebras.
* `ManyBody.isLocalExpectation_fermionExpectation` — the expectations localize this net.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec:setup`, for the setting of
  lattice fermions.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-! ### Averages of conjugations by self-adjoint unitaries -/

section Average

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The composition of the maps `B ↦ (B + g B g) / 2` for the matrices `g` of a list. -/
noncomputable def conjAverage : List (Matrix n n ℂ) → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  | [] => LinearMap.id
  | g :: l => ((1 / 2 : ℂ) • (LinearMap.id + LinearMap.mulLeftRight ℂ (g, g))) ∘ₗ conjAverage l

@[simp]
theorem conjAverage_nil (B : Matrix n n ℂ) : conjAverage [] B = B := rfl

theorem conjAverage_cons (g : Matrix n n ℂ) (l : List (Matrix n n ℂ)) (B : Matrix n n ℂ) :
    conjAverage (g :: l) B =
      (1 / 2 : ℂ) • (conjAverage l B + g * conjAverage l B * g) := rfl

theorem conjAverage_append (l l' : List (Matrix n n ℂ)) (B : Matrix n n ℂ) :
    conjAverage (l ++ l') B = conjAverage l (conjAverage l' B) := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [List.cons_append, conjAverage_cons, ih, ← conjAverage_cons]

/-- The averages do not change the trace against a matrix commuting with the listed matrices. -/
theorem trace_conjAverage_mul {l : List (Matrix n n ℂ)} (hl : ∀ g ∈ l, g * g = 1)
    (B : Matrix n n ℂ) {C : Matrix n n ℂ} (hC : ∀ g ∈ l, Commute g C) :
    (conjAverage l B * C).trace = (B * C).trace := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have h := ih (fun h hh ↦ hl h (.tail _ hh)) fun h hh ↦ hC h (.tail _ hh)
    have h1 : (g * conjAverage l B * g * C).trace = (conjAverage l B * C).trace := by
      rw [mul_assoc, (hC g (.head _)).eq, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc,
        hl g (.head _), one_mul]
    rw [conjAverage_cons, smul_mul_assoc, add_mul, trace_smul, trace_add, h1, h, smul_eq_mul]
    ring

/-- A matrix commuting with the listed matrices is fixed. -/
theorem conjAverage_eq_self {l : List (Matrix n n ℂ)} (hl : ∀ g ∈ l, g * g = 1)
    {B : Matrix n n ℂ} (hB : ∀ g ∈ l, Commute g B) : conjAverage l B = B := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [conjAverage_cons, ih (fun h hh ↦ hl h (.tail _ hh)) fun h hh ↦ hB h (.tail _ hh),
      (hB g (.head _)).eq, mul_assoc, hl g (.head _), mul_one, ← two_smul ℂ B, smul_smul]
    norm_num

/-- The average stays in every subalgebra containing the listed matrices and the argument. -/
theorem conjAverage_mem {l : List (Matrix n n ℂ)} {𝓢 : StarSubalgebra ℂ (Matrix n n ℂ)}
    (hl : ∀ g ∈ l, g ∈ 𝓢) {B : Matrix n n ℂ} (hB : B ∈ 𝓢) : conjAverage l B ∈ 𝓢 := by
  induction l with
  | nil => exact hB
  | cons g l ih =>
    have h := ih fun h hh ↦ hl h (.tail _ hh)
    have hg := hl g (.head _)
    exact 𝓢.smul_mem (add_mem h (mul_mem (mul_mem hg h) hg)) _

/-- The average for self-adjoint matrices commutes with the adjoint. -/
theorem conjAverage_conjTranspose {l : List (Matrix n n ℂ)} (hl : ∀ g ∈ l, star g = g)
    (B : Matrix n n ℂ) : conjAverage l Bᴴ = (conjAverage l B)ᴴ := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have hg : gᴴ = g := hl g (.head _)
    rw [conjAverage_cons, conjAverage_cons, ih fun h hh ↦ hl h (.tail _ hh), conjTranspose_smul,
      conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hg, ← mul_assoc]
    simp

/-- The average commutes with a matrix that commutes with the argument and commutes or
anticommutes with each listed matrix. -/
theorem commute_conjAverage {l : List (Matrix n n ℂ)} {p : Matrix n n ℂ}
    (hl : ∀ g ∈ l, p * g = g * p ∨ p * g = -(g * p)) {B : Matrix n n ℂ} (hB : Commute p B) :
    Commute p (conjAverage l B) := by
  induction l with
  | nil => exact hB
  | cons g l ih =>
    have h := ih fun h hh ↦ hl h (.tail _ hh)
    rw [conjAverage_cons]
    refine (h.add_right ?_).smul_right _
    rcases hl g (.head _) with hg | hg
    · exact (Commute.mul_right hg h).mul_right hg
    · rw [Commute, SemiconjBy]
      calc p * (g * conjAverage l B * g) = p * g * conjAverage l B * g := by
            simp only [mul_assoc]
        _ = -(g * (p * conjAverage l B) * g) := by rw [hg]; simp only [neg_mul, mul_assoc]
        _ = -(g * conjAverage l B * (p * g)) := by rw [h.eq]; simp only [mul_assoc]
        _ = _ := by rw [hg]; simp only [mul_neg, neg_neg, mul_assoc]

/-- The average commutes with every listed matrix, when two of them commute or anticommute. -/
theorem commute_conjAverage_of_mem {l : List (Matrix n n ℂ)} (hl : ∀ g ∈ l, g * g = 1)
    (hll : ∀ g ∈ l, ∀ h ∈ l, g * h = h * g ∨ g * h = -(h * g)) (B : Matrix n n ℂ)
    {g : Matrix n n ℂ} (hg : g ∈ l) : Commute g (conjAverage l B) := by
  induction l with
  | nil => simp at hg
  | cons k l ih =>
    -- the outermost map projects onto the matrices commuting with `k`
    have hk : Commute k (conjAverage (k :: l) B) := by
      rw [conjAverage_cons]
      refine Commute.smul_right ?_ _
      rw [Commute, SemiconjBy, mul_add, add_mul, add_comm]
      have hkk := hl k (.head _)
      congr 1
      · rw [← mul_assoc, ← mul_assoc, hkk, one_mul]
      · rw [mul_assoc _ k k, hkk, mul_one]
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact hk
    · have h := ih (fun h hh ↦ hl h (.tail _ hh))
        (fun h hh h' hh' ↦ hll h (.tail _ hh) h' (.tail _ hh')) hg'
      have := commute_conjAverage (l := [k]) (p := g)
        (fun h hh ↦ by rw [List.mem_singleton.mp hh]; exact hll g hg k (.head _)) h
      rwa [← conjAverage_append] at this

/-- **Convexity.** If `c` is within `r` of all conjugates of `B` by unitaries of a subalgebra which
contains the listed self-adjoint unitaries, then `c` is within `r` of the average. -/
theorem norm_sub_conjAverage_le {l : List (Matrix n n ℂ)} {𝓢 : StarSubalgebra ℂ (Matrix n n ℂ)}
    (hl : ∀ g ∈ l, g ∈ 𝓢) (hs : ∀ g ∈ l, star g = g) (h1 : ∀ g ∈ l, g * g = 1)
    {B : Matrix n n ℂ} {r : ℝ} (c : Matrix n n ℂ)
    (h : ∀ U ∈ 𝓢, U ∈ unitary (Matrix n n ℂ) → ‖c - U * B * star U‖ ≤ r) :
    ‖c - conjAverage l B‖ ≤ r := by
  induction l generalizing c with
  | nil => simpa using h 1 (one_mem _) (one_mem _)
  | cons g l ih =>
    have hg := hl g (.head _)
    have hgs := hs g (.head _)
    have hgg := h1 g (.head _)
    have hgu : g ∈ unitary (Matrix n n ℂ) := by
      rw [Unitary.mem_iff, hgs]
      exact ⟨hgg, hgg⟩
    have ih' := ih (fun h hh ↦ hl h (.tail _ hh)) (fun h hh ↦ hs h (.tail _ hh))
      (fun h hh ↦ h1 h (.tail _ hh))
    set A := conjAverage l B with hA
    have e1 : ‖c - A‖ ≤ r := ih' c h
    have e2 : ‖c - g * A * g‖ ≤ r := by
      have h2 : ‖g * c * g - A‖ ≤ r := ih' _ fun U hU hUu ↦ by
        have := h (g * U) (mul_mem hg hU) (mul_mem hgu hUu)
        rw [star_mul, hgs] at this
        rw [show g * c * g - U * B * star U = g * (c - g * U * B * (star U * g)) * g by
          calc _ = g * c * g - g * g * U * B * star U * (g * g) := by rw [hgg]; simp
            _ = _ := by noncomm_ring, CStarRing.norm_mul_mem_unitary _ hgu,
          CStarRing.norm_mem_unitary_mul _ hgu]
        exact this
      rw [show c - g * A * g = g * (g * c * g - A) * g by
        calc _ = g * g * c * (g * g) - g * A * g := by rw [hgg]; simp
          _ = _ := by noncomm_ring, CStarRing.norm_mul_mem_unitary _ hgu,
        CStarRing.norm_mem_unitary_mul _ hgu]
      exact h2
    rw [conjAverage_cons, ← hA, show c - (1 / 2 : ℂ) • (A + g * A * g) =
      (1 / 2 : ℂ) • ((c - A) + (c - g * A * g)) by module, norm_smul]
    have := norm_add_le (c - A) (c - g * A * g)
    norm_num
    linarith

theorem norm_conjAverage_le {l : List (Matrix n n ℂ)} (hs : ∀ g ∈ l, star g = g)
    (h1 : ∀ g ∈ l, g * g = 1) (B : Matrix n n ℂ) : ‖conjAverage l B‖ ≤ ‖B‖ := by
  have := norm_sub_conjAverage_le (𝓢 := ⊤) (fun _ _ ↦ StarSubalgebra.mem_top) hs h1 (B := B)
    (r := ‖B‖) 0 fun U _ hU ↦ by
      rw [zero_sub, norm_neg, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU),
        CStarRing.norm_mem_unitary_mul _ hU]
  rwa [zero_sub, norm_neg] at this

/-- **Telescoping.** For a list of labels `y`, each with a list of self-adjoint unitaries of a
subalgebra `𝓢 y`, the average over all of them changes `B` by at most the sum of the bounds for the
commutators of `B` with the unitaries of the `𝓢 y`. -/
theorem norm_sub_conjAverage_flatMap_le {ι : Type*} (L : List ι) (f : ι → List (Matrix n n ℂ))
    (𝓢 : ι → StarSubalgebra ℂ (Matrix n n ℂ)) (hl : ∀ y, ∀ g ∈ f y, g ∈ 𝓢 y)
    (hs : ∀ y, ∀ g ∈ f y, star g = g) (h1 : ∀ y, ∀ g ∈ f y, g * g = 1) (B : Matrix n n ℂ)
    (ε : ι → ℝ) (hε : ∀ y ∈ L, ∀ U ∈ 𝓢 y, U ∈ unitary (Matrix n n ℂ) → ‖B * U - U * B‖ ≤ ε y) :
    ‖B - conjAverage (L.flatMap f) B‖ ≤ (L.map ε).sum := by
  induction L with
  | nil => simp
  | cons y L ih =>
    rw [List.flatMap_cons, conjAverage_append, List.map_cons, List.sum_cons]
    have h2 : ‖B - conjAverage (f y) B‖ ≤ ε y :=
      norm_sub_conjAverage_le (hl y) (hs y) (h1 y) B fun U hU hUu ↦ by
        rw [show B - U * B * star U = (B * U - U * B) * star U by
          rw [sub_mul, mul_assoc B, Unitary.mul_star_self_of_mem hUu, mul_one],
          CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hUu)]
        exact hε y (.head _) U hU hUu
    have h3 := (norm_conjAverage_le (hs y) (h1 y) (B - conjAverage (L.flatMap f) B)).trans
      (ih fun z hz ↦ hε z (.tail _ hz))
    rw [map_sub] at h3
    calc _ ≤ ‖B - conjAverage (f y) B‖ +
          ‖conjAverage (f y) B - conjAverage (f y) (conjAverage (L.flatMap f) B)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add h2 h3

end Average

/-! ### Even operators commuting with a mode -/

section Modes

variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]

/-- The Majorana operators `c_a + c_a†` and `i (c_a - c_a†)` of a mode. -/
noncomputable def majorana (a : α) : List (Matrix (α → Fin 2) (α → Fin 2) ℂ) :=
  [annihilation a + (annihilation a)ᴴ, Complex.I • (annihilation a - (annihilation a)ᴴ)]

theorem star_eq_of_mem_majorana {a : α} {g : Matrix (α → Fin 2) (α → Fin 2) ℂ}
    (hg : g ∈ majorana a) : star g = g := by
  simp only [majorana, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · simp [Matrix.star_eq_conjTranspose, add_comm]
  · simp only [Matrix.star_eq_conjTranspose, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I]
    module

theorem creation_mul_self (a : α) : (annihilation a)ᴴ * (annihilation a)ᴴ = 0 := by
  rw [← conjTranspose_mul, annihilation_mul_self, conjTranspose_zero]

theorem mul_self_of_mem_majorana {a : α} {g : Matrix (α → Fin 2) (α → Fin 2) ℂ}
    (hg : g ∈ majorana a) : g * g = 1 := by
  have h := annihilation_mul_creation_add_self a
  simp only [majorana, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · rw [add_mul, mul_add, mul_add, annihilation_mul_self, creation_mul_self, zero_add, add_zero, h]
  · rw [smul_mul_smul_comm, Complex.I_mul_I, sub_mul, mul_sub, mul_sub, annihilation_mul_self,
      creation_mul_self, zero_sub, sub_zero, ← h]
    module

theorem mem_fermionAlgebra_of_mem_majorana {D : Set α} {a : α} (ha : a ∈ D)
    {g : Matrix (α → Fin 2) (α → Fin 2) ℂ} (hg : g ∈ majorana a) : g ∈ fermionAlgebra D := by
  have hc := annihilation_mem_fermionAlgebra ha
  have hc' : (annihilation a)ᴴ ∈ fermionAlgebra D := by
    simpa only [Matrix.star_eq_conjTranspose] using star_mem hc
  simp only [majorana, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  exacts [add_mem hc hc', (fermionAlgebra D).smul_mem (sub_mem hc hc') _]

theorem fermionParity_mul_of_mem_majorana {a : α} {g : Matrix (α → Fin 2) (α → Fin 2) ℂ}
    (hg : g ∈ majorana a) : fermionParity * g = -(g * fermionParity) := by
  have h1 := fermionParity_mul_annihilation a
  have h2 := fermionParity_mul_creation a
  simp only [majorana, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · rw [mul_add, h1, h2, add_mul]
    abel
  · rw [mul_smul_comm, mul_sub, h1, h2, smul_mul_assoc, sub_mul, ← smul_neg]
    congr 1
    abel

/-- Majorana operators anticommute, or they are equal. -/
theorem mul_eq_or_of_mem_majorana {a b : α} {g h : Matrix (α → Fin 2) (α → Fin 2) ℂ}
    (hg : g ∈ majorana a) (hh : h ∈ majorana b) : g * h = h * g ∨ g * h = -(h * g) := by
  have h1 := annihilation_mul_annihilation_add a b
  have h2 : (annihilation a)ᴴ * (annihilation b)ᴴ + (annihilation b)ᴴ * (annihilation a)ᴴ = 0 := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, ← conjTranspose_add,
      annihilation_mul_annihilation_add, conjTranspose_zero]
  have h3 := annihilation_mul_creation_add a b
  have h4 := annihilation_mul_creation_add b a
  simp only [eq_comm (a := b)] at h4
  simp only [majorana, List.mem_cons, List.not_mem_nil, or_false] at hg hh
  by_cases hab : a = b
  · subst hab
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl
    · exact .inl rfl
    · right
      simp only [add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add,
        annihilation_mul_self, creation_mul_self]
      module
    · right
      simp only [add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add,
        annihilation_mul_self, creation_mul_self]
      module
    · exact .inl rfl
  · right
    rw [ite_eq_right hab] at h3 h4
    have e1 := eq_neg_of_add_eq_zero_left h1
    have e2 := eq_neg_of_add_eq_zero_left h2
    have e3 := eq_neg_of_add_eq_zero_left h3
    have e4 := eq_neg_of_add_eq_zero_right h4
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;>
      simp only [add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, e1, e2, e3,
        e4] <;> module

/-- An operator commuting with the Majorana operators of a mode commutes with `c_a` and `c_a†`. -/
theorem commute_annihilation_of_majorana {a : α} {A : Matrix (α → Fin 2) (α → Fin 2) ℂ}
    (h : ∀ g ∈ majorana a, Commute g A) :
    Commute (annihilation a) A ∧ Commute (annihilation a)ᴴ A := by
  have h1 := h _ (.head _)
  have h2 := (h _ (.tail _ (.head _))).smul_left (-Complex.I)
  rw [smul_smul, show -Complex.I * Complex.I = 1 by simp, one_smul] at h2
  constructor
  · have := (h1.add_left h2).smul_left (1 / 2 : ℂ)
    rwa [show (1 / 2 : ℂ) • (annihilation a + (annihilation a)ᴴ +
      (annihilation a - (annihilation a)ᴴ)) = annihilation a by module] at this
  · have := (h1.sub_left h2).smul_left (1 / 2 : ℂ)
    rwa [show (1 / 2 : ℂ) • (annihilation a + (annihilation a)ᴴ -
      (annihilation a - (annihilation a)ᴴ)) = (annihilation a)ᴴ by module] at this

/-- The operators `X + Y c + Z c† + W (c c† - c† c)` with `X, Y, Z, W` in the algebra of `D`. -/
private def IsSplit (D : Set α) (b : α) (A : Matrix (α → Fin 2) (α → Fin 2) ℂ) : Prop :=
  ∃ X ∈ fermionAlgebra D, ∃ Y ∈ fermionAlgebra D, ∃ Z ∈ fermionAlgebra D, ∃ W ∈ fermionAlgebra D,
    A = X + Y * annihilation b + Z * (annihilation b)ᴴ +
      W * (annihilation b * (annihilation b)ᴴ - (annihilation b)ᴴ * annihilation b)

private theorem parity_conj_mem {D : Set α} {A : Matrix (α → Fin 2) (α → Fin 2) ℂ}
    (hA : A ∈ fermionAlgebra D) : fermionParity * A * fermionParity ∈ fermionAlgebra D := by
  have hPP : (fermionParity : Matrix (α → Fin 2) (α → Fin 2) ℂ) * fermionParity = 1 :=
    fermionParity_mul_self
  induction hA using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [fermionParity_mul_annihilation, neg_mul, mul_assoc, hPP, mul_one]
    exact neg_mem (annihilation_mem_fermionAlgebra ha)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, hPP]
    exact (fermionAlgebra D).smul_mem (one_mem _) r
  | add x y _ _ hx hy => rw [mul_add, add_mul]; exact add_mem hx hy
  | mul x y _ _ hx hy =>
    have := mul_mem hx hy
    rw [show fermionParity * x * fermionParity * (fermionParity * y * fermionParity) =
      fermionParity * x * (fermionParity * fermionParity) * y * fermionParity by
        simp only [mul_assoc], hPP, mul_one] at this
    rwa [← mul_assoc]
  | star x _ hx =>
    have := star_mem hx
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_fermionParity, ← mul_assoc] at this

/-- The split operators contain the algebra of `insert b D`. -/
private theorem isSplit_of_mem {D : Set α} {b : α} (hb : b ∉ D)
    {A : Matrix (α → Fin 2) (α → Fin 2) ℂ} (hA : A ∈ fermionAlgebra (insert b D)) :
    IsSplit D b A := by
  set c : Matrix (α → Fin 2) (α → Fin 2) ℂ := annihilation b with hc
  have h0 : c * c = 0 := annihilation_mul_self b
  have h0' : cᴴ * cᴴ = 0 := creation_mul_self b
  have h1 : c * cᴴ = 1 - cᴴ * c := eq_sub_of_add_eq (annihilation_mul_creation_add_self b)
  have hccc : c * (cᴴ * c) = c := by rw [← mul_assoc, h1, sub_mul, one_mul, mul_assoc, h0]; simp
  have hccc' : cᴴ * (c * cᴴ) = cᴴ := by
    rw [h1, mul_sub, mul_one, ← mul_assoc, h0', zero_mul, sub_zero]
  -- the left multiples of split operators by elements of the larger algebra are split
  suffices h : ∀ B, IsSplit D b B → IsSplit D b (A * B) by
    simpa using h 1 ⟨1, one_mem _, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, by simp⟩
  have hl {a : Matrix (α → Fin 2) (α → Fin 2) ℂ} (ha : a ∈ fermionAlgebra D) (B)
      (hB : IsSplit D b B) : IsSplit D b (a * B) := by
    obtain ⟨X, hX, Y, hY, Z, hZ, W, hW, rfl⟩ := hB
    exact ⟨a * X, mul_mem ha hX, a * Y, mul_mem ha hY, a * Z, mul_mem ha hZ, a * W, mul_mem ha hW,
      by simp only [mul_add, mul_assoc]⟩
  have hcs (B) (hB : IsSplit D b B) : IsSplit D b (c * B) ∧ IsSplit D b (cᴴ * B) := by
    obtain ⟨X, hX, Y, hY, Z, hZ, W, hW, rfl⟩ := hB
    have gX := annihilation_mul_eq_of_notMem hb hX
    have gY := annihilation_mul_eq_of_notMem hb hY
    have gZ := annihilation_mul_eq_of_notMem hb hZ
    have gW := annihilation_mul_eq_of_notMem hb hW
    have pX := parity_conj_mem hX
    have pY := parity_conj_mem hY
    have pZ := parity_conj_mem hZ
    have pW := parity_conj_mem hW
    rw [← hc] at gX gY gZ gW
    set X' := fermionParity * X * fermionParity
    set Y' := fermionParity * Y * fermionParity
    set Z' := fermionParity * Z * fermionParity
    set W' := fermionParity * W * fermionParity
    constructor
    · refine ⟨(1 / 2 : ℂ) • Z', (fermionAlgebra D).smul_mem pZ _, X' - W', sub_mem pX pW, 0,
        zero_mem _, (1 / 2 : ℂ) • Z', (fermionAlgebra D).smul_mem pZ _, ?_⟩
      have : c * (X + Y * c + Z * cᴴ + W * (c * cᴴ - cᴴ * c)) =
          X' * c + Y' * (c * c) + Z' * (c * cᴴ) + W' * (c * c * cᴴ - c * (cᴴ * c)) := by
        simp only [mul_add, mul_sub, ← mul_assoc, gX.1, gY.1, gZ.1, gW.1]
      rw [this, h0, hccc, h1]
      simp only [mul_sub, sub_mul, mul_zero, zero_mul, smul_mul_assoc, mul_one]
      module
    · refine ⟨(1 / 2 : ℂ) • Y', (fermionAlgebra D).smul_mem pY _, 0, zero_mem _, X' + W',
        add_mem pX pW, -((1 / 2 : ℂ) • Y'), neg_mem ((fermionAlgebra D).smul_mem pY _), ?_⟩
      have : cᴴ * (X + Y * c + Z * cᴴ + W * (c * cᴴ - cᴴ * c)) =
          X' * cᴴ + Y' * (cᴴ * c) + Z' * (cᴴ * cᴴ) + W' * (cᴴ * (c * cᴴ) - cᴴ * cᴴ * c) := by
        simp only [mul_add, mul_sub, ← mul_assoc, gX.2, gY.2, gZ.2, gW.2]
      rw [this, h0', hccc', h1]
      simp only [mul_sub, add_mul, mul_zero, zero_mul, smul_mul_assoc, mul_one, neg_mul]
      module
  have hadd {B B' : Matrix (α → Fin 2) (α → Fin 2) ℂ} (hB : IsSplit D b B)
      (hB' : IsSplit D b B') : IsSplit D b (B + B') := by
    obtain ⟨X, hX, Y, hY, Z, hZ, W, hW, rfl⟩ := hB
    obtain ⟨X₂, hX₂, Y₂, hY₂, Z₂, hZ₂, W₂, hW₂, rfl⟩ := hB'
    exact ⟨_, add_mem hX hX₂, _, add_mem hY hY₂, _, add_mem hZ hZ₂, _, add_mem hW hW₂, by
      simp only [add_mul]; abel⟩
  have hgen (a : α) (ha : a ∈ insert b D) (B) (hB : IsSplit D b B) :
      IsSplit D b (annihilation a * B) ∧ IsSplit D b ((annihilation a)ᴴ * B) := by
    rcases ha with rfl | ha
    · exact hcs B hB
    · have := annihilation_mem_fermionAlgebra ha
      refine ⟨hl this B hB, hl ?_ B hB⟩
      simpa only [Matrix.star_eq_conjTranspose] using star_mem this
  rw [fermionAlgebra, ← StarSubalgebra.mem_toSubalgebra, StarAlgebra.adjoin_toSubalgebra] at hA
  induction hA using Algebra.adjoin_induction with
  | mem x hx =>
    intro B hB
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact (hgen a ha B hB).1
    · obtain ⟨a, ha, hax⟩ := Set.mem_star.mp hx
      rw [← star_star x, ← hax, Matrix.star_eq_conjTranspose]
      exact (hgen a ha B hB).2
  | algebraMap r => exact fun B hB ↦ hl ((fermionAlgebra D).algebraMap_mem r) B hB
  | add x y _ _ hx hy => exact fun B hB ↦ by rw [add_mul]; exact hadd (hx B hB) (hy B hB)
  | mul x y _ _ hx hy => exact fun B hB ↦ by rw [mul_assoc]; exact hx _ (hy B hB)

/-- An even operator of `insert b D` commuting with `c_b` and `c_b†` is an operator of `D`. -/
private theorem mem_fermionAlgebra_of_commute {D : Set α} {b : α} (hb : b ∉ D)
    {A : Matrix (α → Fin 2) (α → Fin 2) ℂ} (hA : A ∈ fermionAlgebra (insert b D))
    (hP : Commute fermionParity A) (h : Commute (annihilation b) A)
    (h' : Commute (annihilation b)ᴴ A) : A ∈ fermionAlgebra D := by
  obtain ⟨X, hX, Y, hY, Z, hZ, W, hW, hAe⟩ := isSplit_of_mem hb hA
  set c : Matrix (α → Fin 2) (α → Fin 2) ℂ := annihilation b with hc
  set P : Matrix (α → Fin 2) (α → Fin 2) ℂ := fermionParity with hPdef
  have hPP : P * P = 1 := fermionParity_mul_self
  have h0 : c * c = 0 := annihilation_mul_self b
  have h0' : cᴴ * cᴴ = 0 := creation_mul_self b
  have h1 : c * cᴴ + cᴴ * c = 1 := annihilation_mul_creation_add_self b
  have hccc : c * cᴴ * c = c := by
    rw [eq_sub_of_add_eq h1, sub_mul, one_mul, mul_assoc, h0, mul_zero, sub_zero]
  have hccc' : cᴴ * c * cᴴ = cᴴ := by
    rw [eq_sub_of_add_eq' h1, sub_mul, one_mul, mul_assoc, h0', mul_zero, sub_zero]
  have gr {x} (hx : x ∈ fermionAlgebra D) := annihilation_mul_eq_of_notMem hb hx
  rw [← hc, ← hPdef] at gr
  -- `A = c A c† + c† A c`, and this map sends the odd terms to zero
  have hK (B : Matrix (α → Fin 2) (α → Fin 2) ℂ) (hB : Commute c B) (hB' : Commute cᴴ B) :
      B = c * B * cᴴ + cᴴ * B * c := by
    rw [hB.eq, hB'.eq, mul_assoc, mul_assoc, ← mul_add, h1, mul_one]
  have hcalc {X Y Z W} (hX : X ∈ fermionAlgebra D) (hY : Y ∈ fermionAlgebra D)
      (hZ : Z ∈ fermionAlgebra D) (hW : W ∈ fermionAlgebra D) :
      c * (X + Y * c + Z * cᴴ + W * (c * cᴴ - cᴴ * c)) * cᴴ +
        cᴴ * (X + Y * c + Z * cᴴ + W * (c * cᴴ - cᴴ * c)) * c =
          P * X * P - P * W * P * (c * cᴴ - cᴴ * c) := by
    have h2 : c * (X + Y * c + Z * cᴴ + W * (c * cᴴ - cᴴ * c)) * cᴴ =
        P * X * P * (c * cᴴ) + P * Y * P * (c * c) * cᴴ + P * Z * P * c * (cᴴ * cᴴ) +
          P * W * P * ((c * c) * cᴴ * cᴴ - c * cᴴ * c * cᴴ) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, (gr hX).1, (gr hY).1, (gr hZ).1,
        (gr hW).1]
    have h3 : cᴴ * (X + Y * c + Z * cᴴ + W * (c * cᴴ - cᴴ * c)) * c =
        P * X * P * (cᴴ * c) + P * Y * P * cᴴ * (c * c) + P * Z * P * (cᴴ * cᴴ) * c +
          P * W * P * (cᴴ * c * cᴴ * c - (cᴴ * cᴴ) * c * c) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, (gr hX).2, (gr hY).2, (gr hZ).2,
        (gr hW).2]
    rw [h2, h3, h0, h0', hccc, hccc']
    calc _ = P * X * P * (c * cᴴ + cᴴ * c) - P * W * P * (c * cᴴ - cᴴ * c) := by
          simp only [mul_zero, zero_mul]
          noncomm_ring
      _ = _ := by rw [h1, mul_one]
  have e1 : A = P * X * P - P * W * P * (c * cᴴ - cᴴ * c) := by
    rw [← hcalc hX hY hZ hW, ← hAe]
    exact hK A h h'
  have e2 : A = X - W * (c * cᴴ - cᴴ * c) := by
    have hq : (c * cᴴ - cᴴ * c) * P = P * (c * cᴴ - cᴴ * c) := by
      have h2 : P * c = -(c * P) := fermionParity_mul_annihilation b
      have h3 : P * cᴴ = -(cᴴ * P) := fermionParity_mul_creation b
      rw [mul_sub, sub_mul, ← mul_assoc P, h2, ← mul_assoc P, h3, neg_mul, neg_mul, mul_assoc c P,
        h3, mul_assoc cᴴ P, h2]
      simp only [mul_neg, neg_neg, mul_assoc]
    calc A = P * A * P := by rw [hP.eq, mul_assoc, hPP, mul_one]
      _ = (P * P) * X * (P * P) - (P * P) * W * (P * ((c * cᴴ - cᴴ * c) * P)) := by
        nth_rw 1 [e1]
        simp only [mul_sub, sub_mul, mul_assoc]
      _ = _ := by rw [hq, ← mul_assoc P P, hPP, one_mul, mul_one, one_mul, one_mul]
  have e3 : A = P * X * P + P * W * P * (c * cᴴ - cᴴ * c) := by
    have h2 := hcalc hX (zero_mem _) (zero_mem _) (neg_mem hW)
    simp only [zero_mul, add_zero, neg_mul, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h2
    rw [← e2, ← hK A h h'] at h2
    exact h2
  have : A = P * X * P := by
    have h2 : (2 : ℂ) • A = (2 : ℂ) • (P * X * P) := by
      rw [two_smul]; nth_rw 1 [e1]; rw [e3]; module
    simpa using congrArg ((1 / 2 : ℂ) • ·) h2
  exact this ▸ parity_conj_mem hX

/-- An even operator commuting with `c_b` and `c_b†` for all modes `b` of a finite set is an
operator of the remaining modes. -/
private theorem mem_fermionAlgebra_of_forall_commute (F : Finset α) {D : Set α}
    (hF : Disjoint (F : Set α) D) {A : Matrix (α → Fin 2) (α → Fin 2) ℂ}
    (hA : A ∈ fermionAlgebra (↑F ∪ D)) (hP : Commute fermionParity A)
    (h : ∀ b ∈ F, Commute (annihilation b) A ∧ Commute (annihilation b)ᴴ A) :
    A ∈ fermionAlgebra D := by
  induction F using Finset.induction_on with
  | empty => simpa using hA
  | insert b F hb ih =>
    rw [Finset.coe_insert, Set.disjoint_insert_left] at hF
    refine ih hF.2 ?_ fun a ha ↦ h a (Finset.mem_insert_of_mem ha)
    have h1 := h b (Finset.mem_insert_self b F)
    refine mem_fermionAlgebra_of_commute (b := b) ?_ ?_ hP h1.1 h1.2
    · simpa using ⟨hb, hF.1⟩
    · rwa [Finset.coe_insert, Set.insert_union] at hA

end Modes

/-! ### The expectations of the regions -/

section Regions

variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α] {V : Type*} (site : α → V)

/-- All operators of the modes at the sites of a region `D`. -/
noncomputable def siteFermionAlgebra (D : Finset V) :
    StarSubalgebra ℂ (Matrix (α → Fin 2) (α → Fin 2) ℂ) :=
  fermionAlgebra (site ⁻¹' D)

/-- **The even algebras of lattice fermions are an observable net** for the algebras of all
operators of the regions. -/
instance isObservableNet_siteEvenAlgebra :
    IsObservableNet (siteEvenAlgebra site) (siteFermionAlgebra site) where
  toIsLocalNet := isLocalNet_siteEvenAlgebra site
  commute_field _ _ h _ ha _ hb := commute_of_mem_evenAlgebra_of_mem_fermionAlgebra
    ((Finset.disjoint_coe.mpr h).preimage site) ha hb

variable [Fintype V] [DecidableEq V]

/-- The Majorana operators of the modes at a site. -/
private noncomputable def siteMajorana (y : V) : List (Matrix (α → Fin 2) (α → Fin 2) ℂ) :=
  (Finset.univ.filter fun a ↦ site a = y).toList.flatMap majorana

omit [Fintype V] in
private theorem mem_siteMajorana {y : V} {g : Matrix (α → Fin 2) (α → Fin 2) ℂ} :
    g ∈ siteMajorana site y ↔ ∃ a, site a = y ∧ g ∈ majorana a := by
  simp [siteMajorana]

/-- **The expectation onto the even algebra of a region**: the average of the conjugations by the
Majorana operators of the modes outside the region. -/
noncomputable def fermionExpectation (D : Finset V) (B : Matrix (α → Fin 2) (α → Fin 2) ℂ) :
    Matrix (α → Fin 2) (α → Fin 2) ℂ :=
  conjAverage (Dᶜ.toList.flatMap fun y ↦
    (Finset.univ.filter fun a ↦ site a = y).toList.flatMap majorana) B

private theorem mem_outside {D : Finset V} {g : Matrix (α → Fin 2) (α → Fin 2) ℂ} :
    g ∈ Dᶜ.toList.flatMap (siteMajorana site) ↔ ∃ a, site a ∉ D ∧ g ∈ majorana a := by
  simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_compl, mem_siteMajorana]
  exact ⟨fun ⟨y, hy, a, ha, hg⟩ ↦ ⟨a, ha ▸ hy, hg⟩, fun ⟨a, ha, hg⟩ ↦ ⟨_, ha, a, rfl, hg⟩⟩

private theorem fermionExpectation_eq (D : Finset V) (B : Matrix (α → Fin 2) (α → Fin 2) ℂ) :
    fermionExpectation site D B = conjAverage (Dᶜ.toList.flatMap (siteMajorana site)) B := rfl

/-- **The expectations localize the even algebras of lattice fermions.** -/
instance isLocalExpectation_fermionExpectation :
    IsLocalExpectation (siteEvenAlgebra site) (siteFermionAlgebra site)
      (fermionExpectation site) where
  isLinearMap D := (conjAverage _).isLinear
  norm_le D B := by
    rw [fermionExpectation_eq]
    refine norm_conjAverage_le (fun g hg ↦ ?_) (fun g hg ↦ ?_) B
    all_goals obtain ⟨a, -, hg⟩ := (mem_outside site).mp hg
    exacts [star_eq_of_mem_majorana hg, mul_self_of_mem_majorana hg]
  conjTranspose D B := by
    rw [fermionExpectation_eq, fermionExpectation_eq]
    refine conjAverage_conjTranspose (fun g hg ↦ ?_) B
    obtain ⟨a, -, hg⟩ := (mem_outside site).mp hg
    exact star_eq_of_mem_majorana hg
  exists_eq_smul_one B hB := by
    rw [siteEvenAlgebra, Finset.coe_empty, Set.preimage_empty, mem_evenAlgebra] at hB
    have h : fermionAlgebra (∅ : Set α) ≤ ⊥ := StarAlgebra.adjoin_le (by simp)
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.mp (h hB.1)
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
  mem_inter D D' B hB := by
    have hB' (g) (hg : g ∈ fermionAlgebra (site ⁻¹' (D' : Set V))ᶜ) : Commute B g :=
      commute_of_mem_evenAlgebra_of_mem_fermionAlgebra disjoint_compl_right hB hg
    rw [siteEvenAlgebra, mem_evenAlgebra] at hB
    rw [fermionExpectation_eq, siteEvenAlgebra, mem_evenAlgebra]
    have hP : Commute fermionParity (conjAverage (Dᶜ.toList.flatMap (siteMajorana site)) B) :=
      commute_conjAverage (fun g hg ↦ by
        obtain ⟨a, -, hg⟩ := (mem_outside site).mp hg
        exact .inr (fermionParity_mul_of_mem_majorana hg)) hB.2
    refine ⟨mem_fermionAlgebra_of_forall_commute (Finset.univ.filter fun a ↦ site a ∉ D ∩ D') ?_
      ?_ hP fun b hb ↦ commute_annihilation_of_majorana fun g hg ↦ ?_, hP⟩
    · rw [Set.disjoint_left]
      intro a ha
      simpa using ha
    · have h (a : α) : a ∈ (↑(Finset.univ.filter fun a ↦ site a ∉ D ∩ D') : Set α) ∪
          site ⁻¹' ↑(D ∩ D') := by
        by_cases ha : site a ∈ D ∩ D'
        exacts [Set.mem_union_right _ ha, Set.mem_union_left _ (by simpa using ha)]
      refine conjAverage_mem (fun g hg ↦ ?_) (fermionAlgebra_mono (fun a _ ↦ h a) hB.1)
      obtain ⟨a, -, hg⟩ := (mem_outside site).mp hg
      exact mem_fermionAlgebra_of_mem_majorana (h a) hg
    by_cases hbD : site b ∈ D
    · -- the modes outside `D'` commute with `B`, and up to a sign with the Majorana operators
      refine commute_conjAverage (fun h hh ↦ ?_) (hB' g (mem_fermionAlgebra_of_mem_majorana
        (a := b) (fun h ↦ (Finset.mem_filter.mp hb).2 (Finset.mem_inter.mpr ⟨hbD, h⟩)) hg)).symm
      obtain ⟨a, -, hh⟩ := (mem_outside site).mp hh
      exact mul_eq_or_of_mem_majorana hg hh
    · refine commute_conjAverage_of_mem (fun h hh ↦ ?_) (fun h hh h' hh' ↦ ?_) B
        ((mem_outside site).mpr ⟨b, hbD, hg⟩)
      · obtain ⟨a, -, hh⟩ := (mem_outside site).mp hh
        exact mul_self_of_mem_majorana hh
      · obtain ⟨a, -, hh⟩ := (mem_outside site).mp hh
        obtain ⟨a', -, hh'⟩ := (mem_outside site).mp hh'
        exact mul_eq_or_of_mem_majorana hh hh'
  eq_self D B hB := by
    rw [fermionExpectation_eq]
    refine conjAverage_eq_self (fun g hg ↦ ?_) (fun g hg ↦ ?_)
    all_goals obtain ⟨a, ha, hg⟩ := (mem_outside site).mp hg
    · exact mul_self_of_mem_majorana hg
    · exact (commute_of_mem_evenAlgebra_of_mem_fermionAlgebra
        (D := site ⁻¹' D) (D' := (site ⁻¹' D)ᶜ) disjoint_compl_right hB
        (mem_fermionAlgebra_of_mem_majorana (a := a) (by simpa using ha) hg)).symm
  trace_mul D B C hC := by
    rw [fermionExpectation_eq]
    refine trace_conjAverage_mul (fun g hg ↦ ?_) B (fun g hg ↦ ?_)
    all_goals obtain ⟨a, ha, hg⟩ := (mem_outside site).mp hg
    · exact mul_self_of_mem_majorana hg
    · exact (commute_of_mem_evenAlgebra_of_mem_fermionAlgebra
        (D := site ⁻¹' D) (D' := (site ⁻¹' D)ᶜ) disjoint_compl_right hC
        (mem_fermionAlgebra_of_mem_majorana (a := a) (by simpa using ha) hg)).symm
  norm_sub_le D B ε hε := by
    rw [fermionExpectation_eq, ← Finset.sum_map_toList]
    refine norm_sub_conjAverage_flatMap_le _ _ (fun y ↦ siteFermionAlgebra site {y})
      (fun y g hg ↦ ?_) (fun y g hg ↦ ?_) (fun y g hg ↦ ?_) B ε fun y hy ↦
        hε y (by simpa using hy)
    all_goals obtain ⟨a, ha, hg⟩ := (mem_siteMajorana site).mp hg
    exacts [mem_fermionAlgebra_of_mem_majorana (by simpa using ha) hg,
      star_eq_of_mem_majorana hg, mul_self_of_mem_majorana hg]

end Regions

end ManyBody
