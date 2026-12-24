/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Module.FinSpanOfFinrank
public import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourReduction
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Self-adjoint matrix spaces of dimension three without a common eigenvector

Let \(T \subseteq M_n(\mathbb{C})\) be a self-adjoint subspace of dimension at most \(3\) that
contains the identity and whose elements have no common eigenvector. Suppose that \(n = 3\), or
that \(n = 4\) and \(T\) contains no matrix of rank \(1\) or \(2\). Then \(T\) has no proper
nontrivial invariant subspace and contains no nonzero matrix of square zero. If moreover
\(1, U, V \in T\) are linearly independent, then \(U^\dagger U + V^\dagger V \notin T\).

These results are the scalar case of the lower bound for Gram spans in
`QICLean.Kraus.Wielandt.ConfusabilityGramThreeDim`.

## Main results

* `Kraus.irreducible_of_no_common_eigenvector`
* `Kraus.eq_smul_one_of_commute_of_irreducible`: Schur's lemma.
* `Kraus.eq_zero_of_mul_self_eq_zero_of_no_common_eigenvector`
* `Kraus.conjTranspose_mul_self_add_not_mem_of_linearIndependent`

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

/-! ### Two quadrics and invariant subspaces -/

/-- A binary quadratic form over the complex numbers has a nontrivial zero. -/
private lemma exists_binary_quadratic_zero (a b c : ℂ) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ a * x ^ 2 + b * (x * y) + c * y ^ 2 = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, .inl one_ne_zero, by simp [ha]⟩
  · obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (b := b) (c := c) ha (IsAlgClosed.isSquare _)
    exact ⟨x, 1, .inr one_ne_zero, by linear_combination hx⟩

/-- Two ternary quadratic forms that are monic in the first variable have a common nontrivial zero:
their resultant is a binary quartic form, which has a nontrivial zero. -/
private lemma exists_common_zero (a b c d e a' b' c' d' e' : ℂ) :
    ∃ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      x ^ 2 + (a * y + b * z) * x + (c * y ^ 2 + d * (y * z) + e * z ^ 2) = 0 ∧
      x ^ 2 + (a' * y + b' * z) * x + (c' * y ^ 2 + d' * (y * z) + e' * z ^ 2) = 0 := by
  let B : ℂ → ℂ → ℂ := fun y z ↦ a * y + b * z
  let B' : ℂ → ℂ → ℂ := fun y z ↦ a' * y + b' * z
  let C : ℂ → ℂ → ℂ := fun y z ↦ c * y ^ 2 + d * (y * z) + e * z ^ 2
  let C' : ℂ → ℂ → ℂ := fun y z ↦ c' * y ^ 2 + d' * (y * z) + e' * z ^ 2
  let F : ℂ → ℂ → ℂ := fun y z ↦
    (C y z - C' y z) ^ 2 + (B y z - B' y z) * (B y z * C' y z - B' y z * C y z)
  obtain ⟨y, z, hyz, hF⟩ : ∃ y z, (y ≠ 0 ∨ z ≠ 0) ∧ F y z = 0 := by
    by_contra! hF
    let β : ℂ → ℂ → Polynomial ℂ := fun a b ↦ .C a * .X + .C b
    let γ : ℂ → ℂ → ℂ → Polynomial ℂ := fun c d e ↦ .C c * .X ^ 2 + .C d * .X + .C e
    let p : Polynomial ℂ := (γ c d e - γ c' d' e') ^ 2 +
      (β a b - β a' b') * (β a b * γ c' d' e' - β a' b' * γ c d e)
    have hp : ∀ t, p.eval t = F t 1 := fun t ↦ by simp [p, β, γ, F, B, B', C, C']
    have hdeg : p.degree = 0 := by
      by_contra h
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p h
      exact hF t 1 (.inr one_ne_zero) ((hp t).symm.trans ht)
    obtain ⟨k, hk⟩ : ∃ k, ∀ t, F t 1 = k :=
      ⟨p.coeff 0, fun t ↦ by rw [← hp, Polynomial.eq_C_of_degree_eq_zero hdeg]; simp⟩
    refine hF 1 0 (.inl one_ne_zero) ?_
    simp only [F, B, B', C, C'] at hk ⊢
    linear_combination (hk 2 - 4 * hk 1 + 6 * hk 0 - 4 * hk (-1) + hk (-2)) / 24
  suffices h : ∃ x, x ^ 2 + B y z * x + C y z = 0 ∧ x ^ 2 + B' y z * x + C' y z = 0 by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, y, z, .inr hyz, hx⟩
  by_cases hB : B y z - B' y z = 0
  · obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (a := 1) (b := B y z) (c := C y z) one_ne_zero
      (IsAlgClosed.isSquare _)
    have hC : C y z - C' y z = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.mp ?_
      linear_combination hF - (B y z * C' y z - B' y z * C y z) * hB
    exact ⟨x, by linear_combination hx, by linear_combination hx - x * hB - hC⟩
  · refine ⟨(C' y z - C y z) / (B y z - B' y z), ?_, ?_⟩ <;> field_simp <;>
      linear_combination hF

/-- For endomorphisms \(A, B\) of a two-dimensional space, \(x + yA + zB\) is singular at the zeros
of a ternary quadratic form that is monic in \(x\). -/
private lemma exists_quadratic_singular {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 2) (A B : V →ₗ[ℂ] V) :
    ∃ a b c d e : ℂ, ∀ x y z : ℂ,
      x ^ 2 + (a * y + b * z) * x + (c * y ^ 2 + d * (y * z) + e * z ^ 2) = 0 →
        ∃ v ≠ 0, x • v + y • A v + z • B v = 0 := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_eq_succ hV
  let β := Module.finBasisOfFinrankEq ℂ V hV
  let M := LinearMap.toMatrix β β A
  let N := LinearMap.toMatrix β β B
  refine ⟨M 0 0 + M 1 1, N 0 0 + N 1 1, M 0 0 * M 1 1 - M 0 1 * M 1 0,
    M 0 0 * N 1 1 + N 0 0 * M 1 1 - M 0 1 * N 1 0 - N 0 1 * M 1 0,
    N 0 0 * N 1 1 - N 0 1 * N 1 0, fun x y z h ↦ ?_⟩
  have hdet : LinearMap.det (x • LinearMap.id + y • A + z • B) = 0 := by
    rw [← LinearMap.det_toMatrix β, map_add, map_add, _root_.map_smul, _root_.map_smul,
      _root_.map_smul, LinearMap.toMatrix_id, det_fin_two, ← h]
    simp [M, N]
    ring
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.bot_lt_ker_of_det_eq_zero hdet).ne'
  exact ⟨v, hv0, by simpa using hv⟩

section Space

variable {n : ℕ} {T : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}

/-- A one-dimensional invariant subspace consists of common eigenvectors. -/
private lemma exists_common_eigenvector_of_finrank_eq_one {V : Submodule ℂ (Fin n → ℂ)}
    (hV : ∀ X ∈ T, ∀ v ∈ V, X *ᵥ v ∈ V) (h1 : Module.finrank ℂ V = 1) :
    ∃ v ≠ 0, ∀ X ∈ T, ∃ μ : ℂ, X *ᵥ v = μ • v := by
  obtain ⟨⟨v, hv⟩, hv0, h⟩ := finrank_eq_one_iff'.mp h1
  refine ⟨v, fun h0 ↦ hv0 (Subtype.ext h0), fun X hX ↦ ?_⟩
  obtain ⟨μ, hμ⟩ := h ⟨X *ᵥ v, hV X hX v hv⟩
  exact ⟨μ, (congrArg Subtype.val hμ).symm⟩

/-- A unital space of matrices without common eigenvector contains linearly independent
\(1, A, B\). -/
private lemma exists_linearIndependent_one_pair [NeZero n]
    (hno : ¬∃ v ≠ 0, ∀ X ∈ T, ∃ μ : ℂ, X *ᵥ v = μ • v) :
    ∃ A ∈ T, ∃ B ∈ T, LinearIndependent ℂ ![1, A, B] := by
  have key : ∀ A : Matrix (Fin n) (Fin n) ℂ, ¬T ≤ Submodule.span ℂ (Set.range ![1, A]) :=
    fun A hle ↦ by
      obtain ⟨v, hv, μ, hμ⟩ := A.exists_mulVec_eq_smul
      refine hno ⟨v, hv, fun X hX ↦ ?_⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hle hX)
      exact ⟨c 0 + c 1 * μ, by simp [add_mulVec, smul_mulVec, hμ, add_smul, mul_smul]⟩
  obtain ⟨A, hA, hA1⟩ := not_le_iff_exists_mem_notMem.mp (key 0)
  have hli : LinearIndependent ℂ ![1, A] := by
    have hs : (![1, A] : Fin 2 → Matrix (Fin n) (Fin n) ℂ) = Fin.snoc ![1] A := by
      ext i : 1; fin_cases i <;> rfl
    rw [hs, linearIndependent_finSnoc]
    exact ⟨LinearIndependent.of_subsingleton 0 one_ne_zero, fun h ↦ hA1
      (Submodule.span_mono (by simp) h)⟩
  obtain ⟨B, hB, hB1⟩ := not_le_iff_exists_mem_notMem.mp (key A)
  have hs : (![1, A, B] : Fin 3 → Matrix (Fin n) (Fin n) ℂ) = Fin.snoc ![1, A] B := by
    ext i : 1; fin_cases i <;> rfl
  exact ⟨A, hA, B, hB, by rw [hs, linearIndependent_finSnoc]; exact ⟨hli, hB1⟩⟩

/-- **Irreducibility in dimensions \(3\) and \(4\).** Let \(T \subseteq M_n(\mathbb{C})\) be a
self-adjoint space of dimension at most \(3\) that contains the identity and has no common
eigenvector, where \(n = 3\), or \(n = 4\) and \(T\) contains no matrix of rank \(1\) or \(2\).
Then \(T\) has no proper nontrivial invariant subspace. -/
theorem irreducible_of_no_common_eigenvector
    (hn : n = 3 ∨ n = 4 ∧ ∀ X ∈ T, X ≠ 0 → 3 ≤ X.rank) (h1 : 1 ∈ T) (hadj : ∀ X ∈ T, Xᴴ ∈ T)
    (hno : ¬∃ v ≠ 0, ∀ X ∈ T, ∃ μ : ℂ, X *ᵥ v = μ • v) {V : Submodule ℂ (Fin n → ℂ)}
    (hV : ∀ X ∈ T, ∀ v ∈ V, X *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  by_contra! hV0
  obtain ⟨W, hVW, hW⟩ := exists_isCompl_of_invariant hadj hV
  have hdim := Submodule.finrank_add_eq_of_isCompl hVW
  have hVpos := Submodule.one_le_finrank_iff.mpr hV0.1
  have hWpos : 1 ≤ Module.finrank ℂ W := Submodule.one_le_finrank_iff.mpr fun h ↦
    hV0.2 (by simpa [h] using hVW.sup_eq_top)
  rw [Module.finrank_fin_fun] at hdim
  have hV1 : Module.finrank ℂ V ≠ 1 := fun h ↦
    hno (exists_common_eigenvector_of_finrank_eq_one hV h)
  have hW1 : Module.finrank ℂ W ≠ 1 := fun h ↦
    hno (exists_common_eigenvector_of_finrank_eq_one hW h)
  obtain rfl | ⟨rfl, hrank⟩ := hn
  · omega
  obtain ⟨A, hA, B, hB, hli⟩ := exists_linearIndependent_one_pair hno
  let res : ∀ {V : Submodule ℂ (Fin 4 → ℂ)}, (∀ X ∈ T, ∀ v ∈ V, X *ᵥ v ∈ V) → ∀ {X}, X ∈ T →
      V →ₗ[ℂ] V := fun {V} hV {X} hX ↦ X.mulVecLin.restrict (hV X hX)
  obtain ⟨a, b, c, d, e, hs⟩ := exists_quadratic_singular (by omega) (res hV hA) (res hV hB)
  obtain ⟨a', b', c', d', e', hs'⟩ := exists_quadratic_singular (by omega) (res hW hA) (res hW hB)
  obtain ⟨x, y, z, hxyz, h0, h0'⟩ := exists_common_zero a b c d e a' b' c' d' e'
  obtain ⟨v, hv, hXv⟩ := hs _ _ _ h0
  obtain ⟨w, hw, hXw⟩ := hs' _ _ _ h0'
  let X : Matrix (Fin 4) (Fin 4) ℂ := x • 1 + y • A + z • B
  have hX : X ∈ T := T.add_mem (T.add_mem (T.smul_mem x h1) (T.smul_mem y hA)) (T.smul_mem z hB)
  have hX0 : X ≠ 0 := fun h ↦ by
    have := Fintype.linearIndependent_iff.mp hli ![x, y, z] (by simpa [Fin.sum_univ_three] using h)
    have h2 := this 0
    have h3 := this 1
    have h4 := this 2
    simp only [cons_val] at h2 h3 h4
    simp [h2, h3, h4] at hxyz
  have hker : ∀ u : Fin 4 → ℂ, x • u + y • A *ᵥ u + z • B *ᵥ u = 0 → X *ᵥ u = 0 := fun u h ↦ by
    simpa [X, add_mulVec, smul_mulVec] using h
  have h2 := rank_add_two_le_of_mulVec_eq_zero hVW.inf_eq_bot v.property w.property
    (fun h ↦ hv (Subtype.ext h)) (fun h ↦ hw (Subtype.ext h))
    (hker _ (congrArg Subtype.val hXv)) (hker _ (congrArg Subtype.val hXw))
  have := hrank X hX hX0
  omega

/-- Schur's lemma for an irreducible space of matrices. -/
theorem eq_smul_one_of_commute_of_irreducible [NeZero n]
    (hirr : ∀ V : Submodule ℂ (Fin n → ℂ), (∀ X ∈ T, ∀ v ∈ V, X *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : ∀ X ∈ T, C * X = X * C) : ∃ μ : ℂ, C = μ • 1 := by
  obtain ⟨v, hv, μ, hμ⟩ := C.exists_mulVec_eq_smul
  refine ⟨μ, ?_⟩
  have hker : ∀ w, w ∈ LinearMap.ker (C - μ • 1).mulVecLin ↔ C *ᵥ w = μ • w := fun w ↦ by
    simp [sub_eq_zero]
  rcases hirr (LinearMap.ker (C - μ • 1).mulVecLin) fun X hX w hw ↦ by
    rw [hker] at hw ⊢
    rw [mulVec_mulVec, hC X hX, ← mulVec_mulVec, hw, mulVec_smul] with h | h
  · exact absurd ((Submodule.eq_bot_iff _).mp h v ((hker v).mpr hμ)) hv
  · refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [(hker _).mp (h ▸ Submodule.mem_top), smul_mulVec, one_mulVec]

/-- Under the hypotheses of `irreducible_of_no_common_eigenvector`, \(T\) contains no nonzero
matrix with square zero. -/
theorem eq_zero_of_mul_self_eq_zero_of_no_common_eigenvector
    (hn : n = 3 ∨ n = 4 ∧ ∀ X ∈ T, X ≠ 0 → 3 ≤ X.rank) (hT : Module.finrank ℂ T ≤ 3)
    (h1 : 1 ∈ T) (hadj : ∀ X ∈ T, Xᴴ ∈ T)
    (hno : ¬∃ v ≠ 0, ∀ X ∈ T, ∃ μ : ℂ, X *ᵥ v = μ • v) {N : Matrix (Fin n) (Fin n) ℂ}
    (hN : N ∈ T) (hN2 : N * N = 0) : N = 0 := by
  by_contra hN0
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hN2
  rw [Fintype.card_fin] at hr
  obtain rfl | ⟨rfl, hrank⟩ := hn
  · have hli : LinearIndependent ℂ ![1, N, Nᴴ] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : c 0 • 1 + c 1 • N + c 2 • Nᴴ = 0 := by simpa [Fin.sum_univ_three] using hc
      have htr : N.trace = 0 :=
        (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by rw [sq, hN2]⟩).eq_zero
      have h0 : c 0 = 0 := by
        simpa [trace_conjTranspose, htr] using congrArg Matrix.trace hc'
      have h2 : c 2 = 0 := by
        have h := congrArg (N * ·) hc'
        simp only [h0, zero_smul, zero_add, Matrix.mul_add, Matrix.mul_smul, hN2, smul_zero,
          Matrix.mul_zero] at h
        exact (smul_eq_zero.mp h).resolve_right fun h ↦
          hN0 (Matrix.self_mul_conjTranspose_eq_zero.mp h)
      have h1 : c 1 = 0 := by simpa [h0, h2, hN0] using hc'
      intro j
      fin_cases j <;> assumption
    have hspan := hli.span_range_eq_of_finrank_le (T := T)
      (fun k ↦ by fin_cases k; exacts [h1, hN, hadj N hN]) (by simpa using hT)
    have hd := Matrix.rank_add_finrank_ker N
    have hd' := Matrix.rank_add_finrank_ker Nᴴ
    rw [rank_conjTranspose] at hd'
    have hinf := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker N.mulVecLin)
      (LinearMap.ker Nᴴ.mulVecLin)
    have hsup := (LinearMap.ker N.mulVecLin ⊔ LinearMap.ker Nᴴ.mulVecLin).finrank_le
    rw [Module.finrank_fin_fun] at hsup
    obtain ⟨v, ⟨hv, hv'⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.mp (by omega :
        1 ≤ Module.finrank ℂ ↥(LinearMap.ker N.mulVecLin ⊓ LinearMap.ker Nᴴ.mulVecLin)))
    refine hno ⟨v, hv0, fun X hX ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan ▸ hX)
    replace hv : N *ᵥ v = 0 := hv
    replace hv' : Nᴴ *ᵥ v = 0 := hv'
    exact ⟨c 0, by simp [Fin.sum_univ_three, add_mulVec, smul_mulVec, hv, hv']⟩
  · have := hrank N hN hN0
    omega

/-- A binary quadratic form over the complex numbers is a product of two linear forms. -/
private lemma exists_factorization (α β δ : ℂ) :
    ∃ p q r s : ℂ, α = 2 * (p * r) ∧ β = p * s + q * r ∧ δ = 2 * (q * s) := by
  by_cases hα : α = 0
  · exact ⟨0, 1, β, δ / 2, by simp [hα], by ring, by ring⟩
  · obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (β ^ 2 - α * δ)
    refine ⟨1, (β + w) / α, α / 2, (β - w) / 2, by ring, by field_simp; ring, ?_⟩
    field_simp
    linear_combination -hw

/-- **The scalar case.** Let \(T\) be a self-adjoint irreducible space of dimension at most \(3\)
without nonzero elements of square zero. If \(1, U, V \in T\) are linearly independent, then
\(U^\dagger U + V^\dagger V \notin T\).

Proof: write \(U^\dagger = a + \alpha U + \beta V\) and \(V^\dagger = b + \gamma U + \delta V\).
The commutator \(C = [U, V]\) is orthogonal to \(T\) for the trace pairing, it is not zero by
Schur's lemma, and \(C^\dagger\) is a multiple of \(C\); hence \(\gamma = \beta\). The quadratic
form with coefficients \(\alpha, \beta, \delta\) is nondegenerate, and its factorization gives
\(A, B \in T\) with \(AB + BA\) scalar. By Schur's lemma \(A^2\) and \(B^2\) are scalar, so a
nontrivial combination of \(A\) and \(B\) has square zero. -/
theorem conjTranspose_mul_self_add_not_mem_of_linearIndependent [NeZero n]
    (hT : Module.finrank ℂ T ≤ 3) (hadj : ∀ X ∈ T, Xᴴ ∈ T)
    (hirr : ∀ V : Submodule ℂ (Fin n → ℂ), (∀ X ∈ T, ∀ v ∈ V, X *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (hsq : ∀ N ∈ T, N * N = 0 → N = 0) (h1 : 1 ∈ T) {U V : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ T) (hV : V ∈ T) (hli : LinearIndependent ℂ ![1, U, V]) :
    Uᴴ * U + Vᴴ * V ∉ T := by
  intro hQ
  have hexp : ∀ X ∈ T, ∃ a b c : ℂ, X = a • (1 : Matrix (Fin n) (Fin n) ℂ) + b • U + c • V :=
    fun X hX ↦ by
      rw [← hli.span_range_eq_of_finrank_le (T := T)
        (fun k ↦ by fin_cases k; exacts [h1, hU, hV]) (by simpa using hT),
        Submodule.mem_span_range_iff_exists_fun] at hX
      obtain ⟨c, rfl⟩ := hX
      exact ⟨c 0, c 1, c 2, by simp [Fin.sum_univ_three]⟩
  have hcoef : ∀ a b c : ℂ, a • (1 : Matrix (Fin n) (Fin n) ℂ) + b • U + c • V = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := fun a b c h ↦ by
    have := Fintype.linearIndependent_iff.mp hli ![a, b, c]
      (by simpa [Fin.sum_univ_three] using h)
    exact ⟨this 0, this 1, this 2⟩
  obtain ⟨a, α, β, hUh⟩ := hexp _ (hadj U hU)
  obtain ⟨b, γ, δ, hVh⟩ := hexp _ (hadj V hV)
  -- The quadratic part of the relation.
  have hQ' : α • (U * U) + β • (V * U) + γ • (U * V) + δ • (V * V) ∈ T := by
    have : α • (U * U) + β • (V * U) + γ • (U * V) + δ • (V * V) =
        Uᴴ * U + Vᴴ * V - (a • U + b • V) := by
      rw [hUh, hVh]
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      module
    rw [this]
    exact T.sub_mem hQ (T.add_mem (T.smul_mem a hU) (T.smul_mem b hV))
  -- The commutator is trace orthogonal to the space.
  have htr : ∀ X ∈ T, (X * (U * V - V * U)).trace = 0 := fun X hX ↦ by
    obtain ⟨a, b, c, rfl⟩ := hexp X hX
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, trace_add,
      trace_smul, trace_sub, trace_mul_comm U V]
    rw [← Matrix.mul_assoc U V U, trace_mul_comm (U * V) U, ← Matrix.mul_assoc V U V,
      trace_mul_comm (V * U) V]
    simp
  have hsymm : (γ - β) * ((U * V - V * U) * (U * V - V * U)).trace = 0 := by
    have h := htr _ hQ'
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, trace_add,
      trace_smul, trace_sub, smul_eq_mul, Matrix.mul_assoc] at h ⊢
    have e1 : (U * (U * (V * U))).trace = (U * (U * (U * V))).trace := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
    have e2 : (V * (V * (U * V))).trace = (V * (V * (V * U))).trace := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
    have e3 : (V * (U * (V * U))).trace = (U * (V * (U * V))).trace := by
      rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    have e4 : (V * (U * (U * V))).trace = (U * (V * (V * U))).trace := by
      rw [trace_mul_comm, Matrix.mul_assoc, trace_mul_comm U]; simp only [Matrix.mul_assoc]
    rw [e1, e2, e3, e4] at h
    rw [e3, e4]
    linear_combination 2 * h
  have hC : U * V - V * U ≠ 0 := fun h ↦ by
    obtain ⟨μ, hμ⟩ := eq_smul_one_of_commute_of_irreducible hirr (C := V) fun X hX ↦ by
      obtain ⟨a, b, c, rfl⟩ := hexp X hX
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, sub_eq_zero.mp h]
    exact one_ne_zero (hcoef (-μ) 0 1 (by rw [hμ]; module)).2.2
  have hγ : γ = β := by
    refine sub_eq_zero.mp ((mul_eq_zero.mp hsymm).resolve_right fun h ↦ hC ?_)
    have hadjC : (U * V - V * U)ᴴ = (γ * β - δ * α) • (U * V - V * U) := by
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hUh, hVh]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul]
      module
    rw [← trace_conjTranspose_mul_self_eq_zero_iff, hadjC, Matrix.smul_mul, trace_smul, h,
      smul_zero]
  subst hγ
  obtain ⟨p, q, r, s, hα, hγ, hδ⟩ := exists_factorization α γ δ
  have hΔ : p * s - q * r ≠ 0 := fun h ↦ by
    have e1 : (star a + star α * a + star γ * b) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        (star α * α + star γ * γ - 1) • U + (star α * γ + star γ * δ) • V = 0 := by
      have h := congrArg conjTranspose hUh
      simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one,
        conjTranspose_conjTranspose] at h
      rw [hUh, hVh, ← sub_eq_zero] at h
      rw [← neg_eq_zero, ← h]
      module
    have e2 : (star b + star γ * a + star δ * b) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        (star γ * α + star δ * γ) • U + (star γ * γ + star δ * δ - 1) • V = 0 := by
      have h := congrArg conjTranspose hVh
      simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one,
        conjTranspose_conjTranspose] at h
      rw [hUh, hVh, ← sub_eq_zero] at h
      rw [← neg_eq_zero, ← h]
      module
    obtain ⟨-, e3, e4⟩ := hcoef _ _ _ e1
    obtain ⟨-, -, e5⟩ := hcoef _ _ _ e2
    have h2 : γ ^ 2 = α * δ := by
      rw [hα, hγ, hδ]; linear_combination (p * s - q * r) * h
    have h3 : γ = 0 := by linear_combination α * e4 - γ * e3 + star γ * h2
    rw [h3] at e3 e5 h2
    have h4 : α * δ = 0 := by rw [← h2]; ring
    rcases mul_eq_zero.mp h4 with h0 | h0
    · simp [h0] at e3
    · simp [h0] at e5
  -- The quadratic part is a scalar anticommutator of shifted factors.
  obtain ⟨x, y, z, hxyz⟩ := hexp _ hQ'
  obtain ⟨s', t', hy, hz⟩ : ∃ s' t', 2 * (s' * p + t' * r) = y ∧ 2 * (s' * q + t' * s) = z :=
    ⟨(y * s - z * r) * (p * s - q * r)⁻¹ / 2, (z * p - y * q) * (p * s - q * r)⁻¹ / 2,
      by linear_combination y * mul_inv_cancel₀ hΔ, by linear_combination z * mul_inv_cancel₀ hΔ⟩
  let A : Matrix (Fin n) (Fin n) ℂ := p • U + q • V - t' • 1
  let B : Matrix (Fin n) (Fin n) ℂ := r • U + s • V - s' • 1
  let e : ℂ := x + 2 * (s' * t')
  have hAB : A * B + B * A = e • 1 := by
    have : A * B + B * A = (α • (U * U) + γ • (V * U) + γ • (U * V) + δ • (V * V)) -
        (2 * (s' * p + t' * r)) • U - (2 * (s' * q + t' * s)) • V + (2 * (s' * t')) • 1 := by
      simp only [A, B, hα, hγ, hδ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      module
    rw [this, hxyz, hy, hz]
    simp only [e]
    module
  have hcomm : ∀ C : Matrix (Fin n) (Fin n) ℂ, Commute C A → Commute C B →
      ∃ μ : ℂ, C = μ • 1 := fun C hCA hCB ↦ by
    have hU' : U = (p * s - q * r)⁻¹ • (s • A - q • B + (s * t' - q * s') • 1) := by
      rw [eq_inv_smul_iff₀ hΔ]; simp only [A, B]; module
    have hV' : V = (p * s - q * r)⁻¹ • (p • B - r • A + (p * s' - r * t') • 1) := by
      rw [eq_inv_smul_iff₀ hΔ]; simp only [A, B]; module
    have hCU : Commute C U := by
      rw [hU']
      exact (((hCA.smul_right s).sub_right (hCB.smul_right q)).add_right
        ((Commute.one_right C).smul_right _)).smul_right _
    have hCV : Commute C V := by
      rw [hV']
      exact (((hCB.smul_right p).sub_right (hCA.smul_right r)).add_right
        ((Commute.one_right C).smul_right _)).smul_right _
    refine eq_smul_one_of_commute_of_irreducible hirr fun X hX ↦ ?_
    obtain ⟨a, b, c, rfl⟩ := hexp X hX
    exact ((((Commute.one_right C).smul_right a).add_right (hCU.smul_right b)).add_right
      (hCV.smul_right c)).eq
  have hsqcomm : ∀ {A B : Matrix (Fin n) (Fin n) ℂ}, A * B + B * A = e • 1 → Commute (A * A) B :=
    fun {A B} h ↦ by
      have h1 := congrArg (A * ·) h
      have h2 := congrArg (· * A) h
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul] at h1 h2
      change A * A * B = B * (A * A)
      have := h1.trans h2.symm
      rw [Matrix.mul_assoc]
      rw [Matrix.mul_assoc A B A, add_comm (A * (B * A)), add_left_inj, Matrix.mul_assoc B A A]
        at this
      exact this
  obtain ⟨μ, hμ⟩ := hcomm (A * A) ((Commute.refl A).mul_left (Commute.refl A)) (hsqcomm hAB)
  obtain ⟨ν, hν⟩ := hcomm (B * B) (hsqcomm (by rw [add_comm, hAB]))
    ((Commute.refl B).mul_left (Commute.refl B))
  obtain ⟨u, v, huv, h0⟩ := exists_binary_quadratic_zero μ e ν
  have hN := hsq (u • A + v • B) (T.add_mem
      (T.smul_mem u (T.sub_mem (T.add_mem (T.smul_mem p hU) (T.smul_mem q hV)) (T.smul_mem t' h1)))
      (T.smul_mem v (T.sub_mem (T.add_mem (T.smul_mem r hU) (T.smul_mem s hV)) (T.smul_mem s' h1))))
    (by
      have : (u • A + v • B) * (u • A + v • B) =
          u ^ 2 • (A * A) + (u * v) • (A * B + B * A) + v ^ 2 • (B * B) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        module
      rw [this, hμ, hν, hAB, ← zero_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ), ← h0]
      module)
  obtain ⟨-, e1, e2⟩ := hcoef (-(u * t' + v * s')) (u * p + v * r) (u * q + v * s) (by
    rw [← hN]; simp only [A, B]; module)
  refine huv.elim (fun h ↦ h ?_) fun h ↦ h ?_
  · refine (mul_eq_zero.mp ?_).resolve_right hΔ
    linear_combination s * e1 - r * e2
  · refine (mul_eq_zero.mp ?_).resolve_right hΔ
    linear_combination p * e2 - q * e1

end Space

end Kraus

end
