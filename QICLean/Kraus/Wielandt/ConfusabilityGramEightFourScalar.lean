/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourReduction
public import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourScalarNormalForm
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourScalarHermitian
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The scalar branch of the \((8, 4)\) Gram-span problem

Let \(K \subseteq M_{8 \times 4}(\mathbb{C})\) have dimension at least \(4\) and constant rank
\(4\), and let its Gram span \(T\) have dimension at most \(4\) and contain no matrix of rank
\(1\) or \(2\). Then \(K\) does not contain both \([I_4; 0]\) and \([0; I_4]\).

Otherwise \(K\) has a traceless normal form \([M; N], [L; M]\) with \(M\) real and diagonal, and
\(T\) is spanned by \(I_4, M, L, N\). For \(i \ne j\) the pair \((L_{ij}, N_{ij})\) solves two
linear equations with coefficients depending only on \(m_i, m_j\), so that for fixed \(j\) the
\(m_i\) with \((L_{ij}, N_{ij}) \ne 0\) are zeros of one quadratic polynomial. Since \(T\) acts
irreducibly, every \(j\) has exactly one \(i \ne j\) with \(L_{ij} = N_{ij} = 0\). The resulting
relations between the coefficients contradict the orthogonality of the corresponding columns.

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.ScalarNormalForm.exists_relations`: the linear relations between the entries.
* `Kraus.ScalarNormalForm.exists_opposite`: the pattern of vanishing entries.
* `Kraus.ScalarNormalForm.not_diagonal`: there is no normal form with a real diagonal \(M\).
* `Kraus.not_scalar_gramSpan_eq_four_of_eq_eight_four`: the scalar branch is empty.

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat84" => Matrix (Fin 4 ⊕ Fin 4) (Fin 4) ℂ

/-! ### The Gram span of a traceless normal form -/

/-- Four distinct elements exhaust the index set \(\{0, 1, 2, 3\}\). -/
private lemma fin4_eq_or {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (k : Fin 4) : k = a ∨ k = b ∨ k = c ∨ k = d := by
  omega

/-- Two linear relations with a nonzero solution have vanishing determinant. -/
private lemma det_eq_zero_of_relations {a b c d x y : ℂ} (h₁ : a * x + b * y = 0)
    (h₂ : c * x + d * y = 0) (hxy : ¬(x = 0 ∧ y = 0)) : a * d - b * c = 0 := by
  by_cases hx : x = 0
  · refine (mul_eq_zero.mp ?_).resolve_right fun hy ↦ hxy ⟨hx, hy⟩
    linear_combination a * h₂ - c * h₁
  · refine (mul_eq_zero.mp ?_).resolve_right hx
    linear_combination d * h₁ - b * h₂

namespace ScalarNormalForm

variable {K : Submodule ℂ Mat84} {L M N : Mat4}

/-- In a traceless normal form \(I_4, M, L, N\) are linearly independent. -/
theorem linearIndependent_one_blocks (h : ScalarNormalForm K L M N) :
    LinearIndependent ℂ ![1, M, L, N] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : c 0 • (1 : Mat4) + c 1 • M + c 2 • L + c 3 • N = 0 := by
    simpa [Fin.sum_univ_four] using hc
  have h0 : c 0 = 0 := by
    simpa [h.trace_L, h.trace_M, h.trace_N] using congrArg Matrix.trace hc'
  have h1 := Fintype.linearIndependent_iff.mp h.linearIndependent_blocks ![c 2, c 1, c 3] (by
    rw [h0, zero_smul, zero_add] at hc'
    simpa [Fin.sum_univ_three, add_comm (c 1 • M)] using hc')
  intro j
  fin_cases j
  exacts [h0, h1 1, h1 0, h1 2]

/-- The Gram span of a traceless normal form is spanned by \(I_4, M, L, N\). -/
theorem exists_expansion (h : ScalarNormalForm K L M N) {X : Mat4} (hX : X ∈ gramSpan K) :
    ∃ a b c d : ℂ, X = a • (1 : Mat4) + b • M + c • L + d • N := by
  have hspan := h.linearIndependent_one_blocks.span_range_eq_of_finrank_le (T := gramSpan K)
    (fun k ↦ by
      fin_cases k
      exacts [by simpa using fromRows_gram_mem h.mem₀ h.mem₀,
        by simpa using fromRows_gram_mem h.mem₀ h.mem₂,
        by simpa using fromRows_gram_mem h.mem₀ h.mem₃,
        by simpa using fromRows_gram_mem h.mem₁ h.mem₂])
    (by simpa using h.finrank_le)
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hX
  obtain ⟨c, hc⟩ := hX
  exact ⟨c 0, c 1, c 2, c 3, by simpa [Fin.sum_univ_four] using hc.symm⟩

/-- The Gram span of a traceless normal form acts irreducibly on \(\mathbb{C}^4\). -/
theorem eq_bot_or_eq_top (h : ScalarNormalForm K L M N) {V : Submodule ℂ (Fin 4 → ℂ)}
    (hV : ∀ X ∈ gramSpan K, ∀ v ∈ V, X *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  refine irreducible_of_four_dim_rank_ge_three_of_eq_four ?_
    (fun X hX ↦ conjTranspose_mem_gramSpan hX) h.le_rank hV
  have h4 := finrank_span_eq_card h.linearIndependent_one_blocks
  refine h4.symm.trans_le (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
  rintro _ ⟨k, rfl⟩
  fin_cases k
  exacts [by simpa using fromRows_gram_mem h.mem₀ h.mem₀,
    by simpa using fromRows_gram_mem h.mem₀ h.mem₂,
    by simpa using fromRows_gram_mem h.mem₀ h.mem₃,
    by simpa using fromRows_gram_mem h.mem₁ h.mem₂]

variable {m : Fin 4 → ℝ}

/-- The eigenvalues of the diagonal middle block are distinct. -/
theorem injective_eigenvalues
    (h : ScalarNormalForm K L (diagonal fun j ↦ (m j : ℂ)) N) : Function.Injective m := by
  intro a b hab
  by_contra hne
  let X : Mat4 := diagonal fun k ↦ (m k : ℂ) - m a
  have hX : X = -(m a : ℂ) • (1 : Mat4) + (1 : ℂ) • diagonal fun j ↦ (m j : ℂ) := by
    ext r s
    by_cases hrs : r = s <;> simp [X, hrs, sub_eq_add_neg, add_comm]
  have hXT : X ∈ gramSpan K := hX ▸ add_mem
    (Submodule.smul_mem _ _ (by simpa using fromRows_gram_mem h.mem₀ h.mem₀))
    (Submodule.smul_mem _ _ (by simpa using fromRows_gram_mem h.mem₀ h.mem₂))
  have hX0 : X ≠ 0 := fun h0 ↦ one_ne_zero <|
    Fintype.linearIndependent_iff.mp h.linearIndependent_one_blocks ![-(m a : ℂ), 1, 0, 0]
      (by simpa [Fin.sum_univ_four] using hX.symm.trans h0) 1
  have h1 := h.le_rank X hXT hX0
  have h2 := rank_diagonal_add_two_le (w := fun k ↦ (m k : ℂ) - m a) hne (sub_self _)
    (by simp [hab])
  change X.rank + 2 ≤ _ at h2
  omega

/-- The entries of the Gram span at \((i, j)\) vanish when those of \(L\) and \(N\) do. -/
theorem apply_eq_zero (h : ScalarNormalForm K L (diagonal fun j ↦ (m j : ℂ)) N) {i j : Fin 4}
    (hij : i ≠ j) (hL : L i j = 0) (hN : N i j = 0) : ∀ X ∈ gramSpan K, X i j = 0 := by
  intro X hX
  obtain ⟨a, b, c, d, rfl⟩ := h.exists_expansion hX
  simp [hij, hL, hN]

/-- The off-diagonal entries of \(L\) and \(N\) satisfy the linear relations coming from
\(L^\dagger, N^\dagger \in T\) and from the Gram product of \([M; N]\) and \([L; M]\). -/
theorem exists_relations (h : ScalarNormalForm K L (diagonal fun j ↦ (m j : ℂ)) N) :
    ∃ β γ β' γ' cL cN : ℂ, star β * β' + star γ * β = 0 ∧ star β * γ' + star γ * γ = 1 ∧
      (∀ i j, i ≠ j →
        ((m i : ℂ) + β * m j - cL) * L i j + (γ * m j - cN) * N i j = 0) ∧
      ∀ i j, i ≠ j →
        (β' * m j - (star cL * β' + star cN * β)) * L i j +
          ((m i : ℂ) + γ' * m j - (star cL * γ' + star cN * γ)) * N i j = 0 := by
  have hMh : (diagonal fun j ↦ (m j : ℂ))ᴴ = diagonal fun j ↦ (m j : ℂ) := by simp
  have hLT : Lᴴ ∈ gramSpan K :=
    conjTranspose_mem_gramSpan (by simpa using fromRows_gram_mem h.mem₀ h.mem₃)
  have hNT : Nᴴ ∈ gramSpan K :=
    conjTranspose_mem_gramSpan (by simpa using fromRows_gram_mem h.mem₁ h.mem₂)
  obtain ⟨a₁, b₁, β', γ', hLh⟩ := h.exists_expansion hLT
  obtain ⟨a₂, b₂, β, γ, hNh⟩ := h.exists_expansion hNT
  obtain ⟨a₃, b₃, cL, cN, hG⟩ := h.exists_expansion (fromRows_gram_mem h.mem₂ h.mem₃)
  have hJ : ∀ k, ![star a₂ + star β * a₁ + star γ * a₂, star b₂ + star β * b₁ + star γ * b₂,
      star β * β' + star γ * β, star β * γ' + star γ * γ - 1] k = 0 := by
    refine Fintype.linearIndependent_iff.mp h.linearIndependent_one_blocks _ ?_
    have hNN := conjTranspose_conjTranspose N
    conv_lhs at hNN => rw [hNh]
    simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hMh] at hNN
    rw [hLh, hNh] at hNN
    simp only [Fin.sum_univ_four, cons_val]
    rw [← sub_eq_zero.mpr hNN]
    module
  have hLe : ∀ i j, i ≠ j → star (L j i) = β' * L i j + γ' * N i j := fun i j hij ↦ by
    simpa [hij] using congrFun₂ hLh i j
  have hNe : ∀ i j, i ≠ j → star (N j i) = β * L i j + γ * N i j := fun i j hij ↦ by
    simpa [hij] using congrFun₂ hNh i j
  have hGe : ∀ i j, i ≠ j →
      m i * L i j + star (N j i) * m j = cL * L i j + cN * N i j := fun i j hij ↦ by
    have := congrFun₂ hG i j
    rw [hMh, Matrix.add_apply, diagonal_mul, mul_diagonal, conjTranspose_apply] at this
    simpa [hij] using this
  refine ⟨β, γ, β', γ', cL, cN, hJ 2, sub_eq_zero.mp (hJ 3), fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · linear_combination hGe i j hij - (m j : ℂ) * hNe i j hij
  · have h1 := congrArg star (hGe j i hij.symm)
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal] at h1
    simp only [Complex.star_def] at hLe hNe ⊢
    rw [Complex.conj_conj] at h1
    linear_combination h1 - (m j - starRingEnd ℂ cL) * hLe i j hij +
      starRingEnd ℂ cN * hNe i j hij

/-- A vertex \(j\) of the support graph of \((L, N)\) has at most one non-neighbour. -/
theorem eq_of_forall_apply_eq_zero (h : ScalarNormalForm K L (diagonal fun j ↦ (m j : ℂ)) N)
    {j a b : Fin 4} (hja : a ≠ j) (hjb : b ≠ j) (ha : L a j = 0 ∧ N a j = 0)
    (hb : L b j = 0 ∧ N b j = 0) : a = b := by
  by_contra hab
  have hsymm : ∀ {k l : Fin 4}, k ≠ l → L k l = 0 ∧ N k l = 0 → L l k = 0 ∧ N l k = 0 :=
    fun hkl h0 ↦ by
      have := h.apply_eq_zero hkl h0.1 h0.2
      constructor
      · simpa using this _ (conjTranspose_mem_gramSpan (fromRows_gram_mem h.mem₀ h.mem₃))
      · simpa using this _ (conjTranspose_mem_gramSpan (fromRows_gram_mem h.mem₁ h.mem₂))
  obtain ⟨i, hij, hia, hib⟩ : ∃ i, i ≠ j ∧ i ≠ a ∧ i ≠ b := by
    clear * -
    decide +revert
  have hcases := fin4_eq_or hij hia hib hja.symm hjb.symm hab
  have hcol : ∀ X : Mat4, X i j = 0 → X a j = 0 → X b j = 0 →
      X *ᵥ Pi.single j 1 = X j j • Pi.single j 1 := fun X h1 h2 h3 ↦ by
    ext k
    rcases hcases k with rfl | rfl | rfl | rfl <;> simp [*]
  have hM0 : (diagonal fun j ↦ (m j : ℂ)) ≠ 0 := h.linearIndependent_one_blocks.ne_zero 1
  have hMj := hcol (diagonal fun j ↦ (m j : ℂ)) (by simp [hij]) (by simp [hja]) (by simp [hjb])
  have hej : (Pi.single j 1 : Fin 4 → ℂ) ≠ 0 := by simp
  have hN : N i j ≠ 0 := fun h0 ↦ hM0 (eq_zero_of_traceless_of_common_eigenvector h.rank_eq h.mem₀
    h.mem₁ h.mem₂ h.trace_M h.trace_N hej hMj (hcol N h0 ha.2 hb.2)).1
  have hL : L i j ≠ 0 := fun h0 ↦ hM0 (eq_zero_of_traceless_of_common_eigenvector h.rank_eq h.mem₀
    h.mem₁ h.mem₃ h.trace_L h.trace_M hej (hcol L h0 ha.1 hb.1) hMj).2
  -- The columns of `j` and of a non-neighbour are orthogonal, so `i` has the same non-neighbours.
  have hi : ∀ {k}, k ≠ j → L k j = 0 ∧ N k j = 0 → L i k = 0 ∧ N i k = 0 := fun {k} hkj hk ↦ by
    have hk' := hsymm hkj hk
    have hsum : ∀ X : Mat4, X j k = 0 → X a j = 0 → X b j = 0 →
        (Xᴴ * X) j k = star (X i j) * X i k := fun X h1 h2 h3 ↦ by
      rw [Matrix.mul_apply]
      refine Fintype.sum_eq_single i fun l hl ↦ ?_
      rcases hcases l with rfl | rfl | rfl | rfl <;> simp_all
    have h1 := h.apply_eq_zero hkj.symm hk'.1 hk'.2 _ (fromRows_gram_mem h.mem₃ h.mem₃)
    have h2 := h.apply_eq_zero hkj.symm hk'.1 hk'.2 _ (fromRows_gram_mem h.mem₂ h.mem₂)
    rw [Matrix.add_apply, hsum L hk'.1 ha.1 hb.1] at h1
    rw [Matrix.add_apply, hsum N hk'.2 ha.2 hb.2] at h2
    simp only [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_ne _ hkj.symm,
      add_zero, zero_add, mul_eq_zero, star_eq_zero, hL, hN, false_or] at h1 h2
    exact ⟨h1, h2⟩
  let V : Submodule ℂ (Fin 4 → ℂ) :=
    LinearMap.ker (LinearMap.proj (φ := fun _ ↦ ℂ) a) ⊓
      LinearMap.ker (LinearMap.proj (φ := fun _ ↦ ℂ) b)
  have hmemV : ∀ v, v ∈ V ↔ v a = 0 ∧ v b = 0 := fun v ↦ Iff.rfl
  have hV : ∀ X ∈ gramSpan K, ∀ v ∈ V, X *ᵥ v ∈ V := fun X hX v hv ↦ by
    rw [hmemV] at hv ⊢
    have key : ∀ {k}, k ≠ j → k ≠ i → L k j = 0 ∧ N k j = 0 → ∑ l, X k l * v l = 0 :=
      fun hkj hki hk ↦ Finset.sum_eq_zero fun l _ ↦ by
        rcases hcases l with rfl | rfl | rfl | rfl
        · have hk'' := hsymm hki.symm (hi hkj hk)
          rw [h.apply_eq_zero hki hk''.1 hk''.2 X hX, zero_mul]
        · rw [h.apply_eq_zero hkj hk.1 hk.2 X hX, zero_mul]
        · rw [hv.1, mul_zero]
        · rw [hv.2, mul_zero]
    exact ⟨key hja hia.symm ha, key hjb hib.symm hb⟩
  rcases h.eq_bot_or_eq_top hV with h0 | h0
  · have : (Pi.single j 1 : Fin 4 → ℂ) ∈ V := (hmemV _).mpr (by simp [hja, hjb])
    rw [h0, Submodule.mem_bot] at this
    exact hej this
  · have : (Pi.single a 1 : Fin 4 → ℂ) ∈ V := h0 ▸ Submodule.mem_top
    simpa using ((hmemV _).mp this).1

/-- The support graph of \((L, N)\) is a \(4\)-cycle: there is a fixed-point-free involution \(s\)
of the vertices such that \(L_{ij}\) and \(N_{ij}\), \(i \ne j\), both vanish exactly when
\(i = s(j)\). A vertex has at most two neighbours \(i\) since the eigenvalues \(m_i\) are distinct
zeros of a quadratic polynomial. -/
theorem exists_opposite (h : ScalarNormalForm K L (diagonal fun j ↦ (m j : ℂ)) N) :
    ∃ s : Fin 4 → Fin 4, Function.Involutive s ∧ (∀ j, s j ≠ j) ∧
      (∀ j, L (s j) j = 0 ∧ N (s j) j = 0) ∧
      ∀ i j, i ≠ j → i ≠ s j → ¬(L i j = 0 ∧ N i j = 0) := by
  obtain ⟨β, γ, β', γ', cL, cN, -, -, h1, h2⟩ := h.exists_relations
  have hs : ∀ j, ∃ a, a ≠ j ∧ L a j = 0 ∧ N a j = 0 := fun j ↦ by
    by_contra! hno
    let q : ℂ := cL + (star cL * γ' + star cN * γ)
    have hp : ∀ a, a ≠ j → ((m a : ℂ) + β * m j - cL) *
        ((m a : ℂ) + γ' * m j - (star cL * γ' + star cN * γ)) -
          (γ * m j - cN) * (β' * m j - (star cL * β' + star cN * β)) = 0 := fun a ha ↦
      det_eq_zero_of_relations (h1 a j ha) (h2 a j ha) fun h0 ↦ hno a ha h0.1 h0.2
    have hsum : ∀ a b, a ≠ j → b ≠ j → a ≠ b → (m a : ℂ) + m b + (β + γ') * m j - q = 0 :=
      fun a b ha hb hab ↦ by
        have hne : (m a : ℂ) - m b ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast h.injective_eigenvalues.ne hab)
        refine (mul_eq_zero.mp ?_).resolve_left hne
        simp only [q]
        linear_combination hp a ha - hp b hb
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :
        ∃ a b c, a ≠ j ∧ b ≠ j ∧ c ≠ j ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      clear * -
      decide +revert
    refine h.injective_eigenvalues.ne hbc ?_
    exact_mod_cast (by linear_combination hsum a b ha hb hab - hsum a c ha hc hac :
      (m b : ℂ) = m c)
  choose s hsj hs0 using hs
  have hsymm : ∀ j, L j (s j) = 0 ∧ N j (s j) = 0 := fun j ↦ by
    have := h.apply_eq_zero (hsj j) (hs0 j).1 (hs0 j).2
    constructor
    · simpa using this _ (conjTranspose_mem_gramSpan (fromRows_gram_mem h.mem₀ h.mem₃))
    · simpa using this _ (conjTranspose_mem_gramSpan (fromRows_gram_mem h.mem₁ h.mem₂))
  exact ⟨s, fun j ↦ h.eq_of_forall_apply_eq_zero (hsj _) (hsj j).symm (hs0 _) (hsymm j), hsj, hs0,
    fun i j hij hi h0 ↦ hi (h.eq_of_forall_apply_eq_zero hij (hsj j) h0 (hs0 j))⟩

/-- There is no traceless normal form with a real diagonal middle block. -/
theorem not_diagonal (h : ScalarNormalForm K L (diagonal fun j ↦ (m j : ℂ)) N) : False := by
  obtain ⟨β, γ, β', γ', cL, cN, hJ₁, hJ₂, h1, h2⟩ := h.exists_relations
  obtain ⟨s, hs, hsj, hs0, hne⟩ := h.exists_opposite
  let d : ℂ := star cL * β' + star cN * β
  let e : ℂ := star cL * γ' + star cN * γ
  have hm : ∀ {i j}, i ≠ j → (m i : ℂ) ≠ m j := fun hij ↦ by
    exact_mod_cast h.injective_eigenvalues.ne hij
  have hmem : ∀ {i j}, i ≠ j → i ≠ s j → s i ≠ j ∧ s i ≠ s j := fun {i j} hij hi ↦
    ⟨fun h0 ↦ hi (by rw [← h0, hs]), hs.injective.ne hij⟩
  -- Sum and product of the two zeros `m i`, `m (s i)` of the quadratic polynomial of `j`.
  have hp : ∀ i j, i ≠ j → i ≠ s j → ((m i : ℂ) + β * m j - cL) * ((m i : ℂ) + γ' * m j - e) -
      (γ * m j - cN) * (β' * m j - d) = 0 := fun i j hij hi ↦
    det_eq_zero_of_relations (h1 i j hij) (h2 i j hij) (hne i j hij hi)
  have hsum : ∀ i j, i ≠ j → i ≠ s j → (m i : ℂ) + m (s i) = cL + e - (β + γ') * m j :=
    fun i j hij hi ↦ by
      refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (hm (hsj i).symm)))
      linear_combination hp i j hij hi - hp (s i) j (hmem hij hi).1 (hmem hij hi).2
  obtain ⟨c, hc0, hcs⟩ : ∃ c, c ≠ 0 ∧ c ≠ s 0 := by
    generalize s 0 = a
    decide +revert
  have hγ' : γ' = -β := by
    have : (β + γ') * ((m 0 : ℂ) - m (s 0)) = 0 := by
      linear_combination hsum c 0 hc0 hcs - hsum c (s 0) hcs (by rwa [hs])
    linear_combination (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (hm (hsj 0).symm))
  have hall : ∀ i, (m i : ℂ) + m (s i) = cL + e := fun i ↦ by
    obtain ⟨j, hij, hi⟩ : ∃ j, i ≠ j ∧ s i ≠ j := by
      generalize s i = a
      decide +revert
    linear_combination hsum i j hij (fun h0 ↦ hi (by rw [h0, hs])) - m j * hγ'
  have he : e = -cL := by
    have htr : ∑ i, (m i : ℂ) = 0 := by simpa [trace] using h.trace_M
    have h4 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hall i
    rw [Finset.sum_add_distrib, hs.bijective.sum_comp fun i ↦ (m i : ℂ), htr] at h4
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    linear_combination -h4 / 4
  have hms : ∀ i, (m (s i) : ℂ) = -m i := fun i ↦ by linear_combination hall i + he
  have hm0 : ∀ i, (m i : ℂ) ≠ 0 := fun i h0 ↦ hm (hsj i) (by rw [hms, h0, neg_zero])
  have hprod : ∀ i j, i ≠ j → i ≠ s j →
      (m i : ℂ) ^ 2 = (β * m j - cL) ^ 2 + (γ * m j - cN) * (β' * m j - d) := fun i j hij hi ↦ by
    linear_combination hp i j hij hi + ((m i : ℂ) + β * m j - cL) * (he - m j * hγ')
  have hsq : (m 0 : ℂ) ^ 2 - m c ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    refine mul_ne_zero (fun h0 ↦ hm hcs ?_) (sub_ne_zero.mpr (hm hc0.symm))
    rw [hms]
    linear_combination h0
  have hlin : 2 * β * cL + γ * d + cN * β' = 0 := by
    have e1 := hprod c 0 hc0 hcs
    have e2 := hprod c (s 0) hcs (by rwa [hs])
    rw [hms] at e2
    refine (mul_eq_zero.mp ?_).resolve_right (hm0 0)
    linear_combination (e1 - e2) / 2
  have e1 := hprod c 0 hc0 hcs
  have e2 := hprod 0 c hc0.symm fun h0 ↦ hcs (by rw [h0, hs])
  have hγβ' : γ * β' = -(1 + β ^ 2) := by
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hsq)
    linear_combination e2 - e1 + ((m 0 : ℂ) - m c) * hlin
  have hu : (m 0 : ℂ) ^ 2 + m c ^ 2 = cL ^ 2 + cN * d := by
    linear_combination e1 + (m 0 : ℂ) ^ 2 * hγβ' - m 0 * hlin
  have hγ : star γ * γ = 1 + star β * β := by linear_combination hJ₂ - star β * hγ'
  have hβ : star β = β := by linear_combination star β * hγβ' + β * hγ - γ * hJ₁
  have hcN : γ * star cN = β * star cL - cL := by linear_combination he - star cL * hγ'
  have hcN' : star γ * cN = β * cL - star cL := by
    have := congrArg star hcN
    simp only [star_mul', star_sub, star_star, hβ] at this
    linear_combination this
  -- The sum of squares of the eigenvalues bounds the real part of `cL` away from zero.
  have hre : cL + star cL ≠ 0 := fun h0 ↦ by
    have h3 : (1 + β * star β) * ((m 0 : ℂ) ^ 2 + m c ^ 2) + 2 * (cL * star cL) = 0 := by
      have hγd : γ * d = -(star cL + β * cL) := by
        linear_combination star cL * hγβ' + β * hcN
      linear_combination (1 + β * star β) * hu - (cN * d) * hγ + (γ * d) * hcN' +
        (β * cL - star cL) * hγd + (cL ^ 2 - 0) * β * hβ + (cL + star cL) * h0
    simp only [Complex.star_def, Complex.mul_conj] at h3
    norm_cast at h3
    have h4 : 0 < m 0 ^ 2 := by
      have := hm0 0
      norm_cast at this
      positivity
    have := Complex.normSq_nonneg β
    have := Complex.normSq_nonneg cL
    have : 0 < (1 + Complex.normSq β) * (m 0 ^ 2 + m c ^ 2) := by positivity
    linarith
  -- Orthogonality of the columns `w` and `s w` forces an edge at `c` to vanish.
  have hcols : ∀ w c, c ≠ w → c ≠ s w → (γ * m w) ^ 2 = cN ^ 2 := fun w c hcw hcs ↦ by
    by_contra hγw
    have hd₁ : γ * m w - cN ≠ 0 := fun h0 ↦ hγw (by linear_combination (γ * m w + cN) * h0)
    have hd₂ : -(γ * m w) - cN ≠ 0 := fun h0 ↦ hγw (by linear_combination (cN - γ * m w) * h0)
    have hww := hs0 w
    have hws : L w (s w) = 0 ∧ N w (s w) = 0 := by simpa only [hs w] using hs0 (s w)
    have hcases : ∀ l, l ≠ c ∧ l ≠ s c → l = w ∨ l = s w := by
      intro l hl
      have := fin4_eq_or hcw hcs (hsj c).symm (hsj w).symm (hmem hcw hcs).1.symm
        (hmem hcw hcs).2.symm l
      tauto
    have hsumX : ∀ X : Mat4, X (s w) w = 0 → X w (s w) = 0 → (Xᴴ * X) w (s w) =
        star (X c w) * X c (s w) + star (X (s c) w) * X (s c) (s w) := fun X hX hX' ↦ by
      rw [Matrix.mul_apply]
      refine Fintype.sum_eq_add c (s c) (hsj c).symm fun l hl ↦ ?_
      rcases hcases l hl with rfl | rfl <;> simp [hX, hX']
    have o₁ := h.apply_eq_zero (hsj w).symm hws.1 hws.2 _ (fromRows_gram_mem h.mem₃ h.mem₃)
    have o₂ := h.apply_eq_zero (hsj w).symm hws.1 hws.2 _ (fromRows_gram_mem h.mem₂ h.mem₂)
    rw [Matrix.add_apply, hsumX L hww.1 hws.1] at o₁
    rw [Matrix.add_apply, hsumX N hww.2 hws.2] at o₂
    simp only [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_ne _ (hsj w).symm,
      add_zero, zero_add] at o₁ o₂
    have r₀ := h1 c w hcw
    have r₁ := h1 c (s w) hcs
    have r₂ := h1 (s c) w (hmem hcw hcs).1
    have r₃ := h1 (s c) (s w) (hmem hcw hcs).2
    rw [hms] at r₁ r₂ r₃
    rw [hms] at r₃
    have r₀' := congrArg star r₀
    have r₂' := congrArg star r₂
    simp only [star_add, star_sub, star_mul', star_neg, star_zero, hβ, Complex.star_def,
      Complex.conj_ofReal] at r₀' r₂' o₁ o₂ hre
    have hzero : star (L c w) * L c (s w) = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero (hm0 c)) hre)
      simp only [Complex.star_def]
      let A := starRingEnd ℂ γ * m w - starRingEnd ℂ cN
      linear_combination
        (-(m c : ℂ) + β * m w - starRingEnd ℂ cL) * (-(m c : ℂ) + β * -m w - cL) * o₁ -
        A * (γ * -m w - cN) * o₂ -
        (m c + β * -m w - cL) * L c (s w) * r₀' + A * starRingEnd ℂ (N c w) * r₁ -
        (-(m c : ℂ) + β * -m w - cL) * L (s c) (s w) * r₂' + A * starRingEnd ℂ (N (s c) w) * r₃
    rcases mul_eq_zero.mp hzero with h0 | h0
    · have hL0 : L c w = 0 := star_eq_zero.mp h0
      rw [hL0, mul_zero, zero_add] at r₀
      exact hne c w hcw hcs ⟨hL0, (mul_eq_zero.mp r₀).resolve_left hd₁⟩
    · rw [h0, mul_zero, zero_add] at r₁
      refine hne c (s w) hcs (by rwa [hs]) ⟨h0, (mul_eq_zero.mp r₁).resolve_left ?_⟩
      rwa [mul_neg]
  have hγ0 : γ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, Complex.star_def, mul_comm, Complex.mul_conj] at hγ
    norm_cast at hγ
    linarith [Complex.normSq_nonneg β]
  refine mul_ne_zero (pow_ne_zero 2 hγ0) hsq ?_
  linear_combination hcols 0 c hc0 hcs - hcols c 0 hc0.symm fun h0 ↦ hcs (by rw [h0, hs])

end ScalarNormalForm

/-- **The scalar branch at \((8, 4)\) is empty.** No subspace \(K\) of the \(8 \times 4\)
matrices of dimension at least \(4\) with constant rank \(4\) on \(K \setminus \{0\}\), whose
Gram span has dimension at most \(4\) and avoids ranks \(1\) and \(2\), contains both
\([I_4; 0]\) and \([0; I_4]\). -/
theorem not_scalar_gramSpan_eq_four_of_eq_eight_four {K : Submodule ℂ Mat84}
    (hdim : 4 ≤ Module.finrank ℂ K) (hrank : ∀ A ∈ K, A ≠ 0 → A.rank = 4)
    (h₀ : fromRows 1 0 ∈ K) (h₁ : fromRows 0 1 ∈ K)
    (hT4 : Module.finrank ℂ (gramSpan K) ≤ 4)
    (hTno2 : ∀ X ∈ gramSpan K, X ≠ 0 → 3 ≤ X.rank) : False := by
  obtain ⟨L, M, N, h⟩ := exists_scalarNormalForm hdim hrank h₀ h₁ hT4 hTno2
  obtain ⟨_, _, _, _, h'⟩ := h.exists_diagonal_middle
  exact h'.not_diagonal

end Kraus

end
