/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Stabilizer.StabilizerPurity
import QICLean.Entropy.Stabilizer.BoxWeightBound

/-!
# The nonlocal stabilizer Rényi entropy

For a pure state `ψ` of `nA + nB` qubits the nonlocal stabilizer Rényi entropy is the infimum of
`M₂ ((U_A ⊗ U_B) ψ)` over the local unitaries `U_A`, `U_B`. Conjecture `conj:cb` (CB optimality) of
arXiv:2609.13106 asserts that it is attained at the state `∑ k, μ k |k⟩|k⟩`, where the
Schmidt coefficients `μ 0 ≥ μ 1 ≥ ⋯` are placed at the binary numbers `k`.

The conjecture in full generality is open. This file proves it for two classes of spectra.

* `StabilizerEntropy.nonlocalEntropy_eq_of_dyadic`: spectra that are constant on the sets
  `{0}`, `{1}`, `{2, 3}`, `{4, …, 7}`, …, for all `nA`, `nB`. This is Theorem `thm:resDyadic` of
  arXiv:2609.13106; the proof given here is different.
* `StabilizerEntropy.nonlocalEntropy_eq_of_codyadic`: for `nA = nB = n`, spectra whose steps
  lie at the ranks `2 ^ n - 2 ^ k` with `k + 2 ≤ n`. For `n ≥ 3` this class contains spectra of rank
  larger than six that are not of the first kind, for example the flat spectrum of rank seven for
  `n = 3`.

Separately, `StabilizerEntropy.stabilizerPurity_le_schmidtState_of_norm_eq` compares the state
`∑ k, μ k |k⟩|k⟩` with all states whose amplitudes have the same moduli up to a permutation,
for every spectrum. This covers local unitaries that permute basis vectors and change
their phases, and no others.

## Main definitions

* `StabilizerEntropy.localUnitary`, `StabilizerEntropy.schmidtState`,
  `StabilizerEntropy.nonlocalEntropy`.
* `StabilizerEntropy.IsCubeOptimal` — the inequality for eight unitary matrices on one side of the
  cut from which optimality follows.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace StabilizerEntropy

open Matrix BinaryRearrangement

variable {n nA nB : ℕ}

/-! ### Definitions -/

/-- The vector `(U_A ⊗ U_B) ψ`. -/
def localUnitary (UA : Matrix (Fin nA → ZMod 2) (Fin nA → ZMod 2) ℂ)
    (UB : Matrix (Fin nB → ZMod 2) (Fin nB → ZMod 2) ℂ) (ψ : (Fin nA ⊕ Fin nB → ZMod 2) → ℂ) :
    (Fin nA ⊕ Fin nB → ZMod 2) → ℂ :=
  fun x ↦ ∑ y, UA (x ∘ Sum.inl) (y ∘ Sum.inl) * UB (x ∘ Sum.inr) (y ∘ Sum.inr) * ψ y

/-- The amplitudes of the state `∑ k, μ k |k⟩|k⟩`, where `k` runs over the binary numbers that label
a basis vector of both subsystems (arXiv:2609.13106, Eq. `eq:cbstate`). -/
def schmidtState (nA nB : ℕ) (μ : ℕ → ℝ) (x : Fin nA ⊕ Fin nB → ZMod 2) : ℝ :=
  if (binaryIndex (x ∘ Sum.inl) : ℕ) = binaryIndex (x ∘ Sum.inr) then
    μ (binaryIndex (x ∘ Sum.inl)) else 0

/-- **The nonlocal stabilizer Rényi entropy**, the infimum of `M₂ ((U_A ⊗ U_B) ψ)` over the local
unitaries (arXiv:2609.13106, Eq. `eq:MNLsre`). -/
noncomputable def nonlocalEntropy (ψ : (Fin nA ⊕ Fin nB → ZMod 2) → ℂ) : ℝ :=
  ⨅ U : Matrix.unitaryGroup (Fin nA → ZMod 2) ℂ × Matrix.unitaryGroup (Fin nB → ZMod 2) ℂ,
    stabilizerRenyiEntropy (localUnitary (U.1 : Matrix _ _ ℂ) (U.2 : Matrix _ _ ℂ) ψ)

/-- The cube weights of eight unitary matrices, averaged with the products of the numbers `μ` at the
labels. -/
noncomputable def spectralWeight (μ : ℕ → ℝ)
    (U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) : ℝ :=
  ∑ l : Fin 8 → Fin n → ZMod 2,
    (∏ j, μ (binaryIndex (l j))) * Complex.normSq (cubeAmplitude U l)

/-- The spectral weight of `μ` is largest for eight identity matrices. -/
def IsCubeOptimal (n : ℕ) (μ : ℕ → ℝ) : Prop :=
  ∀ U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
    (∀ j, U j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) →
      spectralWeight μ U ≤
        spectralWeight μ fun _ ↦ (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)

/-! ### Embedding fewer bits into more -/

/-- The bit string `x` followed by zeros. -/
def pad (m n : ℕ) : (Fin m → ZMod 2) →+ (Fin n → ZMod 2) where
  toFun x i := if h : (i : ℕ) < m then x ⟨i, h⟩ else 0
  map_zero' := by funext i; simp
  map_add' x y := by funext i; by_cases h : (i : ℕ) < m <;> simp [h]

theorem binaryIndex_pad {m : ℕ} (h : m ≤ n) (x : Fin m → ZMod 2) :
    (binaryIndex (pad m n x) : ℕ) = binaryIndex x := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rcases lt_or_ge i n with hi | hi
  · have h1 := testBit_binaryIndex (pad m n x) ⟨i, hi⟩
    rw [h1]
    by_cases him : i < m
    · rw [testBit_binaryIndex x ⟨i, him⟩]
      simp [pad, him]
    · rw [testBit_binaryIndex_of_le x (not_lt.mp him)]
      simp [pad, him]
  · rw [testBit_binaryIndex_of_le _ hi, testBit_binaryIndex_of_le _ (h.trans hi)]

theorem pad_injective {m : ℕ} (h : m ≤ n) : Function.Injective (pad m n) := fun x y hxy ↦
  binaryIndex.injective (Fin.ext (by rw [← binaryIndex_pad h, ← binaryIndex_pad h, hxy]))

theorem exists_pad_eq {m : ℕ} (h : m ≤ n) {y : Fin n → ZMod 2}
    (hy : (binaryIndex y : ℕ) < 2 ^ m) : ∃ x, pad m n x = y :=
  ⟨binaryIndex.symm ⟨_, hy⟩, binaryIndex.injective (Fin.ext (by rw [binaryIndex_pad h]; simp))⟩

/-! ### The value in the computational basis -/

/-- The sum of the products of `μ` over all cubes. -/
noncomputable def cubeSum (n : ℕ) (μ : ℕ → ℝ) : ℝ :=
  ∑ p : Fin 4 → Fin n → ZMod 2, ∏ j, μ (binaryIndex (cubePoint p j))

theorem cubeSum_eq_of_le {m : ℕ} (h : m ≤ n) {μ : ℕ → ℝ} (hμ : ∀ k, 2 ^ m ≤ k → μ k = 0) :
    cubeSum n μ = cubeSum m μ := by
  rw [cubeSum, sum_cubes_eq_of_range (pad m n) (pad_injective h) (fun x ↦ μ (binaryIndex x))
    fun y hy ↦ exists_pad_eq h (by by_contra hc; exact hy (hμ _ (not_lt.mp hc)))]
  simp only [binaryIndex_pad h, cubeSum]

private theorem eq_of_comp {x y : Fin nA ⊕ Fin nB → ZMod 2} (h1 : x ∘ Sum.inl = y ∘ Sum.inl)
    (h2 : x ∘ Sum.inr = y ∘ Sum.inr) : x = y := by
  funext i
  rcases i with i | i
  exacts [congrFun h1 i, congrFun h2 i]

/-- The embedding `x ↦ (x, x)`, with zeros appended. -/
private def diagonal (m nA nB : ℕ) : (Fin m → ZMod 2) →+ (Fin nA ⊕ Fin nB → ZMod 2) where
  toFun x := Sum.elim (pad m nA x) (pad m nB x)
  map_zero' := by funext i; rcases i with i | i <;> simp
  map_add' x y := by funext i; rcases i with i | i <;> simp

private theorem diagonal_injective : Function.Injective (diagonal (min nA nB) nA nB) :=
  fun _ _ h ↦ pad_injective (min_le_left nA nB)
    (congrArg (fun f : Fin nA ⊕ Fin nB → ZMod 2 ↦ f ∘ Sum.inl) h)

private theorem schmidtState_diagonal (μ : ℕ → ℝ) (x : Fin (min nA nB) → ZMod 2) :
    schmidtState nA nB μ (diagonal (min nA nB) nA nB x) = μ (binaryIndex x) := by
  have hl : (diagonal (min nA nB) nA nB x) ∘ Sum.inl = pad (min nA nB) nA x := rfl
  have hr : (diagonal (min nA nB) nA nB x) ∘ Sum.inr = pad (min nA nB) nB x := rfl
  rw [schmidtState, hl, hr, binaryIndex_pad (min_le_left nA nB),
    binaryIndex_pad (min_le_right nA nB), ite_eq_left rfl]

private theorem exists_diagonal_eq {μ : ℕ → ℝ} (hμ : ∀ k, 2 ^ min nA nB ≤ k → μ k = 0)
    {y : Fin nA ⊕ Fin nB → ZMod 2} (hy : schmidtState nA nB μ y ≠ 0) :
    ∃ x, diagonal (min nA nB) nA nB x = y := by
  unfold schmidtState at hy
  split_ifs at hy with h
  · have hlt : (binaryIndex (y ∘ Sum.inl) : ℕ) < 2 ^ min nA nB := by
      by_contra hc; exact hy (hμ _ (not_lt.mp hc))
    obtain ⟨x, hx⟩ := exists_pad_eq (min_le_left nA nB) hlt
    refine ⟨x, eq_of_comp hx ?_⟩
    change pad (min nA nB) nB x = _
    refine binaryIndex.injective (Fin.ext ?_)
    rw [binaryIndex_pad (min_le_right nA nB), ← h, ← hx, binaryIndex_pad (min_le_left nA nB)]
  · exact absurd rfl hy

theorem stabilizerPurity_schmidtState {μ : ℕ → ℝ} (hμ : ∀ k, 2 ^ min nA nB ≤ k → μ k = 0) :
    stabilizerPurity (fun x ↦ (schmidtState nA nB μ x : ℂ)) = cubeSum (min nA nB) μ := by
  rw [stabilizerPurity_eq_of_range (diagonal (min nA nB) nA nB) diagonal_injective
    (schmidtState nA nB μ) fun y hy ↦ exists_diagonal_eq hμ hy,
    stabilizerPurity_ofReal fun x ↦ schmidtState nA nB μ (diagonal (min nA nB) nA nB x), cubeSum]
  simp only [schmidtState_diagonal]

theorem spectralWeight_one (μ : ℕ → ℝ) :
    spectralWeight μ (fun _ : Fin 8 ↦ (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)) =
      cubeSum n μ := by
  symm
  refine Finset.sum_of_injOn (fun p j ↦ cubePoint p j)
    (fun p _ q _ h ↦ eq_of_cubePoint_eq fun j ↦ congrFun h j) (fun _ _ ↦ Finset.mem_univ _)
    (fun l _ hl ↦ ?_) fun q _ ↦ ?_
  · by_cases h : cubeAmplitude (fun _ ↦ 1) l = 0
    · rw [h, map_zero, mul_zero]
    · obtain ⟨p, hp⟩ := exists_cube_of_cubeAmplitude_one_ne_zero h
      exact absurd ⟨p, by simp, (funext hp).symm⟩ hl
  · have : cubeAmplitude (fun _ : Fin 8 ↦ (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ))
        (fun j ↦ cubePoint q j) = 1 := by
      rw [cubeAmplitude, Finset.sum_eq_single q]
      · simp
      · intro p _ hp
        obtain ⟨j, hj⟩ : ∃ j, cubePoint p j ≠ cubePoint q j := by
          by_contra hc
          push Not at hc
          exact hp (eq_of_cubePoint_eq hc)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
      · simp
    simp only [this, map_one, mul_one]

/-! ### Rearrangement of the amplitudes, for every spectrum -/

/-- **Permutations and phases of basis vectors.** Let `μ 0 ≥ μ 1 ≥ ⋯ ≥ 0` be any Schmidt
coefficients. Among all states `ψ` whose amplitudes have the same moduli as those of
`∑ k, μ k |k⟩|k⟩`, with the same multiplicities, that state has the largest stabilizer purity.

This includes the images of `∑ k, μ k |k⟩|k⟩` under local unitaries that permute the
basis vectors and multiply them by phases. It is weaker than Conjecture `conj:cb` of
arXiv:2609.13106, which concerns all local unitaries. -/
theorem stabilizerPurity_le_schmidtState_of_norm_eq {μ : ℕ → ℝ} (hanti : Antitone μ)
    (hsupp : ∀ k, 2 ^ min nA nB ≤ k → μ k = 0)
    (ψ : (Fin nA ⊕ Fin nB → ZMod 2) → ℂ) (σ : Equiv.Perm (Fin nA ⊕ Fin nB → ZMod 2))
    (hσ : ∀ x, ‖ψ (σ x)‖ = schmidtState nA nB μ x) :
    stabilizerPurity ψ ≤ stabilizerPurity fun x ↦ (schmidtState nA nB μ x : ℂ) := by
  classical
  have hmN : min nA nB ≤ nA + nB := (min_le_left _ _).trans (Nat.le_add_right _ _)
  let ι : (Fin (nA + nB) → ZMod 2) ≃+ (Fin nA ⊕ Fin nB → ZMod 2) :=
    { Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _) with map_add' := fun _ _ ↦ rfl }
  let a : (Fin (min nA nB) → ZMod 2) → Fin (nA + nB) → ZMod 2 := pad (min nA nB) (nA + nB)
  let b : (Fin (min nA nB) → ZMod 2) → Fin (nA + nB) → ZMod 2 :=
    fun x ↦ ι.symm (diagonal (min nA nB) nA nB x)
  have ha : Function.Injective a := pad_injective hmN
  have hb : Function.Injective b := ι.symm.injective.comp diagonal_injective
  let e : {z // z ∈ Set.range a} ≃ {z // z ∈ Set.range b} :=
    (Equiv.ofInjective a ha).symm.trans (Equiv.ofInjective b hb)
  let ρ : Equiv.Perm (Fin (nA + nB) → ZMod 2) := e.extendSubtype
  have hρ (z : Fin (nA + nB) → ZMod 2) :
      schmidtState nA nB μ (ι (ρ z)) = μ (binaryIndex z) := by
    by_cases hz : z ∈ Set.range a
    · obtain ⟨x, rfl⟩ := hz
      have h1 : ρ (a x) = b x := by
        rw [show ρ (a x) = e ⟨a x, x, rfl⟩ from e.extendSubtype_apply_of_mem _ ⟨x, rfl⟩]
        have : (Equiv.ofInjective a ha).symm ⟨a x, x, rfl⟩ = x :=
          Equiv.ofInjective_symm_apply ha x
        change (Equiv.ofInjective b hb ((Equiv.ofInjective a ha).symm ⟨a x, x, rfl⟩)).val = b x
        rw [this]; rfl
      rw [h1, show ι (b x) = diagonal (min nA nB) nA nB x from ι.apply_symm_apply _,
        schmidtState_diagonal, show (binaryIndex (a x) : ℕ) = binaryIndex x from
          binaryIndex_pad hmN x]
    · rw [hsupp (binaryIndex z) (by
        by_contra hc; exact hz (exists_pad_eq hmN (not_le.mp hc)))]
      by_contra hne
      obtain ⟨x, hx⟩ := exists_diagonal_eq hsupp hne
      exact e.extendSubtype_not_mem z hz ⟨x, by
        change ι.symm (diagonal (min nA nB) nA nB x) = ρ z
        rw [hx, ι.symm_apply_apply]⟩
  have hpull : ∑ p : Fin 4 → Fin nA ⊕ Fin nB → ZMod 2, ∏ j, ‖ψ (cubePoint p j)‖ =
      ∑ p : Fin 4 → Fin (nA + nB) → ZMod 2, ∏ j, ‖ψ (ι (cubePoint p j))‖ :=
    sum_cubes_eq_of_range ι.toAddMonoidHom ι.injective (fun x ↦ ‖ψ x‖) fun y _ ↦ ι.surjective y
  rw [stabilizerPurity_schmidtState hsupp, ← cubeSum_eq_of_le hmN hsupp]
  refine (stabilizerPurity_le_sum_norm ψ).trans (hpull.trans_le ?_)
  exact linearFormSum_le_of_isBinaryDecreasing cubeForm
    (f := fun _ z ↦ ‖ψ (ι z)‖) (g := fun _ z ↦ μ (binaryIndex z)) (fun _ _ ↦ norm_nonneg _)
    (fun _ ↦ ((ρ.trans ι.toEquiv).trans σ).trans ι.symm.toEquiv)
    (fun _ ↦ funext fun z ↦ by
      change μ (binaryIndex z) = ‖ψ (ι (ι.symm (σ (ι (ρ z)))))‖
      rw [ι.apply_symm_apply, hσ, hρ])
    fun _ x y hxy ↦ hanti hxy

/-! ### Reduction to one side of the cut -/

private theorem vertexConj_mul (j : Fin 8) (x y : ℂ) :
    vertexConj j (x * y) = vertexConj j x * vertexConj j y := by
  unfold vertexConj; split_ifs <;> simp

private theorem vertexConj_sum {ι : Type*} (j : Fin 8) (s : Finset ι) (f : ι → ℂ) :
    vertexConj j (∑ i ∈ s, f i) = ∑ i ∈ s, vertexConj j (f i) := by
  unfold vertexConj; split_ifs <;> simp

private theorem map_vertexConj_mem {U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) (j : Fin 8) :
    U.map (vertexConj j) ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  by_cases h : vertexBit j 0 + vertexBit j 1 + vertexBit j 2 = 0
  · have : U.map (vertexConj j) = U := by ext a b; simp [vertexConj, h]
    rwa [this]
  · have he : U.map (vertexConj j) = U.map (starRingEnd ℂ) := by ext a b; simp [vertexConj, h]
    rw [he, Matrix.mem_unitaryGroup_iff]
    have := congrArg (fun M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ ↦ M.map (starRingEnd ℂ))
      (Matrix.mem_unitaryGroup_iff.mp hU)
    simp only [Matrix.map_mul] at this
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this

/-- Families of bit strings of both subsystems are pairs of families. -/
private def splitEquiv (ι : Type*) : (ι → Fin nA ⊕ Fin nB → ZMod 2) ≃
    (ι → Fin nA → ZMod 2) × (ι → Fin nB → ZMod 2) where
  toFun l := (fun j ↦ l j ∘ Sum.inl, fun j ↦ l j ∘ Sum.inr)
  invFun q j := Sum.elim (q.1 j) (q.2 j)
  left_inv l := by funext j i; rcases i with i | i <;> rfl
  right_inv _ := rfl

private theorem cubePoint_comp_inl (p : Fin 4 → Fin nA ⊕ Fin nB → ZMod 2) (j : Fin 8) :
    cubePoint p j ∘ Sum.inl = cubePoint (fun k ↦ p k ∘ Sum.inl) j := by
  simp only [cubePoint_eq]; rfl

private theorem cubePoint_comp_inr (p : Fin 4 → Fin nA ⊕ Fin nB → ZMod 2) (j : Fin 8) :
    cubePoint p j ∘ Sum.inr = cubePoint (fun k ↦ p k ∘ Sum.inr) j := by
  simp only [cubePoint_eq]; rfl

/-- The sum over the cubes of a locally rotated state, expanded in the labels of the Schmidt
vectors. -/
private theorem gowersCubeSum_localUnitary (UA : Matrix (Fin nA → ZMod 2) (Fin nA → ZMod 2) ℂ)
    (UB : Matrix (Fin nB → ZMod 2) (Fin nB → ZMod 2) ℂ) (c : (Fin nA ⊕ Fin nB → ZMod 2) → ℝ) :
    gowersCubeSum (localUnitary UA UB fun x ↦ (c x : ℂ)) =
      ∑ l : Fin 8 → Fin nA ⊕ Fin nB → ZMod 2, ((∏ j, c (l j) : ℝ) : ℂ) *
        (cubeAmplitude (fun j ↦ UA.map (vertexConj j)) (fun j ↦ l j ∘ Sum.inl) *
          cubeAmplitude (fun j ↦ UB.map (vertexConj j)) fun j ↦ l j ∘ Sum.inr) := by
  have h1 (p : Fin 4 → Fin nA ⊕ Fin nB → ZMod 2) :
      ∏ j, vertexConj j (localUnitary UA UB (fun x ↦ (c x : ℂ)) (cubePoint p j)) =
      ∑ l : Fin 8 → Fin nA ⊕ Fin nB → ZMod 2, ((∏ j, c (l j) : ℝ) : ℂ) *
        ((∏ j, UA.map (vertexConj j) (cubePoint (fun k ↦ p k ∘ Sum.inl) j) (l j ∘ Sum.inl)) *
          ∏ j, UB.map (vertexConj j) (cubePoint (fun k ↦ p k ∘ Sum.inr) j) (l j ∘ Sum.inr)) := by
    simp only [localUnitary, vertexConj_sum, vertexConj_mul, vertexConj_ofReal]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Finset.prod_mul_distrib, cubePoint_comp_inl, cubePoint_comp_inr, Matrix.map_apply,
      Complex.ofReal_prod]
    ring
  rw [gowersCubeSum]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.mul_sum, cubeAmplitude, cubeAmplitude, Finset.sum_mul_sum]
  congr 1
  rw [← (splitEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

private theorem sum_split (F : (Fin 8 → Fin nA → ZMod 2) → (Fin 8 → Fin nB → ZMod 2) → ℝ) :
    ∑ l : Fin 8 → Fin nA ⊕ Fin nB → ZMod 2, F (fun j ↦ l j ∘ Sum.inl) (fun j ↦ l j ∘ Sum.inr) =
      ∑ a, ∑ b, F a b := by
  rw [← (splitEquiv (Fin 8)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

private theorem sum_ite_le {N : ℕ} {μ : ℕ → ℝ} (hμ : ∀ k, 0 ≤ μ k) (k : ℕ) :
    ∑ b : Fin N → ZMod 2, (if k = binaryIndex b then μ k else 0) ≤ μ k := by
  by_cases h : ∃ b : Fin N → ZMod 2, k = binaryIndex b
  · obtain ⟨b, hb⟩ := h
    rw [Finset.sum_eq_single b, ite_eq_left hb]
    · intro b' _ hne
      exact ite_eq_right fun h ↦ hne (binaryIndex.injective (Fin.ext (h.symm.trans hb)))
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right (h b)]
    exact hμ k

/-- **Reduction to one side.** If the spectral weight of `μ` is largest for the identity matrices on
both subsystems, no local unitaries increase the stabilizer purity of `∑ k, μ k |k⟩|k⟩`. -/
theorem stabilizerPurity_localUnitary_le {μ : ℕ → ℝ} (hμ : ∀ k, 0 ≤ μ k)
    (hsupp : ∀ k, 2 ^ min nA nB ≤ k → μ k = 0) (hA : IsCubeOptimal nA μ) (hB : IsCubeOptimal nB μ)
    {UA : Matrix (Fin nA → ZMod 2) (Fin nA → ZMod 2) ℂ}
    (hUA : UA ∈ Matrix.unitaryGroup (Fin nA → ZMod 2) ℂ)
    {UB : Matrix (Fin nB → ZMod 2) (Fin nB → ZMod 2) ℂ}
    (hUB : UB ∈ Matrix.unitaryGroup (Fin nB → ZMod 2) ℂ) :
    stabilizerPurity (localUnitary UA UB fun x ↦ (schmidtState nA nB μ x : ℂ)) ≤
      stabilizerPurity fun x ↦ (schmidtState nA nB μ x : ℂ) := by
  set VA := fun j ↦ UA.map (vertexConj j)
  set VB := fun j ↦ UB.map (vertexConj j)
  have hc (x : Fin nA ⊕ Fin nB → ZMod 2) : 0 ≤ schmidtState nA nB μ x := by
    unfold schmidtState; split_ifs; exacts [hμ _, le_rfl]
  have hsymm (x : Fin nA ⊕ Fin nB → ZMod 2) : schmidtState nA nB μ x =
      if (binaryIndex (x ∘ Sum.inr) : ℕ) = binaryIndex (x ∘ Sum.inl) then
        μ (binaryIndex (x ∘ Sum.inr)) else 0 := by
    unfold schmidtState
    by_cases h : (binaryIndex (x ∘ Sum.inl) : ℕ) = binaryIndex (x ∘ Sum.inr)
    · rw [ite_eq_left h, ite_eq_left h.symm, h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hsideA : ∑ l : Fin 8 → Fin nA ⊕ Fin nB → ZMod 2, (∏ j, schmidtState nA nB μ (l j)) *
      Complex.normSq (cubeAmplitude VA fun j ↦ l j ∘ Sum.inl) ≤ spectralWeight μ VA := by
    unfold schmidtState
    rw [sum_split fun a b ↦ (∏ j, if (binaryIndex (a j) : ℕ) = binaryIndex (b j) then
      μ (binaryIndex (a j)) else 0) * Complex.normSq (cubeAmplitude VA a)]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ ↦ Finset.univ)
      fun j b ↦ if (binaryIndex (a j) : ℕ) = binaryIndex b then μ (binaryIndex (a j)) else 0]
    exact Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun b _ ↦ by
      split_ifs; exacts [hμ _, le_rfl]) fun j _ ↦ sum_ite_le hμ _
  have hsideB : ∑ l : Fin 8 → Fin nA ⊕ Fin nB → ZMod 2, (∏ j, schmidtState nA nB μ (l j)) *
      Complex.normSq (cubeAmplitude VB fun j ↦ l j ∘ Sum.inr) ≤ spectralWeight μ VB := by
    simp only [hsymm]
    rw [sum_split fun a b ↦ (∏ j, if (binaryIndex (b j) : ℕ) = binaryIndex (a j) then
      μ (binaryIndex (b j)) else 0) * Complex.normSq (cubeAmplitude VB b), Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ ↦ Finset.univ)
      fun j a ↦ if (binaryIndex (b j) : ℕ) = binaryIndex a then μ (binaryIndex (b j)) else 0]
    exact Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun b _ ↦ by
      split_ifs; exacts [hμ _, le_rfl]) fun j _ ↦ sum_ite_le hμ _
  have hvalA : spectralWeight μ VA ≤ cubeSum (min nA nB) μ := by
    rw [← cubeSum_eq_of_le (min_le_left nA nB) hsupp, ← spectralWeight_one]
    exact hA VA fun j ↦ map_vertexConj_mem hUA j
  have hvalB : spectralWeight μ VB ≤ cubeSum (min nA nB) μ := by
    rw [← cubeSum_eq_of_le (min_le_right nA nB) hsupp, ← spectralWeight_one]
    exact hB VB fun j ↦ map_vertexConj_mem hUB j
  rw [stabilizerPurity_schmidtState hsupp]
  have hnorm : stabilizerPurity (localUnitary UA UB fun x ↦ (schmidtState nA nB μ x : ℂ)) ≤
      ∑ l : Fin 8 → Fin nA ⊕ Fin nB → ZMod 2, (∏ j, schmidtState nA nB μ (l j)) *
        ((Complex.normSq (cubeAmplitude VA fun j ↦ l j ∘ Sum.inl) +
          Complex.normSq (cubeAmplitude VB fun j ↦ l j ∘ Sum.inr)) / 2) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, stabilizerPurity_eq_gowersCubeSum,
      gowersCubeSum_localUnitary]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    have h0 : 0 ≤ ∏ j, schmidtState nA nB μ (l j) := Finset.prod_nonneg fun j _ ↦ hc _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [norm_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖cubeAmplitude VA fun j ↦ l j ∘ Sum.inl‖ -
      ‖cubeAmplitude VB fun j ↦ l j ∘ Sum.inr‖)]
  refine hnorm.trans ?_
  have hsplit : ∑ l : Fin 8 → Fin nA ⊕ Fin nB → ZMod 2, (∏ j, schmidtState nA nB μ (l j)) *
        ((Complex.normSq (cubeAmplitude VA fun j ↦ l j ∘ Sum.inl) +
          Complex.normSq (cubeAmplitude VB fun j ↦ l j ∘ Sum.inr)) / 2) =
      (∑ l : Fin 8 → Fin nA ⊕ Fin nB → ZMod 2, (∏ j, schmidtState nA nB μ (l j)) *
        Complex.normSq (cubeAmplitude VA fun j ↦ l j ∘ Sum.inl) +
      ∑ l : Fin 8 → Fin nA ⊕ Fin nB → ZMod 2, (∏ j, schmidtState nA nB μ (l j)) *
        Complex.normSq (cubeAmplitude VB fun j ↦ l j ∘ Sum.inr)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsplit]
  linarith

/-! ### Local unitaries and the infimum -/

theorem localUnitary_localUnitary (UA VA : Matrix (Fin nA → ZMod 2) (Fin nA → ZMod 2) ℂ)
    (UB VB : Matrix (Fin nB → ZMod 2) (Fin nB → ZMod 2) ℂ)
    (ψ : (Fin nA ⊕ Fin nB → ZMod 2) → ℂ) :
    localUnitary UA UB (localUnitary VA VB ψ) = localUnitary (UA * VA) (UB * VB) ψ := by
  funext x
  simp only [localUnitary, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum, Finset.sum_mul,
    ← ((splitEquiv Unit).symm.trans (Equiv.funUnique Unit _)).sum_comp, Fintype.sum_prod_type,
    ← (Equiv.funUnique Unit (Fin nA → ZMod 2)).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← (Equiv.funUnique Unit (Fin nB → ZMod 2)).symm.sum_comp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change UA (x ∘ Sum.inl) a * UB (x ∘ Sum.inr) b * (VA a (z ∘ Sum.inl) * VB b (z ∘ Sum.inr) * ψ z) =
    UA (x ∘ Sum.inl) a * VA a (z ∘ Sum.inl) * (UB (x ∘ Sum.inr) b * VB b (z ∘ Sum.inr)) * ψ z
  ring

theorem localUnitary_one (ψ : (Fin nA ⊕ Fin nB → ZMod 2) → ℂ) : localUnitary 1 1 ψ = ψ := by
  funext x
  rw [localUnitary, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    by_cases h : x ∘ Sum.inl = y ∘ Sum.inl
    · have h2 : x ∘ Sum.inr ≠ y ∘ Sum.inr := fun h2 ↦ hy (eq_of_comp h.symm h2.symm)
      rw [Matrix.one_apply_ne h2, mul_zero, zero_mul]
    · rw [Matrix.one_apply_ne h, zero_mul, zero_mul]
  · simp

/-- **Optimality of the computational basis** for a spectrum that is optimal on both sides. The
state `ψ` is given by its Schmidt decomposition `(U_A ⊗ U_B) ∑ k, μ k |k⟩|k⟩`. -/
theorem nonlocalEntropy_eq_of_isCubeOptimal {μ : ℕ → ℝ} (hμ : ∀ k, 0 ≤ μ k) (h0 : μ 0 ≠ 0)
    (hsupp : ∀ k, 2 ^ min nA nB ≤ k → μ k = 0) (hA : IsCubeOptimal nA μ) (hB : IsCubeOptimal nB μ)
    (UA : Matrix.unitaryGroup (Fin nA → ZMod 2) ℂ) (UB : Matrix.unitaryGroup (Fin nB → ZMod 2) ℂ) :
    nonlocalEntropy (localUnitary (UA : Matrix _ _ ℂ) (UB : Matrix _ _ ℂ)
        fun x ↦ (schmidtState nA nB μ x : ℂ)) =
      stabilizerRenyiEntropy fun x ↦ (schmidtState nA nB μ x : ℂ) := by
  set φ : (Fin nA ⊕ Fin nB → ZMod 2) → ℂ := fun x ↦ (schmidtState nA nB μ x : ℂ) with hφ
  have hφ0 : φ ≠ 0 := by
    intro h
    have := congrFun h 0
    have hb (N : ℕ) : (binaryIndex (0 : Fin N → ZMod 2) : ℕ) = 0 :=
      Nat.eq_of_testBit_eq fun i ↦ by
        rw [Nat.zero_testBit]
        rcases lt_or_ge i N with hi | hi
        · rw [testBit_binaryIndex 0 ⟨i, hi⟩]; simp
        · exact testBit_binaryIndex_of_le _ hi
    have hz : schmidtState nA nB μ 0 = μ 0 := by
      have h1 := hb nA
      have h2 := hb nB
      change (if (binaryIndex (0 : Fin nA → ZMod 2) : ℕ) = binaryIndex (0 : Fin nB → ZMod 2) then
        μ (binaryIndex (0 : Fin nA → ZMod 2)) else 0) = μ 0
      rw [h1, h2, ite_eq_left rfl]
    simp only [hφ, hz, Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact h0 this
  have hge (V : Matrix.unitaryGroup (Fin nA → ZMod 2) ℂ × Matrix.unitaryGroup (Fin nB → ZMod 2) ℂ) :
      stabilizerRenyiEntropy φ ≤ stabilizerRenyiEntropy (localUnitary (V.1 : Matrix _ _ ℂ)
        (V.2 : Matrix _ _ ℂ) (localUnitary (UA : Matrix _ _ ℂ) (UB : Matrix _ _ ℂ) φ)) := by
    rw [localUnitary_localUnitary]
    have hWA : (V.1 : Matrix _ _ ℂ) * (UA : Matrix _ _ ℂ) ∈
        Matrix.unitaryGroup (Fin nA → ZMod 2) ℂ := (V.1 * UA).property
    have hWB : (V.2 : Matrix _ _ ℂ) * (UB : Matrix _ _ ℂ) ∈
        Matrix.unitaryGroup (Fin nB → ZMod 2) ℂ := (V.2 * UB).property
    refine stabilizerRenyiEntropy_le_of_purity_le (fun h ↦ hφ0 ?_)
      (stabilizerPurity_localUnitary_le hμ hsupp hA hB hWA hWB)
    have h1 := congrArg (localUnitary (star ((V.1 : Matrix _ _ ℂ) * (UA : Matrix _ _ ℂ)))
      (star ((V.2 : Matrix _ _ ℂ) * (UB : Matrix _ _ ℂ)))) h
    rw [localUnitary_localUnitary, Matrix.mem_unitaryGroup_iff'.mp hWA,
      Matrix.mem_unitaryGroup_iff'.mp hWB, localUnitary_one] at h1
    rw [h1]
    funext x
    simp [localUnitary]
  refine le_antisymm ?_ (le_ciInf hge)
  refine (ciInf_le ⟨_, Set.forall_mem_range.mpr hge⟩ (UA⁻¹, UB⁻¹)).trans_eq ?_
  rw [localUnitary_localUnitary]
  have hUA : ((UA⁻¹ : Matrix.unitaryGroup (Fin nA → ZMod 2) ℂ) :
      Matrix (Fin nA → ZMod 2) (Fin nA → ZMod 2) ℂ) * UA.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp UA.property
  have hUB : ((UB⁻¹ : Matrix.unitaryGroup (Fin nB → ZMod 2) ℂ) :
      Matrix (Fin nB → ZMod 2) (Fin nB → ZMod 2) ℂ) * UB.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp UB.property
  rw [hUA, hUB, localUnitary_one]

/-! ### Layers -/

/-- The bit strings with binary index below `r`. -/
def initialLabels (n r : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x ↦ (binaryIndex x : ℕ) < r

private theorem layer_cake (μ : ℕ → ℝ) (k : ℕ) : ∀ N, k < N →
    ∑ r ∈ Finset.range N, (μ r - μ (r + 1)) * (if k < r + 1 then 1 else 0) = μ k - μ N
  | 0, h => absurd h (Nat.not_lt_zero k)
  | N + 1, h => by
    rw [Finset.sum_range_succ, ite_eq_left h]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · rw [layer_cake μ k N h']; ring
    · rw [Finset.sum_eq_zero fun r hr ↦ by
        rw [ite_eq_right (by have := Finset.mem_range.mp hr; omega), mul_zero]]
      ring

private theorem boxWeight_eq_sum (U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (L : Fin 8 → Finset (Fin n → ZMod 2)) :
    boxWeight U L = ∑ l : Fin 8 → Fin n → ZMod 2,
      (∏ j, if l j ∈ L j then (1 : ℝ) else 0) * Complex.normSq (cubeAmplitude U l) := by
  simp only [Finset.prod_boole, ite_mul, one_mul, zero_mul, boxWeight]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (Finset.ext fun l ↦ by simp [Fintype.mem_piFinset]) fun _ _ ↦ rfl

/-- **Reduction to projections.** For a decreasing sequence `μ` it suffices to compare the box
weights of the initial segments whose lengths `r + 1` are steps of `μ`. -/
theorem isCubeOptimal_of_steps {μ : ℕ → ℝ} (hanti : Antitone μ)
    (hsupp : ∀ k, 2 ^ n ≤ k → μ k = 0)
    (h : ∀ U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
      (∀ j, U j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) → ∀ r : Fin 8 → ℕ,
        (∀ j, r j < 2 ^ n ∧ μ (r j + 1) ≠ μ (r j)) →
          boxWeight U (fun j ↦ initialLabels n (r j + 1)) ≤
            boxWeight (fun _ ↦ 1) fun j ↦ initialLabels n (r j + 1)) : IsCubeOptimal n μ := by
  intro U hU
  have expand (V : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
      spectralWeight μ V = ∑ r ∈ Fintype.piFinset fun _ : Fin 8 ↦ Finset.range (2 ^ n),
        (∏ j, (μ (r j) - μ (r j + 1))) * boxWeight V fun j ↦ initialLabels n (r j + 1) := by
    have h1 (x : Fin n → ZMod 2) : μ (binaryIndex x) = ∑ r ∈ Finset.range (2 ^ n),
        (μ r - μ (r + 1)) * (if x ∈ initialLabels n (r + 1) then 1 else 0) := by
      have := layer_cake μ (binaryIndex x) (2 ^ n) (binaryIndex x).isLt
      rw [hsupp _ le_rfl, sub_zero] at this
      rw [← this]
      simp [initialLabels]
    simp only [spectralWeight, h1, Finset.prod_univ_sum, boxWeight_eq_sum, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [expand U, expand fun _ ↦ 1]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  by_cases hstep : ∀ j, μ (r j + 1) ≠ μ (r j)
  · refine mul_le_mul_of_nonneg_left (h U hU r fun j ↦ ⟨?_, hstep j⟩)
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hanti (Nat.le_succ _)))
    exact Finset.mem_range.mp (Fintype.mem_piFinset.mp hr j)
  · push Not at hstep
    obtain ⟨j, hj⟩ := hstep
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, sub_self]), zero_mul, zero_mul]

/-! ### Spectra with steps at powers of two -/

private theorem mem_initialLabels_pow {k : ℕ} {x : Fin n → ZMod 2} :
    x ∈ initialLabels n (2 ^ k) ↔ ∀ i : Fin n, k ≤ i → x i = 0 := by
  simp only [initialLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi
    have h1 := testBit_binaryIndex x i
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) hi))] at h1
    have h2 : x i ≠ 1 := of_decide_eq_false h1.symm
    generalize x i = b at h2
    revert h2; revert b; decide
  · intro h
    refine Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_
    rcases lt_or_ge i n with hin | hin
    · rw [testBit_binaryIndex x ⟨i, hin⟩, h ⟨i, hin⟩ hi]; decide
    · exact testBit_binaryIndex_of_le x hin

private theorem initialLabels_mono : Monotone (initialLabels n) := fun _ _ h _ hx ↦
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans_le h⟩

private theorem initialLabels_pow_add (k : ℕ) : ∀ x ∈ initialLabels n (2 ^ k),
    ∀ y ∈ initialLabels n (2 ^ k), ∀ z ∈ initialLabels n (2 ^ k),
      x + y + z ∈ initialLabels n (2 ^ k) := by
  intro x hx y hy z hz
  rw [mem_initialLabels_pow] at *
  intro i hi
  simp [hx i hi, hy i hi, hz i hi]

theorem isCubeOptimal_of_dyadic {μ : ℕ → ℝ} (hanti : Antitone μ)
    (hsupp : ∀ k, 2 ^ n ≤ k → μ k = 0)
    (hstep : ∀ r, μ (r + 1) ≠ μ r → ∃ i, r + 1 = 2 ^ i) : IsCubeOptimal n μ := by
  refine isCubeOptimal_of_steps hanti hsupp fun U hU r hr ↦ ?_
  choose i hi using fun j ↦ hstep (r j) (hr j).2
  simp only [hi]
  exact boxWeight_le_one (A := fun k ↦ initialLabels n (2 ^ k))
    (fun _ _ h ↦ initialLabels_mono (Nat.pow_le_pow_right (by norm_num) h))
    initialLabels_pow_add hU i

/-- **CB optimality for dyadic staircases** (arXiv:2609.13106, Theorem `thm:resDyadic`). Let
`μ 0 ≥ μ 1 ≥ ⋯ ≥ 0` be Schmidt coefficients that are constant on the sets `{0}`, `{1}`, `{2, 3}`,
`{4, …, 7}`, …, that is, whose steps lie at powers of two. Then the nonlocal stabilizer Rényi
entropy of every state with these Schmidt coefficients is the stabilizer Rényi entropy of
`∑ k, μ k |k⟩|k⟩`. -/
theorem nonlocalEntropy_eq_of_dyadic {μ : ℕ → ℝ} (hanti : Antitone μ) (hμ : ∀ k, 0 ≤ μ k)
    (h0 : μ 0 ≠ 0) (hsupp : ∀ k, 2 ^ min nA nB ≤ k → μ k = 0)
    (hstep : ∀ r, μ (r + 1) ≠ μ r → ∃ i, r + 1 = 2 ^ i)
    (UA : Matrix.unitaryGroup (Fin nA → ZMod 2) ℂ) (UB : Matrix.unitaryGroup (Fin nB → ZMod 2) ℂ) :
    nonlocalEntropy (localUnitary (UA : Matrix _ _ ℂ) (UB : Matrix _ _ ℂ)
        fun x ↦ (schmidtState nA nB μ x : ℂ)) =
      stabilizerRenyiEntropy fun x ↦ (schmidtState nA nB μ x : ℂ) :=
  nonlocalEntropy_eq_of_isCubeOptimal hμ h0 hsupp
    (isCubeOptimal_of_dyadic hanti (fun k hk ↦ hsupp k
      ((Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)).trans hk)) hstep)
    (isCubeOptimal_of_dyadic hanti (fun k hk ↦ hsupp k
      ((Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)).trans hk)) hstep) UA UB

/-! ### Spectra with steps at complements of powers of two -/

/-- The empty set, followed by the sets of the `2 ^ k` largest labels. -/
private def finalLabels (n : ℕ) : ℕ → Finset (Fin n → ZMod 2)
  | 0 => ∅
  | k + 1 => Finset.univ.filter fun x ↦ 2 ^ n ≤ (binaryIndex x : ℕ) + 2 ^ k

private theorem binaryIndex_add_one (x : Fin n → ZMod 2) :
    (binaryIndex (x + 1) : ℕ) = 2 ^ n - ((binaryIndex x : ℕ) + 1) := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_two_pow_sub_succ (binaryIndex x).isLt]
  rcases lt_or_ge i n with hi | hi
  · rw [testBit_binaryIndex (x + 1) ⟨i, hi⟩, testBit_binaryIndex x ⟨i, hi⟩, Pi.add_apply,
      Pi.one_apply]
    generalize x ⟨i, hi⟩ = b
    simp only [hi, decide_true, Bool.true_and]
    revert b; decide
  · rw [testBit_binaryIndex_of_le _ hi]
    simp [not_lt.mpr hi]

private theorem mem_finalLabels {k : ℕ} {x : Fin n → ZMod 2} :
    x ∈ finalLabels n (k + 1) ↔ x + 1 ∈ initialLabels n (2 ^ k) := by
  simp only [finalLabels, initialLabels, Finset.mem_filter, Finset.mem_univ, true_and,
    binaryIndex_add_one]
  have := (binaryIndex x).isLt
  omega

private theorem finalLabels_mono : Monotone (finalLabels n) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases k with _ | k
  · exact Finset.empty_subset _
  · intro x hx
    rw [mem_finalLabels] at hx ⊢
    exact initialLabels_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)) hx

private theorem finalLabels_add : ∀ k, ∀ x ∈ finalLabels n k, ∀ y ∈ finalLabels n k,
    ∀ z ∈ finalLabels n k, x + y + z ∈ finalLabels n k
  | 0 => fun x hx ↦ absurd hx (Finset.notMem_empty x)
  | k + 1 => fun x hx y hy z hz ↦ by
    rw [mem_finalLabels] at *
    have h11 : (1 : Fin n → ZMod 2) + 1 = 0 :=
      funext fun _ ↦ CharTwo.add_self_eq_zero (1 : ZMod 2)
    have : x + y + z + 1 = (x + 1) + (y + 1) + (z + 1) := by
      rw [show (x + 1) + (y + 1) + (z + 1) = x + y + z + 1 + (1 + 1) by abel, h11, add_zero]
    rw [this]
    exact initialLabels_pow_add k _ hx _ hy _ hz

private theorem card_finalLabels_le (k : ℕ) : (finalLabels n (k + 1)).card ≤ 2 ^ k := by
  have h : (finalLabels n (k + 1)).card ≤ (Finset.range (2 ^ k)).card := by
    refine Finset.card_le_card_of_injOn (fun x ↦ (binaryIndex (x + 1) : ℕ)) (fun x hx ↦ ?_)
      fun x _ y _ hxy ↦ ?_
    · have := mem_finalLabels.mp (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp this).2)
    · exact add_right_cancel (binaryIndex.injective (Fin.ext hxy))
  rwa [Finset.card_range] at h

theorem isCubeOptimal_of_codyadic {μ : ℕ → ℝ} (hanti : Antitone μ)
    (hsupp : ∀ k, 2 ^ n ≤ k → μ k = 0)
    (hstep : ∀ r, r + 1 < 2 ^ n → μ (r + 1) ≠ μ r → ∃ i, i + 2 ≤ n ∧ r + 1 = 2 ^ n - 2 ^ i) :
    IsCubeOptimal n μ := by
  refine isCubeOptimal_of_steps hanti hsupp fun U hU r hr ↦ ?_
  have hex (j : Fin 8) : ∃ k, initialLabels n (r j + 1) = (finalLabels n k)ᶜ ∧
      4 * (finalLabels n k).card ≤ 2 ^ n := by
    obtain ⟨hlt, hne⟩ := hr j
    rcases Nat.lt_or_ge (r j + 1) (2 ^ n) with h | h
    · obtain ⟨i, hi, he⟩ := hstep (r j) h hne
      refine ⟨i + 1, Finset.ext fun x ↦ ?_, ?_⟩
      · simp only [initialLabels, finalLabels, Finset.mem_compl, Finset.mem_filter,
          Finset.mem_univ, true_and, he]
        omega
      · calc 4 * (finalLabels n (i + 1)).card ≤ 4 * 2 ^ i :=
              Nat.mul_le_mul_left 4 (card_finalLabels_le i)
          _ = 2 ^ (i + 2) := by ring
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hi
    · refine ⟨0, Finset.ext fun x ↦ ?_, by simp [finalLabels]⟩
      have := (binaryIndex x).isLt
      simp only [initialLabels, finalLabels, Finset.mem_compl, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, not_false_iff, iff_true]
      omega
  choose k hk hcard using hex
  simp only [hk]
  exact boxWeight_compl_le_one finalLabels_mono finalLabels_add hU k hcard

/-- **CB optimality for spectra with steps at the ranks `2 ^ n - 2 ^ i`.** Let `nA = nB = n` and let
`μ 0 ≥ μ 1 ≥ ⋯ ≥ 0` be Schmidt coefficients such that `μ (r + 1) ≠ μ r` for `r + 1 < 2 ^ n` only if
`r + 1 = 2 ^ n - 2 ^ i` with `i + 2 ≤ n`. In particular the first `3 · 2 ^ (n - 2)` coefficients are
equal. Then the nonlocal stabilizer Rényi entropy of every state with these Schmidt
coefficients is the stabilizer Rényi entropy of `∑ k, μ k |k⟩|k⟩`.

This is the assertion of Conjecture `conj:cb` of arXiv:2609.13106 for these spectra and the
balanced cut. For `n ≥ 3` they include spectra covered neither by Theorem `thm:resDyadic` nor by
Theorem `thm:resRank6` of that paper, such as the flat spectra of rank `7` for `n = 3` and of the
ranks `12`, `14` and `15` for `n = 4`. -/
theorem nonlocalEntropy_eq_of_codyadic {μ : ℕ → ℝ} (hanti : Antitone μ) (hμ : ∀ k, 0 ≤ μ k)
    (h0 : μ 0 ≠ 0) (hsupp : ∀ k, 2 ^ n ≤ k → μ k = 0)
    (hstep : ∀ r, r + 1 < 2 ^ n → μ (r + 1) ≠ μ r → ∃ i, i + 2 ≤ n ∧ r + 1 = 2 ^ n - 2 ^ i)
    (UA UB : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :
    nonlocalEntropy (localUnitary (UA : Matrix _ _ ℂ) (UB : Matrix _ _ ℂ)
        fun x ↦ (schmidtState n n μ x : ℂ)) =
      stabilizerRenyiEntropy fun x ↦ (schmidtState n n μ x : ℂ) :=
  have h := isCubeOptimal_of_codyadic hanti hsupp hstep
  nonlocalEntropy_eq_of_isCubeOptimal hμ h0 (by rwa [min_self]) h h UA UB

end StabilizerEntropy
