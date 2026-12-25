/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionState
public import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Entropy.Conditional.ConditionalEntropy
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# Entropy inequalities for regions of a pure state

Consequences of subadditivity, strong subadditivity and purity for the regional entropies
`S(R)` of a unit vector on a finite tensor product: the Araki–Lieb inequality
`S(R) ≤ S(R ∪ T) + S(T)` for disjoint regions, the dimension bound
`S(R) ≤ log dim R`, and, on a region `P` of zero entropy, `S(P \ X) = S(X)` for `X ⊆ P`,
additivity `S(X ∪ Y) = S(X) + S(Y)` for `X ⊆ P` and `Y` disjoint from `P`, and
`S(A ∆ P) = S(A)`. No geometry of the sites enters.

Moved from TNLean, `TNLean/Lattice/RegionEntropyInequalities.lean` at commit `e41c3b63`,
restated for `ManyBody.regionEntropy` on an arbitrary family of local alphabets; the dimension
bound `|R| log q` there is the identical-site case of `ManyBody.regionEntropy_le_log_card`.

## Main results

* `ManyBody.regionEntropy_le_union_add` — the Araki–Lieb inequality.
* `ManyBody.regionEntropy_le_log_card` — the dimension bound.
* `ManyBody.regionEntropy_sdiff_eq_of_eq_zero`, `ManyBody.regionEntropy_union_eq_of_eq_zero`,
  `ManyBody.regionEntropy_symmDiff_eq_of_eq_zero` — regions of zero entropy.
* `ManyBody.regionEntropy_eq_zero_of_localDimension_one`: regional entropies with one local
  dimension.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Section 2 (`sec:prelim`), `01-preliminaries.tex`, lines 10–25, and the proof of
  Theorem 1.1, `10-geometry.tex`, lines 846–851.
* TNLean note, *A one-dimensional area law and matrix product state approximation from a
  global gap*, `part1_arealaw.tex`, Section 2 (`sec:setting`).
-/

@[expose] public section

section RegionEntropyInequalities

open scoped BigOperators symmDiff

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (β : V → Type*) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
variable {ψ : EuclideanSpace ℂ ((v : V) → β v)}

/-- **The Araki–Lieb inequality.** For disjoint regions `R` and `T` of a unit vector,
`S(R) ≤ S(R ∪ T) + S(T)`. Two-dimensional area law, `01-preliminaries.tex`, lines 10–25. -/
theorem regionEntropy_le_union_add (hψ : ‖ψ‖ = 1) {R T : Finset V} (hRT : Disjoint R T) :
    regionEntropy ψ R ≤ regionEntropy ψ (R ∪ T) + regionEntropy ψ T := by
  have hdisj : Disjoint (R ∪ T)ᶜ T := disjoint_compl_left_iff.mpr Finset.subset_union_right
  have hRc : Rᶜ = (R ∪ T)ᶜ ∪ T := by
    ext v
    have hv : v ∈ R → v ∉ T := fun hv ↦ Finset.disjoint_left.mp hRT hv
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    tauto
  calc regionEntropy ψ R
      = regionEntropy ψ ((R ∪ T)ᶜ ∪ T) := by
        rw [← regionEntropy_compl β ψ R, hRc]
    _ ≤ regionEntropy ψ (R ∪ T)ᶜ + regionEntropy ψ T :=
        regionEntropy_union_le β ψ hψ _ _ hdisj
    _ = regionEntropy ψ (R ∪ T) + regionEntropy ψ T := by
        rw [regionEntropy_compl]

/-- **The dimension bound.** The entropy of a region of a unit vector is at most the logarithm
of the dimension of its configuration space. -/
theorem regionEntropy_le_log_card (hψ : ‖ψ‖ = 1) (R : Finset V) :
    regionEntropy ψ R ≤ Real.log (Fintype.card (RegionConfig β R)) :=
  Entropy.vonNeumannEntropy_le_log_card (regionState_posSemidef R ψ)
    (trace_regionState_eq_one hψ (D := R))

/-- With `q` states at every site, a region `A` has entropy at most `|A| log q`: the identical-site
case of `ManyBody.regionEntropy_le_log_card`. -/
theorem regionEntropy_le_card_mul_log {q : ℕ} {Ω : EuclideanSpace ℂ (V → Fin q)} (hΩ : ‖Ω‖ = 1)
    (A : Finset V) : regionEntropy Ω A ≤ (A.card : ℝ) * Real.log q := by
  refine (regionEntropy_le_log_card _ hΩ A).trans (le_of_eq ?_)
  simp [RegionConfig, Fintype.card_pi, Real.log_pow]

/-- Inside a region `P` of zero entropy, complementary subregions have equal entropy:
`S(P \ X) = S(X)` for `X ⊆ P`. Two-dimensional area law, `10-geometry.tex`,
lines 846–851. -/
theorem regionEntropy_sdiff_eq_of_eq_zero (hψ : ‖ψ‖ = 1) {P X : Finset V}
    (hP : regionEntropy ψ P = 0) (hX : X ⊆ P) : regionEntropy ψ (P \ X)
        = regionEntropy ψ X := by
  have h1 := regionEntropy_le_union_add β hψ (Finset.disjoint_sdiff (s := X) (t := P))
  have h2 := regionEntropy_le_union_add β hψ (Finset.sdiff_disjoint (s := X) (t := P))
  rw [Finset.union_sdiff_of_subset hX, hP] at h1
  rw [Finset.sdiff_union_of_subset hX, hP] at h2
  linarith

/-- Across a region `P` of zero entropy the entropy is additive: `S(X ∪ Y) = S(X) + S(Y)` for
`X ⊆ P` and `Y` disjoint from `P`. Two-dimensional area law, `10-geometry.tex`,
lines 846–851. -/
theorem regionEntropy_union_eq_of_eq_zero (hψ : ‖ψ‖ = 1) {P X Y : Finset V}
    (hP : regionEntropy ψ P = 0) (hX : X ⊆ P) (hY : Disjoint Y P) :
    regionEntropy ψ (X ∪ Y) = regionEntropy ψ X + regionEntropy ψ Y := by
  have hXY : Disjoint X Y := (hY.mono_right hX).symm
  have hle := regionEntropy_union_le β ψ hψ X Y hXY
  have hsub := regionEntropy_submodular β ψ P (X ∪ Y)
  have hAL := regionEntropy_le_union_add β hψ hY
  have hi : P ∩ (X ∪ Y) = X := by
    ext v
    have hv : v ∈ Y → v ∉ P := fun h ↦ Finset.disjoint_left.mp hY h
    have hv' : v ∈ X → v ∈ P := fun h ↦ hX h
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hu : P ∪ (X ∪ Y) = Y ∪ P := by
    rw [← Finset.union_assoc, Finset.union_eq_left.mpr hX, Finset.union_comm]
  rw [hi, hu, hP] at hsub
  rw [hP] at hAL
  linarith

/-- **Flipping a region of zero entropy.** If `S(P) = 0`, then `S(A ∆ P) = S(A)` for every
region `A`. Two-dimensional area law, `10-geometry.tex`, lines 846–851. -/
theorem regionEntropy_symmDiff_eq_of_eq_zero (hψ : ‖ψ‖ = 1) {P : Finset V}
    (hP : regionEntropy ψ P = 0) (A : Finset V) : regionEntropy ψ (A ∆ P)
        = regionEntropy ψ A := by
  have hA : A = (A ∩ P) ∪ (A \ P) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hAP : A ∆ P = (P \ (A ∩ P)) ∪ (A \ P) := by
    ext v
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hd : Disjoint (A \ P) P := Finset.sdiff_disjoint
  rw [hAP, regionEntropy_union_eq_of_eq_zero β hψ hP Finset.sdiff_subset hd,
    regionEntropy_sdiff_eq_of_eq_zero β hψ hP Finset.inter_subset_right]
  conv_rhs => rw [hA]
  rw [regionEntropy_union_eq_of_eq_zero β hψ hP Finset.inter_subset_right hd]

end ManyBody

end RegionEntropyInequalities

section QuditRegionEntropy

/-!
## Regional entropies with one local dimension

A fact about a system of sites `V` with the same local dimension `q` at every site, which the
regional entropy inequalities of `QICLean.ManyBody.Entropy.RegionEntropyInequalities` do not
contain: for `q = 1` every region of a unit vector has zero entropy. The statement uses no
geometry of `V`.

Moved from TNLean, `TNLean/Lattice/RegionEntropyInequalities.lean`. Changes: namespace
`ManyBody` in place of `TNLean.Lattice`.

### Main results

* `ManyBody.regionEntropy_eq_zero_of_localDimension_one`.

### References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Section 2 (`sec:prelim`), `01-preliminaries.tex`, line 116.
-/

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every region of a unit vector on one-dimensional local spaces has zero entropy: the
regional state has trace one on a one-dimensional configuration space, so its rank is at
most one. Area law, `01-preliminaries.tex`, line 116. -/
theorem regionEntropy_eq_zero_of_localDimension_one
    {Ω : EuclideanSpace ℂ (V → Fin 1)} (hΩ : ‖Ω‖ = 1) (A : Finset V) :
    regionEntropy (X := fun _ ↦ Fin 1) Ω A = 0 := by
  apply vonNeumannEntropy_eq_zero_of_rank_le_one (regionState_posSemidef A Ω)
    (trace_regionState_eq_one hΩ)
  exact (Matrix.rank_le_card_width _).trans_eq (by simp [RegionConfig])

end ManyBody

end QuditRegionEntropy

namespace ManyBody

/-- **Telescoping along an injective key.** For an injective key `κ` into a linear order,
`∑_{i ∈ s} (G {j ∈ s | κ j ≤ κ i} - G {j ∈ s | κ j < κ i}) = G s - G ∅`. -/
theorem sum_sub_filter_key_eq {ι β : Type*} [LinearOrder β] (κ : ι → β)
    (hκ : Function.Injective κ) (G : Finset ι → ℝ) (s : Finset ι) :
    ∑ i ∈ s, (G (s.filter fun j ↦ κ j ≤ κ i) - G (s.filter fun j ↦ κ j < κ i)) =
      G s - G ∅ := by
  classical
  induction s using Finset.induction_on_max_value κ with
  | empty => simp
  | insert a s ha hmax ih =>
    have hlt : ∀ x ∈ s, κ x < κ a := fun x hx ↦
      lt_of_le_of_ne (hmax x hx) fun h ↦ ha (hκ h ▸ hx)
    have h1 : (insert a s).filter (fun j ↦ κ j ≤ κ a) = insert a s :=
      Finset.filter_true_of_mem fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        exacts [le_rfl, (hlt x hx).le]
    have h2 : (insert a s).filter (fun j ↦ κ j < κ a) = s := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl _)]
      exact Finset.filter_true_of_mem hlt
    have h3 : ∀ i ∈ s, (insert a s).filter (fun j ↦ κ j ≤ κ i) =
        s.filter (fun j ↦ κ j ≤ κ i) := fun i hi ↦ by
      rw [Finset.filter_insert, ite_eq_right (not_le.mpr (hlt i hi))]
    have h4 : ∀ i ∈ s, (insert a s).filter (fun j ↦ κ j < κ i) =
        s.filter (fun j ↦ κ j < κ i) := fun i hi ↦ by
      rw [Finset.filter_insert, ite_eq_right (not_lt.mpr (hlt i hi).le)]
    rw [Finset.sum_insert ha, h1, h2,
      Finset.sum_congr rfl fun i hi ↦ by rw [h3 i hi, h4 i hi], ih]
    ring

variable {Λ : Finset (ℤ × ℤ)} {q : ℕ}

/-- **Conditional subadditivity along disjoint regions.** If the `X_i`, `i ∈ s`, are pairwise
disjoint and disjoint from `U`, and `T_i ⊆ U`, then
`S(⋃ X_i ∪ U) ≤ S(U) + ∑_{i ∈ s} S(X_i | T_i)`. -/
private theorem regionEntropy_union_biUnion_le (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) {ι : Type*}
    (Xs T : ι → Finset ↥Λ) (hdisj : Pairwise fun i j ↦ Disjoint (Xs i) (Xs j))
    (U : Finset ↥Λ) (s : Finset ι) (hU : ∀ i ∈ s, Disjoint (Xs i) U ∧ T i ⊆ U) :
    regionEntropy Ω (s.biUnion Xs ∪ U) ≤ regionEntropy Ω U +
      ∑ i ∈ s, (regionEntropy Ω (Xs i ∪ T i) - regionEntropy Ω (T i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hd : Disjoint (Xs a) (s.biUnion Xs ∪ U) := Finset.disjoint_union_right.mpr
      ⟨(Finset.disjoint_biUnion_right _ _ _).mpr fun j hj ↦ hdisj fun h ↦ ha (h ▸ hj),
        (hU a (Finset.mem_insert_self a s)).1⟩
    have h := Entropy.regionEntropy_cond_anti (n := fun _ ↦ q) hd
      ((hU a (Finset.mem_insert_self a s)).2.trans Finset.subset_union_right) Ω
    have := ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)
    rw [Finset.biUnion_insert, Finset.union_assoc, Finset.sum_insert ha]
    linarith

/-- **The chain rule averaged over the last color.** Let `Ω` be a unit vector, `X_i`
pairwise disjoint regions, and `col i < N` colors. Suppose every `i ∈ good` has a buffer `T_i`
contained in the union of the regions of the other colors, with
`S(X_i | T_i) ≤ S(X_i)/2 + β`. Then
`S(⋃ X_i) ≤ ∑_i S(X_i) - (1/(2N)) ∑_{i ∈ good} S(X_i) + |good| β / N`.
For each color `c`, the regions of color `c` are placed after all others; the average over `c`
is the bound. Source: `02-initial.tex`, lines 625–646, the expected entropy chain rule. -/
theorem regionEntropy_biUnion_le_rotations (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1)
    {ι : Type*}
    [Fintype ι] (Xs : ι → Finset ↥Λ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Xs i) (Xs j)) {N : ℕ} (col : ι → ℕ)
    (hcol : ∀ i, col i < N) (good : Finset ι) (T : ι → Finset ↥Λ) (β : ℝ)
    (hT : ∀ i ∈ good, T i ⊆ (Finset.univ.filter fun j ↦ col j ≠ col i).biUnion Xs)
    (hbuf : ∀ i ∈ good, ManyBody.regionEntropy Ω (Xs i ∪ T i) - ManyBody.regionEntropy Ω (T i) ≤
      ManyBody.regionEntropy Ω (Xs i) / 2 + β) :
    ManyBody.regionEntropy Ω (Finset.univ.biUnion Xs) ≤
      ∑ i, ManyBody.regionEntropy Ω (Xs i) -
        (∑ i ∈ good, ManyBody.regionEntropy Ω (Xs i)) / (2 * N) + good.card * β / N := by
  classical
  have h0 : regionEntropy Ω ∅ = 0 := regionEntropy_empty _ Ω hΩ
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · obtain rfl : good = ∅ := Finset.eq_empty_of_isEmpty good
    simp [Finset.univ_eq_empty, h0]
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt (hcol i₀)
  set S : Finset ↥Λ → ℝ := regionEntropy Ω
  set g : ι → ℝ := fun i ↦ if i ∈ good then S (Xs i) / 2 - β else 0 with hg
  -- the regions of the color `c` come last
  have hc (c : ℕ) : S (Finset.univ.biUnion Xs) ≤ ∑ i, S (Xs i) - ∑ i with col i = c, g i := by
    set U := (Finset.univ.filter fun j ↦ col j ≠ c).biUnion Xs
    have h1 := regionEntropy_union_biUnion_le Ω Xs (fun _ ↦ ∅) hdisj ∅
      (Finset.univ.filter fun j ↦ col j ≠ c) fun i _ ↦ by simp
    have h2 := regionEntropy_union_biUnion_le Ω Xs (fun i ↦ if i ∈ good then T i else ∅) hdisj U
      (Finset.univ.filter fun j ↦ col j = c) fun i hi ↦ by
        obtain rfl := (Finset.mem_filter.mp hi).2
        refine ⟨(Finset.disjoint_biUnion_right _ _ _).mpr fun j hj ↦ hdisj fun h ↦
          (Finset.mem_filter.mp hj).2 (h ▸ rfl), ?_⟩
        split_ifs with h
        exacts [hT i h, Finset.empty_subset _]
    have h3 : ∑ i with col i = c, (S (Xs i ∪ if i ∈ good then T i else ∅) -
        S (if i ∈ good then T i else ∅)) ≤ ∑ i with col i = c, (S (Xs i) - g i) :=
      Finset.sum_le_sum fun i _ ↦ by
        by_cases h : i ∈ good
        · simp only [hg, h, ite_true]; linarith [hbuf i h]
        · simp [hg, h, S, h0]
    rw [← Finset.union_biUnion, Finset.filter_union_filter_not_eq] at h2
    change S (_ ∪ ∅) ≤ S ∅ + ∑ i with col i ≠ c, (S (Xs i ∪ ∅) - S ∅) at h1
    simp only [Finset.union_empty, h0, zero_add, sub_zero] at h1
    rw [Finset.sum_sub_distrib (g := g)] at h3
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ col i = c) fun i ↦ S (Xs i)]
    linarith [h2.trans (add_le_add_right h3 _)]
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.range N) ↦ hc c
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Finset.sum_fiberwise_of_maps_to fun i _ ↦
      Finset.mem_range.mpr (hcol i), Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div] at hsum
  have key : S (Finset.univ.biUnion Xs) ≤ (N * ∑ i, S (Xs i) -
      (∑ i ∈ good, S (Xs i)) / 2 + good.card * β) / N := by
    rw [le_div_iff₀ hN]; linarith
  refine key.trans (le_of_eq ?_)
  field_simp

end ManyBody
