/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import QICLean.ManyBody.Sites.Relabel
public import QICLean.ManyBody.Thermal.MutualInformation
import QICLean.Entropy.VonNeumann.EntropyDecomposition
import QICLean.ManyBody.Entropy.MixedRegionEntropy
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# The entropy of blocks of a translation-invariant ring

Let `ρ` be a translation-invariant state of a ring of `N` identical sites, mixed or pure, and let
`S(L)` be the entropy of a block of `L` consecutive sites. By strong subadditivity `S` is concave,
`S(L - 1) + S(L + 1) ≤ 2 S(L)`. The mutual information of a block with the rest of the ring is
`I(L) = S(L) + S(N - L) - S(N)`, so its increment is a difference of two slopes of `S`, and `I(L)`
does not decrease up to half of the ring.

## Main definitions and results

* `ManyBody.IsRingInvariant`: invariance of a matrix under the translation of the ring.
* `ManyBody.ringBlock`: the block of `L` sites that starts at a site.
* `ManyBody.regionEntropyOf_ringBlock_concave`: concavity of the block entropy
  (arXiv:0704.3906, eq. `ConcaveS`).
* `ManyBody.stateMutualInformation_ringBlock_sub`: the increment of `I(L)`
  (arXiv:0704.3906, eq. `Idiff`).
* `ManyBody.stateMutualInformation_ringBlock_mono`: monotonicity of `I(L)`.
* `ManyBody.regionEntropyOf_ringBlock_eq_of_saturation`: if `I(L) = I(L - 1)`, strong subadditivity
  holds with equality between `L` and `N - L`.

## References

* M. M. Wolf, F. Verstraete, M. B. Hastings, J. I. Cirac, *Area laws in quantum systems: mutual
  information and correlations*, arXiv:0704.3906.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open ManyBody.GlobalMarkov

namespace ManyBody

/-- The reduced entropy is invariant under site and basis-label bijections. -/
theorem regionEntropyOf_relabel {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] {X : V → Type*} {X' : V' → Type*} [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (X' v)] (D : Finset V) (D' : Finset V')
    (e : V ≃ V') (hD : ∀ v, v ∈ D ↔ e v ∈ D') (f : ∀ v, X v ≃ X' (e v))
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.IsHermitian) :
    regionEntropyOf (ρ.submatrix (siteConfigurationEquiv e f).symm
        (siteConfigurationEquiv e f).symm) (hρ.submatrix _) D' = regionEntropyOf ρ hρ D := by
  simp only [regionEntropyOf, regionMatrix_relabel D D' e hD f ρ]
  exact vonNeumannEntropy_submatrix_equiv (regionConfigurationEquiv D D' e hD f).symm _ _

variable {N : ℕ} [NeZero N] {α : Type*} [Fintype α] [DecidableEq α]

/-- A matrix on the ring `ℤ_N` of identical sites is translation invariant if it does not change
when both configurations are translated by one site. -/
def IsRingInvariant (ρ : Matrix (Config fun _ : ZMod N ↦ α) (Config fun _ : ZMod N ↦ α) ℂ) : Prop :=
  ∀ σ τ, ρ (fun x ↦ σ (x + 1)) (fun x ↦ τ (x + 1)) = ρ σ τ

/-- The block `{a, a + 1, …, a + L - 1}` of `L ≤ N` consecutive sites of the ring `ℤ_N`. -/
def ringBlock (a : ZMod N) (L : ℕ) : Finset (ZMod N) := {x | (x - a).val < L}

theorem mem_ringBlock {a x : ZMod N} {L : ℕ} : x ∈ ringBlock a L ↔ (x - a).val < L := by
  simp [ringBlock]

/-- The coordinate relative to `a` and to `a + 1`. -/
private theorem val_sub_cases (a x : ZMod N) :
    (x - a).val = (x - (a + 1)).val + 1 ∨ (x - a).val = 0 ∧ (x - (a + 1)).val + 1 = N := by
  have hlt := ZMod.val_lt (x - (a + 1))
  have h : (x - a).val = ((x - (a + 1)).val + 1) % N := by
    rw [show x - a = ((((x - (a + 1)).val + 1 : ℕ)) : ZMod N) by
      push_cast; rw [ZMod.natCast_zmod_val]; ring, ZMod.val_natCast]
  rcases Nat.lt_or_ge ((x - (a + 1)).val + 1) N with h' | h'
  · exact .inl (h.trans (Nat.mod_eq_of_lt h'))
  · have h'' : (x - (a + 1)).val + 1 = N := by omega
    exact .inr ⟨by rw [h, h'', Nat.mod_self], h''⟩

theorem ringBlock_union (a : ZMod N) {L : ℕ} (hL : 1 ≤ L) :
    ringBlock a L ∪ ringBlock (a + 1) L = ringBlock a (L + 1) := by
  ext x
  rw [Finset.mem_union, mem_ringBlock, mem_ringBlock, mem_ringBlock]
  have := ZMod.val_lt (x - (a + 1))
  rcases val_sub_cases a x with h | ⟨h, h'⟩ <;> omega

theorem ringBlock_inter (a : ZMod N) {L : ℕ} (hLN : L < N) :
    ringBlock a L ∩ ringBlock (a + 1) L = ringBlock (a + 1) (L - 1) := by
  ext x
  rw [Finset.mem_inter, mem_ringBlock, mem_ringBlock, mem_ringBlock]
  rcases val_sub_cases a x with h | ⟨h, h'⟩ <;> omega

/-- The complement of a block of `L` sites is a block of `N - L` sites. -/
theorem compl_ringBlock (a : ZMod N) {L : ℕ} (hLN : L ≤ N) :
    (ringBlock a L)ᶜ = ringBlock (a + (L : ZMod N)) (N - L) := by
  ext x
  rw [Finset.mem_compl, mem_ringBlock, mem_ringBlock, not_lt]
  have h1 := ZMod.val_lt (x - a)
  have h2 := ZMod.val_lt (x - (a + (L : ZMod N)))
  have h : (x - a).val = ((x - (a + (L : ZMod N))).val + L) % N := by
    rw [show x - a = ((((x - (a + (L : ZMod N))).val + L : ℕ)) : ZMod N) by
      push_cast; rw [ZMod.natCast_zmod_val]; ring, ZMod.val_natCast]
  rcases Nat.lt_or_ge ((x - (a + (L : ZMod N))).val + L) N with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at h
    omega
  · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at h
    omega

variable {ρ : Matrix (Config fun _ : ZMod N ↦ α) (Config fun _ : ZMod N ↦ α) ℂ}

private theorem regionEntropyOf_ringBlock_succ (hinv : IsRingInvariant ρ) (hρ : ρ.IsHermitian)
    (a : ZMod N) (L : ℕ) :
    regionEntropyOf ρ hρ (ringBlock (a + 1) L) = regionEntropyOf ρ hρ (ringBlock a L) := by
  have h := regionEntropyOf_relabel (X := fun _ : ZMod N ↦ α) (X' := fun _ : ZMod N ↦ α)
    (ringBlock a L) (ringBlock (a + 1) L) (Equiv.addRight 1)
    (fun x ↦ by simp [mem_ringBlock]) (fun _ ↦ Equiv.refl α) hρ
  have hsub : ρ.submatrix
      (siteConfigurationEquiv (X := fun _ : ZMod N ↦ α) (X' := fun _ : ZMod N ↦ α)
        (Equiv.addRight 1) fun _ ↦ Equiv.refl α).symm
      (siteConfigurationEquiv (X := fun _ : ZMod N ↦ α) (X' := fun _ : ZMod N ↦ α)
        (Equiv.addRight 1) fun _ ↦ Equiv.refl α).symm = ρ :=
    Matrix.ext fun σ τ ↦ hinv σ τ
  simpa only [hsub] using h

/-- The entropy of a block of a translation-invariant ring depends only on its length. -/
theorem regionEntropyOf_ringBlock_eq (hinv : IsRingInvariant ρ) (hρ : ρ.IsHermitian)
    (a : ZMod N) (L : ℕ) :
    regionEntropyOf ρ hρ (ringBlock a L) = regionEntropyOf ρ hρ (ringBlock 0 L) := by
  have h (k : ℕ) : regionEntropyOf ρ hρ (ringBlock (k : ZMod N) L) =
      regionEntropyOf ρ hρ (ringBlock 0 L) := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ, regionEntropyOf_ringBlock_succ hinv, ih]
  simpa using h a.val

/-- **Concavity of the block entropy** (arXiv:0704.3906, eq. `ConcaveS`). In a translation-invariant
state of the ring `ℤ_N`, the entropy `S(L)` of a block of `L` sites satisfies
`S(L) ≥ (S(L - 1) + S(L + 1)) / 2` for `1 ≤ L < N`. -/
theorem regionEntropyOf_ringBlock_concave (hinv : IsRingInvariant ρ) (hρ : ρ.PosSemidef) {L : ℕ}
    (hL : 1 ≤ L) (hLN : L < N) :
    (regionEntropyOf ρ hρ.isHermitian (ringBlock 0 (L - 1)) +
        regionEntropyOf ρ hρ.isHermitian (ringBlock 0 (L + 1))) / 2 ≤
      regionEntropyOf ρ hρ.isHermitian (ringBlock 0 L) := by
  have h : regionEntropyOf ρ hρ.isHermitian (ringBlock 0 L ∪ ringBlock (0 + 1) L) +
        regionEntropyOf ρ hρ.isHermitian (ringBlock 0 L ∩ ringBlock (0 + 1) L) ≤
      regionEntropyOf ρ hρ.isHermitian (ringBlock 0 L) +
        regionEntropyOf ρ hρ.isHermitian (ringBlock (0 + 1) L) :=
    regionMatrix_vonNeumannEntropy_submodular _ hρ _ _
  rw [ringBlock_union 0 hL, ringBlock_inter 0 hLN,
    regionEntropyOf_ringBlock_eq hinv _ (0 + 1) (L - 1),
    regionEntropyOf_ringBlock_eq hinv _ (0 + 1) L] at h
  linarith

/-- The slopes of the block entropy do not increase. -/
private theorem slope_antitone (hinv : IsRingInvariant ρ) (hρ : ρ.PosSemidef) {L M : ℕ}
    (hLM : L ≤ M) (hMN : M < N) :
    regionEntropyOf ρ hρ.isHermitian (ringBlock 0 (M + 1)) -
        regionEntropyOf ρ hρ.isHermitian (ringBlock 0 M) ≤
      regionEntropyOf ρ hρ.isHermitian (ringBlock 0 (L + 1)) -
        regionEntropyOf ρ hρ.isHermitian (ringBlock 0 L) := by
  induction M, hLM using Nat.le_induction with
  | base => exact le_rfl
  | succ M hM ih =>
    have h := regionEntropyOf_ringBlock_concave hinv hρ (Nat.le_add_left 1 M) hMN
    rw [Nat.add_sub_cancel] at h
    linarith [ih (by omega)]

/-- The mutual information of a block with the rest of the ring in terms of block entropies. -/
theorem stateMutualInformation_ringBlock_compl (hinv : IsRingInvariant ρ) (hρ : ρ.IsHermitian)
    (a : ZMod N) {L : ℕ} (hLN : L ≤ N) :
    stateMutualInformation ρ hρ (ringBlock a L) (ringBlock a L)ᶜ =
      regionEntropyOf ρ hρ (ringBlock 0 L) + regionEntropyOf ρ hρ (ringBlock 0 (N - L)) -
        vonNeumannEntropy ρ hρ := by
  rw [stateMutualInformation, Finset.union_compl, regionEntropyOf_univ, compl_ringBlock a hLN,
    regionEntropyOf_ringBlock_eq hinv, regionEntropyOf_ringBlock_eq hinv hρ (a + (L : ZMod N))]

/-- **The increment of the mutual information** (arXiv:0704.3906, eq. `Idiff`): for `1 ≤ L ≤ N`,
`I(L) - I(L - 1) = [S(L) - S(L - 1)] - [S(N - L + 1) - S(N - L)]`. -/
theorem stateMutualInformation_ringBlock_sub (hinv : IsRingInvariant ρ) (hρ : ρ.IsHermitian)
    (a : ZMod N) {L : ℕ} (hL : 1 ≤ L) (hLN : L ≤ N) :
    stateMutualInformation ρ hρ (ringBlock a L) (ringBlock a L)ᶜ -
        stateMutualInformation ρ hρ (ringBlock a (L - 1)) (ringBlock a (L - 1))ᶜ =
      (regionEntropyOf ρ hρ (ringBlock 0 L) - regionEntropyOf ρ hρ (ringBlock 0 (L - 1))) -
        (regionEntropyOf ρ hρ (ringBlock 0 (N - L + 1)) -
          regionEntropyOf ρ hρ (ringBlock 0 (N - L))) := by
  rw [stateMutualInformation_ringBlock_compl hinv hρ a hLN,
    stateMutualInformation_ringBlock_compl hinv hρ a (by omega : L - 1 ≤ N),
    show N - (L - 1) = N - L + 1 by omega]
  ring

/-- **The mutual information of a block grows up to half of the ring** (arXiv:0704.3906, after
eq. `Idiff`): `I(L) ≤ I(M)` for `L ≤ M ≤ N / 2`. -/
theorem stateMutualInformation_ringBlock_mono (hinv : IsRingInvariant ρ) (hρ : ρ.PosSemidef)
    (a : ZMod N) {L M : ℕ} (hLM : L ≤ M) (hMN : 2 * M ≤ N) :
    stateMutualInformation ρ hρ.isHermitian (ringBlock a L) (ringBlock a L)ᶜ ≤
      stateMutualInformation ρ hρ.isHermitian (ringBlock a M) (ringBlock a M)ᶜ := by
  induction M, hLM using Nat.le_induction with
  | base => exact le_rfl
  | succ M hM ih =>
    refine (ih (by omega)).trans ?_
    have h := stateMutualInformation_ringBlock_sub hinv hρ.isHermitian a
      (Nat.le_add_left 1 M) (by omega : M + 1 ≤ N)
    rw [Nat.add_sub_cancel] at h
    have h' := slope_antitone hinv hρ (by omega : M ≤ N - (M + 1)) (by have := NeZero.pos N; omega)
    linarith

/-- **Saturation of the mutual information gives equality in strong subadditivity**
(arXiv:0704.3906, after eq. `Idiff`). If `I(L) = I(L - 1)`, all slopes of the block entropy between
`L` and `N - L` are equal, so `S(M) = (S(M - 1) + S(M + 1)) / 2` for `L ≤ M ≤ N - L`. -/
theorem regionEntropyOf_ringBlock_eq_of_saturation (hinv : IsRingInvariant ρ) (hρ : ρ.PosSemidef)
    (a : ZMod N) {L M : ℕ} (hL : 1 ≤ L) (hLM : L ≤ M) (hMN : M ≤ N - L)
    (hI : stateMutualInformation ρ hρ.isHermitian (ringBlock a L) (ringBlock a L)ᶜ =
      stateMutualInformation ρ hρ.isHermitian (ringBlock a (L - 1)) (ringBlock a (L - 1))ᶜ) :
    regionEntropyOf ρ hρ.isHermitian (ringBlock 0 M) =
      (regionEntropyOf ρ hρ.isHermitian (ringBlock 0 (M - 1)) +
        regionEntropyOf ρ hρ.isHermitian (ringBlock 0 (M + 1))) / 2 := by
  have h := stateMutualInformation_ringBlock_sub hinv hρ.isHermitian a hL (by omega : L ≤ N)
  rw [hI, sub_self] at h
  have h1 := slope_antitone hinv hρ (by omega : L - 1 ≤ M - 1) (by omega)
  have h2 := slope_antitone hinv hρ hMN (by omega)
  have h3 := regionEntropyOf_ringBlock_concave hinv hρ (hL.trans hLM) (by omega : M < N)
  rw [Nat.sub_add_cancel hL, Nat.sub_add_cancel (hL.trans hLM)] at h1
  linarith

end ManyBody
