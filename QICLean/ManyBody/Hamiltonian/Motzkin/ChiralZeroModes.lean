/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.ChiralChain
public import QICLean.ManyBody.Hamiltonian.Motzkin.ZeroModes
public import QICLean.ManyBody.Dynamics.InteractionOperations
public import Mathlib.LinearAlgebra.Matrix.Permutation
import QICLean.ManyBody.Hamiltonian.Motzkin.Entropy

/-!
# Extensively entangled zero modes with inversion and chiral symmetry

Karle, Serbyn and Michailidis, arXiv:2102.13633, obtain exponentially large nullspaces from two
symmetries: a spatial inversion that commutes with the Hamiltonian and an operator, a product of
one-site operators, that anticommutes with it. The conjecture of their introduction fails also for
local Hamiltonians with both symmetries. The counterexample is the signed Motzkin chain
`Motzkin.signedChain`, written on the right half of the chain in a reflected basis, so that its
inversion symmetry is the plain reversal `v ↦ 2 n - 1 - v` of the sites. The chiral operator is a
permutation of the basis at each site, the same on all sites of the left half and the same on all
sites of the right half.

**What is not refuted.** The conjecture for generic local Hamiltonians, in the discussion section of
the paper, is untouched: the couplings here are chosen. The couplings also depend on the position,
the chiral operator differs between the two halves, and the site basis has `40` elements. The
product of the inversion and the chiral operator has trace zero here, so the counting argument of
the paper gives no lower bound for this nullspace; its dimension comes from the free qubits.

## Main definitions

* `ManyBody.SymmetricAreaLawZeroModeConjecture` — the conjecture for nearest-neighbour
  Hamiltonians on chains of even length with the two symmetries.
* `Motzkin.symmetricChain` — the counterexample.

## Main results

* `Motzkin.exists_symmetricChain` — the properties of the counterexample.
* `ManyBody.not_symmetricAreaLawZeroModeConjecture` — the refutation.

## References

* V. Karle, M. Serbyn and A. A. Michailidis, arXiv:2102.13633, introduction and Section
  "Exponentially degenerate nullspace".
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- The permutation of the configurations that acts by the permutation `p v` at the site `v`. -/
def onSitePerm {V A : Type*} (p : V → Equiv.Perm A) : Equiv.Perm (Config fun _ : V ↦ A) :=
  Equiv.piCongrRight p

/-- The reversal of the sites of a chain, as a permutation of the configurations. -/
def reversal (L : ℕ) (A : Type*) : Equiv.Perm (Config fun _ : Fin L ↦ A) :=
  Equiv.arrowCongr Fin.revPerm (Equiv.refl A)

/-- **The conjecture under the symmetries of its source**, on chains of `2 n` sites with
nearest-neighbour terms. The hypotheses are those of `ManyBody.AreaLawZeroModeConjecture`, together
with the invariance of each Hamiltonian under the reversal of the sites and a product of involutive
basis permutations of the sites that anticommutes with it. The spectrum of each Hamiltonian is then
symmetric about zero. arXiv:2102.13633, introduction and Section "Exponentially degenerate
nullspace", where the chiral operator is a product of Pauli matrices. -/
def SymmetricAreaLawZeroModeConjecture : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A]
    (Φ : ∀ n : ℕ, Interaction (fun _ : Fin (n + n) ↦ A)
      (fun j : Fin (n + n - 1) ↦ interval (n + n) j.val (j.val + 2))) (J c : ℝ), 0 < c →
    (∀ n j, ((Φ n).term j).IsHermitian) → (∀ n j, ‖(Φ n).term j‖ ≤ J) →
    (∀ n : ℕ, (2 : ℝ) ^ (c * (n + n : ℕ)) ≤
      Module.finrank ℂ (groundSpace (Φ n).hamiltonian 0)) →
    (∀ n, Commute ((reversal (n + n) A).permMatrix ℂ) (Φ n).hamiltonian) →
    (∀ n, ∃ p : Fin (n + n) → Equiv.Perm A, (∀ v, p v * p v = 1) ∧
      (onSitePerm p).permMatrix ℂ * (Φ n).hamiltonian =
        -((Φ n).hamiltonian * (onSitePerm p).permMatrix ℂ)) →
    ∃ C : ℝ, ∀ n : ℕ, ∃ Ψ ∈ groundSpace (Φ n).hamiltonian 0,
      ‖Ψ‖ = 1 ∧ regionEntropy Ψ (interval (n + n) 0 n) ≤ C

end ManyBody

namespace Motzkin

/-- A permutation of the basis whose matrix entries are preserved commutes with the matrix. -/
private theorem commute_permMatrix {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ}
    {p : Equiv.Perm m} (h : ∀ σ τ, H (p σ) (p τ) = H σ τ) : Commute (p.permMatrix ℂ) H := by
  ext σ τ
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    submatrix_apply, submatrix_apply]
  exact (congrArg (H (p σ)) (p.apply_symm_apply τ)).symm.trans (h σ (p.symm τ))

/-- A permutation of the basis that reverses the matrix entries anticommutes with the matrix. -/
private theorem permMatrix_mul_eq_neg {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ}
    {p : Equiv.Perm m} (h : ∀ σ τ, H (p σ) (p τ) = -H σ τ) :
    p.permMatrix ℂ * H = -(H * p.permMatrix ℂ) := by
  ext σ τ
  rw [Matrix.neg_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, submatrix_apply]
  exact (congrArg (H (p σ)) (p.apply_symm_apply τ)).symm.trans (h σ (p.symm τ))

/-- The action of the reflection on the basis of a site. -/
def reflectSite : Equiv.Perm (Letter × Label) where
  toFun a := (a.1.flip, a.2.reflect)
  invFun a := (a.1.flip, a.2.reflect)
  left_inv a := by simp [Label.reflect_reflect]
  right_inv a := by simp [Label.reflect_reflect]

/-- The flip of the sign on the basis of a site. -/
def flipSite : Equiv.Perm (Letter × Label) where
  toFun a := (a.1, a.2.flip)
  invFun a := (a.1, a.2.flip)
  left_inv a := by simp [Label.flip_flip]
  right_inv a := by simp [Label.flip_flip]

theorem reflectSite_reflectSite (a : Letter × Label) : reflectSite (reflectSite a) = a :=
  reflectSite.left_inv a

/-- The change of basis: the identity on the left half and the reflection on the right half. -/
def halfReflect {n : ℕ} (v : Fin (n + n)) : Equiv.Perm (Letter × Label) :=
  if v.val < n then 1 else reflectSite

theorem halfReflect_symm {n : ℕ} (v : Fin (n + n)) : (halfReflect v).symm = halfReflect v := by
  unfold halfReflect
  split_ifs <;> rfl

theorem reflectSite_halfReflect_rev {n : ℕ} (v : Fin (n + n)) (a : Letter × Label) :
    reflectSite (halfReflect v.rev a) = halfReflect v a := by
  have := v.isLt
  unfold halfReflect
  rw [Fin.val_rev]
  split_ifs
  · omega
  · rfl
  · exact reflectSite_reflectSite a
  · omega

/-- **The symmetric chain**: the signed Motzkin chain in the reflected basis on the right half. -/
noncomputable def symmetricChain (n : ℕ) (t : ℝ) :
    Interaction (fun _ : Fin (n + n) ↦ Letter × Label)
      (fun j : Fin (n + n - 1) ↦ interval (n + n) j.val (j.val + 2)) :=
  (signedChain n t).relabel (Equiv.refl _) halfReflect _ fun _ _ ↦ Iff.rfl

variable {n : ℕ}

theorem hamiltonian_symmetricChain (t : ℝ) : (symmetricChain n t).hamiltonian =
    reindex (siteConfigurationEquiv (X := fun _ : Fin (n + n) ↦ Letter × Label)
        (X' := fun _ : Fin (n + n) ↦ Letter × Label) (Equiv.refl _) halfReflect)
      (siteConfigurationEquiv (X := fun _ : Fin (n + n) ↦ Letter × Label)
        (X' := fun _ : Fin (n + n) ↦ Letter × Label) (Equiv.refl _) halfReflect)
      (signedChain n t).hamiltonian :=
  Interaction.hamiltonian_relabel _ _ _ _ _

theorem symmetricChain_apply (t : ℝ) (σ τ : Fin (n + n) → Letter × Label) :
    (symmetricChain n t).hamiltonian σ τ =
      (signedChain n t).hamiltonian (fun v ↦ halfReflect v (σ v)) fun v ↦ halfReflect v (τ v) := by
  have h (σ : Fin (n + n) → Letter × Label) : (siteConfigurationEquiv
      (X := fun _ : Fin (n + n) ↦ Letter × Label) (X' := fun _ : Fin (n + n) ↦ Letter × Label)
      (Equiv.refl _) halfReflect).symm σ = fun v ↦ halfReflect v (σ v) := by
    funext v
    rw [siteConfigurationEquiv_symm_apply, halfReflect_symm]
    rfl
  rw [hamiltonian_symmetricChain, reindex_apply, submatrix_apply, h, h]

/-- The change of basis carries the zero modes of the signed chain to those of the symmetric
chain. -/
theorem groundSpace_symmetricChain (t : ℝ) :
    groundSpace (symmetricChain n t).hamiltonian 0 =
      (groundSpace (signedChain n t).hamiltonian 0).map
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (siteConfigurationEquiv
          (X := fun _ : Fin (n + n) ↦ Letter × Label)
          (X' := fun _ : Fin (n + n) ↦ Letter × Label) (Equiv.refl _) halfReflect)).toLinearEquiv :
          EuclideanSpace ℂ (Fin (n + n) → Letter × Label) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (n + n) → Letter × Label)) := by
  rw [hamiltonian_symmetricChain]
  exact groundSpace_reindex _ _ _

/-- The Hamiltonian of the symmetric chain commutes with the reversal of the sites. -/
theorem commute_reversal_symmetricChain (t : ℝ) :
    Commute ((reversal (n + n) (Letter × Label)).permMatrix ℂ)
      (symmetricChain n t).hamiltonian := by
  refine commute_permMatrix fun σ τ ↦ ?_
  have hv (σ : Fin (n + n) → Letter × Label) : (fun v : Fin (n + n) ↦
      reflectSite (halfReflect v.rev (reversal (n + n) (Letter × Label) σ v.rev))) =
        fun v ↦ halfReflect v (σ v) := by
    funext v
    rw [reflectSite_halfReflect_rev]
    exact congrArg (fun u ↦ halfReflect v (σ u)) (Fin.rev_rev v)
  rw [symmetricChain_apply, symmetricChain_apply, ← signedChain_apply_reflect]
  exact congrArg₂ (signedChain n t).hamiltonian (hv σ) (hv τ)

/-- The chiral symmetry in the basis of the symmetric chain. -/
def chiralSite (v : Fin (n + n)) : Equiv.Perm (Letter × Label) :=
  halfReflect v * flipSite * halfReflect v

theorem halfReflect_mul_self (v : Fin (n + n)) : halfReflect v * halfReflect v = 1 := by
  unfold halfReflect
  split_ifs
  · rfl
  · exact Equiv.ext reflectSite_reflectSite

theorem chiralSite_mul_self (v : Fin (n + n)) : chiralSite v * chiralSite v = 1 := by
  have hf : flipSite * flipSite = 1 := Equiv.ext flipSite.left_inv
  calc _ = halfReflect v * flipSite * (halfReflect v * halfReflect v) * flipSite *
        halfReflect v := by simp only [chiralSite, mul_assoc]
    _ = halfReflect v * (flipSite * flipSite) * halfReflect v := by
        rw [halfReflect_mul_self, mul_one, mul_assoc (halfReflect v)]
    _ = 1 := by rw [hf, mul_one, halfReflect_mul_self]

/-- A product of basis permutations at the sites anticommutes with the Hamiltonian of the symmetric
chain. -/
theorem chiral_symmetricChain (t : ℝ) :
    (onSitePerm chiralSite).permMatrix ℂ * (symmetricChain n t).hamiltonian =
      -((symmetricChain n t).hamiltonian * (onSitePerm chiralSite).permMatrix ℂ) := by
  refine permMatrix_mul_eq_neg fun σ τ ↦ ?_
  have h (σ : Fin (n + n) → Letter × Label) (v : Fin (n + n)) :
      halfReflect v (onSitePerm chiralSite σ v) = flipSite (halfReflect v (σ v)) := by
    change (halfReflect v * chiralSite v) (σ v) = _
    rw [chiralSite, ← mul_assoc, ← mul_assoc, halfReflect_mul_self, one_mul]
    rfl
  rw [symmetricChain_apply, symmetricChain_apply, ← signedChain_apply_flip]
  simp only [h]
  rfl

/-- The labels with all tags equal to `(+, 0)` and arbitrary free qubits: a function of the qubits
extended by zero. -/
private def extendQubits (N : ℕ) : ((Fin N → Bool) → ℂ) →ₗ[ℂ] ((Fin N → Label) → ℂ) where
  toFun φ e := if ∀ v, (e v).1 = (true, false) then φ fun v ↦ (e v).2 else 0
  map_add' φ φ' := by ext e; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' z φ := by ext e; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

private theorem extendQubits_injective (N : ℕ) : Function.Injective (extendQubits N) := by
  intro φ φ' h
  funext q
  simpa [extendQubits] using congrFun h fun v ↦ ((true, false), q v)

/-- The nullspace of the signed chain on `N = 2 n` sites has dimension at least `2 ^ N`. -/
theorem two_pow_le_finrank_signedChain (n : ℕ) (t : ℝ) :
    2 ^ (n + n) ≤ Module.finrank ℂ (groundSpace (signedChain n t).hamiltonian 0) := by
  have hmem (φ) : ampVector (n + n) Label (extendQubits (n + n) φ) ∈
      groundSpace (signedChain n t).hamiltonian 0 := by
    refine ampVector_mem_groundSpace fun e he ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 : ∀ v, (e v).1 = (true, false) := by
      by_contra h
      exact he (ite_eq_right h)
    rw [coupling, h1, h1, coup_self, Int.cast_zero, zero_mul]
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := ((ampVector (n + n) Label).comp (extendQubits (n + n))).codRestrict
      (groundSpace (signedChain n t).hamiltonian 0) hmem)
    fun φ φ' h ↦ extendQubits_injective _ (ampVector_injective _ (congrArg Subtype.val h))
  simpa using h

/-- **Extensively entangled zero modes with inversion and chiral symmetry.** There are a number
`J` and parameters `t n` such that the symmetric chains on `2 n` sites, with nearest-neighbour
Hermitian terms of norm at most `J`, commute with the reversal of the sites, anticommute with a
product of involutive basis permutations of the sites, have nullspaces of dimension at least
`2 ^ (2 n)`, and for `n ≥ 1` every normalized zero mode has half-chain entropy at least `n log 2`.
This refutes the statement for all local Hamiltonians in the introduction of arXiv:2102.13633
under the symmetries used there, and not the statement for generic local Hamiltonians. -/
theorem exists_symmetricChain : ∃ (J : ℝ) (t : ℕ → ℝ), ∀ n,
    (∀ j, ((symmetricChain n (t n)).term j).IsHermitian) ∧
    (∀ j, ‖(symmetricChain n (t n)).term j‖ ≤ J) ∧
    Commute ((reversal (n + n) (Letter × Label)).permMatrix ℂ)
      (symmetricChain n (t n)).hamiltonian ∧
    (∃ p : Fin (n + n) → Equiv.Perm (Letter × Label), (∀ v, p v * p v = 1) ∧
      (onSitePerm p).permMatrix ℂ * (symmetricChain n (t n)).hamiltonian =
        -((symmetricChain n (t n)).hamiltonian * (onSitePerm p).permMatrix ℂ)) ∧
    2 ^ (n + n) ≤ Module.finrank ℂ (groundSpace (symmetricChain n (t n)).hamiltonian 0) ∧
    (1 ≤ n → ∀ Ψ ∈ groundSpace (symmetricChain n (t n)).hamiltonian 0, ‖Ψ‖ = 1 →
      n * Real.log 2 ≤ regionEntropy Ψ (interval (n + n) 0 n)) := by
  obtain ⟨J, hJ⟩ := exists_norm_dressed_term_le commonSign
  choose t h0 h1 hzero using exists_signedChain_zeroMode
  refine ⟨J, t, fun n ↦ ⟨fun j ↦ ?_, fun j ↦ ?_, commute_reversal_symmetricChain _,
    ⟨chiralSite, chiralSite_mul_self, chiral_symmetricChain _⟩, ?_, fun hn Ψ hΨ hnorm ↦ ?_⟩⟩
  · exact Interaction.isHermitian_relabel_term _ _ _ _ (isHermitian_dressed_term j)
  · exact (Interaction.norm_relabel_term _ _ _ _ _ _).trans_le
      (hJ _ _ (fun j a b ↦ abs_coupling_le (h0 n).le (h1 n).le j a b) j)
  · refine (two_pow_le_finrank_signedChain n (t n)).trans (le_of_eq ?_)
    rw [groundSpace_symmetricChain]
    exact (LinearEquiv.finrank_map_eq _ _).symm
  · rw [groundSpace_symmetricChain] at hΨ
    obtain ⟨Ψ₀, hΨ₀, rfl⟩ := hΨ
    have hrel : regionEntropy (relabelVector (X := fun _ : Fin (n + n) ↦ Letter × Label)
        (X' := fun _ : Fin (n + n) ↦ Letter × Label) (Equiv.refl _) halfReflect Ψ₀)
        (interval (n + n) 0 n) = regionEntropy Ψ₀ (interval (n + n) 0 n) :=
      regionEntropy_relabel _ _ _ (fun _ ↦ Iff.rfl) _ _
    refine le_of_le_of_eq ?_ hrel.symm
    have hnorm₀ : ‖Ψ₀‖ = 1 := (LinearIsometryEquiv.norm_map _ _).symm.trans hnorm
    have hker : (signedChain n (t n)).hamiltonian *ᵥ WithLp.ofLp Ψ₀ = 0 := by
      have h2 := mem_groundSpace_iff_mulVec.mp hΨ₀
      rwa [Complex.ofReal_zero, zero_smul] at h2
    exact mul_log_two_le_regionEntropy n hnorm₀ _ (hzero n hn _ hker)

end Motzkin

/-- **The conjecture fails under the symmetries of its source.** Inversion symmetry and a chiral
symmetry do not force a zero mode with bounded half-chain entropy in an exponentially degenerate
nullspace. The statement for generic local Hamiltonians in the discussion section of
arXiv:2102.13633 is not refuted. -/
theorem ManyBody.not_symmetricAreaLawZeroModeConjecture :
    ¬ SymmetricAreaLawZeroModeConjecture := by
  intro h
  obtain ⟨J, t, hJ⟩ := Motzkin.exists_symmetricChain
  obtain ⟨C, hC⟩ := h (Motzkin.Letter × Motzkin.Label)
    (fun n ↦ Motzkin.symmetricChain n (t n)) J 1 one_pos
    (fun n ↦ (hJ n).1) (fun n ↦ (hJ n).2.1) (fun n ↦ by
      rw [one_mul, Real.rpow_natCast]; exact_mod_cast (hJ n).2.2.2.2.1)
    (fun n ↦ (hJ n).2.2.1) fun n ↦ (hJ n).2.2.2.1
  obtain ⟨n, hn⟩ := exists_nat_gt (C / Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Ψ, hΨ, hnorm, hS⟩ := hC (n + 1)
  have h1 := (hJ (n + 1)).2.2.2.2.2 (by omega) Ψ hΨ hnorm
  rw [div_lt_iff₀ hlog] at hn
  push_cast at h1
  nlinarith
