/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.Chain
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Sites.RegionState
import QICLean.ManyBody.Hamiltonian.Motzkin.Entropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A local Hamiltonian with an exponentially large nullspace and no weakly entangled zero mode

Karle, Serbyn and Michailidis, arXiv:2102.13633, introduction: "we conjecture that all local
Hamiltonians with an exponentially degenerate nullspace feature a zero mode with area-law scaling
of entanglement entropy". This file refutes the statement for all local Hamiltonians. The
counterexample is the area-weighted two-coloured Motzkin chain with one free qubit added to every
site. Its terms act on two neighbouring sites and are bounded uniformly in the length; its
nullspace on `N` sites has dimension at least `2 ^ N`; and on `2 n` sites every normalized zero
mode has half-chain entropy at least `n log 2`, a volume law.

**What is not refuted.** The discussion section of the paper has the weaker form "We conjecture the
existence of LEZM with area-law entanglement for generic local Hamiltonians with exponentially
degenerate nullspace". The Hamiltonian here is a special one, so this form is untouched. The
Hamiltonian is moreover positive semidefinite, so it has no spectrum symmetric about zero, which is
the mechanism of the paper for the nullspace; a counterexample with a chiral operator and with
inversion symmetry is in `QICLean.ManyBody.Hamiltonian.Motzkin.ChiralZeroModes`.

## Main definitions

* `ManyBody.AreaLawZeroModeConjecture` — the conjecture for all families of nearest-neighbour
  Hamiltonians on open chains.
* `Motzkin.freeQubitChain` — the counterexample.

## Main results

* `Motzkin.exists_extensive_zeroModes` — the properties of the counterexample.
* `ManyBody.not_areaLawZeroModeConjecture` — the refutation.

## References

* V. Karle, M. Serbyn and A. A. Michailidis, *Area-law entangled eigenstates from nullspaces of
  local Hamiltonians*, arXiv:2102.13633, introduction and discussion.
* Z. Zhang, A. Ahmadain and I. Klich, arXiv:1606.07795: the Motzkin chain with extensive entropy.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- **The conjecture for all local Hamiltonians**, on open chains with nearest-neighbour terms.
For every finite basis `A` of a site and every family of Hermitian nearest-neighbour interactions,
one on each chain of `L` sites, with terms bounded by a common `J` and nullspaces of dimension at
least `2 ^ (c L)` for some `c > 0`, there is a constant `C` such that each chain has a normalized
zero mode with half-chain entropy at most `C`. arXiv:2102.13633, introduction. Restricting the
range to nearest neighbours weakens the conjecture, so its negation here is the stronger
statement. `ManyBody.groundSpace H 0` is the eigenspace of `H` at zero. -/
def AreaLawZeroModeConjecture : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A]
    (Φ : ∀ L : ℕ, Interaction (fun _ : Fin L ↦ A)
      (fun j : Fin (L - 1) ↦ interval L j.val (j.val + 2))) (J c : ℝ), 0 < c →
    (∀ L j, ((Φ L).term j).IsHermitian) → (∀ L j, ‖(Φ L).term j‖ ≤ J) →
    (∀ L : ℕ, (2 : ℝ) ^ (c * L) ≤ Module.finrank ℂ (groundSpace (Φ L).hamiltonian 0)) →
    ∃ C : ℝ, ∀ L : ℕ, ∃ Ψ ∈ groundSpace (Φ L).hamiltonian 0,
      ‖Ψ‖ = 1 ∧ regionEntropy Ψ (interval L 0 (L / 2)) ≤ C

end ManyBody

namespace Motzkin

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The vectors whose coefficients are the area-weighted Motzkin amplitude of the letters times a
function of the labels, as a linear function of the latter. -/
noncomputable def ampVector (N : ℕ) (E : Type*) [Fintype E] :
    ((Fin N → E) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Config fun _ : Fin N ↦ Letter × E) where
  toFun φ := WithLp.toLp 2 fun σ ↦ amp [] (List.ofFn fun v ↦ (σ v).1) * φ fun v ↦ (σ v).2
  map_add' φ φ' := by ext σ; simp [mul_add]
  map_smul' z φ := by ext σ; simp [mul_left_comm]

omit [DecidableEq E] in
theorem ampVector_apply {N : ℕ} (φ : (Fin N → E) → ℂ) (w : Fin N → Letter) (e : Fin N → E) :
    ampVector N E φ (fun v ↦ (w v, e v)) = amp [] (List.ofFn w) * φ e :=
  rfl

omit [DecidableEq E] in
theorem ampVector_injective (N : ℕ) : Function.Injective (ampVector N E) := by
  intro φ φ' h
  funext e
  have h1 := congrArg (fun Ψ : EuclideanSpace ℂ (Config fun _ : Fin N ↦ Letter × E) ↦
    Ψ fun v ↦ (Letter.flat, e v)) h
  simpa [ampVector_apply (w := fun _ ↦ Letter.flat), List.ofFn_const, amp_replicate_flat] using h1

variable {N : ℕ} {sgn : E → E → ℝ} {β : Fin (N - 1) → E → E → ℝ}

/-- A Motzkin amplitude times a function of the labels is a zero mode as soon as the function is
supported on labels with vanishing coupling energy. -/
theorem ampVector_mem_groundSpace {φ : (Fin N → E) → ℂ}
    (hφ : ∀ e, φ e ≠ 0 → ∑ j, β j (e (bondEmb N j 0)) (e (bondEmb N j 1)) = 0) :
    ampVector N E φ ∈ groundSpace (dressed N sgn β).hamiltonian 0 := by
  rw [mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul]
  funext σ
  have h := hamiltonian_dressed_mulVec (sgn := sgn) (β := β) (WithLp.ofLp (ampVector N E φ))
    (fun v ↦ (σ v).1) fun v ↦ (σ v).2
  have hs : slice (WithLp.ofLp (ampVector N E φ)) (fun v ↦ (σ v).2) =
      fun w ↦ φ (fun v ↦ (σ v).2) * amp [] (List.ofFn w) :=
    funext fun w ↦ (ampVector_apply φ w _).trans (mul_comm _ _)
  refine h.trans ?_
  rw [hs, sum_mulVec, Finset.sum_eq_zero fun j _ ↦ by
    rw [smul_mulVec, wordTerm_mulVec_amp, smul_zero]]
  by_cases h0 : φ (fun v ↦ (σ v).2) = 0
  · simp [h0]
  · simp [hφ _ h0]

/-- **The Motzkin chain with a free qubit at every site**: each site has a letter of a
two-coloured Motzkin word and a qubit on which the Hamiltonian acts trivially. -/
noncomputable def freeQubitChain (N : ℕ) : Interaction (fun _ : Fin N ↦ Letter × Bool)
    (fun j : Fin (N - 1) ↦ interval N j.val (j.val + 2)) :=
  dressed N (fun _ _ ↦ 1) fun _ _ _ ↦ 0

/-- Every zero mode of the chain is the Motzkin state times a state of the free qubits. -/
theorem freeQubitChain_zeroMode (hN : 2 ≤ N)
    {Ψ : EuclideanSpace ℂ (Config fun _ : Fin N ↦ Letter × Bool)}
    (hΨ : Ψ ∈ groundSpace (freeQubitChain N).hamiltonian 0) (w : Fin N → Letter)
    (e : Fin N → Bool) :
    Ψ (fun v ↦ (w v, e v)) = amp [] (List.ofFn w) * Ψ fun v ↦ (Letter.flat, e v) := by
  rw [mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul] at hΨ
  have h : (∑ j, wordTerm N j) *ᵥ slice (WithLp.ofLp Ψ) e = 0 := by
    funext w
    have h1 := hamiltonian_dressed_mulVec (sgn := fun _ _ : Bool ↦ 1) (β := fun _ _ _ ↦ 0)
      (WithLp.ofLp Ψ) w e
    rw [show (dressed N (fun _ _ : Bool ↦ 1) fun _ _ _ ↦ 0).hamiltonian =
      (freeQubitChain N).hamiltonian from rfl, hΨ] at h1
    simpa using h1.symm
  exact ((wordHamiltonian_mulVec_eq_zero_iff hN _).mp h w).trans (mul_comm _ _)

/-- **A nullspace of dimension `2 ^ N` without weakly entangled vectors.** There are a finite
basis for a site, a number `J` and nearest-neighbour interactions on the open chains with Hermitian
terms of norm at most `J`, such that the nullspace on `N` sites has dimension at least `2 ^ N` and
every normalized vector in the nullspace on `2 n` sites, `n ≥ 1`, has half-chain entropy at least
`n log 2`. This refutes the statement for all local Hamiltonians in the introduction of
arXiv:2102.13633. It does not refute the statement for generic local Hamiltonians in the discussion
section, and the Hamiltonian does not have the symmetries that produce the nullspace there. -/
theorem exists_extensive_zeroModes :
    ∃ J : ℝ, ∀ N, (∀ j, ((freeQubitChain N).term j).IsHermitian) ∧
      (∀ j, ‖(freeQubitChain N).term j‖ ≤ J) ∧
      2 ^ N ≤ Module.finrank ℂ (groundSpace (freeQubitChain N).hamiltonian 0) ∧
      ∀ n, 1 ≤ n → ∀ Ψ ∈ groundSpace (freeQubitChain (n + n)).hamiltonian 0, ‖Ψ‖ = 1 →
        n * Real.log 2 ≤ regionEntropy Ψ (interval (n + n) 0 n) := by
  obtain ⟨J, hJ⟩ := exists_norm_dressed_term_le (fun _ _ : Bool ↦ (1 : ℝ))
  refine ⟨J, fun N ↦ ⟨fun j ↦ isHermitian_dressed_term j,
    hJ N _ fun _ _ _ ↦ by simp, ?_, fun n hn Ψ hΨ hnorm ↦ ?_⟩⟩
  · have h := LinearMap.finrank_le_finrank_of_injective
      (f := (ampVector N Bool).codRestrict (groundSpace (freeQubitChain N).hamiltonian 0)
        fun φ ↦ ampVector_mem_groundSpace fun _ _ ↦ by simp)
      fun φ φ' h ↦ ampVector_injective N (congrArg Subtype.val h)
    simpa using h
  · exact mul_log_two_le_regionEntropy n hnorm _ fun w e ↦
      freeQubitChain_zeroMode (by omega) hΨ w e

end Motzkin

/-- **The conjecture fails for all local Hamiltonians.** Not every local Hamiltonian with an
exponentially degenerate nullspace has zero modes with bounded half-chain entropy. This is the
statement in the introduction of arXiv:2102.13633; the statement for generic local Hamiltonians in
its discussion section is not refuted. -/
theorem ManyBody.not_areaLawZeroModeConjecture : ¬ AreaLawZeroModeConjecture := by
  intro h
  obtain ⟨J, hJ⟩ := Motzkin.exists_extensive_zeroModes
  obtain ⟨C, hC⟩ := h (Motzkin.Letter × Bool) Motzkin.freeQubitChain J 1 one_pos
    (fun L ↦ (hJ L).1) (fun L ↦ (hJ L).2.1) fun L ↦ by
      rw [one_mul, Real.rpow_natCast]; exact_mod_cast (hJ L).2.2.1
  obtain ⟨n, hn⟩ := exists_nat_gt (C / Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Ψ, hΨ, hnorm, hS⟩ := hC ((n + 1) + (n + 1))
  rw [show ((n + 1) + (n + 1)) / 2 = n + 1 by omega] at hS
  have h1 := (hJ 0).2.2.2 (n + 1) (by omega) Ψ hΨ hnorm
  rw [div_lt_iff₀ hlog] at hn
  push_cast at h1
  nlinarith
