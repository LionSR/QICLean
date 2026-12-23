/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Replica.Configuration.GoodConfigurationMergeMoment
public import QICLean.Analysis.Real.InformationResetScalar
public import QICLean.Representation.TensorPower.CompatiblePhysicalLabel
public import QICLean.ManyBody.Replica.Configuration.PhysicalSingletonDensity
public import QICLean.Representation.SchurWeyl.IidSchurSignedMoments

/-!
# Conditional sharp moment of the actual good-copy density

The two actual merge moments and the three signed physical singleton
moments are taken in the same good-copy density. Five-factor trace
Hölder retains its component mass exactly once, including zero mass.
Every entropy and one-copy moment hypothesis belongs to the original
physical state. The geometric bound for those one-copy moments remains
an explicit separate input.

Source: September 24, 2026 area-law manuscript, `07-comparators.tex`,
lines 218–238 and 550–560, `comparator:signed-label-moments` and
`comparator:component-inverse`, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

section ReplicaGoodConfigurationSignedMoments

/-!
# Signed physical moments of the actual good-copy density

The three one-copy marginals are the partial traces of the original pure
physical state in its specified singleton coordinates. An explicit
logarithmic surprisal bound on any such marginal gives both signs of the
actual singleton label moment, with precisely the mass of the original
excitation component. No component is normalized or reselected.

Source: September 24, 2026 area-law manuscript, `07-comparators.tex`,
lines 218–238 and 550–560, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

noncomputable section
open TensorPower PermutationRepresentation
open scoped BigOperators Matrix Kronecker ComplexOrder Matrix.Norms.Operator

namespace Matrix

variable (ι : Fin 5 → Type*) [∀ f, Fintype (ι f)] [∀ f, DecidableEq (ι f)]
variable (Ω : ι 0 × (ι 1 × ι 2) → ℂ)

variable (k : ℕ) (B : Finset (Fin k))
variable (u : (Fin k → ι 0 × (ι 1 × ι 2)) ×
  ((Fin k → ι 3) × (Fin k → ι 4)) → ℂ)

local instance goodSignedMoment_decidableEqConfig :
    DecidableEq (Config Bᶜ.card ι) := Fintype.decidablePiFintype

/-- A conditional one-copy surprisal bound gives both signed singleton
moments in the same actual good density. The negative sign has coefficient
`2 K` and its explicit Schur polynomial term. Source:
`07-comparators.tex`, lines 218–238 and 550–560. -/
theorem replicaGoodConfigurationMarginal_exp_signed_singleton_le
    (hΩ : ‖WithLp.toLp 2 Ω‖ = 1) (j : Fin 3) {K r : ℝ}
    (hmoment : ∀ v : ℝ, |v| ≤ r →
      Real.log (Entropy.surprisalMoment
        (posSemidef_physicalSingletonDensity ι Ω j).isHermitian.eigenvalues v) ≤
      v * vonNeumannEntropy (physicalSingletonDensity ι Ω j)
        (posSemidef_physicalSingletonDensity ι Ω j).isHermitian + K * v ^ 2)
    {a : ℝ} (ha : 0 ≤ a) (har : 2 * a ≤ r) (ha1 : 2 * a ≤ 1) :
    let m := Bᶜ.card
    let S := vonNeumannEntropy (physicalSingletonDensity ι Ω j)
      (posSemidef_physicalSingletonDensity ι Ω j).isHermitian
    let w := (replicaExcitationProjection Ω k B ⊗ₖ
      (1 : Matrix ((Fin k → ι 3) × (Fin k → ι 4))
        ((Fin k → ι 3) × (Fin k → ι 4)) ℂ)) *ᵥ u
    let F := labelEntropy (subsystemPerm m ι {j.castAdd 2})
    (replicaGoodConfigurationMarginal ι Ω k B u *
      NormedSpace.exp ((a : ℂ) • F)).trace.re ≤
      ‖WithLp.toLp 2 w‖ ^ 2 * Real.exp (a * ((m : ℝ) * S) + (m : ℝ) * K * a ^ 2) ∧
    (replicaGoodConfigurationMarginal ι Ω k B u *
      NormedSpace.exp (((-a : ℝ) : ℂ) • F)).trace.re ≤
      ‖WithLp.toLp 2 w‖ ^ 2 * Real.exp ((-a) * ((m : ℝ) * S) +
        (2 * (m : ℝ) * K * a ^ 2 +
          ((Fintype.card (ι (j.castAdd 2)) ^ 2 : ℕ) : ℝ) / 2 * Real.log ((m : ℝ) + 1))) := by
  intro m S w F
  have hm := PosSemidef.re_trace_piKronecker_exp_signed_labelEntropy_le
    (posSemidef_physicalSingletonDensity ι Ω j)
      (trace_physicalSingletonDensity ι Ω hΩ j) hmoment m ha har ha1
  constructor
  · rw [trace_replicaGoodConfigurationMarginal_exp_singleton_labelEntropy
      ι Ω hΩ k B u j a]
    simpa only [m, S, w, physicalSingletonDensity, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using
      mul_le_mul_of_nonneg_left hm.1 (sq_nonneg ‖WithLp.toLp 2 w‖)
  · rw [trace_replicaGoodConfigurationMarginal_exp_singleton_labelEntropy
      ι Ω hΩ k B u j (-a)]
    simpa only [m, S, w, physicalSingletonDensity, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using
      mul_le_mul_of_nonneg_left hm.2 (sq_nonneg ‖WithLp.toLp 2 w‖)

end Matrix
end

end ReplicaGoodConfigurationSignedMoments

noncomputable section
open Matrix TensorPower PermutationRepresentation
open scoped BigOperators Kronecker ComplexOrder Matrix.Norms.Operator

namespace Matrix

variable (ι : Fin 5 → Type*) [∀ f, Fintype (ι f)] [∀ f, DecidableEq (ι f)]
variable (Ω : ι 0 × (ι 1 × ι 2) → ℂ) (k : ℕ) (B : Finset (Fin k))
variable (u : (Fin k → ι 0 × (ι 1 × ι 2)) ×
  ((Fin k → ι 3) × (Fin k → ι 4)) → ℂ)

local instance goodSharpMoment_decidableEqConfig :
    DecidableEq (Config Bᶜ.card ι) := Fintype.decidablePiFintype

/-- Five actual component moments yield the sharp good-density bound.
The original simultaneous copy symmetry and original marginal surprisal
bounds are explicit. The component may vanish. No marginal identity or
desired expectation bound is supplied as a premise.
Source: `07-comparators.tex`, lines 218–238 and 550–560. -/
theorem replicaGoodConfigurationMarginal_exp_merge_sub_physical_sharp_le
    (hΩ : ‖WithLp.toLp 2 Ω‖ = 1)
    (hu : ∀ σ : Equiv.Perm (Fin k),
      (permOp (copyPerm (ι 0 × (ι 1 × ι 2)) k) σ ⊗ₖ
        (permOp (copyPerm (ι 3) k) σ ⊗ₖ permOp (copyPerm (ι 4) k) σ)) *ᵥ u = u)
    {K r : ℝ}
    (hmoment : ∀ j : Fin 3, ∀ v : ℝ, |v| ≤ r →
      Real.log (Entropy.surprisalMoment
        (posSemidef_physicalSingletonDensity ι Ω j).isHermitian.eigenvalues v) ≤
      v * vonNeumannEntropy (physicalSingletonDensity ι Ω j)
        (posSemidef_physicalSingletonDensity ι Ω j).isHermitian + K * v ^ 2)
    {a : ℝ} (ha : 0 ≤ a) (har : 10 * a ≤ r) (ha1 : 10 * a ≤ 1) :
    let m := Bᶜ.card
    let F := fun S ↦ labelEntropy (subsystemPerm m ι S)
    let S := fun j ↦ vonNeumannEntropy (physicalSingletonDensity ι Ω j)
      (posSemidef_physicalSingletonDensity ι Ω j).isHermitian
    let d := fun j : Fin 5 ↦ Fintype.card (ι j)
    let Λ := ((((d 0 * d 3) ^ 2 : ℕ) : ℝ) + (((d 2 * d 4) ^ 2 : ℕ) : ℝ) +
      ((d 0 ^ 2 : ℕ) : ℝ) / 2 + ((d 2 ^ 2 : ℕ) : ℝ) / 2) / 5
    let w := (replicaExcitationProjection Ω k B ⊗ₖ
      (1 : Matrix ((Fin k → ι 3) × (Fin k → ι 4))
        ((Fin k → ι 3) × (Fin k → ι 4)) ℂ)) *ᵥ u
    (replicaGoodConfigurationMarginal ι Ω k B u * NormedSpace.exp ((a : ℂ) •
      ((F {0} + F {3} - F {0, 3}) + (F {2} + F {4} - F {2, 4}) -
        physicalMergeDeficit ι m))).trace.re ≤
      ‖WithLp.toLp 2 w‖ ^ 2 * Real.exp
        (-(m : ℝ) * a * (S 0 + S 2 - S 1) + 25 * (m : ℝ) * K * a ^ 2 +
          Λ * Real.log ((m : ℝ) + 1)) := by
  classical
  intro m F S d Λ w
  let ρ := replicaGoodConfigurationMarginal ι Ω k B u
  let DC := F {0} + F {3} - F {0, 3}
  let DR := F {2} + F {4} - F {2, 4}
  let b := 5 * a
  let mass := ‖WithLp.toLp 2 w‖ ^ 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbr : 2 * b ≤ r := by dsimp [b]; linarith
  have hb1 : 2 * b ≤ 1 := by dsimp [b]; linarith
  have hm := replicaGoodConfigurationMarginal_exp_mergeDeficits_le
    ι Ω k B u hΩ hu b (by linarith)
  have hQ := replicaGoodConfigurationMarginal_exp_signed_singleton_le
    ι Ω k B u hΩ 0 (hmoment 0) hb hbr hb1
  have hV := replicaGoodConfigurationMarginal_exp_signed_singleton_le
    ι Ω k B u hΩ 2 (hmoment 2) hb hbr hb1
  have hY := replicaGoodConfigurationMarginal_exp_signed_singleton_le
    ι Ω k B u hΩ 1 (hmoment 1) hb hbr hb1
  let M : Fin 5 → ℝ := ![
    (ρ * NormedSpace.exp ((b : ℂ) • DC)).trace.re,
    (ρ * NormedSpace.exp ((b : ℂ) • DR)).trace.re,
    (ρ * NormedSpace.exp (((-b : ℝ) : ℂ) • F {0})).trace.re,
    (ρ * NormedSpace.exp (((-b : ℝ) : ℂ) • F {2})).trace.re,
    (ρ * NormedSpace.exp ((b : ℂ) • F {1})).trace.re]
  let A : Fin 5 → ℝ := ![
    (((d 0 * d 3) ^ 2 : ℕ) : ℝ) * Real.log ((m : ℝ) + 1),
    (((d 2 * d 4) ^ 2 : ℕ) : ℝ) * Real.log ((m : ℝ) + 1),
    (-b) * ((m : ℝ) * S 0) + (2 * (m : ℝ) * K * b ^ 2 +
      ((d 0 ^ 2 : ℕ) : ℝ) / 2 * Real.log ((m : ℝ) + 1)),
    (-b) * ((m : ℝ) * S 2) + (2 * (m : ℝ) * K * b ^ 2 +
      ((d 2 ^ 2 : ℕ) : ℝ) / 2 * Real.log ((m : ℝ) + 1)),
    b * ((m : ℝ) * S 1) + (m : ℝ) * K * b ^ 2]
  have hpoly (n : ℕ) : (((m + 1) ^ n : ℕ) : ℝ) =
      Real.exp ((n : ℝ) * Real.log ((m : ℝ) + 1)) := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by positivity : 0 < (m : ℝ) + 1)]
    congr 1
    ring
  have hbound (i : Fin 5) : M i ≤ mass * Real.exp (A i) := by
    fin_cases i
    · change (ρ * NormedSpace.exp ((b : ℂ) • DC)).trace.re ≤
        mass * Real.exp ((((d 0 * d 3) ^ 2 : ℕ) : ℝ) * Real.log ((m : ℝ) + 1))
      rw [← hpoly]
      exact hm.1.trans_eq (mul_comm _ mass)
    · change (ρ * NormedSpace.exp ((b : ℂ) • DR)).trace.re ≤
        mass * Real.exp ((((d 2 * d 4) ^ 2 : ℕ) : ℝ) * Real.log ((m : ℝ) + 1))
      rw [← hpoly]
      exact hm.2.trans_eq (mul_comm _ mass)
    · exact hQ.2
    · exact hV.2
    · exact hY.1
  have hρ : ρ.PosSemidef := posSemidef_replicaGoodConfigurationMarginal ι Ω k B u
  have hF (T : Finset (Fin 5)) : (F T).IsHermitian := isHermitian_labelObservable _ _
  have hn (H : Matrix (Config m ι) (Config m ι) ℂ) (hH : H.IsHermitian) (v : ℝ) :
      0 ≤ (ρ * NormedSpace.exp ((v : ℂ) • H)).trace.re :=
    hρ.re_trace_mul_exp_nonneg (hH.smul (show IsSelfAdjoint (v : ℂ) by
      simp [isSelfAdjoint_iff]))
  have hM (i : Fin 5) : 0 ≤ M i := by
    fin_cases i
    · exact hn DC (((hF {0}).add (hF {3})).sub (hF {0, 3})) b
    · exact hn DR (((hF {2}).add (hF {4})).sub (hF {2, 4})) b
    · exact hn (F {0}) (hF {0}) (-b)
    · exact hn (F {2}) (hF {2}) (-b)
    · exact hn (F {1}) (hF {1}) b
  have hholder := re_trace_mul_exp_mergeDeficits_sub_physicalMergeDeficit_le ι m hρ a
  have hprod := Real.prod_five_rpow_le_common_exp M A (sq_nonneg ‖WithLp.toLp 2 w‖) hM hbound
  have hfirst : (ρ * NormedSpace.exp ((a : ℂ) •
      (DC + DR - physicalMergeDeficit ι m))).trace.re ≤
        ∏ i, M i ^ (1 / 5 : ℝ) := by
    simpa [M, b, DC, DR, Fin.prod_univ_succ, neg_mul, mul_assoc] using hholder
  calc
    _ ≤ mass * Real.exp ((∑ i, A i) / 5) := hfirst.trans hprod
    _ = _ := by
      congr 1
      congr 1
      simp only [A, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.sum_univ_zero, add_zero, b, Λ]
      ring

end Matrix
