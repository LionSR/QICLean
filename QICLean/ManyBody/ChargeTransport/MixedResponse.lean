/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.MixedControl
public import QICLean.Analysis.Norm.MultilinearDifference

/-!
# Operator perturbation at two fields

Use a seminorm dominating every directional power sum, for
example the optimized fractional root. The coefficient is the
divided difference of the kth power with its continuous value on
the diagonal.
-/

@[expose] public section

open Matrix GaussianFilter Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {S : Finset V}
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T}
  {B : Matrix (Config X) (Config X) ℂ} {m : ℝ} {c : V → ℂ} {k : ℕ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

open Incidence

/-- The mixed operator evaluated at a fixed input, as a multilinear map. -/
noncomputable def mixedResponse (q : V → Op) (k : ℕ) (B : Op) :
    (Fin k → V → ℝ) →ₘₗ[ℝ] Op :=
  ((ContinuousLinearMap.apply ℂ Op B).toLinearMap.restrictScalars ℝ).compMultilinearMap
    (mixedModes q k)

theorem mixedResponse_apply (q : V → Op) (k : ℕ) (B : Op) (f : Fin k → V → ℝ) :
    mixedResponse q k B f = mixedModes q k f B := rfl

theorem mixedResponse_const (q : V → Op) (k : ℕ) (B : Op) (f : V → ℝ) :
    mixedResponse q k B (fun _ ↦ f) =
      (commutatorCLM (chargeMode q fun x ↦ f x) ^ k) B := by
  rw [mixedResponse_apply, mixedModes_const]

namespace IsOnSiteObservable

variable [Fintype ι] {p : Seminorm ℝ (V → ℝ)} {b : V → ℝ}
  (hq : IsOnSiteObservable q) (h : Commute Φ.hamiltonian (regionCharge q Finset.univ))
  (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hm₀ : 0 ≤ m) (hk : 0 < k)
  {z : ι → ℂ} (hu : ∀ f, powerSum T (fun i ↦ ‖Φ.term i - z i • 1‖) k f ≤ p f ^ k)

include hq h hm hm₀ hk hu

theorem norm_mixedResponse_le (f : Fin k → V → ℝ) :
    ‖mixedResponse q k Φ.hamiltonian f‖ ≤ (2 * m) ^ k * ∏ j, p (f j) :=
  hq.norm_mixedModes_le_product hm h hm₀ hk z f (fun _ ↦ apply_nonneg _ _)
    (fun _ ↦ hu _)

/-- The entire operator difference, with no smallness assumption. -/
theorem norm_derivative_sub_le (f g : V → ℝ) :
    ‖(commutatorCLM (chargeMode q fun x ↦ f x) ^ k) Φ.hamiltonian -
      (commutatorCLM (chargeMode q fun x ↦ g x) ^ k) Φ.hamiltonian‖ ≤
      (2 * m) ^ k * p (f - g) * ∑ j ∈ range k, p f ^ j * p g ^ (k - 1 - j) := by
  rw [← mixedResponse_const, ← mixedResponse_const]
  exact (mixedResponse q k Φ.hamiltonian).norm_diagonal_sub_le p
    (hq.norm_mixedResponse_le h hm hm₀ hk hu) f g

theorem norm_derivative_sub_le_of_le {f g : V → ℝ} {R : ℝ}
    (hf : p f ≤ R) (hg : p g ≤ R) :
    ‖(commutatorCLM (chargeMode q fun x ↦ f x) ^ k) Φ.hamiltonian -
      (commutatorCLM (chargeMode q fun x ↦ g x) ^ k) Φ.hamiltonian‖ ≤
      (2 * m) ^ k * p (f - g) * (k * R ^ (k - 1)) := by
  rw [← mixedResponse_const, ← mixedResponse_const]
  exact (mixedResponse q k Φ.hamiltonian).norm_diagonal_sub_le_of_le p (by positivity)
    (apply_nonneg p) (hq.norm_mixedResponse_le h hm hm₀ hk hu) hf hg

omit hu in
/-- Fractional root computed independently for each direction. -/
theorem norm_derivative_sub_le_fractional (hb : ∀ x, 0 ≤ b x)
    (hw : Packing T b (fun i ↦ ‖Φ.term i - z i • 1‖)) (f g : V → ℝ) :
    let a := (fractionalProfile_optimal T hb hk).root
    ‖(commutatorCLM (chargeMode q fun x ↦ f x) ^ k) Φ.hamiltonian -
      (commutatorCLM (chargeMode q fun x ↦ g x) ^ k) Φ.hamiltonian‖ ≤
      (2 * m) ^ k * a (f - g) * ∑ j ∈ range k, a f ^ j * a g ^ (k - 1 - j) := by
  intro a
  exact hq.norm_derivative_sub_le h hm hm₀ hk (z := z) (fun u ↦
    (hw.powerSum_le hk u).trans_eq ((fractionalProfile_optimal T hb hk).root_pow u).symm) f g

end IsOnSiteObservable

end ManyBody
