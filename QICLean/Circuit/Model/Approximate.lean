/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QICLean.Circuit.Model.Protocol
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Channel.Dilation.Stinespring
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Approximate and asymptotic conversions

A matrix `ρ` is converted into `σ` in depth `T` with error `ε` when a protocol of depth at most
`T` maps `ρ` to within trace norm `ε` of `σ`. A protocol contracts the trace norm of every
matrix, so composing two such conversions adds their depths and their errors. For families
indexed by a size `N`, on a family of geometries, a conversion is asymptotic when its errors tend
to `0` at depths eventually bounded by `C (1 + log (N + 1))^k`; conversion in both directions
is an equivalence relation.

**Scope restriction (enlarged sites, no classical feedforward):** the protocols are those of
`QuantumCircuit.IsProtocol`: unbranched circuits of trace-preserving plain gates, whose onsite
families may enlarge the local bases, with every layer of cells of positive cost counted once
whatever the size of the bases, and with no classical feedforward. The source's intersite gates
act on fixed physical qudits and its protocols allow classical communication. On the ring, with
bases bounded independently of the size, equivalence here implies equivalence in the source's sense
after an encoding into a fixed number of wires per site
(`IsBoundedPhaseEquivalent.exists_portRing_isQCccPhaseEquivalent`); without a bound it is not
(`not_isQCccAsymptoticConversion_portRing_bellState_unbounded`). Documented in
`docs/paper-gaps/psc21_local_channel_phase_scope.tex`.

## Main definitions

* `QuantumCircuit.IsApproxConversionBy` — generic approximate conversion by any channel class `P`.
* `QuantumCircuit.IsPolylogAsymptoticBy` — generic polylogarithmic-depth asymptotic conversion.
* `QuantumCircuit.IsApproxConversion` — conversion in depth `T` with trace-norm error `ε`.
* `QuantumCircuit.IsBoundedApproxConversion` — `B`-bounded conversion in depth `T` with error `ε`.
* `QuantumCircuit.IsAsymptoticConversion` — vanishing error at polylogarithmic depth.
* `QuantumCircuit.IsBoundedAsymptoticConversion` — uniform-`B` asymptotic conversion (`B`
  quantified strictly before the system size `N`).
* `QuantumCircuit.IsPhaseEquivalent`, `QuantumCircuit.IsBoundedPhaseEquivalent` — asymptotic
  conversion in both directions (unbounded and uniformly `B`-bounded).

## Main results

* `QuantumCircuit.IsProtocol.traceNorm_map_le` — a protocol contracts the trace norm.
* `QuantumCircuit.IsApproxConversion.trans` — composition adds depths and errors.
* `QuantumCircuit.isApproxConversion_zero_iff` — conversion with error `0` is exact.
* `QuantumCircuit.IsApproxConversion.norm_trace_mul_mul_sub_le` — correlations between regions
  with disjoint light cones factorize up to `ε ‖A‖ ‖B‖ (1 + 2‖⊗ₛ σ₀ s‖₁ + ε)`.
* `QuantumCircuit.IsAsymptoticConversion.trans`, `QuantumCircuit.isPhaseEquivalent_equivalence`.

The declarations restate `TNLean/Circuit/Channel/ApproximateConversion.lean` and
`TNLean/Circuit/Channel/AsymptoticConversion.lean` at commit
`75fc22288234ef66239cb4c2fa0b22914cfa5c6b` (Apache-2.0). The changes: the protocols are those of
any geometry instead of a chain, and the families those of any family of geometries; the trace
norm is `traceNorm` on the configurations instead of `chainTraceNorm`; the contraction
of the trace norm holds for every input, so composition and the equivalence need no Hermitian
inputs.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, paragraph "Phases of matter".
-/

@[expose] public section

open Matrix Filter Topology ManyBody
open scoped Matrix.Norms.L2Operator

namespace QuantumCircuit

variable {S : Type} [Fintype S] [DecidableEq S]

/-- Generic approximate conversion: some channel `Φ` in class `P` sends `ρ` within trace norm `ε`
of `σ`. -/
def IsApproxConversionBy {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (P : (Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) → Prop)
    (ε : ℝ) (ρ : Matrix (Config X) (Config X) ℂ) (σ : Matrix (Config Z) (Config Z) ℂ) : Prop :=
  ∃ Φ, P Φ ∧ traceNorm (Φ ρ - σ) ≤ ε

/-- Composition of approximate conversions for any composable, trace-norm-contractive channel
classes. -/
theorem IsApproxConversionBy.trans {X Y Z : S → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {P₁ : (Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ) → Prop}
    {P₂ : (Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) → Prop}
    {P₁₂ : (Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ) → Prop}
    {ε₁ ε₂ : ℝ} {ρ : Matrix (Config X) (Config X) ℂ}
    {σ : Matrix (Config Y) (Config Y) ℂ} {τ : Matrix (Config Z) (Config Z) ℂ}
    (hcomp : ∀ {Φ₁ Φ₂}, P₁ Φ₁ → P₂ Φ₂ → P₁₂ (Φ₂ ∘ₗ Φ₁))
    (hcont : ∀ {Φ₂}, P₂ Φ₂ → ∀ A, traceNorm (Φ₂ A) ≤ traceNorm A)
    (h₁ : IsApproxConversionBy P₁ ε₁ ρ σ) (h₂ : IsApproxConversionBy P₂ ε₂ σ τ) :
    IsApproxConversionBy P₁₂ (ε₁ + ε₂) ρ τ :=
  let ⟨Φ₁, hΦ₁, herr₁⟩ := h₁
  let ⟨Φ₂, hΦ₂, herr₂⟩ := h₂
  ⟨Φ₂ ∘ₗ Φ₁, hcomp hΦ₁ hΦ₂, traceNorm_comp_sub_le (hcont hΦ₂) herr₁ herr₂⟩

/-- Generic polylogarithmic-depth asymptotic family: errors tend to `0` at depths eventually at
most `C (1 + log (N + 1))^k`. -/
def IsPolylogAsymptoticBy (Q : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∃ (k : ℕ) (C : ℝ) (ε : ℕ → ℝ), 0 ≤ C ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ N : ℕ in atTop, ∃ T : ℕ, (T : ℝ) ≤ C * (1 + Real.log ((N : ℝ) + 1)) ^ k ∧ Q N T (ε N)

/-- Reflexivity of polylogarithmic asymptotic conversion at depth `0` and error `0`. -/
theorem IsPolylogAsymptoticBy.refl {Q : ℕ → ℕ → ℝ → Prop}
    (h : ∀ᶠ N in atTop, Q N 0 0) : IsPolylogAsymptoticBy Q :=
  ⟨0, 0, fun _ ↦ 0, le_rfl, tendsto_const_nhds, h.mono fun _ hN ↦ ⟨0, by simp, hN⟩⟩

/-- A polylogarithmic asymptotic conversion is translated into another one that, for large `N`,
costs a fixed factor in the depth and nothing in the error. -/
theorem IsPolylogAsymptoticBy.mul_depth {Q Q' : ℕ → ℕ → ℝ → Prop} (h : IsPolylogAsymptoticBy Q)
    (c : ℕ) (hstep : ∀ᶠ N in atTop, ∀ T ε, Q N T ε → Q' N (c * T) ε) :
    IsPolylogAsymptoticBy Q' := by
  obtain ⟨p, C, ε, hC, hε, hN⟩ := h
  refine ⟨p, c * C, ε, by positivity, hε, ?_⟩
  filter_upwards [hN, hstep] with N ⟨T, hT, hQ⟩ hs
  refine ⟨c * T, ?_, hs T (ε N) hQ⟩
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hT c.cast_nonneg

/-- Composition of polylogarithmic asymptotic conversions when depths and errors add. -/
theorem IsPolylogAsymptoticBy.trans_add {Q₁ Q₂ Q : ℕ → ℕ → ℝ → Prop}
    (h₁ : IsPolylogAsymptoticBy Q₁) (h₂ : IsPolylogAsymptoticBy Q₂)
    (hstep : ∀ N T₁ T₂ ε₁ ε₂, Q₁ N T₁ ε₁ → Q₂ N T₂ ε₂ → Q N (T₁ + T₂) (ε₁ + ε₂)) :
    IsPolylogAsymptoticBy Q := by
  obtain ⟨k₁, C₁, ε₁, hC₁, hε₁, hN₁⟩ := h₁
  obtain ⟨k₂, C₂, ε₂, hC₂, hε₂, hN₂⟩ := h₂
  refine ⟨max k₁ k₂, C₁ + C₂, ε₁ + ε₂, add_nonneg hC₁ hC₂,
    by rw [← add_zero (0 : ℝ)]; exact hε₁.add hε₂, ?_⟩
  filter_upwards [hN₁, hN₂] with N ⟨T₁, hT₁, h₁⟩ ⟨T₂, hT₂, h₂⟩
  refine ⟨T₁ + T₂, ?_, hstep N T₁ T₂ (ε₁ N) (ε₂ N) h₁ h₂⟩
  have hL : 1 ≤ 1 + Real.log ((N : ℝ) + 1) :=
    le_add_of_nonneg_right (Real.log_nonneg (by linarith [N.cast_nonneg (α := ℝ)]))
  push_cast
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_left k₁ k₂)) hC₁,
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_right k₁ k₂)) hC₂]

/-- Composition of polylogarithmic asymptotic conversions when depths take their maximum and
errors add. -/
theorem IsPolylogAsymptoticBy.trans_max {Q₁ Q₂ Q : ℕ → ℕ → ℝ → Prop}
    (h₁ : IsPolylogAsymptoticBy Q₁) (h₂ : IsPolylogAsymptoticBy Q₂)
    (hstep : ∀ N T₁ T₂ ε₁ ε₂, Q₁ N T₁ ε₁ → Q₂ N T₂ ε₂ → Q N (max T₁ T₂) (ε₁ + ε₂)) :
    IsPolylogAsymptoticBy Q := by
  obtain ⟨k₁, C₁, ε₁, hC₁, hε₁, hN₁⟩ := h₁
  obtain ⟨k₂, C₂, ε₂, hC₂, hε₂, hN₂⟩ := h₂
  refine ⟨max k₁ k₂, max C₁ C₂, ε₁ + ε₂, le_trans hC₁ (le_max_left _ _),
    by rw [← add_zero (0 : ℝ)]; exact hε₁.add hε₂, ?_⟩
  filter_upwards [hN₁, hN₂] with N ⟨T₁, hT₁, h₁⟩ ⟨T₂, hT₂, h₂⟩
  refine ⟨max T₁ T₂, ?_, hstep N T₁ T₂ (ε₁ N) (ε₂ N) h₁ h₂⟩
  have hL : 1 ≤ 1 + Real.log ((N : ℝ) + 1) :=
    le_add_of_nonneg_right (Real.log_nonneg (by linarith [N.cast_nonneg (α := ℝ)]))
  have hLpos : 0 ≤ (1 + Real.log ((N : ℝ) + 1)) ^ max k₁ k₂ := by positivity
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · exact hT₁.trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_left k₁ k₂)) hC₁).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hLpos))
  · exact hT₂.trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_right k₁ k₂)) hC₂).trans
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hLpos))

section Approximate

variable (Γ : Geometry S) {X Y Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
  [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]

/-- `ρ` is converted into `σ` in depth at most `T` with trace-norm error at most `ε`: some map
realised by a protocol of depth at most `T` sends `ρ` to within trace norm `ε` of `σ`
(arXiv:2103.13367, paragraph "Phases of matter", in the model of the module docstring). -/
def IsApproxConversion (T : ℕ) (ε : ℝ) (ρ : Matrix (Config X) (Config X) ℂ)
    (σ : Matrix (Config Z) (Config Z) ℂ) : Prop :=
  IsApproxConversionBy (IsProtocol Γ T) ε ρ σ

variable {Γ}

/-- A protocol contracts the trace norm of every matrix. -/
theorem IsProtocol.traceNorm_map_le {T : ℕ}
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsProtocol Γ T Φ) (A : Matrix (Config X) (Config X) ℂ) :
    traceNorm (Φ A) ≤ traceNorm A := by
  obtain ⟨c, hc, -, rfl, -⟩ := h
  exact (c.isTP_krausFamily KrausGate.ev hc).traceNorm_map_le A

/-- An exact conversion is a conversion with error `0`. -/
theorem IsConversion.isApproxConversion {T : ℕ} {ρ : Matrix (Config X) (Config X) ℂ}
    {σ : Matrix (Config Z) (Config Z) ℂ} (h : IsConversion Γ T ρ σ) :
    IsApproxConversion Γ T 0 ρ σ := by
  obtain ⟨Φ, hΦ, rfl⟩ := h
  exact ⟨Φ, hΦ, by simp [traceNorm_zero]⟩

/-- Every matrix is converted into itself in depth `0` with error `0`. -/
theorem IsApproxConversion.refl (ρ : Matrix (Config X) (Config X) ℂ) :
    IsApproxConversion Γ 0 0 ρ ρ :=
  ⟨LinearMap.id, .id, by simp [traceNorm_zero]⟩

/-- Larger bounds on the depth and the error keep a conversion. -/
theorem IsApproxConversion.mono {T T' : ℕ} {ε ε' : ℝ} {ρ : Matrix (Config X) (Config X) ℂ}
    {σ : Matrix (Config Z) (Config Z) ℂ} (h : IsApproxConversion Γ T ε ρ σ) (hT : T ≤ T')
    (hε : ε ≤ ε') : IsApproxConversion Γ T' ε' ρ σ :=
  let ⟨Φ, hΦ, herr⟩ := h
  ⟨Φ, hΦ.mono hT, herr.trans hε⟩

/-- Conversions compose, adding their depths and their errors: the second protocol contracts
the first error, and the triangle inequality adds the second. -/
theorem IsApproxConversion.trans {T₁ T₂ : ℕ} {ε₁ ε₂ : ℝ} {ρ : Matrix (Config X) (Config X) ℂ}
    {σ : Matrix (Config Y) (Config Y) ℂ} {τ : Matrix (Config Z) (Config Z) ℂ}
    (h₁ : IsApproxConversion Γ T₁ ε₁ ρ σ) (h₂ : IsApproxConversion Γ T₂ ε₂ σ τ) :
    IsApproxConversion Γ (T₁ + T₂) (ε₁ + ε₂) ρ τ :=
  IsApproxConversionBy.trans IsProtocol.comp IsProtocol.traceNorm_map_le h₁ h₂

/-- A conversion with error `0` is exact. -/
theorem isApproxConversion_zero_iff {T : ℕ} {ρ : Matrix (Config X) (Config X) ℂ}
    {σ : Matrix (Config Z) (Config Z) ℂ} :
    IsApproxConversion Γ T 0 ρ σ ↔ IsConversion Γ T ρ σ := by
  refine ⟨fun ⟨Φ, hΦ, herr⟩ ↦ ⟨Φ, hΦ, sub_eq_zero.mp ?_⟩, IsConversion.isApproxConversion⟩
  exact (traceNorm_eq_zero_iff _).mp
    (le_antisymm herr (traceNorm_nonneg _))

omit [Fintype S] [DecidableEq S] [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] in
/-- If the correlations of `A` and `B` factorize exactly in `σ'`, and `σ'` is within trace norm `ε`
of `σ`, then they factorize in `σ` up to `ε ‖A‖ ‖B‖ (1 + 2c + ε)`, where `c` bounds `‖σ'‖₁`: each
expectation in `σ` differs from the one in `σ'` by `|tr((σ - σ') X)| ≤ ε ‖X‖`. -/
theorem norm_trace_mul_mul_sub_le_of_exact_factorization {n : Type*}
    [Fintype n] [DecidableEq n] {σ σ' A B : Matrix n n ℂ} {c ε : ℝ}
    (hexact : (σ' * (A * B)).trace = (σ' * A).trace * (σ' * B).trace)
    (hσ' : traceNorm σ' ≤ c) (herr : traceNorm (σ' - σ) ≤ ε) :
    ‖(σ * (A * B)).trace - (σ * A).trace * (σ * B).trace‖ ≤
      ε * ‖A‖ * ‖B‖ * (1 + 2 * c + ε) := by
  set D := σ - σ'
  have hD : traceNorm D ≤ ε := by
    have hneg : D = (-1 : ℂ) • (σ' - σ) := by simp [D]
    rw [hneg, traceNorm_smul, norm_neg, norm_one, one_mul]; exact herr
  have hε : 0 ≤ ε := (traceNorm_nonneg _).trans hD
  have hc : 0 ≤ c := (traceNorm_nonneg _).trans hσ'
  have hsplit (M : Matrix n n ℂ) : (σ * M).trace = (σ' * M).trace + (D * M).trace := by
    rw [← trace_add, ← Matrix.add_mul, add_sub_cancel]
  have hbound (Y M : Matrix n n ℂ) {r : ℝ} (hY : traceNorm Y ≤ r) :
      ‖(Y * M).trace‖ ≤ ‖M‖ * r :=
    (norm_trace_mul_le_l2_opNorm_mul_traceNorm Y M).trans
      (mul_le_mul_of_nonneg_left hY (norm_nonneg M))
  have hid : (σ * (A * B)).trace - (σ * A).trace * (σ * B).trace =
      (D * (A * B)).trace - (σ' * A).trace * (D * B).trace -
        (D * A).trace * (σ' * B).trace - (D * A).trace * (D * B).trace := by
    rw [hsplit, hsplit A, hsplit B, hexact]; ring
  have h₁ := (hbound D (A * B) hD).trans (mul_le_mul_of_nonneg_right (norm_mul_le A B) hε)
  have h₂ := hbound σ' A hσ'
  have h₃ := hbound D B hD
  have h₄ := hbound D A hD
  have h₅ := hbound σ' B hσ'
  rw [hid]
  calc
    _ ≤ ‖(D * (A * B)).trace‖ + ‖(σ' * A).trace‖ * ‖(D * B).trace‖ +
          ‖(D * A).trace‖ * ‖(σ' * B).trace‖ + ‖(D * A).trace‖ * ‖(D * B).trace‖ :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul _ _).le))
          (norm_mul _ _).le)) (norm_mul _ _).le)
    _ ≤ ‖A‖ * ‖B‖ * ε + (‖A‖ * c) * (‖B‖ * ε) + (‖A‖ * ε) * (‖B‖ * c) +
          (‖A‖ * ε) * (‖B‖ * ε) := by gcongr
    _ = _ := by ring

omit [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] in
/-- **Approximate factorization of correlations.** On a geometry whose cells have positive
cost, let `σ` be converted in depth `T` with error `ε` from a product `⊗ₛ σ₀ s` of unit-trace
factors, and let `c = ‖⊗ₛ σ₀ s‖₁`. For operators `A`, `B` on regions with disjoint `T`-fold
neighbourhoods,
`|tr(σ AB) - tr(σ A) tr(σ B)| ≤ ε ‖A‖ ‖B‖ (1 + 2c + ε)`; for states `c = 1`.

The exact output `σ'` of the protocol factorizes (`IsConversion.trace_mul_mul_eq`). An input `ρ`
within trace norm `δ` of the product is covered by composing with the identity protocol,
which converts the product into `ρ` in depth `0` with error `δ` (`IsApproxConversion.trans`).

Source: arXiv:2103.13367, main text, Proposition `propQCA2`, eq. `eq:necessary_condition`, whose
exact factorization is made approximate in the trace-norm error of the paragraph "Phases of
matter"; here for product inputs and local channels with ancillas and discarding. -/
theorem IsApproxConversion.norm_trace_mul_mul_sub_le [Fintype Γ.Cell]
    (hpos : ∀ b, 0 < Γ.cost b) {T : ℕ} {ε : ℝ}
    {σ₀ : (s : S) → Matrix (X s) (X s) ℂ} (hσ₀ : ∀ s, (σ₀ s).trace = 1)
    {σ : Matrix (Config Z) (Config Z) ℂ} (h : IsApproxConversion Γ T ε (piKronecker σ₀) σ)
    {R R' : Finset S} (hRR' : Disjoint (Γ.neighbourhood^[T] R) (Γ.neighbourhood^[T] R'))
    {A B : Matrix (Config Z) (Config Z) ℂ} (hA : A ∈ supportedOperators Z R)
    (hB : B ∈ supportedOperators Z R') :
    ‖(σ * (A * B)).trace - (σ * A).trace * (σ * B).trace‖ ≤
      ε * ‖A‖ * ‖B‖ * (1 + 2 * traceNorm (piKronecker σ₀) + ε) := by
  obtain ⟨Φ, hΦ, herr⟩ := h
  exact norm_trace_mul_mul_sub_le_of_exact_factorization
    (IsConversion.trace_mul_mul_eq hpos hσ₀ ⟨Φ, hΦ, rfl⟩ hRR' hA hB) (hΦ.traceNorm_map_le _) herr

end Approximate

section Asymptotic

variable {V : ℕ → Type} [∀ N, Fintype (V N)] [∀ N, DecidableEq (V N)]
  (G : ∀ N, Geometry (V N))
  {X Y Z : ∀ N, V N → Type} [∀ N s, Fintype (X N s)] [∀ N s, DecidableEq (X N s)]
  [∀ N s, Fintype (Y N s)] [∀ N s, DecidableEq (Y N s)] [∀ N s, Fintype (Z N s)]
  [∀ N s, DecidableEq (Z N s)]

/-- The family `ρ` is asymptotically converted into `σ` on the family of geometries `G`: the
errors tend to `0` at depths eventually at most `C (1 + log (N + 1))^k`, for constants `C ≥ 0`
and `k` (arXiv:2103.13367, paragraph "Phases of matter", in the model of the module
docstring). -/
def IsAsymptoticConversion (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ)
    (σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ) : Prop :=
  IsPolylogAsymptoticBy fun N T ε ↦ IsApproxConversion (G N) T ε (ρ N) (σ N)

/-- Asymptotic conversion in both directions. -/
def IsPhaseEquivalent (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ)
    (σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ) : Prop :=
  IsAsymptoticConversion G ρ σ ∧ IsAsymptoticConversion G σ ρ

variable {G}

/-- Every family is asymptotically converted into itself. -/
theorem IsAsymptoticConversion.refl (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ) :
    IsAsymptoticConversion G ρ ρ :=
  IsPolylogAsymptoticBy.refl (Eventually.of_forall fun N ↦ IsApproxConversion.refl (ρ N))

/-- Asymptotic conversions compose: the errors add, and the sum of two polylogarithmic depth
bounds is polylogarithmic. -/
theorem IsAsymptoticConversion.trans {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
    {σ : ∀ N, Matrix (Config (Y N)) (Config (Y N)) ℂ}
    {τ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ}
    (h₁ : IsAsymptoticConversion G ρ σ) (h₂ : IsAsymptoticConversion G σ τ) :
    IsAsymptoticConversion G ρ τ :=
  IsPolylogAsymptoticBy.trans_add h₁ h₂ fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂

/-- Every family is phase equivalent to itself. -/
theorem IsPhaseEquivalent.refl (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ) :
    IsPhaseEquivalent G ρ ρ :=
  ⟨.refl ρ, .refl ρ⟩

/-- Phase equivalence is symmetric. -/
theorem IsPhaseEquivalent.symm {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
    {σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ} (h : IsPhaseEquivalent G ρ σ) :
    IsPhaseEquivalent G σ ρ :=
  ⟨h.2, h.1⟩

/-- Phase equivalence is transitive. -/
theorem IsPhaseEquivalent.trans {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
    {σ : ∀ N, Matrix (Config (Y N)) (Config (Y N)) ℂ}
    {τ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ}
    (h₁ : IsPhaseEquivalent G ρ σ) (h₂ : IsPhaseEquivalent G σ τ) : IsPhaseEquivalent G ρ τ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

variable (G X) in
/-- Phase equivalence is an equivalence relation on the families of matrices on `X`. -/
theorem isPhaseEquivalent_equivalence :
    Equivalence (IsPhaseEquivalent G (X := X) (Z := X)) :=
  ⟨.refl, .symm, .trans⟩

end Asymptotic

/-! ### Uniformly bounded approximate and asymptotic conversions -/

section BoundedApproximate

variable (Γ : Geometry S) {X Y Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
  [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]

/-- `ρ` is converted into `σ` in depth at most `T` with trace-norm error at most `ε` by a
`B`-bounded protocol: every basis along the protocol has between `1` and `B` elements
(arXiv:2103.13367, paragraph "Phases of matter" and Supplement, proof of Proposition 2, p. 8). -/
def IsBoundedApproxConversion (B T : ℕ) (ε : ℝ) (ρ : Matrix (Config X) (Config X) ℂ)
    (σ : Matrix (Config Z) (Config Z) ℂ) : Prop :=
  IsApproxConversionBy (IsBoundedProtocol Γ B T) ε ρ σ

variable {Γ}

/-- A bounded approximate conversion is an approximate conversion. -/
theorem IsBoundedApproxConversion.isApproxConversion {B T : ℕ} {ε : ℝ}
    {ρ : Matrix (Config X) (Config X) ℂ} {σ : Matrix (Config Z) (Config Z) ℂ}
    (h : IsBoundedApproxConversion Γ B T ε ρ σ) : IsApproxConversion Γ T ε ρ σ :=
  let ⟨Φ, hΦ, herr⟩ := h
  ⟨Φ, hΦ.isProtocol, herr⟩

/-- Every matrix on `B`-bounded bases is converted into itself in depth `0` with error `0`. -/
theorem IsBoundedApproxConversion.refl {B : ℕ}
    (hX : ∀ s, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B)
    (ρ : Matrix (Config X) (Config X) ℂ) :
    IsBoundedApproxConversion Γ B 0 0 ρ ρ :=
  ⟨LinearMap.id, IsBoundedProtocol.id hX, by simp [traceNorm_zero]⟩

/-- Larger dimension, depth, and error bounds keep a bounded approximate conversion. -/
theorem IsBoundedApproxConversion.mono {B B' T T' : ℕ} {ε ε' : ℝ}
    {ρ : Matrix (Config X) (Config X) ℂ} {σ : Matrix (Config Z) (Config Z) ℂ}
    (h : IsBoundedApproxConversion Γ B T ε ρ σ)
    (hB : B ≤ B') (hT : T ≤ T') (hε : ε ≤ ε') :
    IsBoundedApproxConversion Γ B' T' ε' ρ σ :=
  let ⟨Φ, hΦ, herr⟩ := h
  ⟨Φ, hΦ.mono hB hT, herr.trans hε⟩

/-- Bounded approximate conversions compose with dimension bound `max B₁ B₂`, additive depth,
and additive error. -/
theorem IsBoundedApproxConversion.trans {B₁ B₂ T₁ T₂ : ℕ} {ε₁ ε₂ : ℝ}
    {ρ : Matrix (Config X) (Config X) ℂ} {σ : Matrix (Config Y) (Config Y) ℂ}
    {τ : Matrix (Config Z) (Config Z) ℂ}
    (h₁ : IsBoundedApproxConversion Γ B₁ T₁ ε₁ ρ σ)
    (h₂ : IsBoundedApproxConversion Γ B₂ T₂ ε₂ σ τ) :
    IsBoundedApproxConversion Γ (max B₁ B₂) (T₁ + T₂) (ε₁ + ε₂) ρ τ :=
  IsApproxConversionBy.trans
    (fun hΦ₁ hΦ₂ ↦ (hΦ₁.mono_bound (le_max_left B₁ B₂)).comp (hΦ₂.mono_bound (le_max_right B₁ B₂)))
    (fun hΦ₂ ↦ hΦ₂.isProtocol.traceNorm_map_le) h₁ h₂

end BoundedApproximate

section BoundedAsymptotic

variable {V : ℕ → Type} [∀ N, Fintype (V N)] [∀ N, DecidableEq (V N)]
  (G : ∀ N, Geometry (V N))
  {X Y Z : ∀ N, V N → Type} [∀ N s, Fintype (X N s)] [∀ N s, DecidableEq (X N s)]
  [∀ N s, Fintype (Y N s)] [∀ N s, DecidableEq (Y N s)] [∀ N s, Fintype (Z N s)]
  [∀ N s, DecidableEq (Z N s)]

/-- **Uniform-`B` bounded asymptotic conversion.** The family `ρ` is asymptotically converted into
`σ` on the geometries `G` with a **uniform** local dimension bound `B` quantified strictly before
the system size `N`: there exist `B`, `k`, `C ≥ 0`, and `ε N → 0` such that eventually
`IsBoundedApproxConversion (G N) B T (ε N) (ρ N) (σ N)` at depth `T ≤ C (1 + log (N + 1)) ^ k`.

Quantifying `B` before `N` is the exact condition needed for uniform-overhead compilation to
fixed-physical-qudit `portRing` circuits (`IsBoundedAsymptoticConversion.exists_portRing`).
Source: arXiv:2103.13367, paragraph "Phases of matter" and Supplement, proof of Proposition 2,
p. 8. -/
def IsBoundedAsymptoticConversion (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ)
    (σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ) : Prop :=
  ∃ B : ℕ, IsPolylogAsymptoticBy fun N T ε ↦ IsBoundedApproxConversion (G N) B T ε (ρ N) (σ N)

/-- Uniform-`B` bounded asymptotic conversion in both directions. -/
def IsBoundedPhaseEquivalent (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ)
    (σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ) : Prop :=
  IsBoundedAsymptoticConversion G ρ σ ∧ IsBoundedAsymptoticConversion G σ ρ

variable {G}

/-- Every uniformly bounded asymptotic conversion is an asymptotic conversion. -/
theorem IsBoundedAsymptoticConversion.isAsymptoticConversion
    {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
    {σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ}
    (h : IsBoundedAsymptoticConversion G ρ σ) : IsAsymptoticConversion G ρ σ := by
  obtain ⟨_, k, C, ε, hC, hε, hev⟩ := h
  exact ⟨k, C, ε, hC, hε,
    hev.mono fun _ ⟨T, hT, hconv⟩ ↦ ⟨T, hT, hconv.isApproxConversion⟩⟩

/-- Reflexivity of uniform-`B` bounded asymptotic conversion when the site bases are eventually
uniformly bounded. -/
theorem IsBoundedAsymptoticConversion.refl
    (hX : ∃ B, ∀ᶠ N in atTop, ∀ s, 0 < Nat.card (X N s) ∧ Nat.card (X N s) ≤ B)
    (ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ) :
    IsBoundedAsymptoticConversion G ρ ρ :=
  let ⟨B, hB⟩ := hX
  ⟨B, IsPolylogAsymptoticBy.refl (hB.mono fun N hBN ↦ IsBoundedApproxConversion.refl hBN (ρ N))⟩

/-- Uniform-`B` bounded asymptotic conversions compose, taking `max B₁ B₂` uniformly before
`N`. -/
theorem IsBoundedAsymptoticConversion.trans
    {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
    {σ : ∀ N, Matrix (Config (Y N)) (Config (Y N)) ℂ}
    {τ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ}
    (h₁ : IsBoundedAsymptoticConversion G ρ σ) (h₂ : IsBoundedAsymptoticConversion G σ τ) :
    IsBoundedAsymptoticConversion G ρ τ :=
  let ⟨B₁, h₁⟩ := h₁
  let ⟨B₂, h₂⟩ := h₂
  ⟨max B₁ B₂, IsPolylogAsymptoticBy.trans_add h₁ h₂ fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩

/-- Bounded phase equivalence is symmetric. -/
theorem IsBoundedPhaseEquivalent.symm
    {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
    {σ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ}
    (h : IsBoundedPhaseEquivalent G ρ σ) : IsBoundedPhaseEquivalent G σ ρ :=
  ⟨h.2, h.1⟩

/-- Bounded phase equivalence is transitive. -/
theorem IsBoundedPhaseEquivalent.trans
    {ρ : ∀ N, Matrix (Config (X N)) (Config (X N)) ℂ}
    {σ : ∀ N, Matrix (Config (Y N)) (Config (Y N)) ℂ}
    {τ : ∀ N, Matrix (Config (Z N)) (Config (Z N)) ℂ}
    (h₁ : IsBoundedPhaseEquivalent G ρ σ) (h₂ : IsBoundedPhaseEquivalent G σ τ) :
    IsBoundedPhaseEquivalent G ρ τ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

variable (G X) in
/-- Uniform-`B` bounded phase equivalence is an equivalence relation on any family of uniformly
bounded site systems (in particular on constant-dimension qudits `Qudits (V N) d`). -/
theorem isBoundedPhaseEquivalent_equivalence
    (hX : ∃ B, ∀ᶠ N in atTop, ∀ s, 0 < Nat.card (X N s) ∧ Nat.card (X N s) ≤ B) :
    Equivalence (IsBoundedPhaseEquivalent G (X := X) (Z := X)) :=
  ⟨fun ρ ↦ ⟨.refl hX ρ, .refl hX ρ⟩, .symm, .trans⟩

end BoundedAsymptotic

end QuantumCircuit
