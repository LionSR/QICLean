/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Average.Profiles
public import QICLean.ManyBody.ChargeTransport.Average.MacroscopicLocality
import QICLean.ManyBody.ChargeTransport.RegionalIndex
import QICLean.ManyBody.ChargeTransport.CircleCover
import Mathlib.Tactic.Ring

/-!
# From averaged decay to a finite charge index

Assume a volume-averaged tail, a truncated strength and the state
hypotheses at one size. Only the two corrections have to be
localized, and only at the specified radius. This avoids a uniform
all-radii propagation assumption and saves two volume factors
when passing to a power law.
-/

@[expose] public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

variable {d L w K : ℕ} {m b M t α δ ε η : ℝ} {j : Fin d}

variable [NeZero L] {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)}
  {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}

variable {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {Ua : ZMod L → ℝ → Matrix (Config X) (Config X) ℂ}
variable {f g ν κ ζ : ℕ → ℝ} {r : ℕ → ℕ}

local notation "Op" => Matrix (Config X) (Config X) ℂ
local notation "Tn" => toEuclideanCLM (n := Config X) (𝕜 := ℂ)

/-- The two translates of the half torus are disjoint, even at odd side length. -/
theorem two_mul_card_halfTorus_le (j : Fin d) :
    2 * (halfTorus (L := L) j).card ≤ Fintype.card (Fin d → ZMod L) := by
  let s := halfTorus (L := L) j
  let a : Fin d → ZMod L := Pi.single j ((L / 2 : ℕ) : ZMod L)
  let e := (Equiv.addRight a).toEmbedding
  have hd : Disjoint s (s.map e) := by
    refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨y, hy', rfl⟩ := Finset.mem_map.mp hy
    have hv := (y j).val_lt
    have ha : ((L / 2 : ℕ) : ZMod L).val = L / 2 := ZMod.val_natCast_of_lt (by omega)
    have he : e y j = y j + ((L / 2 : ℕ) : ZMod L) := by simp [e, a]
    simp only [s, halfTorus, Finset.mem_filter, he] at hx hy'
    have hb : (y j).val + ((L / 2 : ℕ) : ZMod L).val < L := by omega
    rw [ZMod.val_add_of_lt hb] at hx
    omega
  simpa only [Finset.card_union_of_disjoint hd, Finset.card_map, two_mul] using
    Finset.card_le_univ (s ∪ s.map e)

/-- With positive side length a volume factor can be taken out exactly. -/
theorem averagedEnvelope_le_card_mul (d j : ℕ) (f g : ℕ → ℝ) (L r : ℕ) [NeZero L] :
    averagedEnvelope d j f g L (r + 1) ≤ (L : ℝ) ^ d * averagedError j f g r := by
  refine le_mul_averagedEnvelope (by positivity) fun K hK ↦ (averagedEnvelope_le hK).trans ?_
  simp only [averagedCost, pow_zero, mul_one]
  rw [mul_left_comm ((L : ℝ) ^ d), mul_add ((L : ℝ) ^ d),
    mul_left_comm ((L : ℝ) ^ d) 2, ← mul_assoc 2]
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left (cutoffPropagation_nonneg _ (abs_nonneg _) zero_le_one _)
      (one_le_pow₀ h1)) le_rfl) (by positivity)

/-- Finite index error as a function of the weighted operator error
`e`, the two standard deviations `ν` and `κ` and the clustering error `ζ`. -/
noncomputable def regionalIndexError (d : ℕ) (m : ℝ) (e ν κ ζ : ℕ → ℝ) (L : ℕ) : ℝ :=
  e L + ν L ^ 2 + 90 * κ L ^ 2 + (10 * m) * ((L : ℝ) ^ d * ν L) +
    (2 * ζ L + (8 * m) * ((L : ℝ) ^ d * ζ L))

/-- At observation radius `r L` each operator error costs two
powers of the volume times the optimized, size-free profile. -/
noncomputable def averagedIndexError (d : ℕ) (m t : ℝ) (f g : ℕ → ℝ) (r : ℕ → ℕ)
    (ν κ ζ : ℕ → ℝ) : ℕ → ℝ :=
  regionalIndexError d m
    (fun L ↦ 13 * (m * t * ((L : ℝ) ^ d * ((L : ℝ) ^ d * averagedError 0 f g (r L))))) ν κ ζ

/-- Quantization for a time-dependent drive with volume-averaged tails.
Both boundary corrections may have extensive norm and support. -/
theorem IsChargeDrive.exists_int_of_averagedBound
    (hΦ : IsChargeDrive Φ q U) (j : Fin d) (hw : w + w < L / 2)
    (hm : ∀ v, ‖q v‖ ≤ m) (hr : r L ≤ w)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1,
      HasAveragedBound (torusGraph d L) T (Φ s).multiWeight f g)
    (hUa : ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
      IsRegionalFlow Φ (torusStrip j a w) (Ua a))
    (ht : t ∈ Icc (0 : ℝ) 1)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    {K₁ K₂ : Op} (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian)
    {S₁ S₂ : Finset (Fin d → ZMod L)}
    (hK₁S : K₁ ∈ supportedOperators X S₁) (hK₂S : K₂ ∈ supportedOperators X S₂)
    (hD : graphNeighborhood (torusGraph d L) S₁ (r L) ⊆ torusStrip j 0 w)
    (hE : graphNeighborhood (torusGraph d L) S₂ (r L) ⊆
      torusStrip j ((L / 2 : ℕ) : ZMod L) w)
    (h₁ : ‖K₁‖ ≤ m * (L : ℝ) ^ d) (h₂ : ‖K₂‖ ≤ m * (L : ℝ) ^ d)
    (hν : 0 ≤ ν L) (hinv : vectorVariance Ω (U t) ≤ ν L ^ 2)
    (hκ : 0 ≤ κ L)
    (hK : vectorVariance Ω (regionCharge q (halfTorus j) - K₁ - K₂) ≤ κ L ^ 2)
    (hclus : ∀ A ∈ supportedOperators X (torusStrip j 0 w),
      ∀ B ∈ supportedOperators X (torusStrip j ((L / 2 : ℕ) : ZMod L) w),
      ‖⟪Ω, Tn (A * B) Ω⟫_ℂ - ⟪Ω, Tn A Ω⟫_ℂ * ⟪Ω, Tn B Ω⟫_ℂ‖ ≤ ζ L * (‖A‖ * ‖B‖)) :
    ∃ n : ℤ, ‖⟪Ω, Tn (chargeIncrement q (halfTorus j) (Ua 0 t)) Ω⟫_ℂ - n‖ ≤
      averagedIndexError d m t f g r ν κ ζ L := by
  have hm₀ := (norm_nonneg _).trans (hm 0)
  have ht₀ := ht.1
  let N := (L : ℝ) ^ d
  let ε := m * t * (N * (N * averagedError 0 f g (r L)))
  have hε := averagedError_nonneg 0 f g (r L)
  have hT := (hΦ.torus_of_averagedStrength j hw hm hb hUa ht).increment
  have hT' : m * (L : ℝ) ^ d * t * averagedEnvelope d 0 f g L (w + 1) ≤ ε := by
    unfold ε N
    rw [mul_right_comm m (_ ^ d), mul_assoc (m * t)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((averagedEnvelope_antitone _ _ _ _ _ (Nat.succ_le_succ hr)).trans
        (averagedEnvelope_le_card_mul d 0 f g L (r L))) (by positivity)) (by positivity)
  have hU {S D : Finset (Fin d → ZMod L)} {A : Op}
      (hA : A ∈ supportedOperators X S)
      (hS : graphNeighborhood (torusGraph d L) S (r L) ⊆ D) (ha : ‖A‖ ≤ m * N) :
      ∃ B ∈ supportedOperators X D, ‖(U t)ᴴ * A * U t - B‖ ≤ ε := by
    obtain ⟨B, hB, h⟩ := exists_norm_conj_sub_le_averagedError hΦ.hermitian hΦ.continuous
      hΦ.zero hΦ.deriv hb hA hS ht
    refine ⟨B, hB, h.trans ?_⟩
    rw [card_torus_sites]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha ht₀) (by positivity)) hε) (le_of_eq ?_)
    unfold ε N
    ring
  have hM : 2 * ((halfTorus (L := L) j).card : ℝ) * m ≤ m * N := by
    rw [mul_comm m, show N = _ from (card_torus_sites d L).symm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast two_mul_card_halfTorus_le j) hm₀
  have hM' : 2 * ((halfTorus j ∩ torusStrip j (0 : ZMod L) w).card : ℝ) * m ≤ m * N :=
    le_trans (by gcongr; exact Finset.inter_subset_left) hM
  have hy := hUa 0 (.inl rfl)
  have hz := hUa _ (.inr rfl)
  obtain ⟨n, hn⟩ := hΦ.charge.exists_int_norm_chargeIncrement_sub_le
    (isCutCover_torusStrip j hw).disjoint hΩ (hΦ.unitary ht)
    (hy.unitary hΦ ht) (hy.mem hΦ ht) (hz.unitary hΦ ht) (hz.mem hΦ ht) hK₁ hK₂
    (supportedOperators_mono (subset_trans subset_graphNeighborhood hD) hK₁S)
    (supportedOperators_mono (subset_trans subset_graphNeighborhood hE) hK₂S)
    hm hM' h₁ (hU hK₁S hD h₁) (hU hK₂S hE h₂) (hT.trans hT') hν hinv hκ hK hclus
  refine ⟨n, hn.trans_eq ?_⟩
  unfold averagedIndexError regionalIndexError ε N
  ring

end ManyBody
