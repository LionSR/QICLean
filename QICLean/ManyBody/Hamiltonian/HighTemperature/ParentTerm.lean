/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.OverlapGraph
public import QICLean.Analysis.ClusterExpansion.Mobius
public import QICLean.Analysis.Norm.MatrixToEuclidean
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Sites.Placement.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The parent terms of a Gibbs state of a non-commuting Hamiltonian

Ge, Molnár and Cirac, arXiv:1508.00570v2, Supplemental Material, section "Gibbs state preparation
in the non-commuting case for high temperatures". For a Hamiltonian `H = ∑_λ h_λ` and projections
`P_μ` onto the complements of maximally entangled pairs, the purified Gibbs state at inverse
temperature `β = 2t` is the zero vector of `∑_μ G_μ` with
`G_μ = e^{tH} P_μ e^{-2tH} P_μ e^{tH}` (eq. `eq:Gnl`). These terms are not local. The cluster
expansion writes `G_μ = ∑_Ω f̌_μ(Ω)` with `f_μ(Ω)` the same expression for the terms in `Ω`.

The parameter `t` is `β/2` in eq. `eq:Gnl` of the source and `β` in the definition of `f_μ` after
Lemma `lem:Mobius`; here `t` is used throughout.

## Main definitions

* `ManyBody.HighTemperature.partialTerm` — the function `f_μ`.
* `ManyBody.HighTemperature.cluster` — the vertices of a set `Ω` together with `μ`.

## Main results

* `ManyBody.HighTemperature.partialTerm_posSemidef`
* `ManyBody.HighTemperature.finrank_ker_sum_partialTerm`
* `ManyBody.HighTemperature.mobius_partialTerm_eq_zero` — Lemma `lem:clusterzero`.
* `ManyBody.HighTemperature.norm_mobius_partialTerm_le` — the bound `(e^{4t} - 1)^{|Ω|}`.
* `ManyBody.HighTemperature.mobius_partialTerm_mem`
-/

@[expose] public section

open Matrix Finset ClusterExpansion SimpleGraph NormedSpace
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody.HighTemperature

section Algebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The expression `e^{tK} P e^{-2tK} P e^{tK}`. -/
noncomputable def sandwich (t : ℝ) (P K : Matrix n n ℂ) : Matrix n n ℂ :=
  exp (t • K) * P * exp ((-(2 * t)) • K) * P * exp (t • K)

/-- The part of the exponent that commutes with everything else cancels. -/
theorem sandwich_add_of_commute (t : ℝ) {P K L : Matrix n n ℂ} (hK : Commute L K)
    (hP : Commute L P) : sandwich t P (K + L) = sandwich t P K := by
  have hexp : ∀ s : ℝ, exp (s • (K + L)) = exp (s • K) * exp (s • L) := fun s ↦ by
    rw [smul_add]
    exact Matrix.exp_add_of_commute _ _ ((hK.symm.smul_left s).smul_right s)
  have hcP : ∀ s : ℝ, Commute (exp (s • L)) P := fun s ↦ ((hP.smul_left s)).exp_left
  have hcK : ∀ s r : ℝ, Commute (exp (s • L)) (exp (r • K)) := fun s r ↦
    ((hK.smul_left s).smul_right r).exp
  have h1 : exp (t • L) * exp ((-(2 * t)) • L) * exp (t • L) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl L).smul_left _).smul_right _),
      ← Matrix.exp_add_of_commute _ _ ?_]
    · rw [← add_smul, ← add_smul, show t + -(2 * t) + t = 0 by ring, zero_smul, exp_zero]
    · rw [← add_smul]; exact ((Commute.refl L).smul_left _).smul_right _
  simp only [sandwich, hexp]
  set a := exp (t • K)
  set b := exp ((-(2 * t)) • K)
  set u := exp (t • L)
  set v := exp ((-(2 * t)) • L)
  have e1 : u * P = P * u := (hcP t).eq
  have e2 : v * P = P * v := (hcP _).eq
  have e3 : u * b = b * u := (hcK t _).eq
  have e4 : v * a = a * v := (hcK _ _).eq
  have e5 : u * a = a * u := (hcK _ _).eq
  calc a * u * P * (b * v) * P * (a * u) = a * (u * P) * b * (v * P) * a * u := by
        simp only [mul_assoc]
    _ = a * P * (u * b) * P * (v * a) * u := by rw [e1, e2]; simp only [mul_assoc]
    _ = a * P * b * (u * P) * a * v * u := by rw [e3, e4]; simp only [mul_assoc]
    _ = a * P * b * P * (u * a) * v * u := by rw [e1]; simp only [mul_assoc]
    _ = a * P * b * P * a * (u * v * u) := by rw [e5]; simp only [mul_assoc]
    _ = _ := by rw [h1, mul_one]

/-- `e^{tK} P e^{-2tK} P e^{tK} = Yᴴ Y` with `Y = e^{-tK} P e^{tK}`. -/
theorem sandwich_eq (t : ℝ) {P K : Matrix n n ℂ} (hK : K.IsHermitian) (hP : P.IsHermitian) :
    sandwich t P K = (exp ((-t) • K) * P * exp (t • K))ᴴ * (exp ((-t) • K) * P * exp (t • K)) := by
  have h : ∀ s : ℝ, (exp (s • K))ᴴ = exp (s • K) := fun s ↦
    (hK.smul (IsSelfAdjoint.all s)).exp.eq
  have h1 : exp ((-(2 * t)) • K) = exp ((-t) • K) * exp ((-t) • K) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2; ring
  rw [conjTranspose_mul, conjTranspose_mul, h, h, hP.eq, sandwich, h1]
  simp only [mul_assoc]

theorem sandwich_posSemidef (t : ℝ) {P K : Matrix n n ℂ} (hK : K.IsHermitian)
    (hP : P.IsHermitian) : (sandwich t P K).PosSemidef := by
  rw [sandwich_eq t hK hP]; exact posSemidef_conjTranspose_mul_self _

theorem sandwich_mulVec_eq_zero_iff (t : ℝ) {P K : Matrix n n ℂ} (hK : K.IsHermitian)
    (hP : P.IsHermitian) (x : n → ℂ) :
    sandwich t P K *ᵥ x = 0 ↔ P *ᵥ (exp (t • K) *ᵥ x) = 0 := by
  rw [sandwich_eq t hK hP, conjTranspose_mul_self_mulVec_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec]
  constructor
  · intro h
    exact mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_exp ((-t) • K))
      (h.trans (mulVec_zero _).symm)
  · intro h; rw [h, mulVec_zero]

end Algebra

variable {V κ M : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {T : κ → Finset V} {B : M → Finset V}
  (Φ : Interaction X T) (P : Interaction X B) (t : ℝ)

/-- The function `f_μ(Ω) = e^{tH_Ω} P_μ e^{-2tH_Ω} P_μ e^{tH_Ω}` of arXiv:1508.00570v2,
Supplemental Material, after Lemma `lem:Mobius`. -/
noncomputable def partialTerm (μ : M) (Ω : Finset κ) : Matrix (Config X) (Config X) ℂ :=
  sandwich t (P.term μ) (∑ k ∈ Ω, Φ.term k)

/-- The set `Ω` together with `μ`, as a set of vertices of the overlap graph of all supports. -/
def cluster [DecidableEq κ] [DecidableEq M] (μ : M) (Ω : Finset κ) : Finset (κ ⊕ M) :=
  insert (.inr μ) (Ω.map .inl)

/-- The overlap graph of the supports of the terms `h_λ` and of the projections `P_μ`. -/
abbrev graph (T : κ → Finset V) (B : M → Finset V) : SimpleGraph (κ ⊕ M) :=
  overlapGraph (Sum.elim T B)

section Positivity

variable {Φ P} (hΦ : ∀ k, (Φ.term k).IsHermitian) (hP : ∀ μ, (P.term μ).IsHermitian)
include hΦ hP

theorem partialTerm_posSemidef (μ : M) (Ω : Finset κ) :
    (partialTerm Φ P t μ Ω).PosSemidef :=
  sandwich_posSemidef t (isSelfAdjoint_sum _ fun k _ ↦ (hΦ k).isSelfAdjoint).isHermitian (hP μ)

end Positivity

section Kernel

variable {Φ P} (hΦ : ∀ k, (Φ.term k).IsHermitian) (hP : ∀ μ, (P.term μ).PosSemidef)
include hΦ hP

/-- The common kernel of parent terms is the image under `e^{-tH}` of the common kernel of the
corresponding projections. -/
theorem sum_partialTerm_mulVec_eq_zero_iff (Ω : Finset κ) (s : Finset M) (x : Config X → ℂ) :
    (∑ μ ∈ s, partialTerm Φ P t μ Ω) *ᵥ x = 0 ↔
      (∑ μ ∈ s, P.term μ) *ᵥ (exp (t • ∑ k ∈ Ω, Φ.term k) *ᵥ x) = 0 := by
  have h : ∀ (G : M → Matrix (Config X) (Config X) ℂ), (∀ μ, (G μ).PosSemidef) →
      ∀ y : Config X → ℂ, (∑ μ ∈ s, G μ) *ᵥ y = 0 ↔ ∀ μ ∈ s, G μ *ᵥ y = 0 := by
    intro G hG y
    constructor
    · intro h0 μ hμ
      have h1 : ∑ μ ∈ s, star y ⬝ᵥ (G μ *ᵥ y) = 0 := by
        rw [← dotProduct_sum, ← sum_mulVec, h0, dotProduct_zero]
      exact (hG μ).dotProduct_mulVec_zero_iff.mp
        ((sum_eq_zero_iff_of_nonneg fun μ _ ↦ (hG μ).dotProduct_mulVec_nonneg y).mp h1 μ hμ)
    · intro h0; rw [sum_mulVec]; exact sum_eq_zero h0
  rw [h _ (fun μ ↦ partialTerm_posSemidef t hΦ (fun μ ↦ (hP μ).isHermitian) μ Ω), h _ hP]
  exact forall₂_congr fun μ _ ↦ sandwich_mulVec_eq_zero_iff t
    (isSelfAdjoint_sum _ fun k _ ↦ (hΦ k).isSelfAdjoint).isHermitian (hP μ).isHermitian x

/-- The kernels of a sum of parent terms and of the sum of the projections have the same
dimension. -/
theorem finrank_ker_sum_partialTerm (Ω : Finset κ) (s : Finset M) :
    Module.finrank ℂ (LinearMap.ker (toEuclideanLin (∑ μ ∈ s, partialTerm Φ P t μ Ω))) =
      Module.finrank ℂ (LinearMap.ker (toEuclideanLin (∑ μ ∈ s, P.term μ))) := by
  set U := exp (t • ∑ k ∈ Ω, Φ.term k)
  have hU : IsUnit U := Matrix.isUnit_exp _
  have hinj : Function.Injective (toEuclideanLin U) := fun x y h ↦
    WithLp.ofLp_injective 2 (mulVec_injective_iff_isUnit.mpr hU (congrArg WithLp.ofLp h))
  let e : EuclideanSpace ℂ (Config X) ≃ₗ[ℂ] EuclideanSpace ℂ (Config X) :=
    LinearEquiv.ofInjectiveEndo _ hinj
  have h : LinearMap.ker (toEuclideanLin (∑ μ ∈ s, partialTerm Φ P t μ Ω)) =
      (LinearMap.ker (toEuclideanLin (∑ μ ∈ s, P.term μ))).comap e.toLinearMap := by
    ext x
    have h1 : ∀ (A : Matrix (Config X) (Config X) ℂ) y, toEuclideanLin A y = 0 ↔
        A *ᵥ y.ofLp = 0 := fun A y ↦
      ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ congrArg (WithLp.toLp 2) h⟩
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, h1, h1]
    exact sum_partialTerm_mulVec_eq_zero_iff t hΦ hP Ω s x.ofLp
  rw [h]
  exact (e.submoduleMap _ |>.finrank_eq.trans (by
    rw [Submodule.map_comap_eq_of_surjective e.surjective]))

end Kernel

/-! ### The cluster expansion -/

variable [DecidableEq κ]

/-- **The cluster expansion**, arXiv:1508.00570v2, Supplemental Material, eq. `eq:clusterexp`. -/
theorem sum_mobius_partialTerm (μ : M) (Ω : Finset κ) :
    ∑ Θ ∈ Ω.powerset, mobius (partialTerm Φ P t μ) Θ = partialTerm Φ P t μ Ω :=
  sum_powerset_mobius _ _

/-- The terms of the cluster expansion act on the sites of the cluster. -/
theorem mobius_partialTerm_mem (μ : M) (Ω : Finset κ) :
    mobius (partialTerm Φ P t μ) Ω ∈ supportedOperators X (B μ ∪ Ω.biUnion T) := by
  refine sum_mem fun Θ hΘ ↦ mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
  have h1 : ∑ k ∈ Θ, Φ.term k ∈ supportedOperators X (B μ ∪ Ω.biUnion T) :=
    sum_mem fun k hk ↦ supportedOperators_mono
      ((subset_biUnion_of_mem T (mem_powerset.mp hΘ hk)).trans subset_union_right) (Φ.mem k)
  have h2 : ∀ s : ℝ, exp (s • ∑ k ∈ Θ, Φ.term k) ∈ supportedOperators X (B μ ∪ Ω.biUnion T) :=
    fun s ↦ exp_mem_supportedOperators (by
      rw [← Complex.coe_smul]; exact SMulMemClass.smul_mem _ h1)
  have h3 : P.term μ ∈ supportedOperators X (B μ ∪ Ω.biUnion T) :=
    supportedOperators_mono subset_union_left (P.mem μ)
  exact mul_mem (mul_mem (mul_mem (mul_mem (h2 _) h3) (h2 _)) h3) (h2 _)

/-- **The norm bound of the cluster expansion**, arXiv:1508.00570v2, Supplemental Material:
`‖f̌_μ(Ω)‖ ≤ (e^{4t} - 1)^{|Ω|}` for terms and projections of norm at most one. -/
theorem norm_mobius_partialTerm_le (hΦ : ∀ k, ‖Φ.term k‖ ≤ 1) (hP : ∀ μ, ‖P.term μ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (μ : M) (Ω : Finset κ) :
    ‖mobius (partialTerm Φ P t μ) Ω‖ ≤ (Real.exp (4 * t) - 1) ^ #Ω := by
  have h1 : ‖(1 : Matrix (Config X) (Config X) ℂ)‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM, map_one]; exact ContinuousLinearMap.norm_id_le
  have hexp : ∀ s : ℝ, IsMajorant (fun Θ : Finset κ ↦ Real.exp (|s| * (1 * #Θ)))
      (fun Θ ↦ exp (s • ∑ k ∈ Θ, Φ.term k)) := fun s ↦ ((isMajorant_sum hΦ).smul s).exp h1
  have hconst := isMajorant_const (κ := κ) (hP μ)
  have h := ((((hexp t).mul hconst).mul (hexp (-(2 * t)))).mul hconst).mul (hexp t) Ω
  refine h.trans_eq ?_
  rw [← mobius_pow_card]
  congr 1
  funext Θ
  rw [← Real.exp_natCast_mul, abs_of_nonneg ht, abs_neg, abs_of_nonneg (by positivity), mul_one,
    mul_one, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

variable [DecidableEq M]

/-- **The cluster expansion runs over connected sets**, arXiv:1508.00570v2, Supplemental Material,
Lemma `lem:clusterzero`: `f̌_μ(Ω) = 0` unless `Ω` together with `μ` is connected in the overlap
graph of the supports. -/
theorem mobius_partialTerm_eq_zero (μ : M) (Ω : Finset κ)
    (h : ¬ ((graph T B).induce (cluster μ Ω : Set (κ ⊕ M))).Connected) :
    mobius (partialTerm Φ P t μ) Ω = 0 := by
  classical
  let W : Set (κ ⊕ M) := cluster μ Ω
  have hμW : .inr μ ∈ W := mem_insert_self _ _
  have hkW : ∀ k ∈ Ω, .inl k ∈ W := fun k hk ↦
    mem_insert_of_mem (mem_map_of_mem _ hk)
  let R : κ → Prop := fun k ↦ ∃ hk : .inl k ∈ W,
    ((graph T B).induce W).Reachable ⟨.inr μ, hμW⟩ ⟨.inl k, hk⟩
  -- a term of `Ω` that is not connected to `μ`
  obtain ⟨a, ha, haR⟩ : ∃ a ∈ Ω, ¬ R a := by
    by_contra! hcon
    refine h ((connected_iff_exists_forall_reachable _).mpr ⟨⟨.inr μ, hμW⟩, ?_⟩)
    rintro ⟨w, hw⟩
    rcases mem_insert.mp hw with rfl | hw'
    · exact Reachable.refl _
    · obtain ⟨k, hk, rfl⟩ := mem_map.mp hw'
      exact (hcon k hk).2
  -- only the connected terms matter
  have hdisj : ∀ k ∈ Ω, ¬ R k → Disjoint (T k) (B μ) := by
    intro k hk hkR
    by_contra hd
    exact hkR ⟨hkW k hk, Adj.reachable (show (graph T B).Adj _ _ from
      overlapGraph_adj_iff_not_disjoint.mpr ⟨by simp, fun h ↦ hd h.symm⟩)⟩
  have hdisj' : ∀ k ∈ Ω, ¬ R k → ∀ j, R j → Disjoint (T k) (T j) := by
    intro k hk hkR j hj
    by_contra hd
    obtain ⟨hj1, hj2⟩ := hj
    refine hkR ⟨hkW k hk, hj2.trans (Adj.reachable (show (graph T B).Adj _ _ from
      overlapGraph_adj_iff_not_disjoint.mpr ⟨?_, fun h ↦ hd h.symm⟩))⟩
    rintro e
    obtain rfl := Sum.inl_injective e
    exact hkR ⟨hj1, hj2⟩
  have hcomm : ∀ {D D' : Finset V} {A A' : Matrix (Config X) (Config X) ℂ},
      A ∈ supportedOperators X D → A' ∈ supportedOperators X D' → Disjoint D D' → Commute A A' :=
    fun hA hA' hD ↦ commute_of_mem_supportedOperators_of_disjoint hA hA' hD
  have key : ∀ Θ ⊆ Ω, partialTerm Φ P t μ Θ = partialTerm Φ P t μ (Θ.filter R) := by
    intro Θ hΘ
    rw [partialTerm, ← sum_filter_add_sum_filter_not Θ R]
    refine sandwich_add_of_commute t ?_ ?_
    · refine Commute.sum_left _ _ _ fun k hk ↦ Commute.sum_right _ _ _ fun j hj ↦ ?_
      obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
      exact hcomm (Φ.mem k) (Φ.mem j) (hdisj' k (hΘ hk1) hk2 j (mem_filter.mp hj).2)
    · refine Commute.sum_left _ _ _ fun k hk ↦ ?_
      obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
      exact hcomm (Φ.mem k) (P.mem μ) (hdisj k (hΘ hk1) hk2)
  refine mobius_eq_zero ha fun Θ hΘ ↦ ?_
  have hΘ' : Θ ⊆ Ω := hΘ.trans (erase_subset _ _)
  rw [key _ (insert_subset ha hΘ'), key Θ hΘ', filter_insert, ite_eq_right haR]

end ManyBody.HighTemperature
