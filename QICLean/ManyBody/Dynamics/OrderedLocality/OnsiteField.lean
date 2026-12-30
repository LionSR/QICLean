/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.Profile
public import QICLean.ManyBody.Dynamics.LocalInteractionOperations
import QICLean.Analysis.Exponential.HermitianProductFormula
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Removing arbitrary single-site fields from the propagation budget

An on-site field splits across every cut. Its unitary flow preserves
every support and acts isometrically on the ordered norms. In a Lie
product, move all the field factors to the left. This conjugates the
remaining slices without changing their cost profile. Passing to the
limit removes the field exactly without any commutation assumption
between the field and the interaction.
-/

@[expose] public section

open Matrix Finset Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {F : Matrix (Config X) (Config X) ℂ} {ι : Type*} [Fintype ι]
    {S : ι → Finset Ω} {Φ : Interaction X S}

/-- A Hermitian field which splits into two local terms for every
bipartition. This includes sums of arbitrary single-site fields. -/
def IsOnsiteField (F : Op) : Prop :=
  ∀ Z : Finset Ω, ∃ L R : Op, L ∈ supportedOperators X Z ∧ R ∈ supportedOperators X Zᶜ ∧
    L.IsHermitian ∧ R.IsHermitian ∧ F = L + R

namespace IsOnsiteField

theorem zero : IsOnsiteField (0 : Op) := fun _ ↦
  ⟨0, 0, zero_mem _, zero_mem _, isHermitian_zero, isHermitian_zero, (zero_add _).symm⟩

theorem isHermitian (h : IsOnsiteField F) : F.IsHermitian := by
  obtain ⟨L, R, _, _, hl, hr, rfl⟩ := h ∅
  exact hl.add hr

/-- Sums of terms on at most one site are on-site fields. -/
theorem of_interaction (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hone : ∀ i, (S i).card ≤ 1 ∨ Φ.term i = 0) : IsOnsiteField Φ.hamiltonian := by
  intro Z
  refine ⟨_, _, ?_, ?_, Φ.isHermitian_partialHamiltonian fun i _ ↦ hHerm i,
    Φ.isHermitian_partialHamiltonian fun i _ ↦ hHerm i,
    (Φ.partialHamiltonian_filter_add_filter_not (fun i ↦ S i ⊆ Z)).symm⟩
  · exact Φ.partialHamiltonian_mem fun i hi ↦ (mem_filter.mp hi).2
  refine Subalgebra.sum_mem _ fun i hi ↦ ?_
  rcases hone i with h | h
  · obtain ⟨x, hx, hn⟩ := not_subset.mp (mem_filter.mp hi).2
    exact supportedOperators_mono (fun y hy ↦ mem_compl.mpr
      ((card_le_one.mp h x hx y hy) ▸ hn)) (Φ.mem i)
  rw [h]
  exact zero_mem _

theorem split (h : IsOnsiteField F) (s : ℝ) (Z : Finset Ω) :
    ∃ U V : Op, U ∈ supportedOperators X Z ∧ V ∈ supportedOperators X Zᶜ ∧
      U ∈ Matrix.unitaryGroup (Config X) ℂ ∧ V ∈ Matrix.unitaryGroup (Config X) ℂ ∧
      hermitianUnitaryPath F s = U * V := by
  obtain ⟨L, R, hl, hr, hl', hr', rfl⟩ := h Z
  exact ⟨_, _, hermitianUnitaryPath_mem_supportedOperators hl s,
    hermitianUnitaryPath_mem_supportedOperators hr s,
    SpectralFilter.hermitianUnitaryPath_mem_unitary hl' s,
    SpectralFilter.hermitianUnitaryPath_mem_unitary hr' s,
    hermitianUnitaryPath_add_of_commute L R
      (commute_of_mem_supportedOperators_of_disjoint hl hr disjoint_compl_right) s⟩

/-- The field flow preserves every support. -/
theorem conj_mem (h : IsOnsiteField F) (s : ℝ) (Z : Finset Ω) (M : Op)
    (hM : M ∈ supportedOperators X Z) :
    (hermitianUnitaryPath F s)ᴴ * M * hermitianUnitaryPath F s ∈ supportedOperators X Z := by
  obtain ⟨U, V, hu, hv, _, hv', he⟩ := h.split s Z
  have hM' : Uᴴ * M * U ∈ supportedOperators X Z := mul_mem (mul_mem (star_mem hu) hM) hu
  have hc := commute_of_mem_supportedOperators_of_disjoint hM' hv disjoint_compl_right
  have hV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hv'
  rw [he, conjTranspose_mul, Matrix.mul_assoc Vᴴ, Matrix.mul_assoc Vᴴ,
    ← Matrix.mul_assoc (Uᴴ * M), hc.eq, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  exact hM'

/-- Multiplying by the field flow has no cost in the ordered norm. -/
theorem orderedProductNorm_mul (h : IsOnsiteField F) {R T : Finset Ω}
    (hc : R ∪ T = univ) (s : ℝ) (M : Op) :
    orderedProductNorm R T (hermitianUnitaryPath F s * M) = orderedProductNorm R T M := by
  obtain ⟨U, V, hu, hv, hu', hv', he⟩ := h.split s R
  have hs : Rᶜ ⊆ T := fun x hx ↦ (mem_union.mp (hc ▸ mem_univ x)).resolve_left (mem_compl.mp hx)
  rw [he, Matrix.mul_assoc, orderedProductNorm_mul_unitary_left hu hu',
    orderedProductNorm_mul_commuting_unitary_left hv (supportedOperators_mono hs hv) hv']

end IsOnsiteField

namespace Interaction

/-- Keep just the terms whose support has at least two sites. -/
noncomputable def couplings (Φ : Interaction X S) : Interaction X S :=
  Φ.restrict (fun i ↦ 1 < (S i).card)

omit [Fintype ι] in
theorem couplings_term (Φ : Interaction X S) (i : ι) :
    Φ.couplings.term i = if 1 < (S i).card then Φ.term i else 0 := rfl

omit [Fintype ι] in
theorem couplings_hermitian (hHerm : ∀ i, (Φ.term i).IsHermitian) (i : ι) :
    (Φ.couplings.term i).IsHermitian :=
  LocalInteraction.isHermitian_restrict_term (hHerm i)

/-- The discarded terms split across every bipartition. -/
theorem sub_couplings_isOnsiteField (hHerm : ∀ i, (Φ.term i).IsHermitian) :
    IsOnsiteField (Φ.hamiltonian - Φ.couplings.hamiltonian) := by
  let p (i : ι) := 1 < (S i).card
  have he : Φ.hamiltonian - Φ.couplings.hamiltonian =
      (Φ.restrict (fun i ↦ ¬ p i)).hamiltonian := by
    unfold couplings p
    rw [LocalInteraction.hamiltonian_restrict, LocalInteraction.hamiltonian_restrict,
      ← Φ.partialHamiltonian_filter_add_filter_not (fun i ↦ 1 < (S i).card), add_sub_cancel_left]
  rw [he]
  refine .of_interaction (fun i ↦ LocalInteraction.isHermitian_restrict_term (hHerm i))
    fun i ↦ or_iff_not_imp_left.mpr fun hi ↦ ?_
  exact LocalInteraction.restrict_term_of_neg (fun hn ↦ hn (lt_of_not_ge hi))

end Interaction

variable [SupportRange Ω] {r : ℕ} {J β : ℝ} {W : Finset Ω → ℝ}
    {K : LocalTermFamily X r J} {A B C : Finset Ω}

private theorem pieceEvolution_add_duration (P : List (LocalStep X r J)) (β : ℝ)
    (s : LocalStep X r J) {t : ℝ} (ht : 0 ≤ t) :
    pieceEvolution (fun _ ↦ True) β (s :: P) (t + s.duration) =
      pieceEvolution (fun _ ↦ True) β P t * stepEvolution (fun _ ↦ True) s.ham β s.duration := by
  rcases ht.eq_or_lt with he | he
  · rw [← he, zero_add, pieceEvolution_zero, Matrix.one_mul, pieceEvolution, ite_eq_left le_rfl]
  rw [pieceEvolution, ite_eq_right (by linarith), add_sub_cancel_right]

/-- A finite Lie product is a power of the field evolution times
a schedule whose every term has the original interaction cost. -/
theorem LocalTermFamily.HasProfile.lieProduct (hK : K.HasProfile W)
    {U : Matrix (Config X) (Config X) ℂ} (hu : U ∈ Matrix.unitaryGroup (Config X) ℂ)
    (hs : ∀ Z M, M ∈ supportedOperators X Z → Uᴴ * M * U ∈ supportedOperators X Z)
    (β : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ∃ P : List (LocalStep X r J), FollowsProfile W P ∧
      (U * stepEvolution (fun _ ↦ True) K β δ) ^ n =
        U ^ n * pieceEvolution (fun _ ↦ True) β P (n * δ) := by
  induction n with
  | zero => exact ⟨[], FollowsProfile.nil, by simp [pieceEvolution]⟩
  | succ n ih =>
    obtain ⟨P, hp, he⟩ := ih
    refine ⟨⟨δ, hδ, K⟩ :: conjAfterSteps U hu hs P 0,
      FollowsProfile.cons.mpr ⟨hK, hp.conjAfter U hu hs 0⟩, ?_⟩
    have hn : 0 ≤ n * δ := by positivity
    have hconj := pieceEvolution_conjAfterSteps_ge (fun _ ↦ True) U hu hs β P
      (r := 0) le_rfl hn
    simp only [pieceEvolution_zero, conjTranspose_one, Matrix.mul_one] at hconj
    have hc (N : Op) : U * (Uᴴ * N) = N := by
      rw [← Matrix.mul_assoc, show U * Uᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hu,
        Matrix.one_mul]
    rw [pow_succ, he, pow_succ, Nat.cast_succ, add_mul, one_mul,
      pieceEvolution_add_duration _ _ _ hn, hconj]
    simp only [Matrix.mul_assoc, hc]

private theorem IsOnsiteField.orderedNorm_lie (hF : IsOnsiteField F) (hK : K.HasProfile W)
    (hcover : A ∪ B ∪ C = univ) (β t : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ P : List (LocalStep X r J), FollowsProfile W P ∧
      orderedNorm A B C ((hermitianUnitaryPath F (-(β * t) / n) *
        hermitianUnitaryPath K.totalHam (-(β * t) / n)) ^ n) =
      orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P |t|) := by
  let s := -(β * t) / n
  let U := hermitianUnitaryPath F s
  have hu : U ∈ Matrix.unitaryGroup (Config X) ℂ :=
    SpectralFilter.hermitianUnitaryPath_mem_unitary hF.isHermitian _
  have hpow (k : ℕ) (M : Op) : orderedNorm A B C (U ^ k * M) = orderedNorm A B C M := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc]
      exact (hF.orderedProductNorm_mul (union_AB_BC_eq_univ hcover) s _).trans ih
  have hstep : ∃ K' : LocalTermFamily X r J, K'.HasProfile W ∧
      hermitianUnitaryPath K.totalHam s = stepEvolution (fun _ ↦ True) K' β (|t| / n) := by
    rcases le_or_gt 0 t with ht | ht
    · refine ⟨K, hK, ?_⟩
      rw [abs_of_nonneg ht, stepEvolution, ← mul_div_assoc, ← neg_div]
      rfl
    refine ⟨K.neg, hK.neg, ?_⟩
    rw [abs_of_neg ht, stepEvolution, LocalTermFamily.hamOf_neg, LocalTermFamily.totalHam]
    unfold Matrix.hermitianUnitaryPath s
    simp only [← mul_div_assoc, mul_neg, neg_neg, smul_neg, neg_smul, neg_div]
  obtain ⟨K', hk', he⟩ := hstep
  obtain ⟨P, hp, heq⟩ := hk'.lieProduct hu (hF.conj_mem s) β
    (by positivity : 0 ≤ |t| / n) n
  refine ⟨P, hp, ?_⟩
  rw [show -(β * t) / n = s by rfl, he, heq, hpow, mul_div_cancel₀ _ (by positivity)]

/-- Pass a closed condition on the ordered norm from all schedules
to the evolution with an arbitrary on-site field. -/
theorem IsOnsiteField.orderedNorm_le_of_profile (hF : IsOnsiteField F) (hK : K.HasProfile W)
    (hcover : A ∪ B ∪ C = univ) (β t : ℝ) {z : ℝ}
    (hle : ∀ P : List (LocalStep X r J), FollowsProfile W P →
      orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P |t|) ≤ z) :
    orderedNorm A B C (hermitianUnitaryPath (F + K.totalHam) (-(β * t))) ≤ z := by
  have hlim := ProductFormula.tendsto_unitary_add hF.isHermitian
    (show K.totalHam.IsHermitian from K.isHermitian_hamOf _) (-(β * t))
  refine le_of_tendsto (((continuous_orderedProductNorm (union_AB_BC_eq_univ hcover)).tendsto
    _).comp hlim) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨P, hp, he⟩ := hF.orderedNorm_lie hK hcover β t hn
  exact he.trans_le (hle P hp)


end ManyBody
