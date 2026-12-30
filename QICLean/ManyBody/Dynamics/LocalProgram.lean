/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CooperativeSignal
import QICLean.ManyBody.Dynamics.TruncatedEvolution
import QICLean.Analysis.Exponential.MatrixFilter

/-!
# Local simulation with binary controls

Each input bit has a location. An edge in a time slice can depend on
two bits at its endpoints. Arbitrarily many time slices may use the
same bit, and different edges may depend on the same bit.

* `Program.schedule` recovers a physical control on every fixed input.
* `Program.truncate` turns boundary commutators into a uniform local
  simulation by a smaller program on the same time interval.
* `Program.congr` and `card_addresses_le` count the bits sufficient to
  evaluate the restricted propagator without any calls outside its region.

The truncation uses the interaction-picture derivative for two static
Hamiltonians on each time slice and telescopes in reverse time order.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody.WeakLink

namespace LayeredGraph

variable {V E ι : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    {G : LayeredGraph V E} {X : V → Type*} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    {u : ι → V} {D S : Finset V} {T τ t : ℝ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- One time slice on a region D. Each edge term depends on at most
two bits located at its endpoints, and obeys its individual norm budget.
The placement u may send many bits to one site. -/
structure Slice (G : LayeredGraph V E) (X : V → Type*) [∀ z, Fintype (X z)]
    [∀ z, DecidableEq (X z)] (u : ι → V) (D : Finset V) where
  /-- The term of an edge on a given input. -/
  term : (ι → Bool) → E → Matrix (Config X) (Config X) ℂ
  /-- Physical edge constraints. -/
  allowed : ∀ b e, (term b e).IsHermitian ∧
    term b e ∈ supportedOperators X (G.pair e) ∧ ‖term b e‖ ≤ G.weight e
  /-- Only edges internal to D contribute. -/
  inactive : ∀ b e, ¬ G.pair e ⊆ D → term b e = 0
  /-- A fixed local set of bits suffices for each term in this slice. -/
  depends : ∀ e, ∃ I : Finset ι, I.card ≤ 2 ∧ (∀ i ∈ I, u i ∈ G.pair e) ∧
    ∀ b b' : ι → Bool, (∀ i ∈ I, b i = b' i) → term b e = term b' e

namespace Slice

/-- The instantaneous Hamiltonian. -/
noncomputable def ham (H : G.Slice X u D) (b : ι → Bool) : Op := ∑ e, H.term b e

/-- Restrict a slice by dropping every edge not contained in S. -/
def restrict (H : G.Slice X u D) (S : Finset V) : G.Slice X u S where
  term b e := if G.pair e ⊆ S then H.term b e else 0
  allowed b e := by
    split
    · exact H.allowed b e
    exact ⟨Matrix.isHermitian_zero, zero_mem _, by simpa using G.nonneg e⟩
  inactive b e h := ite_eq_right h
  depends e := by
    obtain ⟨I,hI,hi,he⟩ := H.depends e
    exact ⟨I,hI,hi,fun b b' h ↦ by rw [he b b' h]⟩

variable (H : G.Slice X u D) (b : ι → Bool)

/-- Summation gives an admissible Hamiltonian. -/
theorem admissible : G.Allowed (H.ham b) := ⟨H.term b,rfl,H.allowed b⟩

/-- The region contains the Hamiltonian's support. -/
theorem supported : H.ham b ∈ supportedOperators X D := by
  refine sum_mem fun e _ ↦ ?_
  by_cases h : G.pair e ⊆ D
  · exact supportedOperators_mono h (H.allowed b e).2.1
  rw [H.inactive b e h]
  exact zero_mem _

/-- All input dependence is inside the region. -/
theorem congr {b b' : ι → Bool} (h : ∀ i, u i ∈ D → b i = b' i) :
    H.ham b = H.ham b' := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hd : G.pair e ⊆ D
  · obtain ⟨I,_,hi,he⟩ := H.depends e
    exact he _ _ fun i hI ↦ h i (hd (hi i hI))
  rw [H.inactive b e hd, H.inactive b' e hd]

end Slice

/-- A finite sequence of local pulses with a fixed time table. The
ordinary controls, positions of the bits and choice of which bits enter
each edge at each step are independent of the bit values. -/
inductive Program (G : LayeredGraph V E) (X : V → Type*) [∀ z, Fintype (X z)]
    [∀ z, DecidableEq (X z)] (u : ι → V) (D : Finset V) :
    ℝ → ((ι → Bool) → Matrix (Config X) (Config X) ℂ) → Prop
  | nil : Program G X u D 0 (fun _ ↦ 1)
  | cons {t τ : ℝ} {U : (ι → Bool) → Matrix (Config X) (Config X) ℂ}
      (H : G.Slice X u D) (hτ : 0 ≤ τ) (rest : Program G X u D t U) :
      Program G X u D (τ + t) (fun b ↦ U b * (H.ham b).hermitianUnitaryPath τ)

variable {U W : (ι → Bool) → Matrix (Config X) (Config X) ℂ}
    {P Q B : Matrix (Config X) (Config X) ℂ}

namespace Program

/-- Every fixed input gives an allowed schedule. -/
theorem schedule (p : G.Program X u D T U) (b : ι → Bool) : Schedule G.Allowed T (U b) := by
  induction p with
  | nil => exact .nil
  | cons H hτ _ ih =>
    exact (Schedule.single (H.admissible b) (H.admissible b).hermitian hτ).trans ih

/-- The final operator acts in the program region. -/
theorem supported (p : G.Program X u D T U) (b : ι → Bool) :
    U b ∈ supportedOperators X D := by
  induction p with
  | nil => exact one_mem _
  | cons H hτ _ ih =>
    exact mul_mem ih (hermitianUnitaryPath_mem_supportedOperators (H.supported b) _)

/-- Reading the bits of the region determines the entire propagator. -/
theorem congr (p : G.Program X u D T U) {b b' : ι → Bool}
    (h : ∀ i, u i ∈ D → b i = b' i) : U b = U b' := by
  induction p with
  | nil => rfl
  | cons H _ _ ih => simp only [ih, H.congr h]

/-- A single slice. -/
theorem single (H : G.Slice X u D) (hτ : 0 ≤ τ) :
    G.Program X u D τ (fun b ↦ (H.ham b).hermitianUnitaryPath τ) := by
  simpa only [one_mul, add_zero] using Program.cons H hτ .nil

/-- Concatenation of two programs. -/
theorem trans (p : G.Program X u D T U) (q : G.Program X u D τ W) :
    G.Program X u D (T + τ) (fun b ↦ W b * U b) := by
  induction p with
  | nil => simpa only [zero_add, mul_one]
  | cons H ht _ ih =>
    simp only [add_assoc, ← mul_assoc]
    exact .cons H ht ih

/-- Idle with a zero Hamiltonian to attain any larger duration. -/
theorem pad (p : G.Program X u D T U) (h : T ≤ τ) :
    G.Program X u D τ U := by
  let H : G.Slice X u D := {
    term := fun _ _ ↦ 0
    allowed := fun _ e ↦ ⟨Matrix.isHermitian_zero, zero_mem _, by simpa using G.nonneg e⟩
    inactive := fun _ _ _ ↦ rfl
    depends := fun _ ↦ ⟨∅, by simp, by simp, fun _ _ _ ↦ rfl⟩ }
  simpa [H, Slice.ham, Matrix.hermitianUnitaryPath] using
    Program.cons H (sub_nonneg.mpr h) p

/-- A known schedule uses no input bits. -/
theorem constant (u : ι → V) (h : Schedule G.Allowed T P) :
    G.Program X u Finset.univ T (fun _ ↦ P) := by
  induction h with
  | nil => exact .nil
  | @step T τ W H _ hh hs ht ih =>
    obtain ⟨F, rfl, hf⟩ := hh
    let K : G.Slice X u Finset.univ := {
      term := fun _ ↦ F
      allowed := fun _ ↦ hf
      inactive := fun _ e h ↦ (h (Finset.subset_univ _)).elim
      depends := fun _ ↦ ⟨∅, by simp, by simp, fun _ _ _ ↦ rfl⟩ }
    exact ih.trans (single K ht)

/-- An extension by any fixed default outside the region is exact
for a restricted program. -/
theorem fill (p : G.Program X u S T U) (b : ι → Bool) :
    U (fun i ↦ if u i ∈ S then b i else false) = U b :=
  p.congr fun _ hi ↦ ite_eq_left hi

/-- Relabel or identify bits without moving them to a different site. -/
theorem reindex {κ : Type*} {v : κ → V} (p : G.Program X u S T U)
    (f : ι → κ) (hf : ∀ i, v (f i) = u i) : G.Program X v S T (fun b ↦ U (b ∘ f)) := by
  classical
  induction p with
  | nil => exact .nil
  | cons H hτ _ ih =>
    let K : G.Slice X v S := {
      term := fun b ↦ H.term (b ∘ f)
      allowed := fun b ↦ H.allowed (b ∘ f)
      inactive := fun b ↦ H.inactive (b ∘ f)
      depends := by
        intro e
        obtain ⟨I,hc,hi,he⟩ := H.depends e
        refine ⟨I.image f, Finset.card_image_le.trans hc, ?_, fun b b' h ↦ ?_⟩
        · intro j hj
          obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hj
          rw [hf]
          exact hi i hi'
        exact he _ _ fun i hi' ↦ h _ (Finset.mem_image_of_mem f hi') }
    exact .cons K hτ ih

end Program

/-- A commutator estimate for the edges crossing S. Every suffix of
a schedule of duration at most T must satisfy the same estimates. -/
def BoundaryBound (G : LayeredGraph V E) (S : Finset V) (T : ℝ)
    {X : V → Type*} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    (B : Matrix (Config X) (Config X) ℂ) (C : E → ℝ) : Prop :=
  ∀ e ∈ crossingTerms G.pair S, ∀ t ≤ T, ∀ W, Schedule G.Allowed t W →
    ∀ A ∈ supportedOperators X (G.pair e), ‖A‖ ≤ G.weight e →
      ‖W * A * Wᴴ * B - B * (W * A * Wᴴ)‖ ≤ C e

private theorem Slice.difference_comm (H : G.Slice X u D) (b : ι → Bool)
    (hB : B ∈ supportedOperators X S) :
    ((H.restrict S).ham b - H.ham b) * B - B * ((H.restrict S).ham b - H.ham b) =
      ∑ e ∈ crossingTerms G.pair S, (B * H.term b e - H.term b e * B) := by
  let Δ (e : E) := (H.restrict S).term b e - H.term b e
  calc
    _ = ∑ e, (Δ e * B - B * Δ e) := by
      rw [ham, ham, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
    _ = ∑ e ∈ crossingTerms G.pair S, (Δ e * B - B * Δ e) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
      by_cases hi : G.pair e ⊆ S
      · simp [Δ, restrict, hi]
      have hdis : Disjoint (G.pair e) S := by
        refine Finset.disjoint_left.mpr fun z hz hz' ↦ he (mem_crossingTerms.mpr
          ⟨⟨z,hz,hz'⟩, ?_⟩)
        exact Finset.not_subset.mp hi
      have hc := commute_of_mem_supportedOperators_of_disjoint (H.allowed b e).2.1 hB hdis
      simp [Δ, restrict, hi, hc.eq]
    _ = ∑ e ∈ crossingTerms G.pair S, (B * H.term b e - H.term b e * B) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hi := Finset.not_subset.mpr (mem_crossingTerms.mp he).2
      simp only [Δ, restrict, ite_eq_right hi, zero_sub, neg_mul, mul_neg]
      abel

private theorem norm_conjugated_comm (h : P ∈ unitary Op) (A B : Op) :
    ‖Pᴴ * B * P * A - A * (Pᴴ * B * P)‖ =
      ‖P * A * Pᴴ * B - B * (P * A * Pᴴ)‖ := by
  have hh : P * Pᴴ = 1 := Unitary.mul_star_self_of_mem h
  have hc (M : Op) : P * (Pᴴ * M) = M := by rw [← mul_assoc, hh, one_mul]
  rw [← CStarRing.norm_mem_unitary_mul _ h,
    ← CStarRing.norm_mul_mem_unitary (P * _) (Unitary.star_mem h), star_eq_conjTranspose,
    norm_sub_rev]
  simp only [mul_sub, sub_mul, mul_assoc, hc, hh, mul_one]

variable {C : E → ℝ}

private theorem Slice.truncate (H : G.Slice X u D) (b : ι → Bool)
    (hτ : 0 ≤ τ) (ht : τ + t ≤ T) (hp : Schedule G.Allowed t P)
    (hs : P ∈ supportedOperators X S) (hb : B ∈ supportedOperators X S)
    (hc : G.BoundaryBound S T B C) :
    let K := (H.restrict S).ham b
    let W := P * K.hermitianUnitaryPath τ
    let U := P * (H.ham b).hermitianUnitaryPath τ
    ‖Wᴴ * B * W - Uᴴ * B * U‖ ≤ (∑ e ∈ crossingTerms G.pair S, C e) * τ := by
  let K := (H.restrict S).ham b
  have hk := (H.restrict S).admissible b
  have hK := (H.restrict S).supported b
  have ha : Pᴴ * B * P ∈ supportedOperators X S := mul_mem (mul_mem (star_mem hs) hb) hs
  have hcomm (s) (h : s ∈ uIcc 0 (-τ)) :
      let F := heisenbergEvolution K s (Pᴴ * B * P)
      ‖(K - H.ham b) * F - F * (K - H.ham b)‖ ≤ ∑ e ∈ crossingTerms G.pair S, C e := by
    rw [uIcc_of_ge (neg_nonpos.mpr hτ)] at h
    have h₁ : 0 ≤ -s := neg_nonneg.mpr h.2
    have h₂ : -s + t ≤ T := (add_le_add_left (neg_le.mp h.1) t).trans ht
    have hF : heisenbergEvolution K s (Pᴴ * B * P) ∈ supportedOperators X S :=
      mul_mem (mul_mem (hermitianUnitaryPath_mem_supportedOperators hK _) ha)
        (hermitianUnitaryPath_mem_supportedOperators hK _)
    dsimp only
    rw [H.difference_comm b hF]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he ↦ ?_)
    let U := P * K.hermitianUnitaryPath (-s)
    have hu : Schedule G.Allowed (-s + t) U := (Schedule.single hk hk.hermitian h₁).trans hp
    have heq : heisenbergEvolution K s (Pᴴ * B * P) = Uᴴ * B * U := by
      simp only [U, K, heisenbergEvolution, conjTranspose_mul,
        SpectralFilter.hermitianUnitaryPath_conjTranspose hk.hermitian, neg_neg, mul_assoc]
    rw [heq, norm_conjugated_comm hu.unitary]
    exact hc e he _ h₂ U hu _ (H.allowed b e).2.1 (H.allowed b e).2.2
  have h := norm_heisenbergEvolution_sub_le_of_commutator_bound
    (H.admissible b).hermitian (Pᴴ * B * P) (-τ) _ hcomm
  simp only [K, conjTranspose_mul, heisenbergEvolution, mul_assoc, abs_neg, abs_of_nonneg hτ,
    neg_neg, SpectralFilter.hermitianUnitaryPath_conjTranspose hk.hermitian,
    SpectralFilter.hermitianUnitaryPath_conjTranspose (H.admissible b).hermitian] at h ⊢
  exact h

private theorem norm_pullback_sub (h : P ∈ unitary Op) (Q R B : Op) :
    ‖(Q * P)ᴴ * B * (Q * P) - (R * P)ᴴ * B * (R * P)‖ =
      ‖Qᴴ * B * Q - Rᴴ * B * R‖ := by
  have he : (Q * P)ᴴ * B * (Q * P) - (R * P)ᴴ * B * (R * P) =
      Pᴴ * (Qᴴ * B * Q - Rᴴ * B * R) * P := by
    simp only [conjTranspose_mul, mul_sub, sub_mul, mul_assoc]
  rw [he, CStarRing.norm_mul_mem_unitary _ h, ← star_eq_conjTranspose,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem h)]

/-- **Uniform spatial truncation.** A single restricted program works
for all inputs, observables on S and boundary estimates. There is no
factor for the number of time slices or for the size of the exterior. -/
theorem Program.truncate (p : G.Program X u D T U) (S : Finset V) :
    ∃ W, G.Program X u S T W ∧ ∀ B ∈ supportedOperators X S, ∀ C : E → ℝ,
      G.BoundaryBound S T B C → ∀ b,
        ‖(W b)ᴴ * B * W b - (U b)ᴴ * B * U b‖ ≤ (∑ e ∈ crossingTerms G.pair S, C e) * T := by
  induction p with
  | nil =>
    refine ⟨_, .nil, fun _ _ _ _ _ ↦ ?_⟩
    simp
  | @cons t τ U H hτ rest ih =>
    obtain ⟨W, p, he⟩ := ih
    refine ⟨_, .cons (H.restrict S) hτ p, fun B hb C hc b ↦ ?_⟩
    have hc' : G.BoundaryBound S t B C := fun e h s hs ↦ hc e h s
      (hs.trans (le_add_of_nonneg_left hτ))
    have h := H.truncate b hτ le_rfl (p.schedule b) (p.supported b) hb hc
    let P := (H.ham b).hermitianUnitaryPath τ
    have hp : P ∈ unitary Op :=
      (Schedule.single (H.admissible b) (H.admissible b).hermitian hτ).unitary
    rw [mul_add]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((W b * P)ᴴ * B * (W b * P)) _).trans
      (add_le_add h ?_)
    exact (norm_pullback_sub hp (W b) (U b) B).le.trans (he B hb C hc' b)

variable [Fintype ι]

/-- The input bits situated in a region of the network. -/
def addresses (u : ι → V) (S : Finset V) : Finset ι :=
  Finset.univ.filter fun i ↦ u i ∈ S

omit [Fintype E] [Fintype V] in
/-- A deterministic budget of m addresses per site. -/
theorem card_addresses_le {m : ℕ}
    (h : ∀ x, (Finset.univ.filter fun i ↦ u i = x).card ≤ m) :
    (addresses u S).card ≤ S.card * m := by
  have he : (addresses u S).card =
      ∑ x ∈ S, (Finset.univ.filter fun i ↦ u i = x).card := by
    classical
    have hs := Finset.sum_fiberwise_of_maps_to (s := addresses u S) (t := S) (g := u)
      (fun _ hi ↦ (Finset.mem_filter.mp hi).2) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun x hx ↦ congrArg Finset.card ?_
    ext i
    simp only [addresses, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_iff_right_of_imp fun hi ↦ hi.symm ▸ hx
  rw [he]
  exact (Finset.sum_le_card_nsmul _ _ m (fun x _ ↦ h x)).trans_eq (smul_eq_mul _ _)

end LayeredGraph

end ManyBody.WeakLink
