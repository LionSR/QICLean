/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.SingletProjection
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.Spectral.Gap.PathProjectionGap
import QICLean.ManyBody.Hamiltonian.IntervalGap
import QICLean.ManyBody.Sites.OneMagnon
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# The spin-wave obstruction to a smaller local gap threshold

The positive spectrum of the open qubit singlet chain on `m + 1` sites starts at
`1 - cos (π/(m+1))`. The lower bound holds on the entire Hilbert space. It follows from
the overlap of neighboring projections and a Dirichlet comparison along the path. For the
XXZ deformation with hopping coefficient `t`, a sine wave attains the open gap
`1 - 2 t cos (π/(m+1))`. On every ring of at least three sites the three-site test
matches the constant one-magnon energy `1 - 2 t`.
For the singlet chain the first nonconstant mode gives the positive eigenvalue
`1 - cos (2π/N)`, tending to zero. Consequently a uniform finite-size threshold for
all two-site projections cannot lie below the open-chain gap.

See Gosset and Mozgunov, arXiv:1512.00088, Section 2, and Koma and Nachtergaele,
arXiv:cond-mat/9512120, Lemma 4.
-/

@[expose] public section

open Matrix Real ManyBody ManyBody.Interaction ProjectionGeometry
open scoped MatrixOrder InnerProductSpace ComplexOrder

namespace SpinChain

noncomputable section

variable {m N : ℕ}

namespace XXZBond

variable (b : XXZBond)

/-- The same positive two-site interaction is used at every volume. -/
def interaction : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := b.projection 0 1

theorem isStarProjection : IsStarProjection b.interaction :=
  isSymmetricProjection_toEuclideanLin_iff.mp (b.isProjection (0 : Fin 2) 1)

theorem chain_term (i : Fin m) :
    (chainTranslates 2 (m + 1) b.interaction).term i = b.projection i.castSucc i.succ := by
  let w := chainWindow (N := m + 1) (k := 2) i.val (by omega)
  have h₀ : w 0 = i.castSucc := by ext; simp [w]
  have h₁ : w 1 = i.succ := by ext; simp [w]
  rw [← h₀, ← h₁, ← b.placeAlong_projection]
  rfl

/-- The lower bound on an open chain holds in every magnetization sector. -/
theorem open_gap (m : ℕ) (μ : ℂ)
    (hμ : μ ∈ spectrum ℂ (chainTranslates 2 (m + 1) b.interaction).hamiltonian) :
    μ = 0 ∨ ((1 - 2 * b.t * cos (π / (m + 1)) : ℝ) : ℂ) ≤ μ := by
  let P (i : Fin m) := toEuclideanLin (b.projection i.castSucc i.succ)
  have he : toEuclideanLin (chainTranslates 2 (m + 1) b.interaction).hamiltonian = ∑ i, P i := by
    rw [LocalInteraction.hamiltonian, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg toEuclideanLin (b.chain_term i)
  rw [← hasEigenvalue_toEuclideanLin_iff_mem_spectrum, he] at hμ
  have hnear (i j : Fin m) (h : i.val + 1 = j.val) (v) :
      -(b.t * ‖P i v‖ * ‖P j v‖) ≤ (⟪P i v, P j v⟫_ℂ).re := by
    have ht : j.castSucc = i.succ := Fin.ext h.symm
    unfold P
    rw [ht]
    apply b.adjacent_bound <;>
      simp only [Ne, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega
  have hfar (i j : Fin m) (h : i.val + 2 ≤ j.val) : Commute (P i) (P j) := by
    unfold P
    rw [← b.chain_term, ← b.chain_term]
    let w (k : Fin m) := chainWindow (N := m + 1) (k := 2) k.val (by omega)
    have hd : Disjoint (Finset.univ.map (w i)) (Finset.univ.map (w j)) := by
      refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨s, -, hsr⟩ := Finset.mem_map.mp hy
      have hs := congrArg Fin.val hsr
      simp only [w, val_chainWindow] at hs
      omega
    exact (commute_placeAlong_of_disjoint (X := fun _ ↦ Fin 2) _ hd b.interaction b.interaction).map
      (toLpLinAlgEquiv 2)
  exact path_gap_of_projected_overlap P (fun _ ↦ b.isProjection _ _)
    b.nonneg hnear hfar μ hμ

/-- All parallel spins have zero energy for every bond. -/
private theorem vacuum (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ v : EuclideanSpace ℂ (ι → Fin 2), v ≠ 0 ∧
      ∀ i j, toEuclideanLin (b.projection i j) v = 0 := by
  let v : EuclideanSpace ℂ (ι → Fin 2) := WithLp.toLp 2 (fun σ ↦ if σ = 0 then 1 else 0)
  refine ⟨v, ?_, ?_⟩
  · intro h
    have he := congrArg (fun w : EuclideanSpace ℂ (ι → Fin 2) ↦ w 0) h
    simp [v] at he
  intro i j
  apply PiLp.ext
  intro σ
  have hs : σ ∘ Equiv.swap i j = 0 ↔ σ = 0 := by
    constructor
    · intro h
      funext k
      simpa using congrFun h (Equiv.swap i j k)
    · intro h
      rw [h]
      rfl
  rw [projection_apply]
  change b.weight (σ i) (σ j) * (if σ = 0 then 1 else 0) -
    b.t * (if σ ∘ Equiv.swap i j = 0 then 1 else 0) = 0
  simp only [hs]
  by_cases h : σ = 0 <;> simp [h, weight]

/-- Open-chain bound with a nonzero zero-energy space. -/
theorem open_isGapped (m : ℕ) :
    IsGapped (chainTranslates 2 (m + 1) b.interaction).hamiltonian 0
      (1 - 2 * b.t * cos (π / (m + 1))) := by
  rw [isGapped_iff_spectrum, groundSpace_zero, Complex.ofReal_zero, zero_add]
  refine ⟨?_, b.open_gap m⟩
  obtain ⟨v, hv, he⟩ := b.vacuum (Fin (m + 1))
  refine (Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv⟩
  rw [LinearMap.mem_ker, LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [b.chain_term, he]

/-- For a mixed-spin bond with parameters `p` and `t`, apply the signed incidence
map to any Dirichlet wave `g` on the bonds. The resulting one-magnon state is an
eigenvector on the sites. -/
private theorem open_mode (hm : 0 < m) (g : ℕ → ℂ) (h₀ : g 0 = 0) (hM : g (m + 1) = 0)
    {a c z : ℂ} (ha : b.p * a + b.t * c = a)
    (hc : (1 - (b.p : ℂ)) * c + b.t * a = c)
    (hne : ∃ i : Fin (m + 1), a * g (i.val + 1) - c * g i.val ≠ 0)
    (hw : ∀ j : ℕ, g (j + 1) - b.t * (g j + g (j + 2)) = z * g (j + 1)) :
    z ∈ spectrum ℂ (chainTranslates 2 (m + 1) b.interaction).hamiltonian := by
  let f := fun i : Fin (m + 1) ↦ a * g (i.val + 1) - c * g i.val
  let v : EuclideanSpace ℂ (Fin (m + 1) → Fin 2) := WithLp.toLp 2 (oneMagnon f)
  have hv : v ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    intro h
    have he := congrArg (fun w : EuclideanSpace ℂ (Fin (m + 1) → Fin 2) ↦ w (singleDown i)) h
    exact hi (by simpa [v, f] using he)
  apply hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mp
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
  apply PiLp.ext
  intro σ
  rw [LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  change ∑ i : Fin m, toEuclideanLin ((chainTranslates 2 (m + 1) b.interaction).term i) v σ = _
  simp only [b.chain_term, b.projection_apply]
  change (∑ i : Fin m, (b.weight (σ i.castSucc) (σ i.succ) * oneMagnon f σ -
    b.t * oneMagnon f (σ ∘ Equiv.swap i.castSucc i.succ))) = z * oneMagnon f σ
  simp only [oneMagnon_comp_swap]
  by_cases hσ : ∃ j, σ = singleDown j
  · obtain ⟨j, rfl⟩ := hσ
    simp only [oneMagnon_singleDown, Function.comp_apply]
    have he (i : Fin m) : b.weight (singleDown j i.castSucc) (singleDown j i.succ) * f j -
        b.t * f (Equiv.swap i.castSucc i.succ j) =
        (if i.val = j.val then z * a * g (j.val + 1) else 0) -
        (if i.val + 1 = j.val then z * c * g j.val else 0) := by
      have hi : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
      by_cases h : j = i.castSucc
      · subst j
        simp only [Equiv.swap_apply_left, singleDown, Ne.symm hi, weight, ite_true, ite_false,
          Fin.val_castSucc, Fin.val_succ, f]
        norm_num
        linear_combination g (i.val + 1) * ha + g i.val * hc + a * hw i.val
      by_cases h' : j = i.succ
      · subst j
        simp only [Equiv.swap_apply_right, singleDown, hi, weight, ite_true, ite_false,
          Fin.val_castSucc, Fin.val_succ, f]
        norm_num
        linear_combination -g (i.val + 1) * hc - g (i.val + 2) * ha - c * hw i.val
      rw [Equiv.swap_apply_of_ne_of_ne h h']
      have h₁ : i.val ≠ j.val := fun he ↦ h (Fin.ext he.symm)
      have h₂ : i.val + 1 ≠ j.val := fun he ↦ h' (Fin.ext he.symm)
      simp [weight, singleDown, Ne.symm h, Ne.symm h', h₁, h₂]
    simp_rw [he]
    rw [Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range (fun i ↦ if i = j.val then z * a * g (j.val + 1) else 0),
      Fin.sum_univ_eq_sum_range (fun i ↦ if i + 1 = j.val then z * c * g j.val else 0),
      Finset.sum_ite_eq']
    have ht : ∀ i : ℕ, (if i + 1 = j.val then z * c * g j.val else 0) =
        (if i = j.val - 1 then z * c * g j.val else 0) := by
      intro i
      by_cases hj : j.val = 0
      · simp [hj, h₀]
      simp only [show i + 1 = j.val ↔ i = j.val - 1 by omega]
    simp_rw [ht]
    rw [Finset.sum_ite_eq']
    rw [ite_eq_left (Finset.mem_range.mpr (by omega : j.val - 1 < m))]
    unfold f
    split
    · ring
    · rw [show j.val = m by simp_all only [Finset.mem_range]; omega, hM]
      ring
  · simp [oneMagnon_eq_zero_of_not_singleDown _ (not_exists.mp hσ)]

/-- The open-chain lower bound is attained. A Dirichlet sine on the bonds gives
site amplitudes `(p+t) sin ((j+1)θ) - (1-p+t) sin (jθ)`. -/
theorem open_eigenvalue (hm : 0 < m) :
    ((1 - 2 * b.t * cos (π / (m + 1)) : ℝ) : ℂ) ∈
      spectrum ℂ (chainTranslates 2 (m + 1) b.interaction).hamiltonian := by
  let θ := π / (m + 1)
  let g (j : ℕ) : ℂ := sin (j * θ)
  let a : ℂ := b.p + b.t
  let c : ℂ := 1 - b.p + b.t
  have h₀ : g 0 = 0 := by simp [g]
  have hM : g (m + 1) = 0 := by
    simp only [g, Nat.cast_add, Nat.cast_one]
    rw [show (m + 1 : ℝ) * θ = π by unfold θ; field_simp, sin_pi, Complex.ofReal_zero]
  have hd : (b.p : ℂ) * (1 - b.p) = (b.t : ℂ) ^ 2 := by exact_mod_cast b.det
  refine b.open_mode hm g h₀ hM (a := a) (c := c) ?_ ?_ ?_ ?_
  · unfold a c
    linear_combination -hd
  · unfold a c
    linear_combination -hd
  · have hg (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) : g j ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      have he := pathSine_pos (m := m) ⟨j - 1, by omega⟩
      simp only [Nat.cast_sub hj, Nat.cast_one, sub_add_cancel] at he
      exact he.ne'
    by_cases ha : a = 0
    · have hc : c ≠ 0 := by
        intro hc
        have he : a + c = ((1 + 2 * b.t : ℝ) : ℂ) := by unfold a c; push_cast; ring
        rw [ha, hc, add_zero, eq_comm, Complex.ofReal_eq_zero] at he
        linarith only [he, b.nonneg]
      refine ⟨Fin.last m, ?_⟩
      rw [Fin.val_last, hM, mul_zero, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hc (hg m hm le_rfl))
    · refine ⟨0, ?_⟩
      rw [Fin.val_zero, h₀, mul_zero, sub_zero, Nat.zero_add]
      exact mul_ne_zero ha (hg 1 (by decide) hm)
  · intro j
    have hs := congrArg (fun y : ℝ ↦ (y : ℂ)) (pathSine_step m j)
    dsimp only [g, θ] at hs ⊢
    push_cast at hs ⊢
    linear_combination -(b.t : ℂ) * hs

section Ring

open Fin.CommRing

variable [NeZero N]

theorem ring_term (hN : 2 ≤ N) (i : Fin N) :
    (translationInvariant N b.interaction).term i = b.projection i (i + 1) := by
  rw [translationInvariant_term_of_le _ hN, interaction, b.placeAlong_projection,
    ringWindow_apply, ringWindow_apply]
  have h₀ : Fin.castLE hN 0 = (0 : Fin N) := Fin.ext rfl
  have h₁ : Fin.castLE hN 1 = (1 : Fin N) := by
    apply Fin.ext
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N)]
    rfl
  rw [h₀, h₁, add_zero]

/-- A common zero-energy vector exists in every ring. -/
theorem ring_zeroSpace (hN : 2 ≤ N) :
    (translationInvariant N b.interaction).zeroSpace ≠ ⊥ := by
  obtain ⟨v, hv, he⟩ := b.vacuum (Fin N)
  rw [zeroSpace_eq_iInf_ker]
  refine (Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv⟩
  rw [Submodule.mem_iInf]
  intro i
  rw [LinearMap.mem_ker, b.ring_term hN, he]

omit [NeZero N] in
private theorem weight_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) (he : ∀ i, e i ≠ i) (f : ι → ℂ) (σ : ι → Fin 2) :
    ∑ i, (b.weight (σ i) (σ (e i)) - b.t) * oneMagnon f σ =
      (1 - 2 * (b.t : ℂ)) * oneMagnon f σ := by
  by_cases hσ : ∃ j, σ = singleDown j
  · obtain ⟨j, rfl⟩ := hσ
    have ht (i : ι) : b.weight (singleDown j i) (singleDown j (e i)) - b.t =
        (if i = j then (b.p : ℂ) - b.t else 0) +
        (if i = e.symm j then (1 - b.p : ℂ) - b.t else 0) := by
      by_cases h : i = j
      · subst j
        have hi : i ≠ e.symm i := fun h ↦ he i (by rw [h, Equiv.apply_symm_apply, ← h])
        simp [weight, singleDown, he, hi]
      by_cases h' : i = e.symm j
      · have h₁ : e i = j := e.eq_symm_apply.mp h'
        rw [ite_eq_left h']
        simp [weight, singleDown, h, h₁]
      have h₁ := mt e.eq_symm_apply.mpr h'
      simp [weight, singleDown, h, h', h₁]
    rw [← Finset.sum_mul]
    simp only [ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  · push Not at hσ
    simp [oneMagnon_eq_zero_of_not_singleDown _ hσ]

/-- The periodic one-magnon equation is a nearest-neighbor difference equation. -/
private theorem ring_mode (hN : 2 ≤ N) (f : Fin N → ℂ) (hf : f 0 ≠ 0) {z : ℂ}
    (hz : ∀ i, f i - b.t * (f (i + 1) + f (i - 1)) = z * f i) :
    z ∈ spectrum ℂ (translationInvariant N b.interaction).hamiltonian := by
  let v : EuclideanSpace ℂ (Fin N → Fin 2) := WithLp.toLp 2 (oneMagnon f)
  have hv : v ≠ 0 := by
    intro he
    have h := congrArg (fun w : EuclideanSpace ℂ (Fin N → Fin 2) ↦ w (singleDown 0)) he
    exact hf (by simpa [v] using h)
  let e := Equiv.addRight (1 : Fin N)
  have he (i : Fin N) : e i ≠ i := by
    have h₁ : (1 : Fin N) ≠ 0 := by
      intro h
      have hu := congrArg Fin.val h
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N), Fin.val_zero] at hu
      omega
    exact fun hi ↦ h₁ (add_left_cancel ((show i + 1 = i from hi).trans (add_zero i).symm))
  apply hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mp
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
  apply PiLp.ext
  intro σ
  rw [LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  simp only [b.ring_term hN, b.projection_apply]
  have hsum : (∑ i, (b.weight (σ i) (σ (e i)) * oneMagnon f σ -
      b.t * oneMagnon f (σ ∘ Equiv.swap i (e i)))) =
      (1 - 2 * (b.t : ℂ)) * oneMagnon f σ + b.t *
        ∑ i, (oneMagnon f σ - oneMagnon f (σ ∘ Equiv.swap i (e i))) := by
    rw [← b.weight_sum e he f σ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  change (∑ i, (b.weight (σ i) (σ (e i)) * oneMagnon f σ -
    b.t * oneMagnon f (σ ∘ Equiv.swap i (e i)))) = z * oneMagnon f σ
  rw [hsum]
  have hmag := oneMagnon_edge_sum e he f σ
  by_cases hσ : ∃ j, σ = singleDown j
  · obtain ⟨j, rfl⟩ := hσ
    simp only [oneMagnon_singleDown] at hmag ⊢
    have hj : f j - b.t * (f (e j) + f (e.symm j)) = z * f j := by
      simpa only [e, Equiv.coe_addRight, Equiv.addRight_symm_apply, sub_eq_add_neg] using hz j
    linear_combination 2 * (b.t : ℂ) * hmag + hj
  · push Not at hσ
    simp only [oneMagnon_eq_zero_of_not_singleDown _ hσ] at hmag ⊢
    linear_combination 2 * (b.t : ℂ) * hmag

/-- The constant one-magnon wave has periodic energy `1 - 2 t`. -/
theorem ring_uniform_mode (hN : 2 ≤ N) :
    ((1 - 2 * b.t : ℝ) : ℂ) ∈ spectrum ℂ (translationInvariant N b.interaction).hamiltonian := by
  apply b.ring_mode hN (fun _ ↦ 1) one_ne_zero
  intro i
  push_cast
  ring

/-- Applying the three-site comparison to the open XXZ bound gives a periodic
lower bound matching the energy of the constant one-magnon mode. -/
theorem ring_isGapped (hN : 3 ≤ N) :
    IsGapped (translationInvariant N b.interaction).hamiltonian 0 (1 - 2 * b.t) := by
  have ht : b.t ≤ 1 / 2 := by
    nlinarith only [b.det, sq_nonneg (b.p - 1 / 2), sq_nonneg (b.t - 1 / 2)]
  have hu := isGapped_translationInvariant_of_chainTranslates b.isStarProjection.nonneg
    b.isStarProjection.le_one (m := 2) (by decide) hN (b.ring_zeroSpace (by omega))
    (b.open_isGapped 2)
  norm_num [cos_pi_div_three] at hu
  rw [intervalGapBound_two (by linarith only [ht])] at hu
  convert hu using 1
  ring

end Ring
end XXZBond

open XXZBond

/-- The isotropic bond is the orthogonal projection onto the two-qubit singlet. -/
def singletBond := isotropic.interaction

theorem singletBond_isStarProjection : IsStarProjection singletBond :=
  isotropic.isStarProjection

/-- The lower bound on the open singlet gap holds in every magnetization sector. -/
theorem open_singlet_gap (m : ℕ) (μ : ℂ)
    (hμ : μ ∈ spectrum ℂ (chainTranslates 2 (m + 1) singletBond).hamiltonian) :
    μ = 0 ∨ ((1 - cos (π / (m + 1)) : ℝ) : ℂ) ≤ μ := by
  simpa [isotropic] using isotropic.open_gap m μ hμ

/-- The lower endpoint is attained by a one-magnon wave. -/
theorem open_singlet_eigenvalue (hm : 0 < m) :
    ((1 - cos (π / (m + 1)) : ℝ) : ℂ) ∈
      spectrum ℂ (chainTranslates 2 (m + 1) singletBond).hamiltonian := by
  simpa [singletBond, isotropic] using isotropic.open_eigenvalue hm

section Ring

open Fin.CommRing

variable [NeZero N]

private theorem cos_shift (hN : 2 ≤ N) (i : Fin N) (a : ℝ) :
    let t := 2 * π / N
    cos (((i + 1).val : ℝ) * t + a) = cos ((i.val + 1 : ℝ) * t + a) := by
  intro t
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have ht : (N : ℝ) * t = 2 * π := by unfold t; field_simp
  rw [← cos_add_nat_mul_two_pi _ ((i.val + 1) / N), ← ht]
  congr 1
  have he := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div (i.val + 1) N)
  push_cast at he
  linarith only [congrArg (fun x ↦ x * t) he]

/-- The first nonconstant Fourier mode gives a positive eigenvalue on the ring. -/
theorem ring_singlet_low_energy (hN : 2 ≤ N) :
    ((1 - cos (2 * π / N) : ℝ) : ℂ) ∈
      spectrum ℂ (translationInvariant N singletBond).hamiltonian := by
  let t := 2 * π / N
  apply isotropic.ring_mode hN (fun i ↦ (cos (i.val * t) : ℂ)) (by simp)
  intro i
  have hp := cos_shift hN i 0
  have hm := cos_shift hN (i - 1) (-t)
  dsimp only at hp hm
  rw [add_zero, add_zero] at hp
  rw [sub_add_cancel] at hm
  change cos (i.val * t + -t) = cos ((((i - 1).val : ℝ) + 1) * t + -t) at hm
  rw [show (((i - 1).val : ℝ) + 1) * t + -t = ((i - 1).val : ℝ) * t by ring] at hm
  change cos (((i + 1).val : ℝ) * t) = cos ((i.val + 1 : ℝ) * t) at hp
  change (cos (i.val * t) : ℂ) - (((1 / 2 : ℝ) : ℂ) * _) = _
  rw [hp, ← hm, add_mul, one_mul, cos_add, cos_add, sin_neg, cos_neg]
  unfold t
  push_cast
  ring

/-- The singlet chain is frustration free on every ring. -/
theorem ring_singlet_zeroSpace (hN : 2 ≤ N) :
    (translationInvariant N singletBond).zeroSpace ≠ ⊥ :=
  isotropic.ring_zeroSpace hN

end Ring

/-- The precise open-chain gap in the ground-space formulation. -/
theorem open_singlet_isGapped (m : ℕ) :
    IsGapped (chainTranslates 2 (m + 1) singletBond).hamiltonian 0 (1 - cos (π / (m + 1))) := by
  simpa [singletBond, isotropic] using isotropic.open_isGapped m

open Filter Topology in
/-- No strictly positive gap holds on all sufficiently large singlet rings. -/
theorem ring_singlet_gapless {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ¬IsGapped (translationInvariant (n + 2) singletBond).hamiltonian 0 δ := by
  have hN : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.cast_le.mpr (show n ≤ n + 2 by omega))
      tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ 2 * π / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hg : Tendsto (fun n : ℕ ↦ 1 - cos (2 * π / ((n + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, cos_zero, sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((continuous_cos.tendsto 0).comp ht)
  filter_upwards [hg.eventually_lt_const hδ] with n hn
  intro h
  have he := (isGapped_iff_spectrum.mp h).2 _ (ring_singlet_low_energy (by omega))
  rw [Complex.ofReal_zero, zero_add, Complex.ofReal_eq_zero, Complex.real_le_real] at he
  have hp : 0 < 1 - cos (2 * π / ((n + 2 : ℕ) : ℝ)) := by
    rw [sub_pos, ← cos_zero]
    apply cos_lt_cos_of_nonneg_of_le_pi le_rfl _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith only [mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  exact hn.not_ge (he.resolve_left hp.ne')

end
end SpinChain
