/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Limits of ground vectors, and symmetry on a continuous family of ground lines

Let `H_n → H` be Hermitian matrices with least eigenvalues `E_n` and `E`. A limit of ground vectors
of `H_n` is a ground vector of `H`: the Rayleigh quotient of `H_n` at a ground vector of `H` bounds
`E_n` from above.

Consequently, if the ground space of `H_t` is a line for each `t` in a connected space and `W`
commutes with every `H_t`, then `W` has the same eigenvalue on all these lines. No continuous choice
of ground vectors is needed: the parameters with a given eigenvalue form a closed set, and there are
finitely many eigenvalues.

## Main results

* `ManyBody.mem_groundSpace_of_tendsto`: limits of ground vectors.
* `ManyBody.span_eq_of_tendsto_groundSpace`: the case of a ground line.
* `ManyBody.exists_eigenvalue_of_groundSpace_eq_span`: a symmetry has one eigenvalue on a connected
  family of ground lines.

These statements are used for paths of gapped Hamiltonians, arXiv:1010.3732, Section II.F.2,
lines 938–991, and Appendix B, lines 2614–2632.
-/

public section

open Filter Matrix
open scoped Topology ComplexOrder

namespace ManyBody

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem posSemidef_sub {H : Matrix α α ℂ} (hH : H.IsHermitian) {E : ℝ}
    (hE : ∀ z ∈ spectrum ℂ H, E ≤ z.re) : (H - (E : ℂ) • 1).PosSemidef :=
  hH.posSemidef_sub_smul_one_of_le_eigenvalues fun i ↦ by
    simpa using hE _ (hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mp
      (hH.hasEigenvalue_toEuclideanLin_iff.mpr ⟨i, rfl⟩))

/-- **A limit of ground vectors is a ground vector.** Let `H_n → H` be Hermitian, with least
eigenvalues `E_n` and `E`. If `u_n → u` and `H_n u_n = E_n u_n`, then `H u = E u`. -/
theorem mem_groundSpace_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {H : ι → Matrix α α ℂ} {H₀ : Matrix α α ℂ} (hH : Tendsto H l (𝓝 H₀))
    (hHn : ∀ n, (H n).IsHermitian) (hH₀ : H₀.IsHermitian) {E : ι → ℝ} {E₀ : ℝ}
    (hE : ∀ n, ∀ z ∈ spectrum ℂ (H n), E n ≤ z.re)
    (hE₀mem : (E₀ : ℂ) ∈ spectrum ℂ H₀) (hE₀ : ∀ z ∈ spectrum ℂ H₀, E₀ ≤ z.re)
    {u : ι → EuclideanSpace ℂ α} {u₀ : EuclideanSpace ℂ α} (hu : Tendsto u l (𝓝 u₀))
    (hmem : ∀ n, u n ∈ groundSpace (H n) (E n)) : u₀ ∈ groundSpace H₀ E₀ := by
  obtain ⟨w, hw, hw0⟩ := (hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mpr
    hE₀mem).exists_hasEigenvector
  replace hw : H₀ *ᵥ w.ofLp = (E₀ : ℂ) • w.ofLp := mem_groundSpace_iff_mulVec.mp hw
  have hww : 0 < star w.ofLp ⬝ᵥ w.ofLp :=
    dotProduct_star_self_pos_iff.mpr fun h ↦ hw0 (WithLp.ofLp_injective 2 h)
  have hu' : Tendsto (fun n ↦ (u n).ofLp) l (𝓝 u₀.ofLp) :=
    ((PiLp.continuous_ofLp 2 _).tendsto u₀).comp hu
  -- the energy of `u_n` is at most that of `w`
  have hle (n : ι) : (star (u n).ofLp ⬝ᵥ H n *ᵥ (u n).ofLp) * (star w.ofLp ⬝ᵥ w.ofLp) ≤
      (star w.ofLp ⬝ᵥ H n *ᵥ w.ofLp) * (star (u n).ofLp ⬝ᵥ (u n).ofLp) := by
    have h := (posSemidef_sub (hHn n) (hE n)).dotProduct_mulVec_nonneg w.ofLp
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg,
      smul_eq_mul] at h
    rw [mem_groundSpace_iff_mulVec.mp (hmem n), dotProduct_smul, smul_eq_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right h (dotProduct_star_self_nonneg _)
  have hform {x : ι → α → ℂ} {x₀ : α → ℂ} (hx : Tendsto x l (𝓝 x₀)) :
      Tendsto (fun n ↦ star (x n) ⬝ᵥ H n *ᵥ x n) l (𝓝 (star x₀ ⬝ᵥ H₀ *ᵥ x₀)) := by
    have hc : Continuous fun p : Matrix α α ℂ × (α → ℂ) ↦ star p.2 ⬝ᵥ p.1 *ᵥ p.2 := by fun_prop
    exact (hc.tendsto (H₀, x₀)).comp (hH.prodMk_nhds hx)
  have hnorm : Tendsto (fun n ↦ star (u n).ofLp ⬝ᵥ (u n).ofLp) l
      (𝓝 (star u₀.ofLp ⬝ᵥ u₀.ofLp)) := by
    have hc : Continuous fun x : α → ℂ ↦ star x ⬝ᵥ x := by fun_prop
    exact (hc.tendsto _).comp hu'
  have hlim := le_of_tendsto_of_tendsto' ((hform hu').mul_const _)
    ((hform tendsto_const_nhds).mul hnorm) hle
  rw [hw, dotProduct_smul, smul_eq_mul, mul_right_comm] at hlim
  have hpos := posSemidef_sub hH₀ hE₀
  have hzero : star u₀.ofLp ⬝ᵥ (H₀ - (E₀ : ℂ) • 1) *ᵥ u₀.ofLp = 0 := by
    refine le_antisymm ?_ (hpos.dotProduct_mulVec_nonneg _)
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, sub_nonpos,
      smul_eq_mul]
    exact le_of_mul_le_mul_right hlim hww
  rw [mem_groundSpace_iff_mulVec, ← sub_eq_zero]
  simpa [sub_mulVec, smul_mulVec] using hpos.dotProduct_mulVec_zero_iff.mp hzero

/-- Let the ground space of `H` be the line of `w`. A nonzero limit of ground vectors along
`H_n → H` spans this line. -/
theorem span_eq_of_tendsto_groundSpace {ι : Type*} {l : Filter ι} [l.NeBot]
    {H : ι → Matrix α α ℂ} {H₀ : Matrix α α ℂ} (hH : Tendsto H l (𝓝 H₀))
    (hHn : ∀ n, (H n).IsHermitian) (hH₀ : H₀.IsHermitian) {E : ι → ℝ} {E₀ : ℝ}
    (hE : ∀ n, ∀ z ∈ spectrum ℂ (H n), E n ≤ z.re)
    (hE₀mem : (E₀ : ℂ) ∈ spectrum ℂ H₀) (hE₀ : ∀ z ∈ spectrum ℂ H₀, E₀ ≤ z.re)
    {u : ι → EuclideanSpace ℂ α} {u₀ w : EuclideanSpace ℂ α} (hu : Tendsto u l (𝓝 u₀))
    (hu₀ : u₀ ≠ 0) (hmem : ∀ n, u n ∈ groundSpace (H n) (E n))
    (hline : groundSpace H₀ E₀ = Submodule.span ℂ {w}) :
    Submodule.span ℂ {w} = Submodule.span ℂ {u₀} := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
    (hline ▸ mem_groundSpace_of_tendsto hH hHn hH₀ hE hE₀mem hE₀ hu hmem)
  have hc : c ≠ 0 := fun h ↦ hu₀ (by rw [h, zero_smul])
  exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) w).symm

/-- **A symmetry has one eigenvalue on a connected family of ground lines.** Let `H_t` be a
continuous family of Hermitian matrices, `t` in a connected space, whose ground space is the line
of `v_t` for each `t`. If `W` commutes with every `H_t`, there is one number `z` with
`W v_t = z v_t` for all `t`. No continuity of `v` is assumed. -/
theorem exists_eigenvalue_of_groundSpace_eq_span {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] [SequentialSpace T] [Nonempty T] {H : T → Matrix α α ℂ}
    (hH : Continuous H) (hHerm : ∀ t, (H t).IsHermitian) {E : T → ℝ}
    (hEmem : ∀ t, (E t : ℂ) ∈ spectrum ℂ (H t)) (hE : ∀ t, ∀ z ∈ spectrum ℂ (H t), E t ≤ z.re)
    {v : T → EuclideanSpace ℂ α} (hline : ∀ t, groundSpace (H t) (E t) = Submodule.span ℂ {v t})
    {W : Matrix α α ℂ} (hW : ∀ t, Commute (H t) W) :
    ∃ z : ℂ, ∀ t, toEuclideanLin W (v t) = z • v t := by
  have hv (t : T) : v t ≠ 0 := fun h0 ↦ by
    have h := hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mpr (hEmem t)
    exact h (show groundSpace (H t) (E t) = ⊥ by rw [hline, h0, Submodule.span_zero_singleton])
  have hinv (t : T) : ∃ z : ℂ, toEuclideanLin W (v t) = z • v t := by
    have h : toEuclideanLin W (v t) ∈ groundSpace (H t) (E t) := by
      have h0 : v t ∈ groundSpace (H t) (E t) := hline t ▸ Submodule.mem_span_singleton_self _
      rw [mem_groundSpace_iff] at h0 ⊢
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, (hW t).eq, toLpLin_mul_same,
        LinearMap.comp_apply, h0, map_smul]
    rw [hline] at h
    exact (Submodule.mem_span_singleton.mp h).imp fun _ ↦ Eq.symm
  choose f hf using hinv
  have hspec (t : T) : f t ∈ spectrum ℂ W :=
    hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mp (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (hf t), hv t⟩)
  have hclosed (z : ℂ) : IsClosed (f ⁻¹' {z}) := by
    refine IsSeqClosed.isClosed fun t t₀ ht ht₀ ↦ ?_
    let u (n : ℕ) := (‖v (t n)‖ : ℂ)⁻¹ • v (t n)
    have hu1 (n : ℕ) : u n ∈ Metric.sphere (0 : EuclideanSpace ℂ α) 1 := by
      simp [u, norm_smul, hv]
    obtain ⟨u₀, hu₀, φ, hφ, hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hu1
    have hWu (n : ℕ) : toEuclideanLin W (u n) = z • u n := by
      rw [map_smul, hf, show f (t n) = z from ht n, smul_comm]
    have hWu₀ : toEuclideanLin W u₀ = z • u₀ := by
      refine tendsto_nhds_unique
        (((toEuclideanLin W).continuous_of_finiteDimensional.tendsto u₀).comp hlim) ?_
      simpa only [Function.comp_def, hWu] using hlim.const_smul z
    have hmem : u₀ ∈ groundSpace (H t₀) (E t₀) :=
      mem_groundSpace_of_tendsto ((hH.tendsto t₀).comp (ht₀.comp hφ.tendsto_atTop))
        (fun _ ↦ hHerm _) (hHerm t₀) (fun _ ↦ hE _) (hEmem t₀) (hE t₀) hlim fun n ↦
          hline (t (φ n)) ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    rw [hline] at hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    have hne : c • v t₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨_, hu₀⟩
    rw [map_smul, hf, smul_comm] at hWu₀
    exact smul_left_injective ℂ hne hWu₀
  let g (t : T) : spectrum ℂ W := ⟨f t, hspec t⟩
  have hfin : Finite (spectrum ℂ W) := W.finite_spectrum
  have hg : Continuous g := continuous_iff_isClosed.mpr fun s _ ↦ by
    have : g ⁻¹' s = ⋃ z ∈ s, f ⁻¹' {(z : ℂ)} := by
      ext t
      simp [g, hspec]
    rw [this]
    exact s.toFinite.isClosed_biUnion fun z _ ↦ hclosed z
  let t₀ : T := Classical.arbitrary T
  refine ⟨f t₀, fun t ↦ ?_⟩
  rw [← show f t = f t₀ from
    congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous g hg t t₀), hf]

end ManyBody
