/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Analysis.Order.LowEnergyPerturbation
public import QICLean.Spectral.LowEnergy.HierarchicalProjection
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Spectral.LowEnergy.Coordinates
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Spectral.Eigenvalue.GlobalGap
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Upper bounds for the gap of an open chain

Changing a unit ground vector `Ω` by a unitary `U` on the first site, chosen with
`Tr (ρ U) = 0` for the regional state `ρ` of `Ω` on that site, gives an orthogonal unit trial
vector. Only the terms meeting the first site change their energy expectation, so the gap above
a unique ground vector is at most `4J` for a range-one interaction with term norms at most `J`
and local dimension at least two. For positive bond terms of norm at most one only the first bond
changes, by at most one, and the gap is at most one.

For positive bond terms of norm at most one and a ground space `G` of any dimension, the argument
is variational. Write the chain as its first `L - m` sites and its last `m` sites. Let `φ` be an
eigenvector for the least eigenvalue of the bonds inside the first `L - m` sites. That eigenvalue
is at most the ground energy, since the other bonds are positive; every product `φ ⊗ χ` then has
energy at most the ground energy plus `m`, since at most `m` bonds meet the last `m` sites. These
products form a space of dimension `q ^ m`; were it larger than `G`, it would contain a nonzero
vector orthogonal to `G`, of energy at least the ground energy plus `γ`. Hence `q ^ m ≤ dim G` for
every natural `m < γ`, and `γ ≤ 1 + log (dim G) / log q`; a ground space of dimension less than
`q`, in particular a unique ground vector, has `γ ≤ 1`.

## Main results

* `ManyBody.Interaction.gap_le_sum_of_mem` — the gap above a unique ground vector is at most the
  energy change of the terms containing one site of dimension at least two.
* `ManyBody.ChainInteraction.gap_le_four_mul_of_range_one` — `Δ ≤ 4J` for a range-one
  interaction.
* `ManyBody.BondInteraction.gap_le_one_of_nonneg_of_le_one` — `Δ ≤ 1` for positive bond terms of
  norm at most one.
* `ManyBody.BondInteraction.pow_le_finrank_ground_of_lt_gap` — `m < γ` implies `m < L` and
  `q ^ m ≤ dim G`.
* `ManyBody.BondInteraction.gap_le_one_of_finrank_lt`,
  `ManyBody.BondInteraction.gap_le_one_add_log_div_log` — `γ ≤ 1` when `dim G < q`, and
  `γ ≤ 1 + log (dim G) / log q`.

## References

* Z. Landau, U. Vazirani and T. Vidick, arXiv:1307.5143v1, `eq:def-ce` and `l:within`,
  `algo53.tex`, lines 291–293 and 509–515.
* I. Arad, A. Kitaev, Z. Landau and U. Vazirani, arXiv:1301.1162v1, Section 5, the normalization
  before equation (4).
* I. Arad, Z. Landau, U. Vazirani and T. Vidick, arXiv:1602.08828v2, Assumption (DG),
  lines 275–279, and the normalization `0 ≤ h_i ≤ 1`, lines 267 and 806.
-/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator ComplexOrder MatrixOrder
  Kronecker

namespace ManyBody

/-- The gap above a unique ground vector is at most the total change of the energies of the terms
whose support contains one given site of dimension at least two. A unitary on that site carries the
ground vector to an orthogonal unit trial vector and changes no other term. -/
theorem Interaction.gap_le_sum_of_mem {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
    {Φ : Interaction X S} (hh : ∀ i, (Φ.term i).IsHermitian) (x : V)
    (hx : 2 ≤ Fintype.card (X x)) {E₀ Δ : ℝ} {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Ω}) {w : ι → ℝ}
    (hw : ∀ i, ∀ φ ψ : EuclideanSpace ℂ (Config X), ‖φ‖ = 1 → ‖ψ‖ = 1 →
      (⟪φ, toEuclideanLin (Φ.term i) φ⟫_ℂ).re - (⟪ψ, toEuclideanLin (Φ.term i) ψ⟫_ℂ).re ≤ w i) :
    Δ ≤ ∑ i with x ∈ S i, w i := by
  classical
  obtain ⟨U, hU⟩ := Matrix.IsHermitian.exists_unitary_trace_mul_eq_zero
    (regionState_isHermitian (X := X) {x} Ω)
      (by simpa [RegionConfig, Fintype.card_pi] using hx)
  let K := place (X := X) {x} (U : Matrix _ _ ℂ)
  have hUunit :
      (U : Matrix (RegionConfig X {x}) (RegionConfig X {x}) ℂ)ᴴ * (U : Matrix _ _ ℂ) = 1 := by
    convert U.property.1 using 1
    ext i j
    simp only [Matrix.one_apply]
    split_ifs <;> rfl
  have hK : Kᴴ * K = 1 := by
    simpa only [K, place_mul, place_conjTranspose, place_one] using
      congrArg (place (X := X) {x}) hUunit
  have hφ : ‖toEuclideanLin K Ω‖ = 1 :=
    (Matrix.norm_toEuclideanLin_of_conjTranspose_mul_self hK Ω).trans hΩ
  have horth : ⟪Ω, toEuclideanLin K Ω⟫_ℂ = 0 := by
    simpa only [K, inner_place] using hU
  have hgap : Δ ≤
      (⟪toEuclideanLin K Ω, toEuclideanLin Φ.hamiltonian (toEuclideanLin K Ω)⟫_ℂ).re - E₀ := by
    simpa [hφ, horth] using
      (hgap.posSemidef_sub_smul_one (Interaction.isHermitian_hamiltonian hh) hΩ
          hspan).gap_le (toEuclideanLin K Ω)
  have hE : (⟪Ω, toEuclideanLin Φ.hamiltonian Ω⟫_ℂ).re = E₀ := by
    have heig : toEuclideanLin Φ.hamiltonian Ω = (E₀ : ℂ) • Ω := by
      rw [← coe_toEuclideanCLM_eq_toEuclideanLin]
      exact (mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self _))
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hsame (i : ι) (hi : x ∉ S i) :
      ⟪toEuclideanLin K Ω, toEuclideanLin (Φ.term i) (toEuclideanLin K Ω)⟫_ℂ =
        ⟪Ω, toEuclideanLin (Φ.term i) Ω⟫_ℂ := by
    have hc := commute_of_mem_supportedOperators_of_disjoint
      (place_mem_supportedOperators (X := X) (U : Matrix _ _ ℂ)) (Φ.mem i)
      (Finset.disjoint_singleton_left.mpr hi)
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← Matrix.toEuclideanLin_mul_apply, ← Matrix.toEuclideanLin_mul_apply, Matrix.mul_assoc,
      ← hc.eq, ← Matrix.mul_assoc, hK, Matrix.one_mul]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun i ↦
      (⟪toEuclideanLin K Ω, toEuclideanLin (Φ.term i) (toEuclideanLin K Ω)⟫_ℂ).re -
        (⟪Ω, toEuclideanLin (Φ.term i) Ω⟫_ℂ).re) (g := fun i ↦ if x ∈ S i then w i else 0)
    fun i _ ↦ by
      split_ifs with hi
      · exact hw i _ _ hφ hΩ
      · simp only [hsame i hi, sub_self, le_refl]
  refine hgap.trans ?_
  rw [← hE, Finset.sum_filter]
  simpa only [LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply, inner_sum,
    Complex.re_sum, Finset.sum_sub_distrib] using hsum

section TrialVector

variable {L q : ℕ} {J E₀ Δ : ℝ} {Ω : EuclideanSpace ℂ (Fin L → Fin q)}

/-- The full-system gap of a nonempty range-one chain with local dimension at least two is
at most four times the interaction norm bound. -/
theorem ChainInteraction.gap_le_four_mul_of_range_one (h : ChainInteraction L q 1)
    (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ J)
    (hL : 0 < L) (hq : 2 ≤ q) (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) :
    Δ ≤ 4 * J := by
  classical
  let x : Fin L := ⟨0, hL⟩
  have hcard : (Finset.univ.filter (fun X : ChainSupport L 1 ↦ x ∈ X.val)).card ≤ 2 := by
    let t := Finset.univ.filter (fun y : Fin L ↦ y.val = 1)
    have ht : t.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
      Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hbound : (Finset.univ.filter (fun X : ChainSupport L 1 ↦ x ∈ X.val)).card ≤
        t.powerset.card := by
      apply Finset.card_le_card_of_injOn (fun X : ChainSupport L 1 ↦ X.val.erase x)
      · refine fun X hX ↦ Finset.mem_powerset.mpr fun y hy ↦ ?_
        have hval := X.property.2 x (Finset.mem_filter.mp hX).2 y (Finset.mem_erase.mp hy).2
        have hy0 : y.val ≠ 0 := fun hy0 ↦ (Finset.mem_erase.mp hy).1 (Fin.ext hy0)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.le_antisymm hval (Nat.one_le_iff_ne_zero.mpr hy0)⟩
      · refine fun X hX Y hY hXY ↦ Subtype.ext ?_
        simpa only [Finset.insert_erase (Finset.mem_filter.mp hX).2,
          Finset.insert_erase (Finset.mem_filter.mp hY).2] using
          congrArg (fun s : Finset (Fin L) ↦ insert x s) hXY
    exact hbound.trans (by
      simpa only [Finset.card_powerset, pow_one] using
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) ht)
  calc
    Δ ≤ ∑ X : ChainSupport L 1 with x ∈ X.val, 2 * J :=
      h.gap_le_sum_of_mem hh x (by simpa using hq) hΩ hgap hspan fun X φ ψ hφ hψ ↦ by
        linarith [(abs_le.mp ((abs_re_inner_toEuclideanLin_le (h.term X) hφ).trans (hhJ X))).2,
          (abs_le.mp ((abs_re_inner_toEuclideanLin_le (h.term X) hψ).trans (hhJ X))).1]
    _ = ((Finset.univ.filter (fun X : ChainSupport L 1 ↦ x ∈ X.val)).card : ℝ) * (2 * J) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (2 * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (mul_nonneg (by norm_num) (h.norm_bound_nonneg hhJ x))
    _ = 4 * J := by ring

/-- An open chain with local dimension at least two and positive nearest-neighbour
contractions has gap at most one above a unique ground vector. This proves the
normalization used in Arad–Kitaev–Landau–Vazirani, arXiv:1301.1162v1, Section 5, before
equation (4).
An endpoint unitary gives an orthogonal unit trial vector. Only the first bond can
change its expectation, and the change is at most one because the bond lies between
zero and the identity. The rank-one gap inequality is essential to the conclusion. -/
theorem BondInteraction.gap_le_one_of_nonneg_of_le_one {L q : ℕ} (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {E₀ Δ : ℝ} {Ω : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Ω‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Ω}) : Δ ≤ 1 := by
  classical
  let x : Fin L := ⟨0, hL⟩
  have hcard : (Finset.univ.filter
      (fun i : Fin (L - 1) ↦ x ∈ interval L i.val (i.val + 2))).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj ↦ Fin.ext <| by
      have hi := mem_interval.mp (Finset.mem_filter.mp hi).2
      have hj := mem_interval.mp (Finset.mem_filter.mp hj).2
      simp only [x] at hi hj
      omega
  calc
    Δ ≤ ∑ i : Fin (L - 1) with x ∈ interval L i.val (i.val + 2), (1 : ℝ) :=
      Φ.gap_le_sum_of_mem (fun i ↦ (Matrix.nonneg_iff_posSemidef.mp (h0 i)).isHermitian) x
        (by simpa using hq) hΩ hgap hspan fun i φ ψ hφ _ ↦ by
          have hψ : 0 ≤ (⟪ψ, toEuclideanLin (Φ.term i) ψ⟫_ℂ).re := by
            simpa only [RCLike.re_to_complex] using
              (isPositive_toEuclideanLin_iff.mpr (h0 i).posSemidef).re_inner_nonneg_right ψ
          linarith [(abs_le.mp ((abs_re_inner_toEuclideanLin_le (Φ.term i) hφ).trans
            ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (h0 i)).mpr (h1 i)))).2]
    _ ≤ 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard

end TrialVector

section GroundDimension

/-- At most `L - c` of the nearest-neighbour terms meet the last `L - c` sites. -/
private theorem card_filter_not_le_le (L c : ℕ) (hc : c ≤ L) :
    (Finset.univ.filter fun i : Fin (L - 1) ↦ ¬ i.val + 2 ≤ c).card ≤ L - c := by
  have h := Finset.card_le_card_of_injOn (t := Finset.range (L - c))
    (s := Finset.univ.filter fun i : Fin (L - 1) ↦ ¬ i.val + 2 ≤ c)
    (fun i : Fin (L - 1) ↦ i.val + 1 - c)
    (by
      intro i hi
      rw [Finset.mem_coe, Finset.mem_filter] at hi
      rw [Finset.mem_coe, Finset.mem_range]
      change i.val + 1 - c < L - c
      have := i.isLt
      have hi' := hi.2
      omega)
    (by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_filter] at hi hj
      have hval : i.val + 1 - c = j.val + 1 - c := hij
      exact Fin.ext (by omega))
  simpa using h

/-- An eigenvector `u` of `K` on the region `B` gives the eigenvectors `u ⊗ χ` of `K ⊗ 1`, one for
every vector `χ` on the complement of `B`. -/
private theorem exists_card_le_finrank_eigenspace_place {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {B : Finset V}
    {K : Matrix (RegionConfig X B) (RegionConfig X B) ℂ} {a : ℝ} {u : RegionConfig X B → ℂ}
    (hu0 : u ≠ 0) (hu : K *ᵥ u = (a : ℂ) • u) :
    Fintype.card (ComplConfig X B) ≤ Module.finrank ℂ (groundSpace (place B K) a) := by
  let T : (ComplConfig X B → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Config X) :=
    { toFun χ := WithLp.toLp 2 fun x ↦ u (cutEquiv X B x).1 * χ (cutEquiv X B x).2
      map_add' _ _ := by ext x; simp [mul_add]
      map_smul' _ _ := by ext x; simp [mul_left_comm] }
  have hT (χ) (p) : T χ ((cutEquiv X B).symm p) = u p.1 * χ p.2 := by
    change u (cutEquiv X B ((cutEquiv X B).symm p)).1 *
      χ (cutEquiv X B ((cutEquiv X B).symm p)).2 = _
    rw [Equiv.apply_symm_apply]
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun χ hχ ↦ by
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hu0
    funext y
    have h := hT χ (a₀, y)
    rw [hχ] at h
    exact (mul_eq_zero.mp h.symm).resolve_left ha₀
  rw [← Module.finrank_fintype_fun_eq_card (R := ℂ), ← LinearMap.finrank_range_of_inj hinj]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨χ, rfl⟩
  rw [mem_groundSpace_iff_mulVec]
  funext x
  obtain ⟨p, rfl⟩ := (cutEquiv X B).symm.surjective x
  have h := congrFun hu p.1
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  rw [place_mulVec_apply, Pi.smul_apply, smul_eq_mul, hT, ← mul_assoc, ← h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Equiv.apply_symm_apply, hT, ← mul_assoc]
  congr 3
  exact congrArg Prod.fst ((cutEquiv X B).apply_symm_apply p)

/-- **The gap is at most logarithmic in the ground-space dimension.** For a
nearest-neighbour chain of `L` sites with terms `0 ≤ h_i ≤ 1`, a gap `γ` above
the least spectral value `μ`, and ground space `G`, every natural `m < γ`
satisfies `m < L` and `q ^ m ≤ dim G`. The positive-contraction normalization
and the gap are those of Arad–Landau–Vazirani–Vidick, arXiv:1602.08828v2, lines 267, 806 and
Assumption (DG), lines 275–279; the source states no bound on `γ`. -/
theorem BondInteraction.pow_le_finrank_ground_of_lt_gap :
    ∀ (L q : ℕ) (Φ : BondInteraction L q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      ∀ m : ℕ, (m : ℝ) < gamma → m < L ∧ q ^ m ≤ Module.finrank ℂ G := by
  classical
  intro L q Φ h0 h1 mu nu gamma H hH hmu hnu hmunu hgap G
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  -- The ground space misses an eigenvector at `nu`, so it is proper.
  have hGlt : Module.finrank ℂ G < q ^ L := by
    obtain ⟨j, hj⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hnu
    have hnot : hH.eigenvectorBasis j ∉ G := by
      intro hmem
      have h0' := (Submodule.mem_spectralSpanLE_iff _ _ _ _).mp hmem j (by rw [hj]; exact hmunu)
      simp [OrthonormalBasis.repr_self] at h0'
    have hne : G ≠ ⊤ := fun htop ↦ hnot (htop ▸ Submodule.mem_top)
    have := Submodule.finrank_lt hne
    simpa [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin] using this
  have hform {A A' : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (h : A ≤ A')
      (x : EuclideanSpace ℂ (Fin L → Fin q)) :
      (⟪x, toEuclideanLin A x⟫_ℂ).re ≤ (⟪x, toEuclideanLin A' x⟫_ℂ).re := by
    simpa [inner_sub_right] using
      (isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp h)).re_inner_nonneg_right x
  have hsq (x : EuclideanSpace ℂ (Fin L → Fin q)) (a : ℝ) :
      (⟪x, (a : ℂ) • x⟫_ℂ).re = a * ‖x‖ ^ 2 := by
    rw [inner_smul_right, Complex.re_ofReal_mul]
    exact congrArg (a * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) x)
  -- The main estimate for cuts with `m ≤ L`.
  have hmain : ∀ m : ℕ, m ≤ L → (m : ℝ) < gamma → q ^ m ≤ Module.finrank ℂ G := by
    intro m hmL hmγ
    set B : Finset (Fin L) := interval L 0 (L - m)
    set S : Finset (Fin (L - 1)) := Finset.univ.filter fun i ↦ i.val + 2 ≤ L - m
    have hsplit : H = Φ.partialHamiltonian S + Φ.partialHamiltonian Sᶜ :=
      (Finset.sum_add_sum_compl S Φ.term).symm
    have hR0 : 0 ≤ Φ.partialHamiltonian Sᶜ := Finset.sum_nonneg fun i _ ↦ h0 i
    have hR1 : Φ.partialHamiltonian Sᶜ ≤ (m : ℂ) • 1 := by
      have hcard : (Sᶜ).card ≤ m := by
        have := card_filter_not_le_le L (L - m) (by omega)
        rw [Finset.compl_filter]
        omega
      calc Φ.partialHamiltonian Sᶜ ≤ ∑ _i ∈ Sᶜ, 1 := Finset.sum_le_sum fun i _ ↦ h1 i
        _ = ((Sᶜ).card : ℂ) • 1 := by rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
        _ ≤ (m : ℂ) • 1 := smul_le_smul_of_nonneg_right (by exact_mod_cast hcard) zero_le_one
    -- the bonds inside the first `L - m` sites and their least eigenvalue `a`
    obtain ⟨K, hK⟩ := exists_eq_place_of_mem_supportedOperators
      (A := Φ.partialHamiltonian S) (D := B) (sum_mem fun i hi ↦ supportedOperators_mono
        (fun v hv ↦ by
          have := (Finset.mem_filter.mp hi).2
          rw [mem_interval] at hv ⊢
          omega) (Φ.mem i))
    have hKh : K.IsHermitian := place_injective B (by
      rw [place_conjTranspose, ← hK]
      exact (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian)
    obtain ⟨a, u, hu, hu1, hKa⟩ := exists_unit_eigenvector_minEigenvalue hKh
    have hlow : (a : ℂ) • 1 ≤ H := by
      have h2 : (a : ℂ) • 1 ≤ Φ.partialHamiltonian S := by
        rw [hK, Matrix.le_iff, ← place_one (D := B), ← place_smul, ← place_sub]
        exact posSemidef_place hKa
      exact h2.trans (by rw [hsplit]; exact le_add_of_nonneg_right hR0)
    have ha : a ≤ mu := by
      obtain ⟨j, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hmu
      have h := hform hlow (hH.eigenvectorBasis j)
      rw [mem_groundSpace_iff.mp (eigenvectorBasis_mem_groundSpace hH rfl), hsq] at h
      rw [map_smul, toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, hsq] at h
      simpa using h
    have hcard : q ^ m ≤ Module.finrank ℂ (groundSpace (place B K) a) := by
      refine le_of_eq_of_le ?_ (exists_card_le_finrank_eigenspace_place
        (fun h ↦ by simp [h] at hu1) hu)
      rw [Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Finset.card_univ,
        Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, card_interval_zero,
        min_eq_right (Nat.sub_le L m), Nat.sub_sub_self hmL]
    refine hcard.trans (Submodule.finrank_le_finrank_of_quadratic_window
      (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) H).toLinearMap G _ (μ := mu) (c := m) hmγ
      (fun w hw ↦ hH.mul_norm_sq_le_re_inner_of_mem_orthogonal_ground hgap hw) fun v hv ↦ ?_)
    have h := hform (add_le_add_right hR1 (Φ.partialHamiltonian S)) v
    rw [← hsplit, map_add, LinearMap.add_apply, inner_add_right, hK,
      mem_groundSpace_iff.mp hv, Complex.add_re, hsq] at h
    refine h.trans ?_
    have h1 : toEuclideanLin ((m : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) v =
        ((m : ℝ) : ℂ) • v := by simp [toLpLin_one]
    rw [h1, hsq, ← add_mul]
    gcongr
  intro m hmγ
  have hmL : m < L := by
    by_contra hLm
    push Not at hLm
    have hLγ : (L : ℝ) < gamma := lt_of_le_of_lt (by exact_mod_cast hLm) hmγ
    have := hmain L le_rfl hLγ
    omega
  exact ⟨hmL, hmain m hmL.le hmγ⟩

/-- **A ground space of dimension below the local dimension has gap at most
one.** In particular a unique ground state has gap at most one.
Arad–Landau–Vazirani–Vidick, arXiv:1602.08828v2, Assumption (DG), lines 275–279. -/
theorem BondInteraction.gap_le_one_of_finrank_lt (L q : ℕ)
    (Φ : BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ) :
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    Module.finrank ℂ G < q → gamma ≤ 1 := by
  intro H hH hmu hnu hmunu hgap G hlt
  by_contra hγ
  push Not at hγ
  have := (BondInteraction.pow_le_finrank_ground_of_lt_gap L q Φ h0 h1 mu nu gamma hmu hnu
    hmunu hgap 1 (by exact_mod_cast hγ)).2
  rw [pow_one] at this
  exact (not_le.mpr hlt) this

/-- **Logarithmic gap bound.** The gap above the ground space of dimension `r`
satisfies `γ ≤ 1 + log r / log q`. Arad–Landau–Vazirani–Vidick, arXiv:1602.08828v2,
Assumption (DG), lines 275–279, with the normalization `0 ≤ h_i ≤ 1` of lines 267 and 806. -/
theorem BondInteraction.gap_le_one_add_log_div_log (L q : ℕ)
    (Φ : BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ) :
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    gamma ≤ 1 + Real.log (Module.finrank ℂ G : ℝ) / Real.log q := by
  intro H hH hmu hnu hmunu hgap G
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hGne : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hr : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr hGne
  have hlogr : 0 ≤ Real.log (Module.finrank ℂ G : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hr)
  rcases le_or_gt gamma 0 with hγ | hγ
  · have := div_nonneg hlogr hlogq.le
    linarith
  set m := ⌈gamma⌉₊ - 1
  have hceil : 1 ≤ ⌈gamma⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hγ).ne'
  have hm : (m : ℝ) = ⌈gamma⌉₊ - 1 := by
    rw [Nat.cast_sub hceil, Nat.cast_one]
  have hmγ : (m : ℝ) < gamma := by
    rw [hm]
    linarith [Nat.ceil_lt_add_one hγ.le]
  have hpow := (BondInteraction.pow_le_finrank_ground_of_lt_gap L q Φ h0 h1 mu nu gamma hmu
    hnu hmunu hgap m hmγ).2
  have hlog : (m : ℝ) * Real.log q ≤ Real.log (Module.finrank ℂ G : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  have hdiv : (m : ℝ) ≤ Real.log (Module.finrank ℂ G : ℝ) / Real.log q :=
    (le_div_iff₀ hlogq).mpr hlog
  have hceil_le : gamma ≤ ⌈gamma⌉₊ := Nat.le_ceil gamma
  linarith

end GroundDimension

end ManyBody
