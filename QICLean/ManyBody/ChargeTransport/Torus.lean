/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.Analysis.Exponential.VectorVariance
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.ValMinAbs
import QICLean.ManyBody.ChargeTransport.Index
import QICLean.ManyBody.Dynamics.RapidDecay

/-!
# The index of charge transport on a discrete torus

The index theorem for sequences of spin systems on the discrete tori `ℤ_L^d` of growing side
length. All errors of the hypotheses decay faster than every power of `L`, uniformly over the
systems, and so does the distance of the transported charge from the integers.

## Main definitions

* `ManyBody.torusGraph` — the nearest-neighbour graph of the discrete torus.
* `ManyBody.torusStrip` — the sites whose `j`-th coordinate is within a distance of a given one.
* `ManyBody.halfTorus` — the sites with `j`-th coordinate in `[0, L / 2)`.

## Main results

* `ManyBody.exists_hasRapidDecay_transportedCharge` — the index theorem.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: spatiall setup` and Theorem
  `thm:main`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

variable {d L : ℕ}

/-- The nearest-neighbour graph of the discrete torus `ℤ_L^d`: two sites are adjacent when they
differ by a unit vector. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section
`sec: spatiall setup`. -/
def torusGraph (d L : ℕ) : SimpleGraph (Fin d → ZMod L) :=
  SimpleGraph.circulantGraph (Set.range fun j ↦ Pi.single j 1)

section

variable [NeZero L]

/-- The strip of sites whose `j`-th coordinate is within `w` of `a`, on the circle `ℤ_L`. -/
def torusStrip (j : Fin d) (a : ZMod L) (w : ℕ) : Finset (Fin d → ZMod L) :=
  {x | (x j - a).valMinAbs.natAbs ≤ w}

theorem mem_torusStrip {j : Fin d} {a : ZMod L} {w : ℕ} {x : Fin d → ZMod L} :
    x ∈ torusStrip j a w ↔ (x j - a).valMinAbs.natAbs ≤ w := by
  simp [torusStrip]

/-- The half torus of sites with `j`-th coordinate in `[0, L / 2)`. Bachmann, Bols, De Roeck and
Fraas, arXiv:1810.07351, Section `sec: spatiall setup`, where it is denoted `Γ`. -/
def halfTorus (j : Fin d) : Finset (Fin d → ZMod L) := {x | (x j).val < L / 2}

omit [NeZero L] in
/-- The triangle inequality on the circle. -/
theorem natAbs_valMinAbs_sub_le (a b c : ZMod L) :
    (a - c).valMinAbs.natAbs ≤ (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := by
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

theorem torusStrip_subset {j : Fin d} {a b : ZMod L} {w w' : ℕ}
    (h : w + (a - b).valMinAbs.natAbs ≤ w') :
    torusStrip j a w ⊆ torusStrip j b w' := fun x hx ↦ by
  rw [mem_torusStrip] at hx ⊢
  exact (natAbs_valMinAbs_sub_le _ a _).trans (by omega)

/-- The `j`-th coordinates of two sites are no further apart than the sites. -/
theorem natAbs_valMinAbs_sub_le_torusGraph_edist (j : Fin d) (x y : Fin d → ZMod L) :
    ((y j - x j).valMinAbs.natAbs : ℕ∞) ≤ (torusGraph d L).edist x y := by
  have hone : ((1 : ZMod L)).valMinAbs.natAbs ≤ 1 := by
    rcases Nat.lt_or_ge L 2 with hL | hL
    · have hL1 : L = 1 := by have := NeZero.ne L; omega
      subst hL1
      rw [Subsingleton.elim (1 : ZMod 1) 0]
      simp
    · have := ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 1) (by omega)
      rw [Nat.cast_one] at this
      simp [this]
  have h := SimpleGraph.natAbs_valMinAbs_sub_le_edist (Γ := torusGraph d L)
    (by decide : 0 < (1 : ℕ)) (fun x ↦ x j) (fun u v huv ↦ ?_) x y
  · simpa using h
  · have hunit (i : Fin d) :
        ((Pi.single i 1 : Fin d → ZMod L) j).valMinAbs.natAbs ≤ 1 := by
      rcases eq_or_ne i j with rfl | hi
      · simpa using hone
      · simp [Pi.single_eq_of_ne hi.symm]
    rw [torusGraph, SimpleGraph.circulantGraph_adj] at huv
    obtain ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩ := huv
    · rw [← ZMod.natAbs_valMinAbs_neg, neg_sub, ← Pi.sub_apply, ← hi]
      exact hunit i
    · rw [← Pi.sub_apply, ← hi]
      exact hunit i

/-- The neighbourhood of a strip is contained in the wider strip. -/
theorem graphNeighborhood_torusStrip_subset (j : Fin d) (a : ZMod L) (w r : ℕ) :
    graphNeighborhood (torusGraph d L) (torusStrip j a w) r ⊆ torusStrip j a (w + r) := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_graphNeighborhood.mp hy
  rw [mem_torusStrip] at hx ⊢
  have h1 : (y j - x j).valMinAbs.natAbs ≤ r := by
    exact_mod_cast (natAbs_valMinAbs_sub_le_torusGraph_edist j x y).trans hxy
  have h2 := natAbs_valMinAbs_sub_le (y j) (x j) a
  omega

omit [NeZero L] in
/-- The coordinates `0` and `L / 2` are at distance `L / 2` on the circle. -/
theorem natAbs_valMinAbs_half : (((L / 2 : ℕ) : ZMod L)).valMinAbs.natAbs = L / 2 := by
  rw [ZMod.valMinAbs_natCast_of_le_half le_rfl, Int.natAbs_natCast]

/-- Sites in the strips around `0` and around `L / 2` have distant `j`-th coordinates. -/
theorem le_natAbs_valMinAbs_sub_of_mem_torusStrip {j : Fin d} {w w' : ℕ} {x y : Fin d → ZMod L}
    (hx : x ∈ torusStrip j 0 w) (hy : y ∈ torusStrip j ((L / 2 : ℕ) : ZMod L) w') :
    L / 2 - (w + w') ≤ (y j - x j).valMinAbs.natAbs := by
  rw [mem_torusStrip] at hx hy
  have h1 := natAbs_valMinAbs_sub_le ((L / 2 : ℕ) : ZMod L) (y j) 0
  have h2 := natAbs_valMinAbs_sub_le (y j) (x j) 0
  rw [sub_zero, natAbs_valMinAbs_half, ← ZMod.natAbs_valMinAbs_neg, neg_sub] at h1
  omega

end

/-- A region of the torus `ℤ_L^d` has at most `(L + 1)^d` sites. -/
theorem card_finset_torus_le [NeZero L] (S : Finset (Fin d → ZMod L)) :
    (S.card : ℝ) ≤ ((L : ℝ) + 1) ^ d := by
  have h1 : (S.card : ℝ) ≤ Fintype.card (Fin d → ZMod L) := by
    exact_mod_cast Finset.card_le_univ S
  refine h1.trans ?_
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  gcongr
  linarith

/-! ### The index theorem -/

universe u

/-- **The index theorem**, in any net of local algebras. Fix the dimension of the torus, a
function `f` of rapid decay and constants `C` and `c > 0`. There is a function `g` of rapid decay
such that the following holds for every side length `L` and every net of local algebras `𝓡` on
the torus `ℤ_L^d`, for instance the supported operators of a spin system or the even algebras of
lattice fermions. Let `q` be local charges with integer eigenvalues, `Q` the charge of the half
torus, `U` a unitary operator and `Ω` a unit vector. Assume

* (i) `U` is almost local: for `A` supported on `S` and every radius `n` there is `R`, supported on
  the `n`-neighbourhood of `S`, with `‖Uᴴ A U - R‖ ≤ f(n) ‖A‖ |S|`;
* (ii) `‖Uᴴ Q U - Q - T₋ - T₊‖ ≤ f(L)` with `T₋` and `T₊` Hermitian, supported on the strips of
  half width `L / 8` around the `j`-th coordinates `0` and `L / 2`, where the choice of `T₋` is such
  that `‖e^{2πi (Q + T₋)} - 1‖ ≤ f(L)` and `‖T₋‖ ≤ C |Λ|`;
* (iii) the variance of `U` in `Ω` is at most `f(L)`;
* (iv) the variance of `Q - K₋ - K₊` in `Ω` is at most `f(L)`, with `K₋` and `K₊` Hermitian,
  supported on the `L / 16`-neighbourhoods of the boundaries `{x_j = 0}` and `{x_j = L / 2 - 1}` of
  the half torus, and of norm at most `C |Λ|`;
* (v) `Ω` is clustering in the `j`-th direction.

Then `⟨Ω, T₋ Ω⟩` is within `g(L)` of an integer. Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, Theorem `thm:main`. The side length need not be even.
The source treats spin systems and lattice fermions on the same footing (Section `sec:setup`,
subsection Locality), through the two properties of a net of local algebras used here. -/
theorem exists_hasRapidDecay_transportedCharge_of_isLocalNet (d : ℕ) {f : ℕ → ℝ}
    (hf : HasRapidDecay f)
    (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] (j : Fin d)
      {ι : Type u} [Fintype ι] [DecidableEq ι]
      {𝓡 : Finset (Fin d → ZMod L) → StarSubalgebra ℂ (Matrix ι ι ℂ)}
      {q : (Fin d → ZMod L) → Matrix ι ι ℂ}
      {U Tm Tp Km Kp : Matrix ι ι ℂ} {Ω : EuclideanSpace ℂ ι},
      IsLocalNet 𝓡 → IsLocalCharge 𝓡 (onSiteCharge q) → U ∈ unitaryGroup ι ℂ → ‖Ω‖ = 1 →
      -- (i)
      (∀ S, ∀ A ∈ 𝓡 S, ∀ n : ℕ,
        ∃ R ∈ 𝓡 (graphNeighborhood (torusGraph d L) S n),
          ‖Uᴴ * A * U - R‖ ≤ f n * ‖A‖ * S.card) →
      -- (ii)
      Tm.IsHermitian → Tp.IsHermitian →
      Tm ∈ 𝓡 (torusStrip j 0 (L / 8)) →
      Tp ∈ 𝓡 (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) →
      ‖Uᴴ * regionCharge q (halfTorus j) * U - regionCharge q (halfTorus j) - Tm - Tp‖ ≤ f L →
      ‖hermitianUnitaryPath (regionCharge q (halfTorus j) + Tm) (2 * Real.pi) - 1‖ ≤ f L →
      ‖Tm‖ ≤ C * Fintype.card (Fin d → ZMod L) →
      -- (iii)
      vectorVariance Ω U ≤ f L →
      -- (iv)
      Km.IsHermitian → Kp.IsHermitian →
      Km ∈ 𝓡
        (graphNeighborhood (torusGraph d L) (torusStrip j 0 0) (L / 16)) →
      Kp ∈ 𝓡 (graphNeighborhood (torusGraph d L)
        (torusStrip j ((L / 2 - 1 : ℕ) : ZMod L) 0) (L / 16)) →
      ‖Km‖ ≤ C * Fintype.card (Fin d → ZMod L) →
      ‖Kp‖ ≤ C * Fintype.card (Fin d → ZMod L) →
      vectorVariance Ω (regionCharge q (halfTorus j) - Km - Kp) ≤ f L →
      -- (v)
      (∀ S S', ∀ A ∈ 𝓡 S, ∀ B ∈ 𝓡 S', ∀ r : ℕ,
        (∀ x ∈ S, ∀ y ∈ S', r ≤ (y j - x j).valMinAbs.natAbs) →
        ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A * B) Ω⟫_ℂ - ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ *
          ⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ ≤
          C * ‖A‖ * ‖B‖ * S.card * S'.card * Real.exp (-(c * r))) →
      ∃ m : ℤ, ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) Tm Ω⟫_ℂ - m‖ ≤ g L := by
  set P : ℕ → ℝ := fun L ↦ ((L : ℝ) + 1) ^ d with hP
  have hP1 (L : ℕ) : 0 ≤ P L := by positivity
  -- the radius `L / 16 - 1`
  have hf1 : HasRapidDecay fun L ↦ |f (L / 2 / 2 / 2 / 2 - 1)| :=
    ((hf.comp_of_le (φ := fun r ↦ r - 1) fun r ↦ by omega).half.half.half.half).abs
  set E : ℕ → ℝ := fun L ↦ |f L| + |f L| + |C| * (P L * (P L * |f (L / 2 / 2 / 2 / 2 - 1)|)) +
    √|f L| + √|f L| + √(|C| * (P L * (P L * Real.exp (-(c * (L / 2 / 2 : ℕ)))))) with hE
  have hErapid : HasRapidDecay E :=
    ((((hf.abs.add hf.abs).add (((hf1.pow_mul _).pow_mul _).const_mul _)).add hf.abs.sqrt).add
      hf.abs.sqrt).add
      ((((hasRapidDecay_exp hc).half.half.pow_mul _).pow_mul _).const_mul _).sqrt
  have hE0 (L : ℕ) : 0 ≤ E L := by positivity
  refine ⟨fun L ↦ (if L < 32 then 1 else 0) + 125 * (E L + |C| * (P L * E L)),
    (hasRapidDecay_ite 32).add ((hErapid.add ((hErapid.pow_mul _).const_mul _)).const_mul _), ?_⟩
  intro L _ j ι _ _ 𝓡 q U Tm Tp Km Kp Ω hR hq hU hΩ hloc hTm hTp hTmS hTpS hT hexp hTmn hvarU hKm
    hKp hKmS hKpS hKmn hKpn hvarK hclus
  have hrest : 0 ≤ 125 * (E L + |C| * (P L * E L)) := by
    have := hE0 L
    have := hP1 L
    positivity
  rcases Nat.lt_or_ge L 32 with hL | hL
  · -- small systems
    set x : ℝ := (⟪Ω, toEuclideanCLM (𝕜 := ℂ) Tm Ω⟫_ℂ).re
    have hx : ((x : ℝ) : ℂ) = ⟪Ω, toEuclideanCLM (𝕜 := ℂ) Tm Ω⟫_ℂ :=
      (isSymmetric_toEuclideanLin_iff.mpr hTm).coe_re_inner_self_apply Ω
    refine ⟨round x, ?_⟩
    beta_reduce
    rw [← hx, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ite_eq_left hL]
    linarith [abs_sub_round x]
  beta_reduce
  rw [ite_eq_right (by omega), zero_add]
  -- the geometry of the strips
  have hcard (S : Finset (Fin d → ZMod L)) : (S.card : ℝ) ≤ P L := card_finset_torus_le S
  have hCcard : C * (Fintype.card (Fin d → ZMod L) : ℝ) ≤ |C| * P L := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_
    gcongr
    exact hcard Finset.univ
  have hdisj : Disjoint (torusStrip j 0 (L / 8))
      (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) := Finset.disjoint_left.mpr fun x hx hx' ↦ by
    have := le_natAbs_valMinAbs_sub_of_mem_torusStrip hx hx'
    simp only [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero] at this
    omega
  have hhalf : (((L / 2 - 1 : ℕ) : ZMod L) - ((L / 2 : ℕ) : ZMod L)).valMinAbs.natAbs ≤ 1 := by
    have h1 : ((L / 2 - 1 : ℕ) : ZMod L) - ((L / 2 : ℕ) : ZMod L) = -((1 : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (by omega)]
      ring
    rw [h1, ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natCast_of_le_half (by omega)]
    simp
  have hKmS' : (graphNeighborhood (torusGraph d L) (torusStrip j 0 0) (L / 16)) ⊆
      torusStrip j 0 (L / 16) := by
    simpa using graphNeighborhood_torusStrip_subset j (0 : ZMod L) 0 (L / 16)
  have hKpS' : (graphNeighborhood (torusGraph d L)
      (torusStrip j ((L / 2 - 1 : ℕ) : ZMod L) 0) (L / 16)) ⊆
      torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 16 + 1) :=
    (graphNeighborhood_torusStrip_subset _ _ 0 (L / 16)).trans (torusStrip_subset (by omega))
  obtain ⟨R₁, hR₁, hR₁n⟩ := hloc _ Km (hR.mono hKmS' hKmS) (L / 16 - 1)
  obtain ⟨R₂, hR₂, hR₂n⟩ := hloc _ Kp (hR.mono hKpS' hKpS) (L / 16 - 1)
  have hεU {K : Matrix ι ι ℂ} (S : Finset (Fin d → ZMod L))
      (hK : ‖K‖ ≤ C * Fintype.card (Fin d → ZMod L)) : f (L / 16 - 1) * ‖K‖ * S.card ≤
        |C| * (P L * (P L * |f (L / 2 / 2 / 2 / 2 - 1)|)) := by
    rw [show L / 2 / 2 / 2 / 2 = L / 16 by omega]
    calc f (L / 16 - 1) * ‖K‖ * S.card ≤ |f (L / 16 - 1)| * (|C| * P L) * P L := by
          gcongr
          · exact le_abs_self _
          · exact hK.trans hCcard
          · exact hcard S
      _ = _ := by ring
  have hsqrt : √|f L| ^ 2 = |f L| := Real.sq_sqrt (abs_nonneg _)
  rw [← totalCharge_onSiteCharge] at hT hexp hvarK
  obtain ⟨m, hm⟩ := exists_int_norm_transportedCharge_sub_le_of_isLocalNet hR hq hdisj subset_rfl
    subset_rfl (fun Z _ ↦ subset_of_onSiteCharge_ne_zero q)
    (fun Z _ ↦ subset_of_onSiteCharge_ne_zero q) hΩ hU
    hTm hTp hKm hKp hTmS hTpS (hR.mono (hKmS'.trans (torusStrip_subset (by simp; omega))) hKmS)
    (hR.mono (hKpS'.trans (torusStrip_subset (by simp; omega))) hKpS)
    (hR.mono ((graphNeighborhood_torusStrip_subset _ _ _ _).trans
      (torusStrip_subset (by simp; omega))) hR₁)
    (hR.mono ((graphNeighborhood_torusStrip_subset _ _ _ _).trans
      (torusStrip_subset (by simp; omega))) hR₂)
    (hTmn.trans hCcard) (hKmn.trans hCcard) (hR₁n.trans (hεU _ hKmn)) (hR₂n.trans (hεU _ hKpn))
    (hT.trans (le_abs_self _)) (hexp.trans (le_abs_self _)) (Real.sqrt_nonneg |f L|)
    (by rw [hsqrt]; exact hvarU.trans (le_abs_self _)) (Real.sqrt_nonneg |f L|)
    (by rw [hsqrt]; exact hvarK.trans (le_abs_self _))
    (ζ := |C| * (P L * (P L * Real.exp (-(c * (L / 2 / 2 : ℕ)))))) (fun A hA B hB ↦ by
      refine (hclus _ _ A hA B hB (L / 2 / 2) fun x hx y hy ↦
        le_trans (by omega) (le_natAbs_valMinAbs_sub_of_mem_torusStrip hx hy)).trans ?_
      calc _ ≤ |C| * ‖A‖ * ‖B‖ * P L * P L * Real.exp (-(c * (L / 2 / 2 : ℕ))) := by
            gcongr
            · exact le_abs_self _
            · exact hcard _
            · exact hcard _
        _ = _ := by ring)
  refine ⟨m, hm.trans (le_of_eq ?_)⟩
  rw [hE]
  ring

/-- **The index theorem.** Fix the dimension of the torus, a function `f` of rapid decay and
constants `C` and `c > 0`. There is a function `g` of rapid decay such that the following holds for
every side length `L` and every spin system on the torus `ℤ_L^d`. Let `q` be on-site charges with
integer eigenvalues, `Q` the charge of the half torus, `U` a unitary operator and `Ω` a unit vector.
Assume

* (i) `U` is almost local: for `A` supported on `S` and every radius `n` there is `R`, supported on
  the `n`-neighbourhood of `S`, with `‖Uᴴ A U - R‖ ≤ f(n) ‖A‖ |S|`;
* (ii) `‖Uᴴ Q U - Q - T₋ - T₊‖ ≤ f(L)` with `T₋` and `T₊` Hermitian, supported on the strips of
  half width `L / 8` around the `j`-th coordinates `0` and `L / 2`, where the choice of `T₋` is such
  that `‖e^{2πi (Q + T₋)} - 1‖ ≤ f(L)` and `‖T₋‖ ≤ C |Λ|`;
* (iii) the variance of `U` in `Ω` is at most `f(L)`;
* (iv) the variance of `Q - K₋ - K₊` in `Ω` is at most `f(L)`, with `K₋` and `K₊` Hermitian,
  supported on the `L / 16`-neighbourhoods of the boundaries `{x_j = 0}` and `{x_j = L / 2 - 1}` of
  the half torus, and of norm at most `C |Λ|`;
* (v) `Ω` is clustering in the `j`-th direction.

Then `⟨Ω, T₋ Ω⟩` is within `g(L)` of an integer. Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, Theorem `thm:main`. The side length need not be even.

This is the case of spin systems, the net `supportedOperators X`, of
`ManyBody.exists_hasRapidDecay_transportedCharge_of_isLocalNet`; lattice fermions are the case of
the even algebras `ManyBody.siteEvenAlgebra`. -/
theorem exists_hasRapidDecay_transportedCharge (d : ℕ) {f : ℕ → ℝ} (hf : HasRapidDecay f)
    (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] (j : Fin d)
      {X : (Fin d → ZMod L) → Type u}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}
      {U Tm Tp Km Kp : Matrix (Config X) (Config X) ℂ} {Ω : EuclideanSpace ℂ (Config X)},
      IsOnSiteCharge q → U ∈ unitaryGroup (Config X) ℂ → ‖Ω‖ = 1 →
      -- (i)
      (∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
        ∃ R ∈ supportedOperators X (graphNeighborhood (torusGraph d L) S n),
          ‖Uᴴ * A * U - R‖ ≤ f n * ‖A‖ * S.card) →
      -- (ii)
      Tm.IsHermitian → Tp.IsHermitian →
      Tm ∈ supportedOperators X (torusStrip j 0 (L / 8)) →
      Tp ∈ supportedOperators X (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) →
      ‖Uᴴ * regionCharge q (halfTorus j) * U - regionCharge q (halfTorus j) - Tm - Tp‖ ≤ f L →
      ‖hermitianUnitaryPath (regionCharge q (halfTorus j) + Tm) (2 * Real.pi) - 1‖ ≤ f L →
      ‖Tm‖ ≤ C * Fintype.card (Fin d → ZMod L) →
      -- (iii)
      vectorVariance Ω U ≤ f L →
      -- (iv)
      Km.IsHermitian → Kp.IsHermitian →
      Km ∈ supportedOperators X
        (graphNeighborhood (torusGraph d L) (torusStrip j 0 0) (L / 16)) →
      Kp ∈ supportedOperators X (graphNeighborhood (torusGraph d L)
        (torusStrip j ((L / 2 - 1 : ℕ) : ZMod L) 0) (L / 16)) →
      ‖Km‖ ≤ C * Fintype.card (Fin d → ZMod L) →
      ‖Kp‖ ≤ C * Fintype.card (Fin d → ZMod L) →
      vectorVariance Ω (regionCharge q (halfTorus j) - Km - Kp) ≤ f L →
      -- (v)
      (∀ S S', ∀ A ∈ supportedOperators X S, ∀ B ∈ supportedOperators X S', ∀ r : ℕ,
        (∀ x ∈ S, ∀ y ∈ S', r ≤ (y j - x j).valMinAbs.natAbs) →
        ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A * B) Ω⟫_ℂ - ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ *
          ⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ ≤
          C * ‖A‖ * ‖B‖ * S.card * S'.card * Real.exp (-(c * r))) →
      ∃ m : ℤ, ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) Tm Ω⟫_ℂ - m‖ ≤ g L := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_transportedCharge_of_isLocalNet.{u} d hf C hc
  exact ⟨g, hg, fun L _ j X _ _ q U Tm Tp Km Kp Ω hq ↦
    h L j (isLocalNet_supportedOperators X) hq.isLocalCharge⟩

end ManyBody
