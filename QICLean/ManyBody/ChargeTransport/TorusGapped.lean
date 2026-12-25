/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Torus
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.PatchClustering
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.Analysis.Exponential.ProjectionCompression
import QICLean.ManyBody.ChargeTransport.PatchIndex
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Hamiltonian.GroundPatch

/-!
# The index of charge transport for gapped ground states on the torus

An interaction of bounded range and bounded strength on the discrete torus is uniformly local, and a
term of range `R` is supported inside the half torus, outside it, or in one of the two strips of
half width `2 R` around its boundaries. For a low-energy patch `P` of a charge-conserving
Hamiltonian of this kind, an almost local unitary operator that almost commutes with `P` moves a
charge `T₋` through a boundary for which `tr(P T₋)` is close to an integer. A unique gapped ground
state is the case of rank one.

## Main definitions

* `ManyBody.IsTorusTransport` — the assumptions on the unitary operator and on the transported
  charges.

## Main results

* `ManyBody.card_edist_eq_torusGraph_le` — the spheres of the torus grow polynomially.
* `ManyBody.isUniformlyLocal_torusGraph` — interactions of finite range and strength on the torus
  are uniformly local.
* `ManyBody.subset_halfTorus_or_subset_torusStrip` — the terms crossing the boundary of the half
  torus.
* `ManyBody.exists_hasRapidDecay_trace_transportedCharge_torus` — the index theorem for a low-energy
  patch.
* `ManyBody.exists_hasRapidDecay_transportedCharge_of_isGapped` — the index theorem for a unique
  gapped ground state.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: case of gapped`, Proposition
  `prop:Ks`, and Theorem `thm:main`.
* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Theorem `thm:Index`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace Nat

namespace ManyBody

variable {d L : ℕ} [NeZero L]

/-! ### The geometry of the torus -/

/-- A ball of radius `r` in the torus has at most `(2 r + 1)^d` sites. -/
theorem card_graphBall_torusGraph_le (x : Fin d → ZMod L) (r : ℕ) :
    (graphBall (torusGraph d L) x r).card ≤ (2 * r + 1) ^ d := by
  have hcoord (a : ZMod L) :
      (Finset.univ.filter fun b : ZMod L ↦ (b - a).valMinAbs.natAbs ≤ r).card ≤ 2 * r + 1 := by
    have h : (Finset.univ.filter fun b : ZMod L ↦ (b - a).valMinAbs.natAbs ≤ r).card ≤
        (Finset.Icc (-(r : ℤ)) r).card := by
      refine Finset.card_le_card_of_injOn (fun b ↦ (b - a).valMinAbs) (fun b hb ↦ ?_) ?_
      · have := (Finset.mem_filter.mp hb).2
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · intro b _ b' _ h
        exact sub_left_injective (ZMod.injective_valMinAbs h)
    refine h.trans ?_
    rw [Int.card_Icc]
    omega
  calc (graphBall (torusGraph d L) x r).card
      ≤ (Fintype.piFinset fun j ↦
          Finset.univ.filter fun b : ZMod L ↦ (b - x j).valMinAbs.natAbs ≤ r).card := by
        refine Finset.card_le_card fun y hy ↦ ?_
        rw [mem_graphBall] at hy
        simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun j ↦ by exact_mod_cast (natAbs_valMinAbs_sub_le_torusGraph_edist j x y).trans hy
    _ ≤ ∏ _j : Fin d, (2 * r + 1) := by
        rw [Fintype.card_piFinset]
        exact Finset.prod_le_prod fun j _ ↦ hcoord (x j)
    _ = _ := by simp

/-- The sphere of radius `r` in the torus has at most `2^d (r + 1)^d` sites. -/
theorem card_edist_eq_torusGraph_le (x : Fin d → ZMod L) (r : ℕ) :
    ((Finset.univ.filter fun y ↦ (torusGraph d L).edist x y = r).card : ℝ) ≤
      2 ^ d * ((r : ℝ) + 1) ^ d := by
  have h : (Finset.univ.filter fun y ↦ (torusGraph d L).edist x y = r).card ≤ (2 * r + 1) ^ d :=
    (Finset.card_le_card fun y hy ↦
      mem_graphBall.mpr (Finset.mem_filter.mp hy).2.le).trans (card_graphBall_torusGraph_le x r)
  calc _ ≤ (((2 * r + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ (2 * ((r : ℝ) + 1)) ^ d := by
        push_cast
        gcongr
        linarith
    _ = _ := mul_pow _ _ _

/-- **Finite range and finite interaction strength.** Let the terms of an interaction on the torus
have distinct nonempty supports of diameter at most `R`, and norms at most `J`. Then the interaction
is uniformly local with constants that depend on `d`, `R` and `J` only. These are the assumptions on
the Hamiltonian in Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section
`sec: case of gapped`. -/
theorem isUniformlyLocal_torusGraph {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)}
    {Φ : Interaction X T} {R : ℕ} {J : ℝ} (hT : Function.Injective T) (hne : ∀ i, (T i).Nonempty)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (torusGraph d L).edist x y ≤ R)
    (hJ : ∀ i, ‖Φ.term i‖ ≤ J) (hJ0 : 0 ≤ J) :
    IsUniformlyLocal (torusGraph d L) Φ R ((2 * R + 1) ^ d) (2 ^ (2 * R + 1) ^ d * J) (2 ^ d)
      d where
  nonempty := hne
  edist_le := hR
  card_le i := by
    obtain ⟨x, hx⟩ := hne i
    exact (Finset.card_le_card fun y hy ↦ mem_graphBall.mpr (hR i x hx y hy)).trans
      (card_graphBall_torusGraph_le x R)
  sum_norm_le x := by
    have hcard : (Finset.univ.filter fun i ↦ x ∈ T i).card ≤ 2 ^ (2 * R + 1) ^ d := by
      calc (Finset.univ.filter fun i ↦ x ∈ T i).card
          ≤ (graphBall (torusGraph d L) x R).powerset.card :=
            Finset.card_le_card_of_injOn T (fun i hi ↦ Finset.mem_powerset.mpr fun y hy ↦
              mem_graphBall.mpr (hR i x (Finset.mem_filter.mp hi).2 y hy)) hT.injOn
        _ ≤ _ := by
            rw [Finset.card_powerset]
            exact Nat.pow_le_pow_right two_pos (card_graphBall_torusGraph_le x R)
    refine (Finset.sum_le_card_nsmul _ _ J fun i _ ↦ hJ i).trans ?_
    rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast hcard
  card_sphere_le := card_edist_eq_torusGraph_le

/-- On the circle, a step of length at most `R` from `[0, L / 2)` to `[L / 2, L)` starts within `R`
of `0` or of `L / 2`. -/
private theorem natAbs_valMinAbs_le_or_of_crossing {R : ℕ} {a b : ZMod L} (ha : a.val < L / 2)
    (hb : L / 2 ≤ b.val) (hab : (b - a).valMinAbs.natAbs ≤ R) :
    (a - 0).valMinAbs.natAbs ≤ R ∨ (a - ((L / 2 : ℕ) : ZMod L)).valMinAbs.natAbs ≤ R := by
  have hbL := b.val_lt
  have hh : ((L / 2 : ℕ) : ZMod L).val = L / 2 := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub (by omega)] at hab
  rw [sub_zero, ← ZMod.natAbs_valMinAbs_neg (a - _), neg_sub, ZMod.valMinAbs_natAbs_eq_min,
    ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub (by omega), hh]
  omega

/-- A set of diameter at most `R` lies inside the half torus, outside it, or in one of the strips of
half width `2 R` around the coordinates `0` and `L / 2`. -/
theorem subset_halfTorus_or_subset_torusStrip (j : Fin d) {R : ℕ} {S : Finset (Fin d → ZMod L)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, (torusGraph d L).edist x y ≤ R) :
    S ⊆ halfTorus j ∨ Disjoint S (halfTorus j) ∨ S ⊆ torusStrip j 0 (2 * R) ∨
      S ⊆ torusStrip j ((L / 2 : ℕ) : ZMod L) (2 * R) := by
  by_cases h₁ : S ⊆ halfTorus j
  · exact Or.inl h₁
  by_cases h₂ : Disjoint S (halfTorus j)
  · exact Or.inr (Or.inl h₂)
  obtain ⟨y, hyS, hy⟩ := Finset.not_subset.mp h₁
  obtain ⟨x, hxS, hx⟩ := Finset.not_disjoint_iff.mp h₂
  have hdist (z : Fin d → ZMod L) (hz : z ∈ S) : (z j - x j).valMinAbs.natAbs ≤ R := by
    exact_mod_cast (natAbs_valMinAbs_sub_le_torusGraph_edist j x z).trans (hS x hxS z hz)
  have hsub {a : ZMod L} (ha : (x j - a).valMinAbs.natAbs ≤ R) : S ⊆ torusStrip j a (2 * R) :=
    fun z hz ↦ by
      rw [mem_torusStrip]
      have := natAbs_valMinAbs_sub_le (z j) (x j) a
      have := hdist z hz
      omega
  simp only [halfTorus, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx hy
  rcases natAbs_valMinAbs_le_or_of_crossing hx hy (hdist y hyS) with h | h
  exacts [Or.inr (Or.inr (Or.inl (hsub h))), Or.inr (Or.inr (Or.inr (hsub h)))]

/-! ### The index theorem -/

/-- **Charge transport on the torus.** The unitary operator `U` moves charge through the two
boundaries of the half torus `{0 ≤ x_j < L / 2}` by `T₋` and `T₊`, with errors measured by the
function `f` and almost preserving the range of the projection `P`:

* `U` is almost local: an observable on `S` is mapped to one within distance `n` of `S`, up to
  `f(n)`;
* the transported charge `Uᴴ Q U - Q` is, up to `f(L)`, the sum of `T₋` and `T₊`, supported in the
  strips of half width `r` around the two boundaries;
* `T₋` is normalized by `e^{2πi(Q + T₋)} = 1` up to `f(L)`, and `‖T₋‖ ≤ C L^d`;
* `U` commutes with `P` up to `f(L)`.

Here `Q` is the charge `Q (halfTorus j)` of the half torus for a function `Q` of the regions:
`regionCharge q` for on-site charges, `totalCharge q` for local charges. Bachmann, Bols, De Roeck
and Fraas, arXiv:2001.06458, Assumption `ass: unitary` with eqs. `eq: splitting` and
`choice of T-`. -/
structure IsTorusTransport [NeZero L] {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (Q : Finset (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ)
    (j : Fin d)
    (r : ℕ) (f : ℕ → ℝ) (C : ℝ) (P U Tm Tp : Matrix (Config X) (Config X) ℂ) : Prop where
  /-- The operator `U` is unitary. -/
  mem_unitaryGroup : U ∈ unitaryGroup (Config X) ℂ
  /-- The operator `U` is almost local. -/
  exists_norm_conj_sub_le : ∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
    ∃ A' ∈ supportedOperators X (graphNeighborhood (torusGraph d L) S n),
      ‖Uᴴ * A * U - A'‖ ≤ f n * ‖A‖ * S.card
  /-- The charge transported through the first boundary is Hermitian. -/
  isHermitian_minus : Tm.IsHermitian
  /-- The charge transported through the second boundary is Hermitian. -/
  isHermitian_plus : Tp.IsHermitian
  /-- The operator `T₋` is supported near the first boundary. -/
  minus_mem : Tm ∈ supportedOperators X (torusStrip j 0 r)
  /-- The operator `T₊` is supported near the second boundary. -/
  plus_mem : Tp ∈ supportedOperators X (torusStrip j ((L / 2 : ℕ) : ZMod L) r)
  /-- The transported charge splits into the contributions of the two boundaries. -/
  norm_conj_sub_le :
    ‖Uᴴ * Q (halfTorus j) * U - Q (halfTorus j) - Tm - Tp‖ ≤ f L
  /-- The additive constant in `T₋` is fixed by the integrality of the spectrum of `Q + T₋`. -/
  norm_exp_sub_one_le :
    ‖hermitianUnitaryPath (Q (halfTorus j) + Tm) (2 * Real.pi) - 1‖ ≤ f L
  /-- The transported charge is at most proportional to the volume. -/
  norm_minus_le : ‖Tm‖ ≤ C * Fintype.card (Fin d → ZMod L)
  /-- The operator `U` almost preserves the range of `P`. -/
  norm_commutator_le : ‖U * P - P * U‖ ≤ f L

/-- The `r`-neighbourhood of a set of diameter at most `R` has diameter at most `R + 2 r`. -/
private theorem edist_le_of_mem_graphNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {R r : ℕ} (hS : ∀ x ∈ S, ∀ y ∈ S, G.edist x y ≤ R) :
    ∀ x ∈ graphNeighborhood G S r, ∀ y ∈ graphNeighborhood G S r,
      G.edist x y ≤ ((R + 2 * r : ℕ) : ℕ∞) := fun x hx y hy ↦ by
  obtain ⟨a, ha, hax⟩ := mem_graphNeighborhood.mp hx
  obtain ⟨b, hb, hby⟩ := mem_graphNeighborhood.mp hy
  calc G.edist x y ≤ G.edist x b + G.edist b y := G.edist_triangle
    _ ≤ G.edist x a + G.edist a b + G.edist b y := add_le_add_left G.edist_triangle _
    _ ≤ r + R + r :=
        add_le_add (add_le_add (SimpleGraph.edist_comm.trans_le hax) (hS a ha b hb)) hby
    _ = ((R + 2 * r : ℕ) : ℕ∞) := by push_cast; ring

/-- **The rational index on the torus, for charges of finite range.** Fix the dimension of the
torus, a gap `γ`, a width `w` with `γ > 2 w`, a rank `p ≥ 1`, the constants of a uniformly local
interaction, a range `R_q` and a bound `m` on the norms of the charges `q_Z`, a function `f` of
rapid decay and a constant `C`. There is a function `g` of rapid decay such that the following holds
for every side length `L`, every direction `j` and every spin system on the torus `ℤ_L^d`. Let `P`
be a low-energy patch of rank `p` and width `w` below the gap `γ` of the Hamiltonian of such an
interaction with Hermitian terms, each conserving the total charge, and let the charges have range
`R_q`. Let `U` be a unitary operator that is almost local, almost commutes with `P`, and transports
the charge `Q_Γ` of the half torus through its two boundaries by `T₋` and `T₊`, see
`IsTorusTransport`. Then `tr(P T₋)` is within `g(L)` of an integer. Bachmann, Bols, De Roeck and
Fraas, arXiv:2001.06458, Theorem `thm:Index`, for the torus.

The constants `2^d` and `d` in the uniform locality are those of the growth of the torus, see
`card_edist_eq_torusGraph_le`.

**Scope restriction (spin systems):** the source treats spin systems and lattice fermions on the
same footing; this is the statement for spin systems, with the charges of Section `sec:charge`. See
`docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_trace_transportedCharge_torus_of_hasChargeRange (d : ℕ) {w γ : ℝ}
    (hγ0 : 0 < γ) (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ m : ℝ) (Rq : ℕ)
    {f : ℕ → ℝ} (hf : HasRapidDecay f) (C : ℝ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] (j : Fin d)
      {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction X T}
      {q : Finset (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}
      {P U Tm Tp : Matrix (Config X) (Config X) ℂ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators X) q → HasChargeRange (torusGraph d L) q Rq →
      (∀ Z, ‖q Z‖ ≤ m) → (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      IsTorusTransport (totalCharge q) j (L / 8) f C P U Tm Tp →
      ∃ k : ℤ, ‖(P * Tm).trace - k‖ ≤ g L := by
  obtain ⟨C₀, c, hC₀, hc, hidx⟩ :=
    exists_int_norm_trace_transportedCharge_sub_le_of_isLowEnergyPatch_of_hasChargeRange hγ0 hγ R
      vR b₀ (2 ^ d) m d Rq
  set P : ℕ → ℝ := fun L ↦ ((L : ℝ) + 1) ^ d with hP
  have hP1 (L : ℕ) : 1 ≤ P L := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
  have he₁ : HasRapidDecay fun r ↦ Real.exp (-(c * √r)) := by
    simpa only [Real.sqrt_eq_rpow] using hasRapidDecay_exp_rpow hc one_half_pos
  set F : ℕ → ℝ := fun L ↦ |f L| + |f L| + P L * |f (L / 2 / 16)| + |f L| +
    Real.exp (-(c * √(L / 16 : ℕ))) + Real.exp (-(c * (L / 16 : ℕ))) with hF
  have hf32 : HasRapidDecay fun L ↦ |f (L / 2 / 16)| :=
    (hf.div_two_pow 4).half.abs
  have hFrapid : HasRapidDecay F :=
    ((((hf.abs.add hf.abs).add (hf32.pow_mul d)).add hf.abs).add
      (he₁.div_two_pow 4)).add
        ((hasRapidDecay_exp hc).div_two_pow 4)
  set R' := R + 2 * Rq with hR'
  refine ⟨fun L ↦ (if L < 128 * (R' + 1) then 1 else 0) + C₀ * (p ! * p ^ 2) * (1 + |C|) * 4 *
    (P L * (P L * (P L * F L))), (hasRapidDecay_ite _).add
      ((((hFrapid.pow_mul d).pow_mul d).pow_mul d).const_mul _), ?_⟩
  intro L _ j X _ _ ι _ T Φ q Pr U Tm Tp hΦ hHerm hq hqR hm hcons hPr hp
    ⟨hU, hloc, hTm, hTp, hTmS, hTpS, hT, hexp, hTmn, hvar⟩
  have hF0 : 0 ≤ F L := by
    have := hP1 L
    positivity
  have hP0 : 0 ≤ P L := zero_le_one.trans (hP1 L)
  have hrest : 0 ≤ C₀ * (p ! * p ^ 2) * (1 + |C|) * 4 * (P L * (P L * (P L * F L))) := by positivity
  rcases Nat.lt_or_ge L (128 * (R' + 1)) with hL | hL
  · obtain ⟨x, hx⟩ := exists_real_trace_mul hPr.isStarProjection hTm
    refine ⟨round x, ?_⟩
    beta_reduce
    rw [hx, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ite_eq_left hL]
    linarith [abs_sub_round x]
  beta_reduce
  rw [ite_eq_right (by omega), zero_add]
  have hcard (S : Finset (Fin d → ZMod L)) : (S.card : ℝ) ≤ P L := card_finset_torus_le S
  have hCcard : C * (Fintype.card (Fin d → ZMod L) : ℝ) ≤ |C| * P L := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_
    gcongr
    exact hcard Finset.univ
  have hstrip (a : ZMod L) (n : ℕ) (hn : 2 * R' + L / 16 + n ≤ L / 8) :
      graphNeighborhood (torusGraph d L)
        (graphNeighborhood (torusGraph d L) (torusStrip j a (2 * R')) (L / 16)) n ⊆
      torusStrip j a (L / 8) :=
    ((graphNeighborhood_mono_left (graphNeighborhood_torusStrip_subset j a _ _)).trans
      (graphNeighborhood_torusStrip_subset j a _ _)).trans (torusStrip_subset (by simpa using hn))
  have hloc' (a : ZMod L) : ∀ A ∈ supportedOperators X
      (graphNeighborhood (torusGraph d L) (torusStrip j a (2 * R')) (L / 16)),
      ∃ A' ∈ supportedOperators X (torusStrip j a (L / 8)),
        ‖Uᴴ * A * U - A'‖ ≤ P L * |f (L / 2 / 16)| * ‖A‖ := fun A hA ↦ by
    obtain ⟨A', hA', h⟩ := hloc _ A hA (L / 2 / 16)
    refine ⟨A', supportedOperators_mono (hstrip a _ (by omega)) hA', h.trans ?_⟩
    calc _ ≤ |f (L / 2 / 16)| * ‖A‖ * P L := by
          gcongr
          · exact le_abs_self _
          · exact hcard _
      _ = _ := by ring
  have hsub (a : ZMod L) : graphNeighborhood (torusGraph d L) (torusStrip j a (2 * R')) (L / 16) ⊆
      torusStrip j a (L / 8) := by simpa using hstrip a 0 (by omega)
  have hgeo (i : ι) : graphNeighborhood (torusGraph d L) (T i) Rq ⊆ halfTorus j ∨
      Disjoint (T i) (halfTorus j) ∨ T i ⊆ torusStrip j 0 (2 * R') ∨
      T i ⊆ torusStrip j ((L / 2 : ℕ) : ZMod L) (2 * R') := by
    rcases subset_halfTorus_or_subset_torusStrip j
      (edist_le_of_mem_graphNeighborhood (r := Rq) (hΦ.edist_le i)) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (h.mono_left subset_graphNeighborhood))
    · exact Or.inr (Or.inr (Or.inl (subset_graphNeighborhood.trans h)))
    · exact Or.inr (Or.inr (Or.inr (subset_graphNeighborhood.trans h)))
  obtain ⟨k, hk⟩ := hidx hΦ hHerm hq hqR hm hcons hPr hp hp1 (Γ := halfTorus j) (r := L / 16)
    hgeo (hsub _) (hsub _) (by omega) (fun x hx y hy ↦ le_trans (by
      have := le_natAbs_valMinAbs_sub_of_mem_torusStrip
        (graphNeighborhood_torusStrip_subset j _ _ _ hx)
        (graphNeighborhood_torusStrip_subset j _ _ _ hy)
      exact_mod_cast (show L / 16 ≤ _ by omega)) (natAbs_valMinAbs_sub_le_torusGraph_edist j x y))
    hU hTm hTp hTmS hTpS (hTmn.trans hCcard) (by positivity) (hloc' _) (hloc' _)
    (hT.trans (le_abs_self _)) (hexp.trans (le_abs_self _))
    (hvar.trans (le_abs_self _))
  refine ⟨k, hk.trans ?_⟩
  have h1 : 1 + |C| * P L ≤ (1 + |C|) * P L := by linarith [hP1 L]
  have h2 : 1 + (Fintype.card (Fin d → ZMod L) : ℝ) ≤ 2 * P L := by
    have := hcard Finset.univ
    rw [Finset.card_univ] at this
    linarith [hP1 L]
  calc _ ≤ C₀ * (p ! * p ^ 2) * ((1 + |C|) * P L) * (2 * P L) ^ 2 * F L := by gcongr
    _ = _ := by ring

/-- **The rational index on the torus.** Fix the dimension of the torus, a gap `γ`, a width `w` with
`γ > 2 w`, a rank `p ≥ 1`, the constants of a uniformly local interaction, a bound `m` on the
on-site charges, a function `f` of rapid decay and a constant `C`. There is a function `g` of rapid
decay such that the following holds for every side length `L`, every direction `j` and every spin
system on the torus `ℤ_L^d`. Let `P` be a low-energy patch of rank `p` and width `w` below the gap
`γ` of the Hamiltonian of such an interaction with Hermitian terms, each conserving the total
charge. Let `U` be a unitary operator that is almost local, almost commutes with `P`, and transports
charge through the two boundaries of the half torus by `T₋` and `T₊`, see `IsTorusTransport`. Then
`tr(P T₋)` is within `g(L)` of an integer. The case `R_q = 0` of
`exists_hasRapidDecay_trace_transportedCharge_torus_of_hasChargeRange`. Bachmann, Bols, De Roeck
and Fraas, arXiv:2001.06458, Theorem `thm:Index`, for the torus.

**Scope restriction (spin systems):** the source treats spin systems and lattice fermions on the
same footing; this is the statement for spin systems. See
`docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_trace_transportedCharge_torus (d : ℕ) {w γ : ℝ} (hγ0 : 0 < γ)
    (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ m : ℝ) {f : ℕ → ℝ}
    (hf : HasRapidDecay f) (C : ℝ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] (j : Fin d)
      {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction X T}
      {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}
      {P U Tm Tp : Matrix (Config X) (Config X) ℂ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      IsTorusTransport (regionCharge q) j (L / 8) f C P U Tm Tp →
      ∃ k : ℤ, ‖(P * Tm).trace - k‖ ≤ g L := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_transportedCharge_torus_of_hasChargeRange d hγ0
    hγ hp1 R vR b₀ |m| 0 hf C
  refine ⟨g, hg, fun L _ j X _ _ ι _ T Φ q P U Tm Tp hΦ hHerm hq hm hcons hP hp hU ↦ ?_⟩
  have hQ : totalCharge (onSiteCharge q) = regionCharge q := funext (totalCharge_onSiteCharge q)
  exact h L j hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge _ q)
    (norm_onSiteCharge_le hm) (by rwa [hQ]) hP hp (by rwa [hQ])

/-- **The index theorem for a unique gapped ground state on the torus.** Fix the dimension of the
torus, a gap `δ`, the constants of a uniformly local interaction, a bound `m` on the on-site
charges, a function `f` of rapid decay and a constant `C`. There is a function `g` of rapid decay
such that the following holds for every side length `L`, every direction `j` and every spin system
on the torus `ℤ_L^d`. Let `Ω` be the unique ground state, with a gap at least `δ`, of the
Hamiltonian of such an interaction with Hermitian terms, each conserving the total charge. Let `Q`
be the charge of the half torus, and let `U` be a unitary operator with the properties (i) to (iii)
of `exists_hasRapidDecay_transportedCharge`: it is almost local, it transports charge through the
two boundaries of the half torus by `T₋` and `T₊`, and the variance of `U` in `Ω` is at most `f(L)`.
Then `⟨Ω, T₋ Ω⟩` is within `g(L)` of an integer. Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, Theorem `thm:main` and Proposition `prop:Ks`.

The constants `2^d` and `d` in the uniform locality are those of the growth of the torus, see
`card_edist_eq_torusGraph_le`.

**Scope restriction (spin systems):** the source treats spin systems and lattice fermions on the
same footing; this is the statement for spin systems. See
`docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_transportedCharge_of_isGapped (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ m : ℝ) {f : ℕ → ℝ} (hf : HasRapidDecay f) (C : ℝ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] (j : Fin d)
      {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction X T}
      {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}
      {U Tm Tp : Matrix (Config X) (Config X) ℂ} {E : ℝ} {Ω : EuclideanSpace ℂ (Config X)},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} → U ∈ unitaryGroup (Config X) ℂ →
      -- (i)
      (∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
        ∃ A' ∈ supportedOperators X (graphNeighborhood (torusGraph d L) S n),
          ‖Uᴴ * A * U - A'‖ ≤ f n * ‖A‖ * S.card) →
      -- (ii)
      Tm.IsHermitian → Tp.IsHermitian →
      Tm ∈ supportedOperators X (torusStrip j 0 (L / 8)) →
      Tp ∈ supportedOperators X (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) →
      ‖Uᴴ * regionCharge q (halfTorus j) * U - regionCharge q (halfTorus j) - Tm - Tp‖ ≤ f L →
      ‖hermitianUnitaryPath (regionCharge q (halfTorus j) + Tm) (2 * Real.pi) - 1‖ ≤ f L →
      ‖Tm‖ ≤ C * Fintype.card (Fin d → ZMod L) →
      -- (iii)
      vectorVariance Ω U ≤ f L →
      ∃ k : ℤ, ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) Tm Ω⟫_ℂ - k‖ ≤ g L := by
  have hγ : 2 * (0 : ℝ) < δ := by rwa [mul_zero]
  have hf' : HasRapidDecay fun n ↦ |f n| + 2 * √|f n| := hf.abs.add (hf.abs.sqrt.const_mul 2)
  have hle (n : ℕ) : f n ≤ |f n| + 2 * √|f n| :=
    (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨g, hg, h⟩ :=
    exists_hasRapidDecay_trace_transportedCharge_torus d hδ hγ le_rfl R vR b₀ m hf' C
  refine ⟨g, hg, ?_⟩
  intro L _ j X _ _ ι _ T Φ q U Tm Tp E Ω hΦ hHerm hq hm hcons hΩ hgap hline hU hloc hTm hTp hTmS
    hTpS hT hexp hTmn hvar
  obtain ⟨k, hk⟩ := h L j hΦ hHerm hq hm hcons
    (hgap.isLowEnergyPatch_vecMulVec (Φ.isHermitian_hamiltonian hHerm) hΩ hline)
    ((trace_vecMulVec_star_self hΩ).trans Nat.cast_one.symm)
    { mem_unitaryGroup := hU
      exists_norm_conj_sub_le := fun S A hA n ↦ by
        obtain ⟨A', hA', h'⟩ := hloc S A hA n
        exact ⟨A', hA', h'.trans (by gcongr; exact hle n)⟩
      isHermitian_minus := hTm
      isHermitian_plus := hTp
      minus_mem := hTmS
      plus_mem := hTpS
      norm_conj_sub_le := hT.trans (hle L)
      norm_exp_sub_one_le := hexp.trans (hle L)
      norm_minus_le := hTmn
      norm_commutator_le := (norm_commutator_vecMulVec_le hΩ hU
        (hvar.trans (le_abs_self _))).trans (le_add_of_nonneg_left (abs_nonneg _)) }
  exact ⟨k, by rwa [trace_vecMulVec_star_mul] at hk⟩

end ManyBody
