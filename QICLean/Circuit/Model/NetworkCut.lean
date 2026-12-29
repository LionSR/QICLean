/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.NetworkLOCC
public import QICLean.Algebra.DimensionFlow.OpenRank
public import QICLean.Channel.Entanglement.SchmidtNumber
import QICLean.Channel.Entanglement.SchmidtNumberCompact
import QICLean.Channel.Entanglement.SeparableOverlap

/-!
# Approximate and exact limits for a network of shared pairs

Each fine-grained branch of a local protocol factors through the
open tensor of the interior vertices. Its Schmidt rank bounds even
the overlap with an approximate target. Sum over the classical
reports and take limits to include the closure of LOCC outputs.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.PairNetwork

open Matrix ManyBody PureLOCC Finset DimensionFlow Filter QuantumInfo
open scoped Matrix Kronecker

open QuantumInfo.Repeater (amp)

attribute [local instance] Coherent.Network.finiteNonempty

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : E → V × V} {s t : V} {d : E → ℕ+} {m n : ℕ+}

/-- The two output registers, listed in site order. -/
abbrev target (s t : V) (m n : ℕ+) := (site s (Fin n)).prod (site t (Fin m))

/-- Index the output with the receiver first so that its Schmidt
matrix is the usual terminal contraction. -/
def flatten (s t : V) (m n : ℕ+) : Fin m × Fin n ≃ (target s t m n).Label where
  toFun p := word (m := n) (n := m) s t p.2 p.1
  invFun x := ((x t).2 rfl, (x s).1 rfl)
  left_inv _ := rfl
  right_inv x := by
    funext v
    refine Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_)
    · subst v; rfl
    subst v; rfl

omit [Fintype V] in
private theorem word_eq (s t : V) (i : Fin n) (j : Fin m) (u : Fin n) (w : Fin m) (v : V) :
    word (m := n) (n := m) s t i j v = word (m := n) (n := m) s t u w v ↔
      (v = s → i = u) ∧ (v = t → j = w) := by
  simp only [word, PureLOCC.pair, Prod.mk.injEq, pin_eq]

omit [Fintype V] in
private theorem ends_fill (G : E → V × V) (d : E → ℕ+) (v : V) (l : Labels d) :
    ends G d (fill (legs G v l)) v = ends G d l v := by
  apply (ends_eq _ _ _ _ _).mpr
  intro e h
  have he : (G e).1 = v ∨ (G e).2 = v := h.imp Eq.symm Eq.symm
  simp [fill, legs, he]

/-- The Schmidt matrix of a product branch factors through the
unencoded interior contraction, including when an edge joins the
terminals directly. -/
theorem branch_factor (hst : s ≠ t)
    (K : ∀ v, Matrix ((target s t m n).basis v) ((systems G d).basis v) ℂ) :
    ∃ (T : Tensors G d ℂ) (L : Matrix (Legs G d s) (Fin n) ℂ)
      (U : Matrix (Fin m) (Legs G d t) ℂ),
      schmidtCoeffMatrix ((piKronecker K *ᵥ resource G d) ∘ flatten s t m n) =
        U * openMatrix T s t * L := by
  let o : Fin m := ⟨0, m.pos⟩
  let p : Fin n := ⟨0, n.pos⟩
  let f (v : V) (i : Fin n) (j : Fin m) (l : Legs G d v) :=
    K v (word (m := n) (n := m) s t i j v) (ends G d (fill l) v)
  let T : Tensors G d ℂ := fun v ↦ f v p o
  let L : Matrix (Legs G d s) (Fin n) ℂ :=
    of fun u i ↦ amp (Fintype.card (Index d)) * f s i o u
  let U : Matrix (Fin m) (Legs G d t) ℂ := of fun j u ↦ f t p j u
  refine ⟨T, L, U, ?_⟩
  ext j i
  rw [OpenMatrix.sandwich]
  have hc (l : Labels d) :
      (piKronecker K *ᵥ ket (ends G d l)) (word (m := n) (n := m) s t i j) =
        ∏ v, f v i j (legs G v l) := by
    simp only [mulVec, dotProduct, ket, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true, piKronecker_apply, f, ends_fill]
  change (piKronecker K *ᵥ resource G d) (word (m := n) (n := m) s t i j) = _
  simp only [resource, mulVec_sum, Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, hc]
  refine sum_congr rfl fun l _ ↦ ?_
  have hs := (word_eq (m := m) (n := n) s t i j i o s).mpr ⟨fun _ ↦ rfl, fun h ↦ (hst h).elim⟩
  have ht := (word_eq (m := m) (n := n) s t i j p j t).mpr ⟨fun h ↦ (hst h.symm).elim, fun _ ↦ rfl⟩
  rw [← mul_prod_erase univ _ (mem_univ s),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨hst.symm, mem_univ t⟩)]
  simp only [L, U, of_apply, f, hs, ht, mul_assoc]
  congr 3
  apply prod_congr rfl
  intro v hv
  have h := (word_eq (m := m) (n := n) s t i j p o v).mpr
    ⟨fun e ↦ ((mem_erase.mp (mem_erase.mp hv).2).1 e).elim,
      fun e ↦ ((mem_erase.mp hv).1 e).elim⟩
  rw [h]

/-- The supremum in the rank bound is attained, and is at most the cut. -/
theorem rank_bound (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    IsGreatest (ranks ℂ G d s t) (sSup (ranks ℂ G d s t)) ∧
      sSup (ranks ℂ G d s t) ≤ (minCut G d hst).val := by
  have h : (minCut G d hst).val ∈ upperBounds (ranks ℂ G d s t) := by
    rintro _ ⟨W, rfl⟩
    exact OpenMatrix.rank_le W hst
  have hx : (ranks ℂ G d s t).Nonempty := ⟨_, fun _ _ ↦ 0, rfl⟩
  have hb : BddAbove (ranks ℂ G d s t) := ⟨_, h⟩
  exact ⟨⟨Nat.sSup_mem hx hb, fun _ hk ↦ le_csSup hb hk⟩, h (Nat.sSup_mem hx hb)⟩

/-- The independent tensor rank is a bound on every product branch. -/
theorem branch_rank (hst : s ≠ t)
    (K : ∀ v, Matrix ((target s t m n).basis v) ((systems G d).basis v) ℂ) :
    schmidtRank ((piKronecker K *ᵥ resource G d) ∘ flatten s t m n) ≤
      sSup (ranks ℂ G d s t) := by
  obtain ⟨T, L, U, h⟩ := branch_factor hst K
  rw [schmidtRank, h]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    ((rank_bound G d hst).1.2 ⟨T, rfl⟩))


/-- All terminal states produced by finite-round LOCC, in terminal order. -/
def outputs (G : E → V × V) (d : E → ℕ+) (s t : V) (m n : ℕ+) :
    Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :=
  {ρ | ∃ Φ, IsFiniteRoundLOCC V (X := (systems G d).basis)
    (Z := (target s t m n).basis) Φ ∧
    (Φ (vecMulVec (resource G d) (star (resource G d)))).submatrix
      (flatten s t m n) (flatten s t m n) = ρ}

/-- Every state produced by adaptive LOCC has Schmidt number bounded
by the open tensor rank. -/
theorem output_rank (hst : s ≠ t) {ρ} (h : ρ ∈ outputs G d s t m n) :
    HasSchmidtNumberLE (sSup (ranks ℂ G d s t)) ρ ∧ ρ.trace = 1 := by
  obtain ⟨Φ, hΦ, rfl⟩ := h
  obtain ⟨c, hc, rfl⟩ := isFiniteRoundLOCC_iff.mp hΦ
  let M := c.map KrausGate.ev (vecMulVec (resource G d) (star (resource G d)))
  let y := flatten s t m n
  let K := c.partyKraus KrausGate.ev
  let x (i : c.Index) := (piKronecker (K i) *ᵥ resource G d) ∘ y
  have he : M.submatrix y y = ∑ i, vecMulVec (x i) (star (x i)) := by
    ext a b
    change (∑ i : c.Index, c.kraus KrausGate.ev i *
      vecMulVec (resource G d) (star (resource G d)) * (c.kraus KrausGate.ev i)ᴴ)
      (y a) (y b) = _
    simp only [mul_vecMulVec_mul_conjTranspose, Matrix.sum_apply,
      Circuit.kraus_eq_piKronecker_partyKraus, vecMulVec_apply, Pi.star_apply]
    rfl
  have ht : (M.submatrix y y).trace = 1 := by
    have hz : (M.submatrix y y).trace = M.trace := y.sum_comp (fun i ↦ M i i)
    rw [hz, show M.trace = _ from c.trace_map KrausGate.ev hc _, trace_vecMulVec,
      resource_norm]
  refine ⟨⟨c.Index, inferInstance, x, ?_, he⟩, ht⟩
  exact fun i ↦ branch_rank hst (K i)

/-- The bound also holds on the closure of the set of outputs. -/
theorem closure_rank (hst : s ≠ t) {ρ} (h : ρ ∈ closure (outputs G d s t m n)) :
    HasSchmidtNumberLE (sSup (ranks ℂ G d s t)) ρ ∧ ρ.trace = 1 :=
  closure_minimal (s := outputs G d s t m n) (fun _ ↦ output_rank hst)
    (isCompact_setOf_hasSchmidtNumberLE_trace_one _).isClosed h

/-- Schmidt number bounds maximally entangled overlap, including
for subnormalized states. -/
theorem rank_overlap {r : ℕ} {ρ : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ}
    (h : HasSchmidtNumberLE r ρ) :
    (m.val : ℝ) * (trace (omegaProj m * ρ)).re ≤ (r : ℝ) * ρ.trace.re := by
  obtain ⟨I, _, ψ, hψ, rfl⟩ := h
  simp only [trace_sum, Complex.re_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ (SeparableOperation.omega_overlap_le_rank m.pos _).trans ?_
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hψ i)) ?_
  rw [trace_vecMulVec, dotProduct_comm, dotProduct_star_self_re]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Approximate output of dimension m and overlap F obeys m F ≤ R₁
for the supremal open rank R₁, in particular m F ≤ the minimum cut. -/
theorem closure_overlap (hst : s ≠ t) {ρ} (h : ρ ∈ closure (outputs G d s t m m)) :
    (m.val : ℝ) * (trace (omegaProj m * ρ)).re ≤ ↑(sSup (ranks ℂ G d s t) : ℕ) := by
  obtain ⟨hr, ht⟩ := closure_rank hst h
  simpa only [ht, Complex.one_re, mul_one] using rank_overlap (m := m) hr


theorem bell_flat (s t : V) (m : ℕ+) :
    bell s t m ∘ flatten s t m m = omegaVec m := by
  funext p
  obtain ⟨i, j⟩ := p
  let e := flatten s t m m
  change (∑ a : Fin m, amp (Fintype.card (Fin m)) • ket (e (a, a))) (e (i, j)) = _
  rw [Finset.sum_apply, sum_eq_single_of_mem i (mem_univ _)]
  · simp [ket, e.injective.eq_iff, omegaVec, amp, eq_comm]
  intro k _ hk
  simp [ket, e.injective.eq_iff, Ne.symm hk]

theorem creates_iff :
    Creates G d s t m ↔ omegaProj m ∈ outputs G d s t m m := by
  let e := flatten s t m m
  have he : (vecMulVec (bell s t m) (star (bell s t m))).submatrix e e = omegaProj m := by
    change vecMulVec (bell s t m ∘ e) (star (bell s t m ∘ e)) = _
    rw [bell_flat]
    rfl
  constructor
  · rintro ⟨Φ, hΦ, h⟩
    exact ⟨Φ, hΦ, by rw [h]; exact he⟩
  rintro ⟨Φ, hΦ, h⟩
  refine ⟨Φ, hΦ, ?_⟩
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  exact congrFun (congrFun (h.trans he.symm) i) j

/-- Deterministic local creation cannot exceed the independent tensor rank. -/
theorem creates_le (hst : s ≠ t) (h : Creates G d s t m) :
    m.val ≤ sSup (ranks ℂ G d s t) := by
  have hi := closure_overlap hst (subset_closure (creates_iff.mp h))
  rw [omegaProj_mul_self, trace_omegaProj m.pos, Complex.one_re, mul_one] at hi
  exact_mod_cast hi

/-- Exact deterministic saturation of the minimum cut at every
sufficiently large integer multiplier. -/
theorem eventually_maximal (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ k : ℕ+ in atTop, IsGreatest {a | Creates G (scale d k) s t a}
      (minCut G (scale d k) hst) := by
  filter_upwards [eventually_creates G d hst] with k hk
  exact ⟨hk, fun _ h ↦ (creates_le hst h).trans (rank_bound G _ hst).2⟩

/-- Exact deterministic entanglement and independent tensor rank
both equal the full cut on every sufficiently large tensor power. -/
theorem eventually_maximal_power (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ j : ℕ in atTop,
      IsGreatest {a | Creates G (d ^ j) s t a} (minCut G d hst ^ j) ∧
      sSup (ranks ℂ G (d ^ j) s t) = (minCut G d hst ^ j).val := by
  filter_upwards [eventually_transmits_power G d hst] with j hj
  have h := hj.creates
  have hb := (rank_bound G (d ^ j) hst).2
  rw [minCut_pow] at hb
  exact ⟨⟨h, fun _ hm ↦ (creates_le hst hm).trans hb⟩, le_antisymm hb (creates_le hst h)⟩

end QuantumCircuit.PairNetwork
