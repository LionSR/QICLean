/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.NetworkCut
import QICLean.Algebra.Unitary.MatrixGramUnitary
import QICLean.Channel.KrausMap.KrausFamilyMixture
import QICLean.Channel.Entanglement.SchmidtNumberCompact
import QICLean.Channel.Schmidt.MaximalOverlap

/-!
# All terminal states of a saturated pair network

A network which coherently transmits its cut dimension can realize
every state of Schmidt number at most that dimension. The converse
holds even under limits of local protocols. In particular the
eventual statement at common multipliers is uniform over all finite
output dimensions and all possibly mixed target states.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit

open Matrix ManyBody PureLOCC Finset DimensionFlow Filter QuantumInfo
open scoped Matrix Kronecker MatrixOrder ComplexOrder

variable {V E I : Type} [Fintype V] [DecidableEq V]

/-- A shared random choice of finitely many finite-round protocols
can be implemented by one more round at a chosen site. -/
theorem IsFiniteRoundLOCC.sample {X Y : V → Type} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Fintype (Y v)] (s : V) [Fintype I]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {Φ : I → Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ}
    (h : ∀ i, IsFiniteRoundLOCC V (Φ i)) :
    ∃ Ψ, IsFiniteRoundLOCC V (X := X) (Z := Y) Ψ ∧
      ∀ ρ, Ψ ρ = ∑ i, (p i : ℂ) • Φ i ρ := by
  let w (v : V) (a : v = s → I) := if e : v = s then p (a e) else 1
  have hw (v) : ∑ a, w v a = 1 := by
    by_cases h : v = s
    · subst v
      let e : I ≃ (s = s → I) := ⟨fun i _ ↦ i, fun f ↦ f rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← e.sum_comp]
      simpa only [w, ↓reduceDIte, e, Equiv.coe_fn_mk] using hs
    let _ : Unique (v = s → I) :=
      ⟨⟨fun e ↦ (h e).elim⟩, fun _ ↦ funext fun e ↦ (h e).elim⟩
    rw [Fintype.sum_unique]
    simp [w, h]
  let k (v : V) : KrausFamily (X v) (X v) := KrausFamily.mixture (w v) (fun _ ↦ 1)
  have hk (v) : (k v).IsTP := by
    refine KrausFamily.isTP_mixture ?_ (hw v) (fun _ ↦ by simp)
    intro i
    unfold w
    split
    · exact hp _
    exact zero_le_one
  let L : Layer (Geometry.sites V) KrausGate X X := Layer.ofOnsite k
  let e : L.Index ≃ I :=
    { toFun := fun i ↦ i.2 ⟨s, by simp [L, Layer.ofOnsite]⟩ rfl
      invFun := fun i ↦ (fun b ↦ absurd b.property (Finset.notMem_empty _), fun _ _ ↦ i)
      left_inv := by
        intro i
        refine Prod.ext (funext fun b ↦ absurd b.property (Finset.notMem_empty _)) ?_
        funext v
        obtain ⟨v, hv⟩ := v
        apply funext
        intro h
        change v = s at h
        subst v
        rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨_, IsFiniteRoundLOCC.step L (Layer.forall_ofOnsite _ hk) (fun i ↦ h (e i)), ?_⟩
  intro ρ
  rw [LinearMap.sum_apply]
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  have he : L.kraus KrausGate.ev i = ((√(p (e i)) : ℝ) : ℂ) • 1 := by
    rw [Layer.kraus_ofOnsite, ← piKronecker_ite_smul_one (ι := X) s]
    congr 1
    funext v
    change ((√(w v (i.2 ⟨v, by simp [L, Layer.ofOnsite]⟩)) : ℝ) : ℂ) •
      (1 : Matrix (X v) (X v) ℂ) = _
    by_cases hv : v = s
    · subst v
      simp only [w, ↓reduceDIte, ite_true]
      rfl
    simp [w, hv]
  rw [LinearMap.comp_apply, singleKrausMap_apply, he, conjTranspose_smul, conjTranspose_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← sq, Complex.ofReal_sqrt_sq _ (hp _), map_smul]


namespace PairNetwork

attribute [local instance] Coherent.Network.finiteNonempty

variable [Fintype E] [DecidableEq E] {G : E → V × V} {s t : V} {d : E → ℕ+}
  {m n D : ℕ+}

theorem convex_outputs (G : E → V × V) (d : E → ℕ+) (s t : V) (m n : ℕ+) :
    Convex ℝ (outputs G d s t m n) := by
  rintro _ ⟨Φ, hΦ, rfl⟩ _ ⟨Ψ, hΨ, rfl⟩ a b ha hb he
  let p (i : Bool) := if i then a else b
  have hp : ∀ i, 0 ≤ p i := by intro i; unfold p; split <;> assumption
  have hs : ∑ i, p i = 1 := by simp [p, he]
  have hg : ∀ i : Bool, IsFiniteRoundLOCC V (if i then Φ else Ψ) := by
    intro i
    split <;> assumption
  obtain ⟨Λ, hΛ, hc⟩ := IsFiniteRoundLOCC.sample s p hp hs hg
  refine ⟨Λ, hΛ, ?_⟩
  rw [hc, Fintype.sum_bool]
  ext i j
  simp [p, Complex.real_smul]

/-- Factor a bounded-rank matrix into a compression and a receiver
isometry. The compression retains the full Gram matrix. -/
theorem compress (A : Matrix (Fin m) (Fin n) ℂ) (hA : A.rank ≤ D.val) (hd : D ≤ m) :
    ∃ (X : Matrix (Fin D) (Fin n) ℂ) (U : Matrix (Fin m) (Fin D) ℂ),
      Aᴴ * A = Xᴴ * X ∧ U.IsIsometry ∧ A = U * X := by
  obtain ⟨B, C, he⟩ := A.exists_mul_eq_of_rank_le hA
  let S := CFC.sqrt (Bᴴ * B)
  have hs : Sᴴ = S := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hh : S * S = Bᴴ * B := CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg
  have hg : Aᴴ * A = (S * C)ᴴ * (S * C) := by
    rw [← he, conjTranspose_mul, conjTranspose_mul, hs, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc S S, hh]
  have hc : Fintype.card (Fin D) ≤ Fintype.card (Fin m) := by simpa using hd
  obtain ⟨U, hu, heq⟩ := exists_isIsometry_mul_eq_of_conjTranspose_mul_eq _ _ hg hc
  exact ⟨_, U, hg, hu, heq⟩

/-- Restriction to any smaller alphabet is local at both terminals. -/
theorem Transmits.restrict (T : Transmits G d s t D)
    {k : ℕ+} (hk : k ≤ D) :
    Transmits G d s t k := by
  let e : Fin k ↪ Fin D := Fin.castLEEmb hk
  have h (v w : V) (i j : Fin k) : pin v (e i) w = pin v (e j) w ↔
      pin v i w = pin v j w := by
    rw [pin_eq, pin_eq]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have hi := Sends.relabel (pin s (A := Fin k)) (fun i ↦ pin s (e i))
    (fun w i j ↦ (h s w i j).symm)
  have ho := Sends.relabel (fun i ↦ pin t (e i)) (pin t) (h t)
  apply Sends.trans (hi.right (fun _ ↦ resource G d))
  exact Sends.trans (T.pull e) ho

private theorem apply_output (s t : V) {k : ℕ+} (x : Fin k × Fin n → ℂ)
    (U : Matrix (Fin m) (Fin k) ℂ) (ψ : Fin m × Fin n → ℂ)
    (he : schmidtCoeffMatrix ψ = U * schmidtCoeffMatrix x) :
    let y (i : Fin k) := ∑ j, U j i • ket (pin t j)
    (∑ a, x a • tensor (ket (pin s a.2)) (y a.1)) ∘ flatten s t m n = ψ := by
  intro y
  funext p
  obtain ⟨i, j⟩ := p
  let e := flatten s t m n
  have hc (u : Fin n) (v : Fin m) :
      ket (PureLOCC.pair (pin s u) (pin t v)) (e (i, j)) =
        if i = v ∧ j = u then 1 else 0 := by
    change (if e (i, j) = e (v, u) then (1 : ℂ) else 0) = _
    simp only [e.injective.eq_iff, Prod.mk.injEq]
  have z := congrArg (fun M ↦ M i j) he
  simp only [schmidtCoeffMatrix_apply, Matrix.mul_apply] at z
  change (∑ a, x a • tensor (ket (pin s a.2)) (y a.1)) (e (i, j)) = _
  simp only [y, tensor_sum_right, tensor_smul_right, tensor_ket, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hc, Fintype.sum_prod_type]
  simp [ite_and, mul_ite, z, mul_comm]

/-- Every normalized vector with Schmidt rank at most the transmitted
dimension can be made by the same network. -/
theorem pure_output (T : Transmits G d s t D)
    {ψ : Fin m × Fin n → ℂ} (hr : HasSchmidtRankLE D.val ψ) (hn : ψ ⬝ᵥ star ψ = 1) :
    vecMulVec ψ (star ψ) ∈ outputs G d s t m n := by
  let k := min D m
  have hk : HasSchmidtRankLE k.val ψ :=
    le_min (show schmidtRank ψ ≤ D.val from hr) (schmidtRank_le_left ψ |>.trans
      (Fintype.card_fin _).le)
  obtain ⟨X, U, hg, hu, he⟩ := compress (schmidtCoeffMatrix ψ) hk (min_le_right D m)
  let x (a : Fin k × Fin n) := X a.1 a.2
  have hx : x ⬝ᵥ star x = 1 := by
    rw [dotProduct_comm, star_dotProduct_eq_trace_conjTranspose_mul]
    change (Xᴴ * X).trace = _
    rw [← hg, ← star_dotProduct_eq_trace_conjTranspose_mul, dotProduct_comm, hn]
  let y (i : Fin k) := ∑ j, U j i • ket (pin t j)
  let z := ∑ a, x a • tensor (ket (pin s a.2)) (y a.1)
  have h := Sends.trans (T.restrict (min_le_left D m)) (Sends.isometry t U hu)
  have hg := send_half (m := k) (n := n) x hx y h
  have hz : z ∘ flatten s t m n = ψ := apply_output s t x U ψ he
  have ho : z ⬝ᵥ star z = 1 := by
    rw [dotProduct, ← (flatten s t m n).sum_comp]
    rw [← hz] at hn
    exact hn
  obtain ⟨Φ, hΦ, hstate⟩ := hg.outer () (resource_norm G d) ho
  refine ⟨Φ, hΦ, ?_⟩
  rw [hstate () ()]
  change vecMulVec (z ∘ flatten s t m n) (star (z ∘ flatten s t m n)) = _
  rw [hz]

/-- Shared classical randomness turns the pure construction into
a preparation of any mixed state with bounded Schmidt number. -/
theorem mixed_output (T : Transmits G d s t D)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hr : HasSchmidtNumberLE D.val ρ) (hn : ρ.trace = 1) :
    ρ ∈ outputs G d s t m n := by
  refine convexHull_min ?_ (convex_outputs G d s t m n) (subset_convexHull_pureStates _ hr hn)
  rintro _ ⟨φ, ⟨hφ, hψ⟩, rfl⟩
  apply pure_output T hψ
  have h := trace_euclideanProj φ
  rwa [euclideanProj, trace_vecMulVec, hφ, Complex.ofReal_one, one_pow] at h

/-- Saturating a cut characterizes the entire achievable state
set at all output dimensions, with or without taking closure. -/
theorem outputs_cut (hst : s ≠ t) (T : Transmits G d s t (minCut G d hst))
    (m n : ℕ+) :
    outputs G d s t m n =
      {ρ | HasSchmidtNumberLE (minCut G d hst).val ρ ∧ ρ.trace = 1} := by
  ext ρ
  constructor
  · intro h
    obtain ⟨hr, hn⟩ := output_rank hst h
    exact ⟨hr.mono (rank_bound G d hst).2, hn⟩
  exact fun h ↦ mixed_output T h.1 h.2

/-- One multiplier threshold works simultaneously for every pair
of output dimensions and every mixed target state. -/
theorem eventually_outputs (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ k : ℕ+ in atTop, ∀ m n, outputs G (scale d k) s t m n =
      {ρ | HasSchmidtNumberLE (minCut G (scale d k) hst).val ρ ∧ ρ.trace = 1} := by
  filter_upwards [Coherent.eventually_routing G d hst] with k h
  obtain ⟨T⟩ := h
  exact outputs_cut hst (Coherent.Network.sends T hst)

/-- A single block-length threshold works for all output dimensions. -/
theorem eventually_outputs_power (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ j : ℕ in atTop, ∀ m n, outputs G (d ^ j) s t m n =
      {ρ | HasSchmidtNumberLE (minCut G d hst ^ j).val ρ ∧ ρ.trace = 1} := by
  filter_upwards [eventually_transmits_power G d hst] with j hj
  rw [← minCut_pow] at hj ⊢
  exact outputs_cut hst hj

end PairNetwork


end QuantumCircuit
