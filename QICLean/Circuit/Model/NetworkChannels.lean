/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.NetworkOutputs
public import QICLean.Channel.Choi.Rectangular
import QICLean.Channel.KrausMap.KrausFamilyComp
import QICLean.Algebra.Matrix.MatrixAux

/-!
# All one-way terminal channels of a pair network

On every branch the operator from input to output has rank at most
the open tensor rank. Conversely a schedule transmitting D letters
allows a source instrument compressing each operator to D rows,
followed by a report-dependent receiver isometry. This characterizes
the full channel set at a saturated cut, including arbitrary finite
input and output dimensions.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit

open Matrix ManyBody PureLOCC Finset DimensionFlow Filter QuantumInfo
open scoped Matrix Kronecker

open ChoiRectangular

attribute [local instance] Coherent.Network.finiteNonempty

variable {V E I : Type} [Fintype V] [DecidableEq V]

/-- An instrument on one factor of a site, reporting its original
index while the other factors at all sites remain unchanged. -/
theorem PureLOCC.localWith {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] (s : V) {X : Bundle V}
    [Fintype I] (K : I → Matrix B A ℂ) (hK : Kraus.IsTP K) :
    ∃ L : Layer (Geometry.sites V) KrausGate ((site s A).prod X).basis
        ((site s B).prod X).basis,
      L.Forall KrausGate.ev KrausFamily.IsTP ∧ ∃ e : L.Index ≃ I, ∀ i a (x : X.Ket),
        L.kraus KrausGate.ev i *ᵥ tensor (ket (pin s a)) x =
          ∑ b, K (e i) b a • tensor (ket (pin s b)) x := by
  obtain ⟨L, hL, e, he⟩ := localInstrument s K hK
  refine ⟨L.tensorRight X.basis, Layer.forall_tensorRight _
    (fun _ h ↦ h.tensorRight _) (fun _ f g h ↦ h.reindex f g) hL,
    (L.tensorRightIndexEquiv X.basis).trans e, ?_⟩
  intro i a x
  erw [Layer.kraus_tensorRight, Implements.mul_tensor, he, tensor_sum_left]
  simp only [tensor_smul_left, Equiv.trans_apply]

namespace PairNetwork

variable [Fintype E] [DecidableEq E] {G : E → V × V} {s t : V} {d : E → ℕ+}
  {m n D : ℕ+}

/-- A rectangular channel realized by LOCC on the network. The
channel equation is imposed on every matrix unit, also off diagonal. -/
def Realizes (G : E → V × V) (d : E → ℕ+) (s t : V) {n m : ℕ+}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ Ψ, IsFiniteRoundLOCC V (X := (input G d s n).basis) (Z := (site t (Fin m)).basis) Ψ ∧
    ∀ i j : Fin n, ∀ a b : Fin m,
      Ψ (vecMulVec (encode G d s (n := n) i) (star (encode G d s (n := n) j)))
        (pin t a) (pin t b) = Φ (Matrix.single i j 1) a b

variable {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}

private theorem input_gram (G : E → V × V) (d : E → ℕ+) (s : V) (i j : Fin n) :
    encode G d s (n := n) i ⬝ᵥ star (encode G d s (n := n) j) =
      if i = j then 1 else 0 := by
  let e := Equiv.arrowProdEquivProdArrow V (site s (Fin n)).basis (systems G d).basis
  have hi : Function.Injective (pin s (A := Fin n)) :=
    fun a b h ↦ (pin_eq s s a b).mp (congrFun h s) rfl
  have hz := resource_norm G d
  rw [dotProduct] at hz
  rw [dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type,
    sum_eq_single_of_mem (pin s i) (mem_univ _)]
  · by_cases h : i = j
    · subst j
      simpa only [e, encode, tensor, ket, Equiv.arrowProdEquivProdArrow_symm_apply,
        ite_true, one_mul, Pi.star_apply] using hz
    simp [e, encode, tensor, ket, hi.eq_iff, h]
  intro v _ hv
  simp [e, encode, tensor, ket, hv]

/-- Transpose the source input leg of a product branch into a
reference index. The resulting vector has the same rank bound as
any fine-grained output state. -/
theorem operator_rank (hst : s ≠ t)
    (K : ∀ v, Matrix ((site t (Fin m)).basis v) ((input G d s n).basis v) ℂ) :
    HasSchmidtRankLE (sSup (ranks ℂ G d s t))
      (fun p : Fin m × Fin n ↦
        (piKronecker K *ᵥ encode G d s (n := n) p.2) (pin t p.1)) := by
  let L (v) : Matrix ((target s t m n).basis v) ((systems G d).basis v) ℂ :=
    of fun y x ↦ K v y.2 (y.1, x)
  have he : (fun p : Fin m × Fin n ↦
      (piKronecker K *ᵥ encode G d s (n := n) p.2) (pin t p.1)) =
      (piKronecker L *ᵥ resource G d) ∘ flatten s t m n := by
    funext p
    simp only [Function.comp_apply, encode, resource, tensor_sum_right, tensor_smul_right,
      tensor_ket, mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply]
    refine sum_congr rfl fun l _ ↦ ?_
    simp only [mulVec, dotProduct, ket, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ite_true]
    rfl
  rw [he]
  exact branch_rank hst L

/-- Every channel realized on the network has Choi Schmidt number
at most the maximum open rank, including rectangular channels. -/
theorem Realizes.choi_rank (h : Realizes G d s t (m := m) (n := n) Φ) (hst : s ≠ t) :
    HasSchmidtNumberLE (sSup (ranks ℂ G d s t)) (choiMatrix Φ) := by
  obtain ⟨Ψ, hΨ, he⟩ := h
  obtain ⟨c, hc, rfl⟩ := isFiniteRoundLOCC_iff.mp hΨ
  let x (q : c.Index) (p : Fin m × Fin n) :=
    (c.kraus KrausGate.ev q *ᵥ encode G d s (n := n) p.2) (pin t p.1)
  let a := QuantumInfo.Repeater.amp n
  refine ⟨c.Index, inferInstance, fun i ↦ a • x i, ?_, ?_⟩
  · intro q
    apply hasSchmidtRankLE_smul
    unfold x
    rw [c.kraus_eq_piKronecker_partyKraus KrausGate.ev q]
    exact operator_rank hst _
  ext ⟨u, i⟩ ⟨v, j⟩
  rw [choiMatrix_apply_single, ← he]
  change (n.val : ℂ)⁻¹ * (∑ q : c.Index, c.kraus KrausGate.ev q *
    vecMulVec (encode G d s (n := n) i) (star (encode G d s (n := n) j)) *
      (c.kraus KrausGate.ev q)ᴴ) (pin t u) (pin t v) = _
  simp only [mul_vecMulVec_mul_conjTranspose, Matrix.sum_apply, Finset.mul_sum,
    vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
    x, a, QuantumInfo.Repeater.star_amp]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← QuantumInfo.Repeater.amp_sq]
  ring

/-- Matrix-unit realization gives a channel without a separate
channel assumption. -/
theorem Realizes.isChannel (h : Realizes G d s t (m := m) (n := n) Φ) (hst : s ≠ t) :
    IsChannel Φ := by
  refine ⟨(isCPMap_iff_choiMatrix_posSemidef _).mpr (h.choi_rank hst).posSemidef,
    (tracePreserving_iff_traceLeft_choiMatrix _).mpr ?_⟩
  obtain ⟨Ψ, hΨ, he⟩ := h
  obtain ⟨c, hc, rfl⟩ := isFiniteRoundLOCC_iff.mp hΨ
  let e : Fin m ≃ (site t (Fin m)).Label :=
    ⟨pin t, fun y ↦ y t rfl, fun _ ↦ rfl, fun y ↦ funext fun v ↦ funext fun hv ↦ by subst v; rfl⟩
  ext i j
  let A := vecMulVec (encode G d s (n := n) i) (star (encode G d s (n := n) j))
  have hz : (∑ u, Φ (Matrix.single i j 1) u u) = A.trace := by
    rw [← c.trace_map KrausGate.ev hc A, trace, ← e.sum_comp]
    exact sum_congr rfl fun u _ ↦ (he i j u u).symm
  simp only [partialTraceLeft_apply, choiMatrix_apply_single, ← Finset.mul_sum, hz,
    A, trace_vecMulVec, input_gram, Matrix.smul_apply, Matrix.one_apply, one_div, smul_eq_mul]


private theorem pin_iso (t : V) (U : Matrix (Fin m) (Fin D) ℂ) (hu : U.IsIsometry)
    (i : Fin D) :
    let z := ∑ a, U a i • ket (pin t a)
    z ⬝ᵥ star z = 1 := by
  let e : Fin m ≃ (site t (Fin m)).Label :=
    ⟨pin t, fun y ↦ y t rfl, fun _ ↦ rfl, fun y ↦ funext fun v ↦ funext fun hv ↦ by subst v; rfl⟩
  have h (a : Fin m) : (∑ j, U j i • ket (e j)) (e a) = U a i := by
    simp [ket, e.injective.eq_iff]
  have hk := congrArg (fun M ↦ M i i) (show Uᴴ * U = 1 from hu)
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, ite_true] at hk
  change (∑ j, U j i • ket (e j)) ⬝ᵥ star (∑ j, U j i • ket (e j)) = _
  rw [dotProduct, ← e.sum_comp]
  simpa only [Pi.star_apply, h, mul_comm] using hk

private theorem continuation (T : Transmits G d s t D)
    (U : Matrix (Fin m) (Fin D) ℂ) (hu : U.IsIsometry) :
    ∃ Ψ, IsFiniteRoundLOCC V (X := (input G d s D).basis) (Z := (site t (Fin m)).basis) Ψ ∧
      ∀ (x y : Fin D → ℂ) (a b : Fin m),
        Ψ (vecMulVec (∑ i, x i • encode G d s (n := D) i)
          (star (∑ i, y i • encode G d s (n := D) i))) (pin t a) (pin t b) =
            (U *ᵥ x) a * star ((U *ᵥ y) b) := by
  let i : Fin D := ⟨0, D.pos⟩
  let x₀ : Fin D → ℂ := fun j ↦ if j = i then 1 else 0
  have h := (T.trans (Sends.isometry t U hu)).linear (B := Fin D → ℂ)
    (D := fun _ ↦ Fin D) (fun x j ↦ x j) (fun _ j ↦ j)
  have hx : (∑ j, x₀ j • encode G d s (n := D) j) ⬝ᵥ
      star (∑ j, x₀ j • encode G d s (n := D) j) = 1 := by
    simp [x₀, ite_smul, input_gram]
  let z (j : Fin D) := ∑ a, U a j • ket (pin t a)
  have hy : (∑ j, x₀ j • z j) ⬝ᵥ star (∑ j, x₀ j • z j) = 1 := by
    simpa [x₀, ite_smul, z] using pin_iso t U hu i
  obtain ⟨Ψ, hΨ, he⟩ := Sends.outer h x₀ hx hy
  refine ⟨Ψ, hΨ, ?_⟩
  have hi : Function.Injective (pin t (A := Fin m)) :=
    fun a b h ↦ (pin_eq t t a b).mp (congrFun h t) rfl
  intro x y a b
  rw [he]
  simp [vecMulVec_apply, ket, hi.eq_iff, mulVec, dotProduct, mul_comm]

/-- A rank-constrained Kraus family can be realized by retaining its
index at the source while transmitting only the common compressed
output alphabet. -/
theorem realizes_kraus (T : Transmits G d s t D) [Fintype I]
    (K : I → Matrix (Fin m) (Fin n) ℂ) (hK : Kraus.IsTP K) (hr : ∀ i, (K i).rank ≤ D.val)
    (hm : ∀ ρ, Φ ρ = ∑ i, K i * ρ * (K i)ᴴ) :
    Realizes G d s t (m := m) (n := n) Φ := by
  let k := min D m
  have hk (i) : (K i).rank ≤ k.val :=
    le_min (hr i) ((rank_le_card_height _).trans (Fintype.card_fin _).le)
  choose X U hg hu he using fun i ↦ compress (K i) (hk i) (min_le_right D m)
  have hx : Kraus.IsTP X := by
    unfold Kraus.IsTP at hK ⊢
    simpa only [hg] using hK
  obtain ⟨L, hL, e, hact⟩ := localWith (X := systems G d) s X hx
  choose Ψ hΨ hmap using fun i ↦ continuation (T.restrict (min_le_left D m)) (U i) (hu i)
  refine ⟨_, IsFiniteRoundLOCC.step L hL (fun q ↦ hΨ (e q)), ?_⟩
  intro i j a b
  rw [LinearMap.sum_apply, hm, Matrix.sum_apply, Matrix.sum_apply]
  refine Fintype.sum_equiv e _ _ fun q ↦ ?_
  rw [LinearMap.comp_apply, singleKrausMap_apply, mul_vecMulVec_mul_conjTranspose]
  have hkq (v : Fin n) : L.kraus KrausGate.ev q *ᵥ encode G d s (n := n) v =
      ∑ u, X (e q) u v • encode G d s (n := k) u := hact q v _
  rw [hkq, hkq, hmap (e q) (fun u ↦ X (e q) u i) (fun u ↦ X (e q) u j), he]
  rw [Matrix.mul_apply, sum_eq_single_of_mem j (mem_univ _), mul_single_apply_same,
    mul_one, conjTranspose_apply]
  · rfl
  intro v _ hv
  rw [mul_single_apply_of_ne _ _ _ _ _ hv, zero_mul]

/-- A channel with bounded Choi Schmidt number can be simulated
exactly once the network transmits that many letters. -/
theorem realizes_of_choi (T : Transmits G d s t D) (hΦ : IsChannel Φ)
    (hr : HasSchmidtNumberLE D.val (choiMatrix Φ)) :
    Realizes G d s t (m := m) (n := n) Φ := by
  obtain ⟨I, _, v, hv, he⟩ := hr
  let K := krausOfChoiDecomp v
  have hm := krausOfChoiDecomp_spec v he
  have hk : Kraus.IsTP K := by
    apply (KrausFamily.isTP_iff_forall_trace_map (K := ⟨I, K⟩)).mpr
    intro ρ
    rw [← hΦ.tp ρ, hm]
    rfl
  refine realizes_kraus T K hk ?_ hm
  intro i
  have h := hasSchmidtRankLE_smul (hv i) (((1 : ℂ) / ((Real.sqrt n : ℝ) : ℂ))⁻¹)
  have hu : K i = schmidtCoeffMatrix ((((1 : ℂ) / ((Real.sqrt n : ℝ) : ℂ))⁻¹) • v i) := by
    ext a b
    simp only [K, krausOfChoiDecomp, schmidtCoeffMatrix_apply, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv, mul_comm]
  rw [hu]
  exact h

/-- Once the cut is transmitted, there is no further restriction on
the channel beyond the Schmidt number of its normalized Choi state. -/
theorem channels_cut (hst : s ≠ t) (T : Transmits G d s t (minCut G d hst)) :
    Realizes G d s t (m := m) (n := n) Φ ↔
      IsChannel Φ ∧ HasSchmidtNumberLE (minCut G d hst).val (choiMatrix Φ) :=
  ⟨fun h ↦ ⟨h.isChannel hst, (h.choi_rank hst).mono (rank_bound G _ hst).2⟩,
    fun h ↦ realizes_of_choi T h.1 h.2⟩

/-- A single threshold works for the entire set of finite-dimensional,
possibly rectangular, quantum channels. -/
theorem eventually_channels (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ k : ℕ+ in atTop, ∀ n m : ℕ+,
      ∀ Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ,
      Realizes G (scale d k) s t (m := m) (n := n) Φ ↔
        IsChannel Φ ∧ HasSchmidtNumberLE (minCut G (scale d k) hst).val (choiMatrix Φ) := by
  filter_upwards [Coherent.eventually_routing G d hst] with k hk
  obtain ⟨T⟩ := hk
  intro n m Φ
  exact channels_cut hst (Coherent.Network.sends T hst)

/-- On tensor powers the full channel set is likewise characterized
before any normalization by the block length. -/
theorem eventually_channels_power (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ j : ℕ in atTop, ∀ n m : ℕ+,
      ∀ Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ,
      Realizes G (d ^ j) s t (m := m) (n := n) Φ ↔
        IsChannel Φ ∧ HasSchmidtNumberLE (minCut G d hst ^ j).val (choiMatrix Φ) := by
  filter_upwards [eventually_transmits_power G d hst] with j hj
  rw [← minCut_pow] at hj ⊢
  exact fun _ _ _ ↦ channels_cut hst hj

end PairNetwork
end QuantumCircuit
