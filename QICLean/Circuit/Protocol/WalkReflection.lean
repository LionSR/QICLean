/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Projection.WalkPolynomial
public import QICLean.Circuit.Protocol.FlaggedReflection

/-!
# Phase reflections from a quantum walk

Let `w` be a word of local projections, performed by a circuit `V` with flags, and let `P` be the
projection onto zero flags. The unitary `q = (1 - 2 Vᴴ P V)(1 - 2 P)` acts on the vectors with zero
flags through the Chebyshev polynomials of `2 wᴴ w - 1`. An average over the powers `q^n`, each
controlled by one further qubit, suppresses the spectrum of `wᴴ w` below `1 - g` with `O(1/√g)`
applications of `V`, and the flags are used again in each application. A power of `q` is controlled
by controlling the two phases only.

## Main results

* `QuantumCircuit.exists_walkReflection_circuit` — the phase reflection.
-/

@[expose] public section

open Matrix ManyBody Polynomial
open scoped Matrix.Norms.L2Operator

namespace QuantumCircuit

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- Circuits in series, with their own depths and sizes. -/
theorem IsUnitaryCircuitWithin.list_prod_map {Γ : Geometry S} {R : Finset S} {J : Type*}
    {T K : J → ℕ} {U : J → Matrix (Config X) (Config X) ℂ}
    (h : ∀ j, IsUnitaryCircuitWithin Γ R (T j) (K j) (U j)) : (l : List J) →
      IsUnitaryCircuitWithin Γ R (l.map T).sum (l.map K).sum (l.map U).prod
  | [] => .one _ X _ _ _
  | j :: l => (h j).mul (list_prod_map h l)

/-- On a qubit there is a unitary `H` with `P Hᴴ (1 - P) H P = P / 2` for the projection `P` onto
the basis vector `z c`. -/
private theorem exists_halfGate (z : Config X) {c : S} (ho : Fintype.card (X c) = 2) :
    ∃ H ∈ unitaryGroup (Config X) ℂ, H ∈ supportedOperators X {c} ∧
      ctrlProj {c} z * (Hᴴ * (1 - ctrlProj {c} z) * H) * ctrlProj {c} z =
        (1 / 2 : ℂ) • ctrlProj {c} z := by
  obtain ⟨F, hFs, hFF, hFh, hPFP⟩ := exists_flipGate z ho
  set P := ctrlProj (X := X) {c} z
  have hPP : P * P = P := isIdempotentElem_ctrlProj _ _
  have hs : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hHh : (((1 / √2 : ℝ) : ℂ) • (1 + Complex.I • F))ᴴ =
      ((1 / √2 : ℝ) : ℂ) • (1 - Complex.I • F) := by
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hFh]
    simp [sub_eq_add_neg]
  have hu : (((1 / √2 : ℝ) : ℂ) • (1 - Complex.I • F)) *
      (((1 / √2 : ℝ) : ℂ) • (1 + Complex.I • F)) = 1 := by
    rw [smul_mul_smul_comm, hs]
    have : (1 - Complex.I • F) * (1 + Complex.I • F) = (2 : ℂ) • 1 := by
      rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, hFF, Complex.I_mul_I]
      module
    rw [this, smul_smul]; norm_num
  refine ⟨((1 / √2 : ℝ) : ℂ) • (1 + Complex.I • F), ?_, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hHh, hu]
  · exact (supportedOperators X {c}).smul_mem (add_mem (one_mem _)
      ((supportedOperators X {c}).smul_mem hFs _)) _
  · rw [hHh]
    set H := ((1 / √2 : ℝ) : ℂ) • (1 + Complex.I • F)
    set H' := ((1 / √2 : ℝ) : ℂ) • (1 - Complex.I • F)
    have h1 : P * H * P = ((1 / √2 : ℝ) : ℂ) • P := by
      rw [mul_smul_comm, smul_mul_assoc, mul_add, mul_one, mul_smul_comm, add_mul, smul_mul_assoc,
        hPFP, hPP, smul_zero, add_zero]
    have h2 : P * H' * P = ((1 / √2 : ℝ) : ℂ) • P := by
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, mul_one, mul_smul_comm, sub_mul, smul_mul_assoc,
        hPFP, hPP, smul_zero, sub_zero]
    have h3 : P * (H' * (1 - P) * H) * P = P * (H' * H) * P - (P * H' * P) * (P * H * P) := by
      calc _ = P * (H' * H) * P - P * H' * P * H * P := by noncomm_ring
        _ = P * (H' * H) * P - P * H' * (P * P) * H * P := by rw [hPP]
        _ = _ := by noncomm_ring
    rw [h3, hu, h1, h2, smul_mul_smul_comm, hs, mul_one, hPP]
    module

private theorem one_add_mul_pow {A : Type*} [Ring A] {N q : A} (hN : N * N = N)
    (hq : Commute N q) (n : ℕ) : (1 + N * (q - 1)) ^ n = 1 + N * (q ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    have h1 : N * q ^ n * (N * q) = N * q ^ n * q := by
      rw [← mul_assoc, mul_assoc N, ← (hq.pow_right n).eq, ← mul_assoc N, hN]
    have h2 : N * q ^ n * N = N * q ^ n := by
      rw [mul_assoc N, ← (hq.pow_right n).eq, ← mul_assoc N, hN]
    have h3 : N * (N * q) = N * q := by rw [← mul_assoc, hN]
    calc _ = 1 + N * q - N + N * q ^ n * (N * q) - N * q ^ n * N + N * q ^ n - N * (N * q) +
          N * N - N := by noncomm_ring
      _ = _ := by rw [h1, h2, h3, hN]; noncomm_ring

/-- One controlled step of the walk on the vectors for which the ancillas `W` are zero. -/
private theorem step_mul_eq {A : Type*} [Ring A] {V V' O O' P N Pa Pw : A} (hO : O' * O = 1)
    (hV : V' * V = 1) (hN : N * N = N) (hOP : Pa * O * Pw = P * Pw) (hOQ : O' * (P * Pw) = P * Pw)
    (hNO : Commute N O') (hNV : Commute N V') (hNV' : Commute N V) (hNP : Commute N P)
    (hWP : Commute Pw P) (hWN : Commute Pw N) (hWV : Commute Pw V) :
    V' * ((O' * ((1 - 2 * (N * Pa)) * O)) * (V * (O' * ((1 - 2 * (N * Pa)) * O)))) * Pw =
      (1 + N * ((1 - 2 * (V' * P * V)) * (1 - 2 * P) - 1)) * Pw := by
  have hφ : O' * ((1 - 2 * (N * Pa)) * O) * Pw = (1 - 2 * (N * P)) * Pw := by
    calc _ = O' * O * Pw - 2 * (O' * N * (Pa * O * Pw)) := by noncomm_ring
      _ = Pw - 2 * (N * (O' * (P * Pw))) := by rw [hO, hOP, ← hNO.eq]; noncomm_ring
      _ = _ := by rw [hOQ]; noncomm_ring
  have hc : Commute Pw (1 - 2 * (N * P)) := by
    have : Commute Pw (N * P) := hWN.mul_right hWP
    have h2 : Commute Pw (2 * (N * P)) := by rw [two_mul]; exact this.add_right this
    exact (Commute.one_right _).sub_right h2
  set Φ := O' * ((1 - 2 * (N * Pa)) * O)
  set φ := 1 - 2 * (N * P) with hφd
  calc _ = V' * (Φ * (V * (Φ * Pw))) := by noncomm_ring
    _ = V' * (Φ * (V * (Pw * φ))) := by rw [hφ, hc.eq]
    _ = V' * (Φ * ((V * Pw) * φ)) := by noncomm_ring
    _ = V' * ((Φ * Pw) * V * φ) := by rw [← hWV.eq]; noncomm_ring
    _ = V' * (φ * (Pw * V) * φ) := by rw [hφ]; noncomm_ring
    _ = V' * φ * V * (Pw * φ) := by rw [hWV.eq]; noncomm_ring
    _ = V' * φ * V * φ * Pw := by rw [hc.eq]; noncomm_ring
    _ = (V' * V - 2 * ((V' * N) * P * V)) * (1 - 2 * (N * P)) * Pw := by rw [hφd]; noncomm_ring
    _ = (1 - 2 * (N * (V' * P * V))) * (1 - 2 * (N * P)) * Pw := by
        rw [hV, ← hNV.eq]; noncomm_ring
    _ = (1 - 2 * (N * (V' * P * V)) - 2 * (N * P) +
          4 * (N * V' * P * (V * N) * P)) * Pw := by noncomm_ring
    _ = (1 - 2 * (N * (V' * P * V)) - 2 * (N * P) + 4 * ((N * N) * (V' * P * V * P))) * Pw := by
        have : N * V' * P * (V * N) * P = (N * N) * (V' * P * V * P) := by
          calc _ = N * V' * (N * P) * V * P := by rw [← hNV'.eq, hNP.eq]; noncomm_ring
            _ = N * (V' * N) * P * V * P := by simp only [mul_assoc]
            _ = N * (N * V') * P * V * P := by rw [← hNV.eq]
            _ = _ := by simp only [mul_assoc]
        rw [this]
    _ = _ := by rw [hN]; noncomm_ring

private theorem pow_mul_eq {A : Type*} [Monoid A] {s t P : A} (h : s * P = t * P)
    (hc : Commute t P) (n : ℕ) : s ^ n * P = t ^ n * P := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, h, hc.eq, ← mul_assoc, ih, mul_assoc, ← hc.eq,
      ← mul_assoc, ← pow_succ]

/-- The average over controlled powers, for the part with all control qubits in the state `z`. -/
private theorem average_prod (z : Config X) {l' : List ℕ} {e : Fin l'.length → S}
    (he : Function.Injective e) {q : Matrix (Config X) (Config X) ℂ}
    (hqs : q ∈ supportedOperators X (Finset.univ.image e)ᶜ)
    {H : Fin l'.length → Matrix (Config X) (Config X) ℂ}
    (hHs : ∀ i, H i ∈ supportedOperators X {e i})
    (hHP : ∀ i, ctrlProj {e i} z * ((H i)ᴴ * (1 - ctrlProj {e i} z) * H i) * ctrlProj {e i} z =
      (1 / 2 : ℂ) • ctrlProj {e i} z) :
    ctrlProj (Finset.univ.image e) z * ((List.finRange l'.length).map fun i ↦
        1 + ((H i)ᴴ * (1 - ctrlProj {e i} z) * H i) * (q ^ l'.get i - 1)).prod *
      ctrlProj (Finset.univ.image e) z =
        aeval q (averagePoly l') * ctrlProj (Finset.univ.image e) z := by
  set B : Finset S := Finset.univ.image e
  have heB : ∀ i, e i ∈ B := fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hcomp : ∀ i, Disjoint ({e i} : Finset S) Bᶜ := fun i ↦
    disjoint_compl_right.mono_left (Finset.singleton_subset_iff.mpr (heB i))
  let r : Fin l'.length → Matrix (Config X) (Config X) ℂ := fun i ↦
    (1 / 2 : ℝ) • (1 + q ^ l'.get i)
  have hrs : ∀ i, r i ∈ supportedOperators X Bᶜ := fun i ↦ by
    have := (supportedOperators X Bᶜ).smul_mem
      (add_mem (one_mem _) (pow_mem hqs (l'.get i))) (1 / 2 : ℂ)
    convert this using 1
    simp only [r]
    rw [← Complex.coe_smul]; norm_num
  have hrprod : ((List.finRange l'.length).map r).prod = aeval q (averagePoly l') := by
    rw [aeval_averagePoly]
    have h1 : l' = (List.finRange l'.length).map l'.get := by simp
    conv_rhs => rw [h1, List.map_map]
    rfl
  rw [← hrprod]
  refine flaggedWord z hrs (fun _ ↦ disjoint_compl_left) heB (fun i ↦ ?_) (fun i ↦ ?_) _
    ((List.nodup_finRange _).map he)
  · have hs1 : ({e i} : Finset S) ⊆ insert (e i) Bᶜ := by simp
    have hs2 : Bᶜ ⊆ insert (e i) Bᶜ := Finset.subset_insert _ _
    exact add_mem (one_mem _) (mul_mem (supportedOperators_mono hs1 (mul_mem (mul_mem
      (star_mem (hHs i)) (sub_mem (one_mem _) (ctrlProj_mem_supportedOperators _ z))) (hHs i)))
      (supportedOperators_mono hs2 (sub_mem (pow_mem hqs _) (one_mem _))))
  · set P := ctrlProj (X := X) {e i} z
    have hPP : P * P = P := isIdempotentElem_ctrlProj _ _
    have hPq : Commute P (q ^ l'.get i - 1) :=
      ((commute_of_mem_supportedOperators_of_disjoint (ctrlProj_mem_supportedOperators {e i} z)
        hqs (hcomp i)).pow_right _).sub_right (Commute.one_right _)
    calc P * (1 + ((H i)ᴴ * (1 - P) * H i) * (q ^ l'.get i - 1)) * P
        = P * P + P * ((H i)ᴴ * (1 - P) * H i) * ((q ^ l'.get i - 1) * P) := by noncomm_ring
      _ = P + (1 / 2 : ℂ) • P * (q ^ l'.get i - 1) := by
          rw [← hPq.eq, ← mul_assoc, hHP, hPP]
      _ = _ := by
          rw [smul_mul_assoc, hPq.eq]
          simp only [r]
          rw [← Complex.coe_smul, smul_mul_assoc, sub_mul, add_mul, one_mul]
          push_cast
          module

/-- The compression of a polynomial of the walk to zero flags. -/
private theorem compression_eq {V w P : Matrix (Config X) (Config X) ℂ} (hVu : Vᴴ * V = 1)
    (hPP : P * P = P) (hPh : Pᴴ = P) (hVP : P * V * P = w * P) (hwP : Commute w P)
    (hwP' : Commute wᴴ P) (g : ℝ[X]) :
    P * aeval ((1 - 2 * (Vᴴ * P * V)) * (1 - 2 * P)) g * P = aeval (wᴴ * w) (walkPoly g) * P := by
  refine mul_aeval_mul_eq hPP ?_ ?_ g
  · calc _ = Vᴴ * P * (V * Vᴴ) * P * V := by noncomm_ring
      _ = Vᴴ * (P * P) * V := by rw [mul_eq_one_comm.mp hVu]; noncomm_ring
      _ = _ := by rw [hPP]
  · have h1 : P * Vᴴ * P = wᴴ * P := by
      have h3 := congrArg conjTranspose hVP
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hPh, ← mul_assoc] at h3
      rw [h3, hwP'.eq]
    calc _ = P * Vᴴ * P * V * P := by noncomm_ring
      _ = P * Vᴴ * (P * P) * V * P := by rw [hPP]
      _ = (P * Vᴴ * P) * (P * V * P) := by noncomm_ring
      _ = wᴴ * (P * w) * P := by rw [h1, hVP]; noncomm_ring
      _ = _ := by rw [← hwP.eq, mul_assoc, mul_assoc, hPP, mul_assoc]

/-- The circuit of a controlled power. -/
private theorem powerCircuit {R : Finset S} {n L k M K₀ : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {V Φ H : Matrix (Config X) (Config X) ℂ}
    (hV : IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R (L * K₀) (M * K₀) V)
    (hΦ : IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R ((2 * k + 1) * K₀)
      (3 * M * K₀) Φ)
    (hH : IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R K₀ K₀ H) :
    IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R (n * ((2 * L + 4 * k + 4) * K₀))
      (n * (10 * M * K₀)) (Hᴴ * ((Vᴴ * (Φ * (V * Φ))) ^ n * H)) := by
  have h1 := IsUnitaryCircuitWithin.list_prod (List.replicate n (Vᴴ * (Φ * (V * Φ))))
    fun U hU ↦ by
      rw [List.eq_of_mem_replicate hU]
      exact hV.conjTranspose.mul (hΦ.mul (hV.mul hΦ))
  rw [List.prod_replicate, List.length_replicate] at h1
  refine (hH.conjTranspose.mul (h1.mul hH)).mono subset_rfl ?_ ?_
  · calc _ = n * ((2 * L + 4 * k + 2) * K₀) + 2 * K₀ := by ring
      _ ≤ n * ((2 * L + 4 * k + 2) * K₀) + n * (2 * K₀) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hn) _
      _ = _ := by ring
  · calc _ = n * (8 * M * K₀) + 2 * K₀ := by ring
      _ ≤ n * (8 * M * K₀) + n * (2 * (M * K₀)) := Nat.add_le_add_left
        ((Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hM)).trans
          (Nat.le_mul_of_pos_left _ hn)) _
      _ = _ := by ring

/-- A power controlled by a rotated qubit, on the vectors for which the ancillas are zero. -/
private theorem controlled_mul_eq {A : Type*} [Ring A] {H H' N q s P : A} (hH : H' * H = 1)
    (hN : N * N = N) (hNq : Commute N q) (hHq : Commute H q) (hPH : Commute P H)
    (hPN : Commute P N) (hPq : Commute P q) (h : s * P = (1 + N * (q - 1)) * P) (n : ℕ) :
    H' * (s ^ n * H) * P = (1 + (H' * N * H) * (q ^ n - 1)) * P := by
  have hc : Commute (1 + N * (q - 1)) P := ((Commute.one_right _).add_right
    (hPN.mul_right (hPq.sub_right (Commute.one_right _)))).symm
  have h1 := pow_mul_eq h hc n
  rw [one_add_mul_pow hN hNq] at h1
  calc _ = H' * (s ^ n * (H * P)) := by simp only [mul_assoc]
    _ = H' * ((s ^ n * P) * H) := by rw [← hPH.eq]; simp only [mul_assoc]
    _ = H' * ((1 + N * (q ^ n - 1)) * (H * P)) := by rw [h1, ← hPH.eq]; simp only [mul_assoc]
    _ = (H' * H + H' * N * ((q ^ n - 1) * H)) * P := by noncomm_ring
    _ = _ := by
        rw [hH, ← ((hHq.pow_right n).sub_right (Commute.one_right _)).eq]
        simp only [mul_assoc]

private theorem prod_mul_eq {A J : Type*} [Ring A] {U U' : J → A} {P : A}
    (h : ∀ i, U' i * P = U i * P) (hc : ∀ i, Commute P (U i)) (l : List J) :
    (l.map U').prod * P = (l.map U).prod * P ∧ Commute P (l.map U).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    refine ⟨?_, (hc i).mul_right ih.2⟩
    rw [mul_assoc, ih.1, ← ih.2.eq, ← mul_assoc, h, mul_assoc, ih.2.eq, mul_assoc]

/-- The circuit of a controlled phase on the vectors with zero flags. -/
private theorem phaseCircuit (z : Config X) {R : Finset S} {k M K₀ : ℕ} (hM : 1 ≤ M)
    (hK : 24576 ≤ K₀) {a c : S} (haR : a ∈ R) (hcR : c ∈ R) (ha2 : Fintype.card (X a) = 2)
    (hc2 : Fintype.card (X c) = 2) {O : Matrix (Config X) (Config X) ℂ}
    (hO : IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R (k * K₀) (M * K₀) O) :
    IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R ((2 * k + 1) * K₀) (3 * M * K₀)
      (Oᴴ * ((1 - 2 * ((1 - ctrlProj {c} z) * ctrlProj {a} z)) * O)) := by
  set N := 1 - ctrlProj (X := X) {c} z
  set Pa := ctrlProj (X := X) {a} z
  have hNs : N ∈ supportedOperators X {c} :=
    sub_mem (one_mem _) (ctrlProj_mem_supportedOperators _ z)
  have hNP : Commute N Pa := (Commute.one_left _).sub_left (commute_ctrlProj _ _ z z)
  have h1 : IsIdempotentElem (N * Pa) := IsIdempotentElem.mul_of_commute hNP
    (isIdempotentElem_ctrlProj {c} z).one_sub (isIdempotentElem_ctrlProj {a} z)
  have h2 : (N * Pa).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, (isHermitian_one.sub (ctrlProj_conjTranspose {c} z)).eq,
      ctrlProj_conjTranspose, hNP.eq]
  have h3 := one_sub_smul_mem_unitaryGroup h1 h2 (b := 2) (by norm_num)
  rw [ofNat_smul_eq_nsmul ℂ 2, two_nsmul, ← two_mul] at h3
  have h5 : N * Pa ∈ supportedOperators X ({c} ∪ {a}) :=
    mul_mem (supportedOperators_mono Finset.subset_union_left hNs)
      (supportedOperators_mono Finset.subset_union_right (ctrlProj_mem_supportedOperators _ z))
  have h4 := isUnitaryCircuitWithin_of_qubits (R := R) (T := {c} ∪ {a}) ⟨c, by simp⟩
    (Finset.union_subset (Finset.singleton_subset_iff.mpr hcR)
      (Finset.singleton_subset_iff.mpr haR))
    (fun s hs ↦ by
      rcases Finset.mem_union.mp hs with h | h <;> rw [Finset.mem_singleton.mp h] <;> assumption)
    ((Finset.card_union_le _ _).trans (by simp)) h3
    (by rw [two_mul]; exact sub_mem (one_mem _) (add_mem h5 h5))
  refine (hO.conjTranspose.mul (h4.mul hO)).mono subset_rfl ?_ ?_
  · have e : (2 * k + 1) * K₀ = 2 * (k * K₀) + K₀ := by ring
    omega
  · have e : 3 * M * K₀ = 2 * (M * K₀) + M * K₀ := by ring
    have := hK.trans (Nat.le_mul_of_pos_left K₀ hM)
    omega

/-- The controlled powers of the walk fix the vectors fixed by `V` with zero flags. -/
private theorem average_fixed {J : Type*} {V P : Matrix (Config X) (Config X) ℂ}
    (hVu : Vᴴ * V = 1) {v : EuclideanSpace ℂ (Config X)}
    (hVv : toEuclideanCLM (𝕜 := ℂ) V v = v) (hPv : toEuclideanCLM (𝕜 := ℂ) P v = v)
    (Y : J → Matrix (Config X) (Config X) ℂ) (n : J → ℕ) (l : List J) :
    toEuclideanCLM (𝕜 := ℂ) (l.map fun i ↦
      1 + Y i * (((1 - 2 * (Vᴴ * P * V)) * (1 - 2 * P)) ^ n i - 1)).prod v = v := by
  set T := toEuclideanCLM (𝕜 := ℂ) (n := Config X)
  have hT : ∀ (A B : Matrix (Config X) (Config X) ℂ) y, T (A * B) y = T A (T B y) := fun A B y ↦ by
    rw [map_mul, mul_apply_eq_comp]
  have hVv' : T Vᴴ v = v := by
    conv_lhs => rw [← hVv]
    rw [← hT, hVu, map_one, one_apply_eq_self]
  have h0 : ∀ {A : Matrix (Config X) (Config X) ℂ}, T A v = v → T (1 - 2 * A) v = -v := fun h ↦ by
    rw [two_mul, map_sub, map_one, map_add, _root_.sub_apply, _root_.add_apply, h,
      one_apply_eq_self]
    abel
  set q := (1 - 2 * (Vᴴ * P * V)) * (1 - 2 * P)
  have hqv : T q v = v := by
    rw [hT, h0 hPv, map_neg, h0 (by rw [hT, hT, hVv, hPv, hVv']), neg_neg]
  have hqn : ∀ n : ℕ, T (q ^ n) v = v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, hT, hqv, ih]
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, hT, ih, map_add, map_one, _root_.add_apply,
      one_apply_eq_self, hT, map_sub, map_one, _root_.sub_apply, hqn, one_apply_eq_self, sub_self,
      map_zero, add_zero]

/-- The part with zero flags of the average over the powers. -/
private theorem zeroPart_eq {q w P B Ω : Matrix (Config X) (Config X) ℂ} {g f : ℝ[X]}
    (hB : B * Ω * B = aeval q g * B) (hPB : Commute P B)
    (hP : P * aeval q g * P = aeval (wᴴ * w) f * P) {x : EuclideanSpace ℂ (Config X)}
    (hx : toEuclideanCLM (𝕜 := ℂ) P x = x) (hx' : toEuclideanCLM (𝕜 := ℂ) B x = x) :
    toEuclideanCLM (𝕜 := ℂ) (P * B * Ω) x = aeval (toEuclideanCLM (𝕜 := ℂ) (wᴴ * w)) f x := by
  set T := toEuclideanCLM (𝕜 := ℂ) (n := Config X)
  have hT : ∀ (A B : Matrix (Config X) (Config X) ℂ) y, T (A * B) y = T A (T B y) := fun A B y ↦ by
    rw [map_mul, mul_apply_eq_comp]
  have h3 : T (aeval (wᴴ * w) f) = aeval (T (wᴴ * w)) f := by
    let T' : Matrix (Config X) (Config X) ℂ →ₐ[ℂ]
      (EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X)) := AlgHom.ofClass T
    exact (aeval_algHom_apply (T'.restrictScalars ℝ) (wᴴ * w) _).symm
  calc T (P * B * Ω) x = T (P * B * Ω) (T B (T P x)) := by rw [hx, hx']
    _ = T (P * (B * Ω * B) * P) x := by rw [← hT, ← hT]; simp only [mul_assoc]
    _ = T (P * aeval q g * (P * B)) x := by rw [hB, hPB.eq]; simp only [mul_assoc]
    _ = _ := by rw [← mul_assoc, hP, hT, hx', hT, hx, h3]

private theorem depth_le {s L k K₀ : ℕ} (hs : 1 ≤ s) :
    2 * (s * ((2 * L + 4 * k + 4) * K₀)) + (2 * k + 1) * K₀ ≤ 10 * s * (L + k + 1) * K₀ := by
  have h1 : (2 * k + 1) * K₀ ≤ s * ((2 * k + 1) * K₀) := Nat.le_mul_of_pos_left _ hs
  calc _ ≤ 2 * (s * ((2 * L + 4 * k + 4) * K₀)) + s * ((2 * k + 1) * K₀) :=
        Nat.add_le_add_left h1 _
    _ = s * (4 * L + 10 * k + 9) * K₀ := by ring
    _ ≤ s * (10 * (L + k + 1)) * K₀ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

private theorem gates_le {s M m K₀ : ℕ} (hs : 1 ≤ s) (hM : 1 ≤ M) (hm : m ≤ s) :
    2 * (s * (10 * M * K₀)) + 3 * (M + m) * K₀ ≤ 30 * s * M * K₀ := by
  have h1 : M + m ≤ 2 * (s * M) := by
    have h3 : M ≤ s * M := Nat.le_mul_of_pos_left _ hs
    have h4 : s ≤ s * M := Nat.le_mul_of_pos_right _ hM
    omega
  calc _ ≤ 2 * (s * (10 * M * K₀)) + 3 * (2 * (s * M)) * K₀ :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h1)) _
    _ ≤ 2 * (s * (10 * M * K₀)) + 3 * (2 * (s * M)) * K₀ + 4 * (s * M) * K₀ :=
        Nat.le_add_right _ _
    _ = _ := by ring

private theorem commute_one_sub_two_mul {A : Type*} [Ring A] {a b : A} (h : Commute a b) :
    Commute a (1 - 2 * b) := by
  rw [two_mul]; exact (Commute.one_right _).sub_right (h.add_right h)

/-- A state with a zero register has zero parts of the register. -/
private theorem ctrlProj_apply_of_subset {Y Y' : Finset S} (h : Y ⊆ Y') {z : Config X}
    {y : EuclideanSpace ℂ (Config X)} (hy : toEuclideanCLM (𝕜 := ℂ) (ctrlProj Y' z) y = y) :
    toEuclideanCLM (𝕜 := ℂ) (ctrlProj Y z) y = y := by
  conv_lhs => rw [← hy]
  rw [← mul_apply_eq_comp, ← map_mul, ctrlProj_mul_of_subset h, hy]

private theorem one_sub_two_mul_mem {Y : Finset S} {M : Matrix (Config X) (Config X) ℂ}
    (h : M ∈ supportedOperators X Y) : 1 - 2 * M ∈ supportedOperators X Y := by
  rw [two_mul]; exact sub_mem (one_mem _) (add_mem h h)

/-- **The circuit for a phase reflection by a quantum walk.** Let the word `w = p_{j_1} ⋯ p_{j_m}`
be as in `exists_flaggedWord_circuit`, with the register `C` of `M` flags. Let `l'` be a list of
positive numbers with sum at most `s`, let `e` give one further qubit for each of them, and let `W`
be a register of `M + |l'| - 1 < 2^k` qubits. For every phase `1 - b` there is one circuit of depth
`O(s (L + k))` with `O(s M)` gates such that, if `v` is fixed by all the projections and
`f(wᴴ w)` takes `x` to `γ v` up to an error `η`, then the circuit takes `x` to `x - b γ v` up to
`|b| η`. Here `f = ∑ c_n T_n(2 X - 1)` with the coefficients `c_n` of `∏ (1 + X^n)/2`. The states
have all registers in the state `z`. -/
theorem exists_walkReflection_circuit {J : Type*} (z : Config X) {R C W : Finset S}
    {k M L σ d s : ℕ} (l' : List ℕ) (hl' : ∀ n ∈ l', 1 ≤ n) (hs : l'.sum ≤ s) (hs1 : 1 ≤ s)
    {e : Fin l'.length → S} (he : Function.Injective e) (heC : ∀ i, e i ∉ C) (heW : ∀ i, e i ∉ W)
    (heR : ∀ i, e i ∈ R) (he2 : ∀ i, Fintype.card (X (e i)) = 2)
    (hd : 1 ≤ d) (hCR : C ⊆ R) (hWR : W ⊆ R) (hCW : Disjoint C W) (hM : 1 ≤ M) (hC : C.card = M)
    (hW : W.card + 1 = M + l'.length) (hk : M + l'.length ≤ 2 ^ k)
    (h2 : ∀ s ∈ C ∪ W, Fintype.card (X s) = 2)
    {D : J → Finset S} {p : J → Matrix (Config X) (Config X) ℂ} {c : J → S} (col : J → ℕ)
    (hp : ∀ j, IsIdempotentElem (p j)) (hp' : ∀ j, (p j).IsHermitian)
    (hpD : ∀ j, p j ∈ supportedOperators X (D j)) (hDσ : ∀ j, (D j).card ≤ σ)
    (hDd : ∀ j, ∀ s ∈ D j, Fintype.card (X s) ≤ d) (hDR : ∀ j, D j ⊆ R)
    (hDC : ∀ j, Disjoint (D j) C) (hDW : ∀ j, Disjoint (D j) W) (hDe : ∀ j i, e i ∉ D j)
    (hc : ∀ j, c j ∈ C)
    (l : List J) (hl : (l.map c).Nodup) (hcol : l.Pairwise fun i j ↦ col j ≤ col i)
    (hcolL : ∀ j ∈ l, col j < L)
    (hdisj : l.Pairwise fun i j ↦ col i = col j → Disjoint (D i) (D j))
    {b : ℂ} (hb : ‖1 - b‖ = 1) :
    ∃ U, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R
        (10 * s * (L + k + 1) * (24576 * (2 * d) ^ (2 * σ)))
        (30 * s * M * (24576 * (2 * d) ^ (2 * σ))) U ∧
      ∀ (x v : EuclideanSpace ℂ (Config X)) (γ : ℂ) (η : ℝ),
        toEuclideanCLM (𝕜 := ℂ) (ctrlProj (C ∪ Finset.univ.image e ∪ W) z) x = x →
        toEuclideanCLM (𝕜 := ℂ) (ctrlProj (C ∪ Finset.univ.image e ∪ W) z) v = v →
        (∀ j, toEuclideanCLM (𝕜 := ℂ) (p j) v = v) →
        ‖aeval (toEuclideanCLM (𝕜 := ℂ) ((l.map p).prodᴴ * (l.map p).prod))
          (walkPoly (averagePoly l')) x - γ • v‖ ≤ η →
        ‖toEuclideanCLM (𝕜 := ℂ) U x - (x - (b * γ) • v)‖ ≤ ‖b‖ * η := by
  classical
  set K₀ := 24576 * (2 * d) ^ (2 * σ) with hK₀
  have hK : 24576 ≤ K₀ := by
    rw [hK₀]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
  set B : Finset S := Finset.univ.image e with hB
  have heB : ∀ i, e i ∈ B := fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hBcard : B.card = l'.length := by
    rw [hB, Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
  have hBR : B ⊆ R := fun s hs ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs; exact heR i
  have hB2 : ∀ s ∈ B, Fintype.card (X s) = 2 := fun s hs ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs; exact he2 i
  have hCB : Disjoint C B := Finset.disjoint_left.mpr fun s h1 h3 ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h3; exact heC i h1
  have hWB : Disjoint W B := Finset.disjoint_left.mpr fun s h1 h3 ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h3; exact heW i h1
  have hDB : ∀ j, Disjoint (D j) B := fun j ↦ Finset.disjoint_left.mpr fun s h1 h3 ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h3; exact hDe j i h1
  -- the word with flags
  obtain ⟨V, hV, hVP, hVs, hVv⟩ := exists_flaggedWord_circuit z hd hCR hC
    (fun s hs ↦ h2 s (Finset.mem_union_left _ hs)) col hp hp' hpD hDσ hDd hDR hDC hc l hl hcol
    hcolL hdisj
  rw [← hK₀] at hV
  have hVY : ∀ {Y : Finset S}, Disjoint C Y → (∀ j, Disjoint (D j) Y) →
      V ∈ supportedOperators X Yᶜ := fun h h' ↦ hVs _
    (fun s hs ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp h hs))
    fun j s hs ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp (h' j) hs)
  -- the test for zero flags of the word
  obtain ⟨W₁, hW₁, hcW₁⟩ := Finset.exists_subset_card_eq (s := W) (n := M - 1) (by omega)
  have hCW₁ := hCW.mono_right hW₁
  obtain ⟨a, ha, O, hO, hOP, hOQ⟩ := exists_zeroTest_circuit z k hCW₁
    (Finset.card_pos.mp (by omega)) (by omega) (by omega)
    fun s hs ↦ h2 s (Finset.union_subset_union subset_rfl hW₁ hs)
  have hCWR := Finset.union_subset hCR (hW₁.trans hWR)
  have hOs := hO.mem_supportedOperators
  have hO' := hO.mono hCWR (Nat.mul_le_mul_left k hK)
    (Nat.mul_le_mul (show W₁.card ≤ M by omega) hK)
  -- the projections
  set Pc := ctrlProj (X := X) C z
  set Pw := ctrlProj (X := X) W z
  set Pa := ctrlProj (X := X) {a} z
  have hWW : ctrlProj (X := X) W₁ z * Pw = Pw := ctrlProj_mul_of_subset hW₁ z
  have cs : ∀ A : Finset S, ctrlProj (X := X) A z ∈ supportedOperators X A :=
    fun A ↦ ctrlProj_mem_supportedOperators A z
  have cc : ∀ {A A' : Finset S} {M M' : Matrix (Config X) (Config X) ℂ},
      M ∈ supportedOperators X A → M' ∈ supportedOperators X A' → Disjoint A A' → Commute M M' :=
    fun h h' h'' ↦ commute_of_mem_supportedOperators_of_disjoint h h' h''
  have pp := fun A A' : Finset S ↦ commute_ctrlProj (X := X) A A' z z
  have hVu := mem_unitaryGroup_iff'.mp hV.mem_unitaryGroup
  have hOu := mem_unitaryGroup_iff'.mp hO.mem_unitaryGroup
  rw [star_eq_conjTranspose] at hVu hOu
  have hOP' : Pa * O * Pw = Pc * Pw := by
    rw [← hWW, ← mul_assoc, hOP, mul_assoc]
  have hOQ' : Oᴴ * (Pc * Pw) = Pc * Pw := by
    have h : O * (Pc * Pw) = Pc * Pw := by
      rw [← hWW, ← mul_assoc Pc, ← mul_assoc O, hOQ]
    conv_lhs => rw [← h]
    rw [← mul_assoc, hOu, one_mul]
  have hWV : Commute Pw V := (cc (hVY hCW hDW) (cs W) disjoint_compl_left).symm
  -- the qubits of the powers
  let N : Fin l'.length → Matrix (Config X) (Config X) ℂ := fun i ↦ 1 - ctrlProj {e i} z
  have hNs : ∀ i, N i ∈ supportedOperators X {e i} := fun i ↦ sub_mem (one_mem _) (cs _)
  have hNN : ∀ i, N i * N i = N i := fun i ↦ (isIdempotentElem_ctrlProj {e i} z).one_sub.eq
  have hsub : ∀ i, ({e i} : Finset S) ⊆ B := fun i ↦ Finset.singleton_subset_iff.mpr (heB i)
  have cj : ∀ {Y : Finset S} {M : Matrix (Config X) (Config X) ℂ},
      M ∈ supportedOperators X Y → Mᴴ ∈ supportedOperators X Y := fun h ↦ star_mem h
  have hVsB := hVY hCB hDB
  have hVsB' : Vᴴ ∈ supportedOperators X Bᶜ := cj hVsB
  have hOd : ∀ i, Disjoint ({e i} : Finset S) (C ∪ W₁) := fun i ↦ by
    rw [Finset.disjoint_singleton_left, Finset.mem_union, not_or]
    exact ⟨heC i, fun h ↦ heW i (hW₁ h)⟩
  have hPcB : Pc ∈ supportedOperators X Bᶜ := supportedOperators_mono
    (fun s hs ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp hCB hs)) (cs C)
  have hcomp : ∀ i, Disjoint ({e i} : Finset S) Bᶜ := fun i ↦
    disjoint_compl_right.mono_left (hsub i)
  -- the walk
  set q := (1 - 2 * (Vᴴ * Pc * V)) * (1 - 2 * Pc) with hq
  have hqs : q ∈ supportedOperators X Bᶜ :=
    mul_mem (one_sub_two_mul_mem (mul_mem (mul_mem hVsB' hPcB) hVsB)) (one_sub_two_mul_mem hPcB)
  have hWq : Commute Pw q := by
    have hWVc : Commute Pw Vᴴ := (cc (cj (hVY hCW hDW)) (cs W) disjoint_compl_left).symm
    exact (commute_one_sub_two_mul ((hWVc.mul_right (pp W C)).mul_right hWV)).mul_right
      (commute_one_sub_two_mul (pp W C))
  choose H hHu hHs hHP using fun i ↦ exists_halfGate z (he2 i)
  have hHu' : ∀ i, (H i)ᴴ * H i = 1 := fun i ↦ mem_unitaryGroup_iff'.mp (hHu i)
  let Φ : Fin l'.length → Matrix (Config X) (Config X) ℂ := fun i ↦
    Oᴴ * ((1 - 2 * (N i * Pa)) * O)
  let Ω' : Fin l'.length → Matrix (Config X) (Config X) ℂ := fun i ↦
    (H i)ᴴ * ((Vᴴ * (Φ i * (V * Φ i))) ^ l'.get i * H i)
  let Ω : Fin l'.length → Matrix (Config X) (Config X) ℂ := fun i ↦
    1 + ((H i)ᴴ * N i * H i) * (q ^ l'.get i - 1)
  have hHq : ∀ i, Commute (H i) q := fun i ↦ cc (hHs i) hqs (hcomp i)
  have hNq : ∀ i, Commute (N i) q := fun i ↦ cc (hNs i) hqs (hcomp i)
  have hWe : ∀ i, Disjoint W {e i} := fun i ↦ Finset.disjoint_singleton_right.mpr (heW i)
  have hWN : ∀ i, Commute Pw (N i) := fun i ↦ cc (cs W) (hNs i) (hWe i)
  have hWH : ∀ i, Commute Pw (H i) := fun i ↦ cc (cs W) (hHs i) (hWe i)
  have hWH' : ∀ i, Commute Pw (H i)ᴴ := fun i ↦
    cc (cs W) (cj (hHs i)) (hWe i)
  have hstep : ∀ i, Vᴴ * (Φ i * (V * Φ i)) * Pw = (1 + N i * (q - 1)) * Pw := fun i ↦
    step_mul_eq hOu hVu (hNN i) hOP' hOQ'
      (cc (hNs i) (cj hOs) (hOd i))
      (cc (hNs i) hVsB' (hcomp i)) (cc (hNs i) hVsB (hcomp i)) (cc (hNs i) hPcB (hcomp i))
      (pp W C) (hWN i) hWV
  have hΩ : ∀ i, Ω' i * Pw = Ω i * Pw := fun i ↦
    controlled_mul_eq (hHu' i) (hNN i) (hNq i) (hHq i) (hWH i) (hWN i) hWq (hstep i) _
  have hWΩ : ∀ i, Commute Pw (Ω i) := fun i ↦ (Commute.one_right _).add_right
    ((((hWH' i).mul_right (hWN i)).mul_right (hWH i)).mul_right
      ((hWq.pow_right _).sub_right (Commute.one_right _)))
  let is := List.finRange l'.length
  have hΩB : ctrlProj B z * (is.map Ω).prod * ctrlProj B z =
      aeval q (averagePoly l') * ctrlProj B z := average_prod z he hqs hHs hHP
  -- the compression to zero flags
  set w := (l.map p).prod with hw
  have hPcc : Pc * Pc = Pc := isIdempotentElem_ctrlProj _ _
  have hwC : w ∈ supportedOperators X Cᶜ := list_prod_mem fun M hM ↦ by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hM
    exact supportedOperators_mono (fun s hs ↦ Finset.mem_compl.mpr
      (Finset.disjoint_left.mp (hDC j) hs)) (hpD j)
  have hwPc : Commute w Pc := cc hwC (cs C) disjoint_compl_left
  have hcomp' : Pc * aeval q (averagePoly l') * Pc =
      aeval (wᴴ * w) (walkPoly (averagePoly l')) * Pc := compression_eq hVu hPcc
        (ctrlProj_conjTranspose C z) hVP hwPc
    (cc (cj hwC) (cs C) disjoint_compl_left) (averagePoly l')
  -- the circuit
  have hΦc : ∀ i, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R
      ((2 * k + 1) * K₀) (3 * M * K₀) (Φ i) := fun i ↦
    phaseCircuit z hM hK (hCWR ha) (heR i)
      (h2 a (Finset.union_subset_union subset_rfl hW₁ ha)) (he2 i) hO'
  have hΩc : ∀ i, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R
      (l'.get i * ((2 * L + 4 * k + 4) * K₀)) (l'.get i * (10 * M * K₀)) (Ω' i) := fun i ↦ by
    have h4 := (isUnitaryCircuitWithin_of_qubits (R := R) (Finset.singleton_nonempty (e i))
      ((hsub i).trans hBR) (fun s hs ↦ by rw [Finset.mem_singleton.mp hs]; exact he2 i)
      (by simp) (hHu i) (hHs i)).mono subset_rfl hK hK
    exact powerCircuit (hl' _ (List.get_mem l' i)) hM hV (hΦc i) h4
  have hsum : ∀ m, (is.map fun i ↦ l'.get i * m).sum ≤ s * m := fun m ↦ by
    have h1 : (is.map fun i ↦ l'.get i * m) = l'.map (· * m) := by
      have h1 : l' = is.map l'.get := by simp [is]
      conv_rhs => rw [h1, List.map_map]
      rfl
    rw [h1, List.sum_map_mul_right, List.map_id']
    exact Nat.mul_le_mul_right _ hs
  have hΩ' := (IsUnitaryCircuitWithin.list_prod_map hΩc is).mono subset_rfl (hsum _) (hsum _)
  have hlen : l'.length ≤ s := by
    refine le_trans ?_ hs
    simpa using List.length_nsmul_le_sum l' 1 hl'
  have hFW : Disjoint (C ∪ B) W := Finset.disjoint_union_left.mpr ⟨hCW, hWB.symm⟩
  obtain ⟨U, hU, hUx⟩ := exists_phaseReflection_of_flags z (F := C ∪ B) (W := W) (k := k)
    (M := M + l'.length) (Finset.union_subset hCR hBR) hWR hFW (by omega)
    (by rw [Finset.card_union_of_disjoint hCB, hC, hBcard]) hW hk (fun s hs ↦ by
      rcases Finset.mem_union.mp hs with h | h
      · rcases Finset.mem_union.mp h with h | h
        exacts [h2 s (Finset.mem_union_left _ h), hB2 s h]
      · exact h2 s (Finset.mem_union_right _ h)) hK hΩ' hb
  refine ⟨U, hU.mono subset_rfl (depth_le hs1) (gates_le hs1 hM hlen),
    fun x v γ η hx hv hpv hη ↦ ?_⟩
  set T := toEuclideanCLM (𝕜 := ℂ) (n := Config X)
  have hT : ∀ (A B : Matrix (Config X) (Config X) ℂ) y, T (A * B) y = T A (T B y) := fun A B y ↦ by
    rw [map_mul, mul_apply_eq_comp]
  have hCs : C ⊆ C ∪ B ∪ W := Finset.subset_union_left.trans Finset.subset_union_left
  have hBs : B ⊆ C ∪ B ∪ W := Finset.subset_union_right.trans Finset.subset_union_left
  have hWs : W ⊆ C ∪ B ∪ W := Finset.subset_union_right
  obtain ⟨hΩe, hWΩ'⟩ := prod_mul_eq hΩ hWΩ is
  set Ω₀ := (is.map Ω).prod
  have hred : ∀ y, T Pw y = y → T (is.map Ω').prod y = T Ω₀ y := fun y hy ↦ by
    conv_lhs => rw [← hy]
    rw [← hT, hΩe, hT, hy]
  have hxW := ctrlProj_apply_of_subset hWs hx
  have hvW := ctrlProj_apply_of_subset hWs hv
  have hvC := ctrlProj_apply_of_subset hCs hv
  refine hUx x v γ η (ctrlProj_apply_of_subset Finset.subset_union_left hv) hvW ?_ ?_ ?_
  · -- the state `v` is fixed
    rw [hred v hvW]
    exact average_fixed hVu (hVv v hpv) hvC _ _ is
  · rw [hT, hred x hxW]
    conv_lhs => rw [← hT, hWΩ'.eq, hT, hxW]
  · rw [hT, hred x hxW, ← hT, ctrlProj_union,
      zeroPart_eq hΩB (pp C B) hcomp' (ctrlProj_apply_of_subset hCs hx)
      (ctrlProj_apply_of_subset hBs hx)]
    exact hη

end QuantumCircuit
