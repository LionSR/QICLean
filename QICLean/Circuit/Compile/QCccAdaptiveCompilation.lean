/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.QCccAdaptiveTeleport
import QICLean.Circuit.Compile.QCccAdaptiveBlockCompile
import QICLean.Channel.Dilation.Stinespring
import QICLean.Circuit.Compile.QCccPort

/-!
# Compiling fixed-order bounded adaptive protocols into constant-block `QCcc`

Compiles any `K`-block fixed-order bounded adaptive protocol on `Geometry.ring N` (local dimension
bound `B ≤ d ^ m`, `m ≥ 1`, `N ≥ 2`) into a **`(K + 1)`-block** `QCcc` protocol on
`Geometry.portRing N (2 * m + 1)` with environments on `nonPortWires N (2 * m + 1)`, fixed port
dimension `d`, and per-block depth `2 * m * T`. The compiled block count `K + 1` depends
only on `K` and is independent of `N`.

Using `QCccAdaptiveBlockCompile`:
1. Prepending each block's routed quantum subprotocol via `IsUnitaryDilation.comp_isQCccBlock`
   compiles each `IsOrderedBoundedQCccBlock` into one `IsQCccBlock` between `siteWire` systems.
2. Composing over `K` blocks and prepending the input wire-code decoder yields `(K + 1)`-block
   compilation between arbitrary sitewise wire codes, lifting directly to asymptotic conversion and
   phase equivalence.

## Main results

* `QuantumCircuit.IsOrderedBoundedQCccBlock.exists_portRing_isQCccBlock`
* `QuantumCircuit.IsOrderedBoundedAdaptiveProtocol.exists_portRing_isQCccProtocol`
* `IsOrderedBoundedAdaptiveAsymptoticConversion.exists_portRing_isQCccAsymptoticConversion`
* `QuantumCircuit.IsOrderedBoundedAdaptivePhaseEquivalent.exists_portRing_isQCccPhaseEquivalent`

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text ("Quantum circuits and LOCC",
  "State transformations with QC and LOCC", "Phases of matter") and Supplement, Prop. 2, p. 8.
-/

@[expose] public section

open Matrix ManyBody Filter Topology Complex
open scoped BigOperators Kronecker

namespace QuantumCircuit

section ForwardCompilation

/-- **Single-block compilation:** every fixed-order bounded `QCcc` block of depth `T₁` on
`Geometry.ring N` (`N ≥ 2`, `1 ≤ m`, `B ≤ d ^ m`) compiles into one `IsQCccBlock` of depth
`2 * m * T₁` on `Geometry.portRing N (2 * m + 1)` between `siteWire` systems concentrated on wire
`w₂ = 2`.

Source: arXiv:2103.13367, main text ("State transformations with QC and LOCC") and Supplement,
Proposition 2, p. 8. -/
theorem IsOrderedBoundedQCccBlock.exists_portRing_isQCccBlock
    {N m d B T₁ : ℕ} [NeZero d] [NeZero B] (hN : 2 ≤ N) (hm : 1 ≤ m) (hB : B ≤ d ^ m)
    {X Z : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsOrderedBoundedQCccBlock N B T₁ Φ) :
    let W := 2 * m + 1
    let w₂ : Fin W := ⟨2, by omega⟩
    ∃ Φw : Matrix (Config (siteWire W w₂ X)) (Config (siteWire W w₂ X)) ℂ →ₗ[ℂ]
        Matrix (Config (siteWire W w₂ Z)) (Config (siteWire W w₂ Z)) ℂ,
      IsQCccBlock (Geometry.portRing N W) (nonPortWires N W) d (2 * m * T₁) Φw ∧
      Φw ∘ₗ (reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ X).symm).toLinearMap =
        (reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ Z).symm).toLinearMap ∘ₗ Φ := by
  intro W w₂
  have hw₂0 : w₂ ≠ 0 := by simp [w₂, Fin.ext_iff]
  have hD : ∀ i : Fin N, ∃ w : Fin W, (i, w) ∈ nonPortWires N W := fun i ↦
    ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
  obtain ⟨order, Y, _, _, Φ_Q, Φ_C, -, hQ, hC, rfl⟩ := h
  have hX := hQ.dimension_bounds.1
  have hY := hC.dimension_bounds.1
  have hZ := hC.dimension_bounds.2
  have : ∀ s, Nonempty (X s) := fun s ↦ (Nat.card_pos_iff.mp (hX s).1).1
  have : ∀ s, Nonempty (Y s) := fun s ↦ (Nat.card_pos_iff.mp (hY s).1).1
  have : ∀ s, Nonempty (Z s) := fun s ↦ (Nat.card_pos_iff.mp (hZ s).1).1
  let eY : ∀ s, Y s ↪ Fin B := fun s ↦ Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact (hY s).2))
  let aX : ∀ s, X s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) s := fun s ↦
    (Classical.choice (nonempty_register_embedding hB (hX s).2)).trans (portDataEmbedding N m d s)
  let aB : ∀ s, Fin B ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) s := fun s ↦
    (Classical.choice (nonempty_register_embedding hB (by simp))).trans (portDataEmbedding N m d s)
  obtain ⟨Φ_encX, hΦ_encX, hm_encX⟩ := exists_siteWire_to_qudits (w₂ := w₂) hw₂0 aX hD
  obtain ⟨Φ_Q', hΦ_Q', hm_Q'⟩ :=
    hQ.exists_portRing_of_code hN hB aX (fun s ↦ (eY s).trans (aB s)) (nonPortWires N W) hD
  obtain ⟨Φ_decB, hΦ_decB, hm_decB⟩ := exists_qudits_to_siteWire (w₂ := w₂) hw₂0 aB hD
  obtain ⟨R_m, R_l, Φ_C', hRm, hRl, hnorm, hC'eq⟩ := hC.exists_uniformNormalControl eY
  obtain ⟨Φ_Cw, hΦ_Cw, hm_Cw⟩ := hnorm.exists_portRing_isQCccBlock_zero (d := d) hm hRm hRl
  have hdil : IsUnitaryDilation (Geometry.portRing N W) (nonPortWires N W) d (2 * m * T₁)
      (Φ_decB ∘ₗ Φ_Q' ∘ₗ Φ_encX) :=
    ((hΦ_encX.comp hΦ_Q').comp hΦ_decB).mono le_rfl (by omega)
  refine ⟨Φ_Cw ∘ₗ (Φ_decB ∘ₗ Φ_Q' ∘ₗ Φ_encX),
    (hdil.comp_isQCccBlock hΦ_Cw).mono le_rfl (by omega), LinearMap.ext fun ρ ↦ ?_⟩
  have h1 := LinearMap.congr_fun hm_encX ρ
  have h2 := LinearMap.congr_fun hm_Q' ρ
  rw [map_encodeCircuit_trans (e := eY)] at h2
  have h3 := LinearMap.congr_fun hm_decB ((encodeCircuit (Geometry.ring N) eY).map KrausGate.ev
    (Φ_Q ρ))
  have h4 := LinearMap.congr_fun hm_Cw ((encodeCircuit (Geometry.ring N) eY).map KrausGate.ev
    (Φ_Q ρ))
  have h5 := LinearMap.congr_fun hC'eq (Φ_Q ρ)
  simp only [LinearMap.comp_apply] at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, h4, h5]

/-- **Fixed-order bounded adaptive protocols compile into `(K + 1)`-block `QCcc` on `portRing`.**
Every `K`-block fixed-order bounded adaptive protocol of total quantum depth `T` on
`Geometry.ring N` (`N ≥ 2`, `1 ≤ m`, `B ≤ d ^ m`) compiles between arbitrary sitewise wire codes
`a, b` on `Geometry.portRing N (2 * m + 1)` into a `(K + 1)`-block `IsQCccProtocol` of per-block
depth `2 * m * T`, with environments restricted to `nonPortWires N (2 * m + 1)` and fixed port
dimension `d`. The compiled block count `K + 1` is independent of `N`.

Source: arXiv:2103.13367, main text ("State transformations with QC and LOCC", "Phases of matter")
and Supplement, Proposition 2, p. 8. -/
theorem IsOrderedBoundedAdaptiveProtocol.exists_portRing_isQCccProtocol
    {N m d B K T : ℕ} [NeZero d] (hN : 2 ≤ N) (hm : 1 ≤ m) (hB : B ≤ d ^ m)
    {X Z : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsOrderedBoundedAdaptiveProtocol N B K T Φ)
    (a : ∀ s, X s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (2 * m + 1)) d) s)
    (b : ∀ s, Z s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (2 * m + 1)) d) s) :
    ∃ Φ', IsQCccProtocol (Geometry.portRing N (2 * m + 1)) (nonPortWires N (2 * m + 1))
        d (K + 1) (2 * m * T) Φ' ∧
      Φ' ∘ₗ (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * m + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) a).map KrausGate.ev =
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * m + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) b).map KrausGate.ev ∘ₗ Φ := by
  let W := 2 * m + 1
  let w₂ : Fin W := ⟨2, by omega⟩
  have hw₂0 : w₂ ≠ 0 := by simp [w₂, Fin.ext_iff]
  have hD : ∀ i : Fin N, ∃ w : Fin W, (i, w) ∈ nonPortWires N W := fun i ↦
    ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
  have hBpos : 0 < B :=
    lt_of_lt_of_le (h.dimension_bounds.1 ⟨0, by omega⟩).1 (h.dimension_bounds.1 ⟨0, by omega⟩).2
  have : NeZero B := ⟨hBpos.ne'⟩
  have hinter : ∀ {K' T' : ℕ} {X' Z' : Fin N → Type}
      [∀ s, Fintype (X' s)] [∀ s, DecidableEq (X' s)]
      [∀ s, Fintype (Z' s)] [∀ s, DecidableEq (Z' s)]
      {Ψ : Matrix (Config X') (Config X') ℂ →ₗ[ℂ] Matrix (Config Z') (Config Z') ℂ},
      IsOrderedBoundedAdaptiveProtocol N B K' T' Ψ →
      (b' : ∀ s, Z' s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) s) →
      ∃ Ψ', IsQCccProtocol (Geometry.portRing N W) (nonPortWires N W) d (K' + 1) (2 * m * T') Ψ' ∧
        Ψ' ∘ₗ (reindexAlgEquiv ℂ ℂ (siteWireConfigEquiv W w₂ X').symm).toLinearMap =
          (reindexAlgEquiv ℂ ℂ
            (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d))).toLinearMap ∘ₗ
            (encodeCircuit (Geometry.ring N) b').map KrausGate.ev ∘ₗ Ψ := by
    intro K' T' X' Z' _ _ _ _ Ψ hΨ b'
    induction hΨ with
    | @zero T0 X0 Z0 _ _ _ _ Φ0 hΦ0 =>
      have hX0 := hΦ0.dimension_bounds.1
      have : ∀ s, Nonempty (X0 s) := fun s ↦ (Nat.card_pos_iff.mp (hX0 s).1).1
      let a0 : ∀ s, X0 s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) s := fun s ↦
        (Classical.choice (nonempty_register_embedding hB (hX0 s).2)).trans
          (portDataEmbedding N m d s)
      obtain ⟨Φ_enc, hΦ_enc, hm_enc⟩ := exists_siteWire_to_qudits (w₂ := w₂) hw₂0 a0 hD
      obtain ⟨Φ0', hΦ0', hm0'⟩ := hΦ0.exists_portRing_of_code hN hB a0 b' (nonPortWires N W) hD
      refine ⟨Φ0' ∘ₗ Φ_enc, ((hΦ_enc.comp hΦ0').mono le_rfl (by omega)).isQCccBlock.isQCccProtocol,
        LinearMap.ext fun ρ ↦ ?_⟩
      have h1 := LinearMap.congr_fun hm_enc ρ
      have h2 := LinearMap.congr_fun hm0' ρ
      simp only [LinearMap.comp_apply] at h1 h2 ⊢; rw [h1, h2]
    | @succ K1 T1 T2 Ttot X1 Y1 Z1 _ _ _ _ _ _ Φ1 Φ2 h1 _ hsum ih =>
      obtain ⟨Φ1', hΦ1', hm1'⟩ :=
        IsOrderedBoundedQCccBlock.exists_portRing_isQCccBlock hN hm hB h1
      obtain ⟨Φ2', hΦ2', hm2'⟩ := ih b'
      refine ⟨Φ2' ∘ₗ Φ1',
        .succ (hΦ1'.mono le_rfl (Nat.mul_le_mul_left _ (by omega)))
          (hΦ2'.mono le_rfl (Nat.mul_le_mul_left _ (by omega))),
        LinearMap.ext fun ρ ↦ ?_⟩
      have ha := LinearMap.congr_fun hm1' ρ
      have hb := LinearMap.congr_fun hm2' (Φ1 ρ)
      simp only [LinearMap.comp_apply] at ha hb ⊢; rw [ha, hb]
  have hX := h.dimension_bounds.1
  have : ∀ s, Nonempty (X s) := fun s ↦ (Nat.card_pos_iff.mp (hX s).1).1
  obtain ⟨Φ_dec, hΦ_dec, hm_dec⟩ := exists_qudits_to_siteWire (w₂ := w₂) hw₂0 a hD
  obtain ⟨Φ_int, hΦ_int, hm_int⟩ := hinter h b
  cases hΦ_int with
  | succ hFirst hRest =>
    rename_i Φ_first Φ_rest
    refine ⟨Φ_rest ∘ₗ (Φ_first ∘ₗ Φ_dec),
      .succ ((hΦ_dec.comp_isQCccBlock hFirst).mono le_rfl (by omega)) hRest,
      LinearMap.ext fun ρ ↦ ?_⟩
    have h1 := LinearMap.congr_fun hm_dec ρ
    have h2 := LinearMap.congr_fun hm_int ρ
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    rw [h1, h2]

private theorem exists_portRing_isQCccAsymptoticConversion_of_ordered_uniform
    {d m B K : ℕ} [NeZero d] (hm : 1 ≤ m) (hB : B ≤ d ^ m)
    (ρ σ : ∀ N : ℕ, Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ)
    (hconv : ∃ (p : ℕ) (C : ℝ) (ε : ℕ → ℝ), 0 ≤ C ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∃ T : ℕ, (T : ℝ) ≤ C * (1 + Real.log ((N : ℝ) + 1)) ^ p ∧
        IsOrderedBoundedAdaptiveApproxConversion N B K T (ε N) (ρ N) (σ N)) :
    let enc (N : ℕ) :
        Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ →ₗ[ℂ]
          Matrix (Config (Qudits (Fin N × Fin (2 * m + 1)) d))
            (Config (Qudits (Fin N × Fin (2 * m + 1)) d)) ℂ :=
      (reindexAlgEquiv ℂ ℂ
        (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * m + 1)) d))).toLinearMap ∘ₗ
        (encodeCircuit (Geometry.ring N) (portWireEmbedding N m d)).map KrausGate.ev
    IsQCccAsymptoticConversion (fun N ↦ Geometry.portRing N (2 * m + 1))
      (fun N ↦ nonPortWires N (2 * m + 1)) d (fun N ↦ enc N (ρ N)) (fun N ↦ enc N (σ N)) := by
  intro enc
  obtain ⟨p, C, ε, hC, hε, hN⟩ := hconv
  refine ⟨K + 1, p, (2 * m : ℝ) * C, ε, by positivity, hε, ?_⟩
  filter_upwards [hN, eventually_ge_atTop 2] with N ⟨T, hT, Φ, hΦ, herr⟩ hN2
  obtain ⟨Φ', hΦ', hm'⟩ :=
    hΦ.exists_portRing_isQCccProtocol hN2 hm hB (portWireEmbedding N m d) (portWireEmbedding N m d)
  refine ⟨2 * m * T, ?_, Φ', hΦ', ?_⟩
  · push_cast
    calc
      (2 : ℝ) * (m : ℝ) * (T : ℝ)
        ≤ (2 : ℝ) * (m : ℝ) * (C * (1 + Real.log ((N : ℝ) + 1)) ^ p) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = (2 * (m : ℝ)) * C * (1 + Real.log ((N : ℝ) + 1)) ^ p := by ring
  · have hcomm : Φ' (enc N (ρ N)) = enc N (Φ (ρ N)) := by
      simpa only [LinearMap.comp_apply, enc] using LinearMap.congr_fun hm' (ρ N)
    rw [hcomm, ← map_sub]
    let emb : Config (Qudits (Fin N) d) ↪ Config (Qudits (Fin N × Fin (2 * m + 1)) d) :=
      (Function.Embedding.piCongrRight (portWireEmbedding N m d)).trans
        (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * m + 1)) d)).toEmbedding
    have henc_eq : enc N (Φ (ρ N) - σ N) = (KrausFamily.embed emb).map (Φ (ρ N) - σ N) := by
      simp only [enc, emb, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        reindex_map_encodeCircuit, KrausFamily.map_embed_apply]
    rw [henc_eq]
    exact ((KrausFamily.isTP_embed emb).traceNorm_map_le _).trans herr

/-- **Fixed-order bounded adaptive asymptotic conversion embeds into constant-block physical-port
`QCcc` asymptotic conversion.** Taking `m = Nat.clog d B ≥ 1`, the `portWireEmbedding`-encoded
families satisfy `IsQCccAsymptoticConversion` on `Geometry.portRing N (2 * m + 1)` with fixed block
count `K + 1` and polylogarithmic per-block depth.

Source: arXiv:2103.13367, main text ("Phases of matter") and Supplement, Prop. 2, p. 8. -/
theorem IsOrderedBoundedAdaptiveAsymptoticConversion.exists_portRing_isQCccAsymptoticConversion
    {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ρ σ : ∀ N : ℕ, Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ}
    (h : IsOrderedBoundedAdaptiveAsymptoticConversion ρ σ) :
    ∃ m : ℕ, 1 ≤ m ∧
      let enc (N : ℕ) :
          Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ →ₗ[ℂ]
            Matrix (Config (Qudits (Fin N × Fin (2 * m + 1)) d))
              (Config (Qudits (Fin N × Fin (2 * m + 1)) d)) ℂ :=
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * m + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) (portWireEmbedding N m d)).map KrausGate.ev
      IsQCccAsymptoticConversion (fun N ↦ Geometry.portRing N (2 * m + 1))
        (fun N ↦ nonPortWires N (2 * m + 1)) d (fun N ↦ enc N (ρ N)) (fun N ↦ enc N (σ N)) := by
  obtain ⟨B, K, p, C, ε, hC, hε, hev⟩ := h
  obtain ⟨N₀, ⟨_, _, _, hΦ₀, _⟩, hN₀⟩ := (hev.and (eventually_ge_atTop 2)).exists
  obtain ⟨hm1, hBm⟩ := one_le_clog_and_le_pow_clog hd (hΦ₀.dimension_bounds.1 ⟨0, by omega⟩).2
  exact ⟨Nat.clog d B, hm1,
    exists_portRing_isQCccAsymptoticConversion_of_ordered_uniform hm1 hBm ρ σ
      ⟨p, C, ε, hC, hε, hev⟩⟩

/-- **Fixed-order bounded adaptive phase equivalence embeds into constant-block physical-port `QCcc`
phase equivalence.** Choosing `m = Nat.clog d (max B₁ B₂) ≥ 1` covers both directions on one shared
`Geometry.portRing N (2 * m + 1)` wire geometry.

Source: arXiv:2103.13367, main text ("Phases of matter") and Supplement, Prop. 2, p. 8. -/
theorem IsOrderedBoundedAdaptivePhaseEquivalent.exists_portRing_isQCccPhaseEquivalent
    {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ρ σ : ∀ N : ℕ, Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ}
    (h : IsOrderedBoundedAdaptivePhaseEquivalent ρ σ) :
    ∃ m : ℕ, 1 ≤ m ∧
      let enc (N : ℕ) :
          Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ →ₗ[ℂ]
            Matrix (Config (Qudits (Fin N × Fin (2 * m + 1)) d))
              (Config (Qudits (Fin N × Fin (2 * m + 1)) d)) ℂ :=
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * m + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) (portWireEmbedding N m d)).map KrausGate.ev
      IsQCccPhaseEquivalent (fun N ↦ Geometry.portRing N (2 * m + 1))
        (fun N ↦ nonPortWires N (2 * m + 1)) d (fun N ↦ enc N (ρ N)) (fun N ↦ enc N (σ N)) := by
  obtain ⟨⟨B₁, K₁, p₁, C₁, ε₁, hC₁, hε₁, hev₁⟩, ⟨B₂, K₂, p₂, C₂, ε₂, hC₂, hε₂, hev₂⟩⟩ := h
  obtain ⟨N₀, ⟨_, _, _, hΦ₀, _⟩, hN₀⟩ := (hev₁.and (eventually_ge_atTop 2)).exists
  have hB₁d : Nat.card (Fin d) ≤ B₁ := (hΦ₀.dimension_bounds.1 ⟨0, by omega⟩).2
  obtain ⟨hm1, hBm⟩ := one_le_clog_and_le_pow_clog hd (hB₁d.trans (le_max_left B₁ B₂))
  exact ⟨Nat.clog d (max B₁ B₂), hm1,
    exists_portRing_isQCccAsymptoticConversion_of_ordered_uniform hm1
      ((le_max_left B₁ B₂).trans hBm) ρ σ ⟨p₁, C₁, ε₁, hC₁, hε₁, hev₁⟩,
    exists_portRing_isQCccAsymptoticConversion_of_ordered_uniform hm1
      ((le_max_right B₁ B₂).trans hBm) σ ρ ⟨p₂, C₂, ε₂, hC₂, hε₂, hev₂⟩⟩

end ForwardCompilation

end QuantumCircuit
