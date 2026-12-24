/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.PortCode
public import QICLean.Circuit.Model.QCcc
import QICLean.Channel.Dilation.Stinespring

/-!
# Compiling bounded protocols and unitary dilations into physical-port `QCcc`

Every unitary dilation `IsUnitaryDilation Γ D B T Φ` is a `1`-block `QCcc` protocol
(`IsUnitaryDilation.isQCccBlock`) with no intermediate measurements. Combining this with the
bounded physical-port compiler (`IsBoundedProtocol.exists_portRing_of_code`) shows that any
`B`-bounded depth-`T` ring protocol (`B ≤ d ^ k`, `N ≥ 2`) compiles between arbitrary sitewise
wire codes `a, b` (in particular the physical-port code `portWireEmbedding`) into a `1`-block
`QCcc` protocol on `Geometry.portRing N (2 * k + 1)` of depth `2 * k * T` with environments on
any wire set `D` meeting every site and dimension at most `d` outside `D`
(`IsBoundedProtocol.exists_portRing_isQCccBlock`).

For families of states on rings of size `N` converted by polylogarithmic-depth protocols whose
intermediate local dimensions are bounded by one constant `B ≤ d ^ k` quantified **before** `N`,
the encoded states on `portWireEmbedding` are asymptotically converted in the fixed-block
physical-port `QCcc` model with `1` `QCcc` block and port dimension `d`
(`exists_portRing_isQCccAsymptoticConversion_of_uniform_bound`). Taking `k = ⌈log_d B⌉` (or
`⌈log_d (max B₁ B₂)⌉` for mutual conversion) gives the direct inclusions of
`IsBoundedAsymptoticConversion` and `IsBoundedPhaseEquivalent` on the ring into
`IsQCccAsymptoticConversion` and `IsQCccPhaseEquivalent` on the physical-port ring
(`IsBoundedAsymptoticConversion.exists_portRing_isQCccAsymptoticConversion`,
`IsBoundedPhaseEquivalent.exists_portRing_isQCccPhaseEquivalent`).

## Main results

* `QuantumCircuit.IsUnitaryDilation.isQCccBlock` — every unitary dilation is one `QCcc` block
  with no measurements.
* `QuantumCircuit.IsBoundedProtocol.exists_portRing_isQCccBlock` — any `B`-bounded ring protocol
  compiles into one physical-port `QCcc` block of depth `2 * k * T`.
* `QuantumCircuit.exists_portRing_isQCccAsymptoticConversion_of_uniform_bound` — uniformly
  `B`-bounded polylogarithmic-depth ring conversions embed into `1`-block physical-port `QCcc`
  asymptotic conversions on `portWireEmbedding`.
* `QuantumCircuit.IsBoundedAsymptoticConversion.exists_portRing_isQCccAsymptoticConversion`,
  `QuantumCircuit.IsBoundedPhaseEquivalent.exists_portRing_isQCccPhaseEquivalent` — direct
  inclusions of bounded-base asymptotic conversion and phase equivalence into fixed-block
  physical-port `QCcc` asymptotic conversion and phase equivalence.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text, paragraph "Phases of matter", and
  Supplement, proof of Proposition 2, p. 8.
-/

@[expose] public section

open Matrix Filter Topology ManyBody

namespace QuantumCircuit

section UnitaryDilationToQCcc

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
  {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]

/-- **Every unitary dilation is one `QCcc` block.** A map realized by a unitary dilation of depth
at most `T` with environments on `D` and bases bounded by `B` outside `D` belongs to
`IsQCccBlock Γ D B T` with an empty measurement list (`sites = []`). -/
theorem IsUnitaryDilation.isQCccBlock {D : Finset S} {B T : ℕ}
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsUnitaryDilation Γ D B T Φ) : IsQCccBlock Γ D B T Φ := by
  obtain ⟨E, F, i₁, i₂, i₃, i₄, e₀, u, hD, hdim, hu, hub, hd, rfl⟩ := h
  obtain ⟨cid, hcid, hcid_map⟩ := isSequentialSiteLOCC_id (Γ := Γ) (Y := fun s ↦ Z s × F s)
  refine ⟨E, F, i₁, i₂, i₃, i₄, e₀, u, [], cid, hD, hdim, hu, hub, hd, List.nodup_nil, hcid, ?_⟩
  rw [hcid_map, LinearMap.id_comp]
  rfl

end UnitaryDilationToQCcc

section BoundedPortQCcc

variable {N k d : ℕ} [NeZero d]

/-- **Compiling a bounded ring protocol into one physical-port `QCcc` block.** Let `Φ` be a
`B`-bounded depth-`T` protocol on `Geometry.ring N` (`N ≥ 2`, `B ≤ d ^ k`). Between any sitewise
wire codes `a, b` on `Geometry.portRing N (2 * k + 1)` and any environment wire set `D` meeting
every site (for `k ≥ 1`, choosing `D` to exclude all port wires `(i, 0)` keeps every counted
intersite gate on two `d`-dimensional ports), there exists a single `QCcc` block `Φ'` of depth
at most `2 * k * T` intertwining `Φ` with the wire codes `a` and `b`. -/
theorem IsBoundedProtocol.exists_portRing_isQCccBlock {X Z : Fin N → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)] {B T : ℕ}
    (hN : 2 ≤ N) (hB : B ≤ d ^ k)
    {Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config Z) (Config Z) ℂ}
    (h : IsBoundedProtocol (Geometry.ring N) B T Φ)
    (a : ∀ s, X s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s)
    (b : ∀ s, Z s ↪ blockSystem Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d) s)
    (D : Finset (Fin N × Fin (2 * k + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ Φ', IsQCccBlock (Geometry.portRing N (2 * k + 1)) D d (2 * k * T) Φ' ∧
      Φ' ∘ₗ (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) a).map KrausGate.ev =
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) b).map KrausGate.ev ∘ₗ Φ := by
  obtain ⟨Φ', hΦ', hm⟩ := h.exists_portRing_of_code hN hB a b D hD
  exact ⟨Φ', hΦ'.isQCccBlock, hm⟩

/-- **Uniformly bounded asymptotic ring conversions embed into physical-port `QCcc`.**
Let `d ≥ 1`, `k ≥ 1`, and `B ≤ d ^ k` be fixed **before** `N`, and let `D N` be the non-port
wires `{(i, w) | w ≠ 0}` of `Geometry.portRing N (2 * k + 1)`. Suppose a family of density
matrices `ρ N` on `Fin N → Fin d` is converted asymptotically into `σ N` by `B`-bounded ring
protocols of polylogarithmic depth with trace-norm error `ε N → 0`. Then the port-encoded
families `encode(ρ N)` and `encode(σ N)` (storing each qudit on port wire `0` with all `2k`
data/scratch wires initialized to `0`) satisfy `IsQCccAsymptoticConversion` on
`Geometry.portRing N (2 * k + 1)` with fixed port dimension `d`, environments on `D N`, and
fixed block count `1`.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter", and Supplement, proof of
Proposition 2, p. 8. -/
theorem exists_portRing_isQCccAsymptoticConversion_of_uniform_bound
    {d k B : ℕ} [NeZero d] (hk : 1 ≤ k) (hB : B ≤ d ^ k)
    (ρ σ : ∀ N : ℕ, Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ)
    (hconv : ∃ (p : ℕ) (C : ℝ) (ε : ℕ → ℝ), 0 ≤ C ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∃ T : ℕ, (T : ℝ) ≤ C * (1 + Real.log ((N : ℝ) + 1)) ^ p ∧
        ∃ Φ, IsBoundedProtocol (Geometry.ring N) B T Φ ∧
          traceNorm (Φ (ρ N) - σ N) ≤ ε N) :
    let enc (N : ℕ) :
        Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ →ₗ[ℂ]
          Matrix (Config (Qudits (Fin N × Fin (2 * k + 1)) d))
            (Config (Qudits (Fin N × Fin (2 * k + 1)) d)) ℂ :=
      (reindexAlgEquiv ℂ ℂ
        (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
        (encodeCircuit (Geometry.ring N) (portWireEmbedding N k d)).map KrausGate.ev
    let D (N : ℕ) : Finset (Fin N × Fin (2 * k + 1)) :=
      Finset.univ.filter fun w ↦ w.2 ≠ 0
    IsQCccAsymptoticConversion
      (fun N ↦ Geometry.portRing N (2 * k + 1)) D d
      (fun N ↦ enc N (ρ N)) (fun N ↦ enc N (σ N)) := by
  intro enc D
  obtain ⟨p, C, ε, hC, hε, hN⟩ := hconv
  refine ⟨1, p, (2 * k : ℝ) * C, ε, by positivity, hε, ?_⟩
  filter_upwards [hN, eventually_ge_atTop 2] with N ⟨T, hT, Φ, hΦ, herr⟩ hN2
  have hD : ∀ i : Fin N, ∃ w : Fin (2 * k + 1), (i, w) ∈ D N := fun i ↦
    ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
  obtain ⟨Φ', hΦ', hm⟩ :=
    hΦ.exists_portRing_isQCccBlock hN2 hB (portWireEmbedding N k d) (portWireEmbedding N k d)
      (D N) hD
  refine ⟨2 * k * T, ?_, Φ', hΦ'.isQCccProtocol, ?_⟩
  · push_cast
    calc
      (2 : ℝ) * (k : ℝ) * (T : ℝ)
        ≤ (2 : ℝ) * (k : ℝ) * (C * (1 + Real.log ((N : ℝ) + 1)) ^ p) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = (2 * (k : ℝ)) * C * (1 + Real.log ((N : ℝ) + 1)) ^ p := by ring
  · have hstep : Φ' (enc N (ρ N)) - enc N (σ N) = enc N (Φ (ρ N) - σ N) := by
      have hcomm : Φ' (enc N (ρ N)) = enc N (Φ (ρ N)) := by
        simpa only [LinearMap.comp_apply, enc] using LinearMap.congr_fun hm (ρ N)
      rw [hcomm, ← map_sub]
    rw [hstep]
    have hnorm : traceNorm (enc N (Φ (ρ N) - σ N)) ≤
        traceNorm (Φ (ρ N) - σ N) := by
      let emb : Config (Qudits (Fin N) d) ↪ Config (Qudits (Fin N × Fin (2 * k + 1)) d) :=
        (Function.Embedding.piCongrRight (portWireEmbedding N k d)).trans
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d)).toEmbedding
      have henc_eq : enc N (Φ (ρ N) - σ N) =
          (KrausFamily.embed emb).map (Φ (ρ N) - σ N) := by
        simp only [enc, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
          map_encodeCircuit, reindexAlgEquiv_eq_basisInclusion_mul, KrausFamily.map_embed_apply]
        have hbi : basisInclusion emb =
            basisInclusion
                (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d)).toEmbedding *
              basisInclusion (Function.Embedding.piCongrRight (portWireEmbedding N k d)) :=
          (basisInclusion_mul_basisInclusion _ _).symm
        rw [hbi, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [henc_eq]
      exact (KrausFamily.isTP_embed emb).traceNorm_map_le _
    exact hnorm.trans herr

/-- **Bounded-base asymptotic conversion embeds into physical-port `QCcc` asymptotic conversion.**
For physical qudit dimension `d ≥ 2`, if `(ρ N)` converts asymptotically into `(σ N)` on
`Geometry.ring N` with a uniform local dimension bound `B` quantified strictly before `N`, then
taking `k = Nat.clog d B ≥ 1` (independent of `N`), the `portWireEmbedding`-encoded families
satisfy `IsQCccAsymptoticConversion` on `Geometry.portRing N (2 * k + 1)` with environments
restricted to `nonPortWires N (2 * k + 1)`, fixed port dimension `d`, and fixed block count `1`.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter", and Supplement, proof of
Proposition 2, p. 8. -/
theorem IsBoundedAsymptoticConversion.exists_portRing_isQCccAsymptoticConversion
    {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ρ σ : ∀ N : ℕ, Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ}
    (h : IsBoundedAsymptoticConversion (fun N ↦ Geometry.ring N) ρ σ) :
    ∃ k : ℕ, 1 ≤ k ∧
      let enc (N : ℕ) :
          Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ →ₗ[ℂ]
            Matrix (Config (Qudits (Fin N × Fin (2 * k + 1)) d))
              (Config (Qudits (Fin N × Fin (2 * k + 1)) d)) ℂ :=
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) (portWireEmbedding N k d)).map KrausGate.ev
      IsQCccAsymptoticConversion
        (fun N ↦ Geometry.portRing N (2 * k + 1)) (fun N ↦ nonPortWires N (2 * k + 1)) d
        (fun N ↦ enc N (ρ N)) (fun N ↦ enc N (σ N)) := by
  obtain ⟨B, p, C, ε, hC, hε, hev⟩ := h
  obtain ⟨N₀, ⟨_, _, _, hΦ₀, _⟩, hN₀⟩ := (hev.and (eventually_ge_atTop 2)).exists
  obtain ⟨hk1, hBk⟩ := one_le_clog_and_le_pow_clog hd (hΦ₀.dimension_bounds.1 ⟨0, by omega⟩).2
  exact ⟨Nat.clog d B, hk1,
    exists_portRing_isQCccAsymptoticConversion_of_uniform_bound hk1 hBk ρ σ
      ⟨p, C, ε, hC, hε, hev⟩⟩

/-- **Bounded-base phase equivalence embeds into physical-port `QCcc` phase equivalence.**
For physical qudit dimension `d ≥ 2`, if `(ρ N)` and `(σ N)` are `IsBoundedPhaseEquivalent` on
`Geometry.ring N`, then choosing a single wire count `2 * k + 1` with
`k = Nat.clog d (max B₁ B₂) ≥ 1` covering both directions' uniform local dimension bounds, the
`portWireEmbedding`-encoded families satisfy `IsQCccPhaseEquivalent` on
`Geometry.portRing N (2 * k + 1)` with environments restricted to `nonPortWires N (2 * k + 1)`
and fixed port dimension `d` (with `1` `QCcc` block in each direction).

Source: arXiv:2103.13367, main text, paragraph "Phases of matter", and Supplement, proof of
Proposition 2, p. 8. -/
theorem IsBoundedPhaseEquivalent.exists_portRing_isQCccPhaseEquivalent
    {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ρ σ : ∀ N : ℕ, Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ}
    (h : IsBoundedPhaseEquivalent (fun N ↦ Geometry.ring N) ρ σ) :
    ∃ k : ℕ, 1 ≤ k ∧
      let enc (N : ℕ) :
          Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ →ₗ[ℂ]
            Matrix (Config (Qudits (Fin N × Fin (2 * k + 1)) d))
              (Config (Qudits (Fin N × Fin (2 * k + 1)) d)) ℂ :=
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) (portWireEmbedding N k d)).map KrausGate.ev
      IsQCccPhaseEquivalent
        (fun N ↦ Geometry.portRing N (2 * k + 1)) (fun N ↦ nonPortWires N (2 * k + 1)) d
        (fun N ↦ enc N (ρ N)) (fun N ↦ enc N (σ N)) := by
  obtain ⟨⟨B₁, p₁, C₁, ε₁, hC₁, hε₁, hev₁⟩, ⟨B₂, p₂, C₂, ε₂, hC₂, hε₂, hev₂⟩⟩ := h
  obtain ⟨N₀, ⟨_, _, _, hΦ₀, _⟩, hN₀⟩ := (hev₁.and (eventually_ge_atTop 2)).exists
  have hB₁d : Nat.card (Fin d) ≤ B₁ := (hΦ₀.dimension_bounds.1 ⟨0, by omega⟩).2
  obtain ⟨hk1, hBk⟩ := one_le_clog_and_le_pow_clog hd (hB₁d.trans (le_max_left B₁ B₂))
  exact ⟨Nat.clog d (max B₁ B₂), hk1,
    exists_portRing_isQCccAsymptoticConversion_of_uniform_bound hk1
      ((le_max_left B₁ B₂).trans hBk) ρ σ ⟨p₁, C₁, ε₁, hC₁, hε₁, hev₁⟩,
    exists_portRing_isQCccAsymptoticConversion_of_uniform_bound hk1
      ((le_max_right B₁ B₂).trans hBk) σ ρ ⟨p₂, C₂, ε₂, hC₂, hε₂, hev₂⟩⟩

end BoundedPortQCcc

end QuantumCircuit
