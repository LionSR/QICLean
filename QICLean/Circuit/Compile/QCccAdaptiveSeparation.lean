/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.QCccAdaptiveLOCCBase
public import QICLean.Circuit.Model.QCcc
import QICLean.Circuit.Compile.QCccAdaptiveCoarsen
import QICLean.Circuit.Compile.QCccAdaptiveObstruction

/-!
# Adaptive measurement-order separation from depth-zero `QCcc`

Proves that adaptive measurement order is genuinely necessary to simulate general whole-site
bounded adaptive protocols (`IsBoundedAdaptiveProtocol`) by constant-block depth-`0` wire-level
`QCcc` protocols (`IsQCccProtocol`):

1. **Control-selected measurement-chain gadget (`ctrlMap`):** a single depth-`0`, `B = 2` bounded
   sequential-control channel on `N` qubits that measures `C` control qubits in the computational
   basis to select a permutation `π : Equiv.Perm (Fin m)` and then executes a sequential adaptive
   `Z`/`X` measurement chain along `(data (π 0), …, data (π (m - 1)))`, resetting a disjoint output
   qubit `out` to the final outcome.
2. **Port-ring separation (`exists_boundedAdaptive_not_depthZero_portRing_isQCccProtocol`):** for
   every block budget `k`, wire multiplicity `W ≥ 1`, and physical dimension `d ≥ 1`, there exists
   a system size `N ≥ 2` and a `1`-block depth-`0`, `B = 2` bounded adaptive channel on `N` qubits
   that cannot be simulated between any sitewise wire codes on `Geometry.portRing N W` by any
   `k`-block depth-`0` `IsQCccProtocol`, regardless of ancilla budget or discard set.
3. **Sharp four-qubit ring separation (`exists_ring4_boundedAdaptive_not_depthZero_isQCccBlock`):**
   on `Geometry.ring 4` (`C = 1, out = 1, m = 2`), a single depth-`0`, `B = 2` bounded `QCcc` block
   cannot be realized as a depth-`0` fixed-order `IsQCccBlock` for any discard set or ancilla
   dimension bound.

## Main results

* `QuantumCircuit.exists_boundedAdaptive_not_depthZero_portRing_isQCccProtocol`
* `QuantumCircuit.exists_ring4_boundedAdaptive_not_depthZero_isQCccBlock`

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, main text ("Quantum circuits and LOCC",
  "State transformations with QC and LOCC").
-/

@[expose] public section

open Matrix ManyBody Complex
open scoped BigOperators Kronecker

namespace QuantumCircuit

section Separation

/-! ### Single-qubit measurement and reset primitives -/

/-- Kraus operator `x` of computational-basis (`b = 0`) or Hadamard-basis (`b = 1`) single-qubit
projective measurement returning the outcome in the computational basis. -/
noncomputable def basisMeasOp (b x : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b = 0 then Matrix.single x x 1 else Matrix.single x x 1 * Qubit.hadamardᴴ

/-- Single-qubit projective measurement in the `Z` (`b = 0`) or `X` (`b = 1`) basis. -/
private noncomputable def basisMeas (b : Fin 2) : KrausFamily (Fin 2) (Fin 2) :=
  ⟨Fin 2, basisMeasOp b⟩

private theorem basisMeas_isTP (b : Fin 2) : (basisMeas b).IsTP := by
  change ∑ x : Fin 2, (basisMeasOp b x)ᴴ * basisMeasOp b x = 1
  by_cases hb : b = 0
  · subst hb
    simp only [basisMeasOp, ↓reduceIte, conjTranspose_single, star_one, single_mul_single_same,
      mul_one]
    exact sum_single_one
  · simp only [basisMeasOp, hb, ↓reduceIte, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_single, star_one]
    have hmul : ∀ x : Fin 2,
        Qubit.hadamard * Matrix.single x x (1 : ℂ) * (Matrix.single x x 1 * Qubit.hadamardᴴ) =
          Qubit.hadamard * Matrix.single x x 1 * Qubit.hadamardᴴ := fun x ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.single x x 1), single_mul_single_same,
        mul_one, ← Matrix.mul_assoc]
    simp_rw [hmul]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_single_one, Matrix.mul_one,
      Qubit.hadamard_conjTranspose, Qubit.hadamard_mul_self]

private theorem basisMeasOp_zero_mulVec (x y : Fin 2) :
    basisMeasOp 0 x *ᵥ Pi.single y (1 : ℂ) = if x = y then Pi.single y 1 else 0 := by
  ext z
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [basisMeasOp, mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]

private theorem basisMeasOp_one_mulVec (x y : Fin 2) :
    basisMeasOp 1 x *ᵥ (Qubit.hadamard *ᵥ Pi.single y (1 : ℂ)) =
      if x = y then Pi.single y 1 else 0 := by
  have h1 : basisMeasOp 1 x = Matrix.single x x 1 * Qubit.hadamardᴴ := by simp [basisMeasOp]
  rw [h1, mulVec_mulVec, Matrix.mul_assoc, Qubit.hadamard_conjTranspose, Qubit.hadamard_mul_self,
    Matrix.mul_one]
  simpa [basisMeasOp] using basisMeasOp_zero_mulVec x y

/-- Single-qubit channel resetting a qubit to computational basis state `|val⟩`. -/
def resetQubit (val : Fin 2) : KrausFamily (Fin 2) (Fin 2) :=
  ⟨Fin 2, fun j ↦ Matrix.single val j 1⟩

private theorem resetQubit_isTP (val : Fin 2) : (resetQubit val).IsTP := by
  change ∑ j : Fin 2, ((resetQubit val).op j)ᴴ * (resetQubit val).op j = 1
  simp only [resetQubit, conjTranspose_single, star_one, single_mul_single_same, mul_one]
  exact sum_single_one

private theorem krausFamily_op_eq {α β : Type} (F G : KrausFamily α β) (h : F = G) (k : F.Index) :
    F.op k = G.op (cast (congrArg KrausFamily.Index h) k) := by subst h; rfl

/-- Onsite channel on `N` qubits resetting site `out` to `|val⟩` and acting as identity
elsewhere. -/
noncomputable def resetAt {N : ℕ} (out : Fin N) (val : Fin 2) :
    Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ →ₗ[ℂ]
      Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ :=
  LinearMap.id ∘ₗ
    (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate)
      fun s ↦ if s = out then resetQubit val else KrausFamily.single 1)).map KrausGate.ev

private theorem resetAt_isBoundedSequentialControl {N : ℕ} (rem : Finset (Fin N))
    (out : Fin N) (val : Fin 2) : IsBoundedSequentialControl N 2 rem (resetAt out val) := by
  have h2 : ∀ _ : Fin N, 0 < Nat.card (Fin 2) ∧ Nat.card (Fin 2) ≤ 2 := fun _ ↦ by simp
  refine IsBoundedSequentialControl.onsite
    (fun s ↦ if s = out then resetQubit val else KrausFamily.single 1)
    (fun s ↦ by by_cases hs : s = out <;>
      simp [hs, resetQubit_isTP, (KrausFamily.isUnitary_single (one_mem _)).isTP]) h2 h2 (.done h2)

/-- Support predicate stating that state vector `u` vanishes outside `{x | x s = y}`. -/
private def SupportedAt {N : ℕ} (u : Config (Qudits (Fin N) 2) → ℂ)
    (s : Fin N) (y : Fin 2) : Prop :=
  ∀ x : Config (Qudits (Fin N) 2), x s ≠ y → u x = 0

private theorem supportedAt_productVector {N : ℕ} (φ : ∀ _ : Fin N, Fin 2 → ℂ)
    (s : Fin N) (y : Fin 2) (hφ : φ s = Pi.single y 1) :
    SupportedAt (productVector φ) s y := fun x hx ↦ by
  simp only [productVector]
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hφ, Pi.single_apply, ite_eq_right hx])

private theorem supportedAt_placeSingleSite_ne {N : ℕ} {s₀ s : Fin N} (hne : s ≠ s₀)
    (K : Matrix (Fin 2) (Fin 2) ℂ) {u : Config (Qudits (Fin N) 2) → ℂ} {y : Fin 2}
    (hu : SupportedAt u s y) :
    SupportedAt (placeSingleSite s₀ K *ᵥ u) s y := fun z hz ↦ by
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hxs : x s = y
  · have hzero : placeSingleSite s₀ K z x = 0 := by
      simp only [placeSingleSite, piKronecker_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ s)
        (by rw [dite_eq_right hne, one_apply_ne (hxs.symm ▸ hz)])
    rw [hzero, zero_mul]
  · rw [hu x hxs, mul_zero]

private theorem resetAt_outputsAt_out {N : ℕ} (out : Fin N) (val : Fin 2)
    (u : Config (Qudits (Fin N) 2) → ℂ) :
    OutputsAt (resetAt out val) u out val := fun z hz ↦ by
  let o : ∀ _ : Fin N, KrausFamily (Fin 2) (Fin 2) :=
    fun s ↦ if s = out then resetQubit val else KrausFamily.single 1
  simp only [resetAt, LinearMap.comp_apply, LinearMap.id_apply, Circuit.map_ofLayer,
    KrausFamily.map_apply, Layer.krausFamily, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  have hrow : ∀ x : Config (Qudits (Fin N) 2),
      (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o).kraus KrausGate.ev idx z x = 0 :=
    fun x ↦ by
      rw [Layer.kraus_ofOnsite, piKronecker_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ out) ?_
      let k : (o out).Index := idx.2 ⟨out, by simp [Layer.ofOnsite]⟩
      change (o out).op k (z out) (x out) = 0
      rw [krausFamily_op_eq (o out) (resetQubit val) (ite_eq_left rfl) k]
      dsimp only [resetQubit]; rw [Matrix.single_apply]
      exact ite_eq_right fun ⟨h1, _⟩ ↦ hz h1.symm
  simp only [Matrix.mul_apply, conjTranspose_apply]
  exact Finset.sum_eq_zero fun x _ ↦ by
    rw [Finset.sum_eq_zero fun c _ ↦ by rw [hrow c, zero_mul], zero_mul]

private theorem resetAt_outputsAt_of_supported {N : ℕ} {out s : Fin N} (hne : s ≠ out)
    (val y : Fin 2) {u : Config (Qudits (Fin N) 2) → ℂ} (hu : SupportedAt u s y) :
    OutputsAt (resetAt out val) u s y := fun z hz ↦ by
  let o : ∀ _ : Fin N, KrausFamily (Fin 2) (Fin 2) :=
    fun t ↦ if t = out then resetQubit val else KrausFamily.single 1
  simp only [resetAt, LinearMap.comp_apply, LinearMap.id_apply, Circuit.map_ofLayer,
    KrausFamily.map_apply, Layer.krausFamily, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  have hmulvec :
      ((Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o).kraus KrausGate.ev idx *ᵥ u) z =
        0 := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxs : x s = y
    · have hzero : (Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o).kraus
          KrausGate.ev idx z x = 0 := by
        rw [Layer.kraus_ofOnsite, piKronecker_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        let k : (o s).Index := idx.2 ⟨s, by simp [Layer.ofOnsite]⟩
        change (o s).op k (z s) (x s) = 0
        rw [krausFamily_op_eq (o s) (KrausFamily.single 1) (ite_eq_right hne) k]
        exact one_apply_ne (hxs.symm ▸ hz)
      rw [hzero, zero_mul]
    · rw [hu x hxs, mul_zero]
  have hent := congrFun (congrFun (singleKrausMap_vecMulVec
    ((Layer.ofOnsite (Γ := Geometry.ring N) (G := KrausGate) o).kraus KrausGate.ev idx) u) z) z
  simp only [vecMulVec_apply, Pi.star_apply, hmulvec, zero_mul] at hent
  exact hent

/-! ### Sequential adaptive `Z`/`X` measurement chain -/

/-- Adaptive sequential measurement chain along `tail` starting in basis `prev`: measures the head
of `tail` in `Z` (`prev = 0`) or `X` (`prev = 1`), uses the outcome as the next measurement basis,
and resets `out` to the final outcome. -/
noncomputable def chainMap {N : ℕ} (out : Fin N) :
    Fin 2 → List (Fin N) →
    (Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ →ₗ[ℂ]
      Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ)
  | prev, [] => resetAt out prev
  | prev, s :: rest =>
    ∑ x : Fin 2,
      chainMap out x rest ∘ₗ singleKrausMap (placeSingleSite s (basisMeasOp prev x))

private theorem chainMap_isBoundedSequentialControl {N : ℕ} (out : Fin N) :
    ∀ (tail : List (Fin N)) (prev : Fin 2) (rem : Finset (Fin N)),
      (∀ s ∈ tail, s ∈ rem) → tail.Nodup →
      IsBoundedSequentialControl N 2 rem (chainMap out prev tail)
  | [], prev, rem, _, _ => resetAt_isBoundedSequentialControl rem out prev
  | s :: rest, prev, rem, hsub, hnd => by
    have ⟨hs_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
    have h2 : ∀ _ : Fin N, 0 < Nat.card (Fin 2) ∧ Nat.card (Fin 2) ≤ 2 := fun _ ↦ by simp
    exact IsBoundedSequentialControl.measure s (hsub s List.mem_cons_self) (basisMeas prev)
      (basisMeas_isTP prev) h2 _ fun x ↦
        chainMap_isBoundedSequentialControl out rest x (rem.erase s)
          (fun t ht ↦ Finset.mem_erase.mpr
            ⟨fun hts ↦ hs_rest (hts ▸ ht), hsub t (List.mem_cons_of_mem s ht)⟩)
          hnd_rest

private theorem chainMap_outputsAt_of_supported {N : ℕ} (out : Fin N) :
    ∀ (tail : List (Fin N)) (prev : Fin 2) {s : Fin N} (_hne : s ≠ out) (_hnot : s ∉ tail)
      {y : Fin 2} {u : Config (Qudits (Fin N) 2) → ℂ},
      SupportedAt u s y → OutputsAt (chainMap out prev tail) u s y
  | [], prev, _, hne, _, _, _, hu => resetAt_outputsAt_of_supported hne prev _ hu
  | s₀ :: rest, prev, s, hne, hnot, _, u, hu => fun z hz ↦ by
    have hss0 : s ≠ s₀ := fun h ↦ hnot (h ▸ List.mem_cons_self)
    have hnot_rest : s ∉ rest := fun h ↦ hnot (List.mem_cons_of_mem s₀ h)
    simp only [chainMap, LinearMap.sum_apply, LinearMap.comp_apply, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [singleKrausMap_apply, singleKrausMap_vecMulVec]
    exact chainMap_outputsAt_of_supported out rest x hne hnot_rest
      (supportedAt_placeSingleSite_ne hss0 (basisMeasOp prev x) hu) z hz

private theorem placeSingleSite_basisMeasOp_zero_productVector {N : ℕ}
    (s : Fin N) (φ : ∀ _ : Fin N, Fin 2 → ℂ) (x x₀ : Fin 2) (hφ : φ s = Pi.single x₀ 1) :
    placeSingleSite s (basisMeasOp 0 x) *ᵥ productVector φ =
      if x = x₀ then productVector φ else 0 := by
  rw [placeSingleSite_mulVec_productVector]
  by_cases hxx : x = x₀
  · subst hxx; rw [ite_eq_left rfl]; congr 1; funext t
    by_cases hts : t = s
    · subst hts; simp only [↓reduceDIte]; rw [hφ, basisMeasOp_zero_mulVec, ite_eq_left rfl]
    · simp only [hts, ↓reduceDIte]
  · rw [ite_eq_right hxx]; ext z; simp only [productVector, Pi.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    simp only [↓reduceDIte]; rw [hφ, basisMeasOp_zero_mulVec, ite_eq_right hxx, Pi.zero_apply]

private theorem placeSingleSite_basisMeasOp_one_productVector {N : ℕ}
    (s : Fin N) (φ : ∀ _ : Fin N, Fin 2 → ℂ) (x x₀ : Fin 2)
    (hφ : φ s = Qubit.hadamard *ᵥ Pi.single x₀ 1) :
    placeSingleSite s (basisMeasOp 1 x) *ᵥ productVector φ =
      if x = x₀ then productVector (Function.update φ s (Pi.single x₀ 1)) else 0 := by
  rw [placeSingleSite_mulVec_productVector]
  by_cases hxx : x = x₀
  · subst hxx; rw [ite_eq_left rfl]; congr 1; funext t
    by_cases hts : t = s
    · subst hts; simp only [↓reduceDIte, Function.update_self]
      rw [hφ, basisMeasOp_one_mulVec, ite_eq_left rfl]
    · simp only [hts, ↓reduceDIte, Function.update_of_ne hts]
  · rw [ite_eq_right hxx]; ext z; simp only [productVector, Pi.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    simp only [↓reduceDIte]; rw [hφ, basisMeasOp_one_mulVec, ite_eq_right hxx, Pi.zero_apply]

private theorem vecMulVec_zero_eq {α : Type} :
    vecMulVec (0 : α → ℂ) (star (0 : α → ℂ)) = 0 := by ext a b; simp [vecMulVec]

private theorem chainMap_cons_zero_productVector {N : ℕ} (out s : Fin N) (rest : List (Fin N))
    (φ : ∀ _ : Fin N, Fin 2 → ℂ) (x₀ : Fin 2) (hφ : φ s = Pi.single x₀ 1) :
    chainMap out 0 (s :: rest) (vecMulVec (productVector φ) (star (productVector φ))) =
      chainMap out x₀ rest (vecMulVec (productVector φ) (star (productVector φ))) := by
  simp only [chainMap, LinearMap.sum_apply, LinearMap.comp_apply]
  refine (Finset.sum_eq_single x₀ (fun x _ hx ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · rw [singleKrausMap_apply, singleKrausMap_vecMulVec,
      placeSingleSite_basisMeasOp_zero_productVector s φ x x₀ hφ, ite_eq_right hx,
      vecMulVec_zero_eq, map_zero]
  · rw [singleKrausMap_apply, singleKrausMap_vecMulVec,
      placeSingleSite_basisMeasOp_zero_productVector s φ x₀ x₀ hφ, ite_eq_left rfl]

private theorem chainMap_cons_one_productVector {N : ℕ} (out s : Fin N) (rest : List (Fin N))
    (φ : ∀ _ : Fin N, Fin 2 → ℂ) (x₀ : Fin 2) (hφ : φ s = Qubit.hadamard *ᵥ Pi.single x₀ 1) :
    chainMap out 1 (s :: rest) (vecMulVec (productVector φ) (star (productVector φ))) =
      chainMap out x₀ rest
        (vecMulVec (productVector (Function.update φ s (Pi.single x₀ 1)))
          (star (productVector (Function.update φ s (Pi.single x₀ 1))))) := by
  simp only [chainMap, LinearMap.sum_apply, LinearMap.comp_apply]
  refine (Finset.sum_eq_single x₀ (fun x _ hx ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · rw [singleKrausMap_apply, singleKrausMap_vecMulVec,
      placeSingleSite_basisMeasOp_one_productVector s φ x x₀ hφ, ite_eq_right hx,
      vecMulVec_zero_eq, map_zero]
  · rw [singleKrausMap_apply, singleKrausMap_vecMulVec,
      placeSingleSite_basisMeasOp_one_productVector s φ x₀ x₀ hφ, ite_eq_left rfl]

private theorem chainMap_out_last {N : ℕ} (out : Fin N) :
    ∀ (tail : List (Fin N)) (hne : tail ≠ []) (_hnd : tail.Nodup) (b : Fin 2)
      (φ : ∀ _ : Fin N, Fin 2 → ℂ),
      (∀ s ∈ tail, φ s = if s = tail.getLast hne then Pi.single b 1 else Pi.single 0 1) →
      OutputsAt (chainMap out 0 tail) (productVector φ) out b
  | [], hne, _, _, _, _ => absurd rfl hne
  | [s], _, _, b, φ, hφ => fun z hz ↦ by
    have hs : φ s = Pi.single b 1 := by simpa using hφ s List.mem_cons_self
    rw [chainMap_cons_zero_productVector out s [] φ b hs]
    exact resetAt_outputsAt_out out b (productVector φ) z hz
  | s :: s' :: rest, _, hnd, b, φ, hφ => fun z hz ↦ by
    have ⟨hs_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hs_ne : s ≠ (s' :: rest).getLast (List.cons_ne_nil _ _) :=
      fun h ↦ hs_not (h ▸ List.getLast_mem _)
    have hs : φ s = Pi.single 0 1 := by
      have h := hφ s List.mem_cons_self
      rw [List.getLast_cons (List.cons_ne_nil _ _), ite_eq_right hs_ne] at h; exact h
    rw [chainMap_cons_zero_productVector out s (s' :: rest) φ 0 hs]
    exact chainMap_out_last out (s' :: rest) (List.cons_ne_nil _ _) hnd_rest b φ
      (fun t ht ↦ by
        have h := hφ t (List.mem_cons_of_mem s ht)
        rwa [List.getLast_cons (List.cons_ne_nil _ _)] at h) z hz

private theorem chainMap_site_Z {N : ℕ} (out : Fin N) :
    ∀ (tail : List (Fin N)) (_hnd : tail.Nodup) (_hout : out ∉ tail)
      (j : Fin tail.length) (x : Fin 2) (φ : ∀ _ : Fin N, Fin 2 → ℂ),
      (∀ s ∈ tail, φ s = if s = tail[j] then Pi.single x 1 else Pi.single 0 1) →
      OutputsAt (chainMap out 0 tail) (productVector φ) tail[j] x
  | [], _, _, j, _, _, _ => Fin.elim0 j
  | s :: rest, hnd, hout, j, x, φ, hφ => by
    have ⟨hs_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hs_out : s ≠ out := fun h ↦ hout (h ▸ List.mem_cons_self)
    have hout_rest : out ∉ rest := fun h ↦ hout (List.mem_cons_of_mem s h)
    refine Fin.cases (fun hφ z hz ↦ ?_) (fun j' hφ z hz ↦ ?_) j hφ
    · have hs : φ s = Pi.single x 1 := by simpa using hφ s List.mem_cons_self
      rw [chainMap_cons_zero_productVector out s rest φ x hs]
      exact chainMap_outputsAt_of_supported out rest x hs_out hs_not
        (supportedAt_productVector φ s x hs) z hz
    · have hj_eq : (s :: rest)[j'.succ] = rest[j'] := rfl
      have hs_ne : s ≠ rest[j'] := fun h ↦ hs_not (h ▸ List.getElem_mem j'.isLt)
      have hs : φ s = Pi.single 0 1 := by
        have h := hφ s List.mem_cons_self; rw [hj_eq, ite_eq_right hs_ne] at h; exact h
      rw [chainMap_cons_zero_productVector out s rest φ 0 hs]
      exact chainMap_site_Z out rest hnd_rest hout_rest j' x φ
        (fun t ht ↦ by have h := hφ t (List.mem_cons_of_mem s ht); rwa [hj_eq] at h) z hz

private theorem chainMap_site_X_zero {N : ℕ} (out s : Fin N) (rest : List (Fin N))
    (hnd : (s :: rest).Nodup) (hout : out ∉ s :: rest) (x : Fin 2)
    (φ : ∀ _ : Fin N, Fin 2 → ℂ) (hs : φ s = Qubit.hadamard *ᵥ Pi.single x 1) :
    OutputsAt (chainMap out 1 (s :: rest)) (productVector φ) s x := fun z hz ↦ by
  have ⟨hs_not, _⟩ := List.nodup_cons.mp hnd
  have hs_out : s ≠ out := fun h ↦ hout (h ▸ List.mem_cons_self)
  rw [chainMap_cons_one_productVector out s rest φ x hs]
  exact chainMap_outputsAt_of_supported out rest x hs_out hs_not
    (supportedAt_productVector _ s x (by simp)) z hz

private theorem chainMap_site_X_pos {N : ℕ} (out : Fin N) :
    ∀ (tail : List (Fin N)) (_hnd : tail.Nodup) (_hout : out ∉ tail)
      (j : Fin tail.length) (hj : 0 < j.val) (x : Fin 2) (φ : ∀ _ : Fin N, Fin 2 → ℂ),
      (∀ s ∈ tail, φ s =
        if s = tail[j] then Qubit.hadamard *ᵥ Pi.single x 1
        else if s = tail[j.val - 1]'(by omega) then Pi.single 1 1
        else Pi.single 0 1) →
      OutputsAt (chainMap out 0 tail) (productVector φ) tail[j] x
  | [], _, _, j, _, _, _, _ => Fin.elim0 j
  | s :: rest, hnd, hout, j, hj, x, φ, hφ => by
    have ⟨hs_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hout_rest : out ∉ rest := fun h ↦ hout (List.mem_cons_of_mem s h)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    have hk_lt : k < rest.length := by have := j.isLt; simp only [List.length_cons] at this; omega
    have hj_eq : (s :: rest)[j] = rest[k] := by simp [Fin.getElem_fin, hk]
    rcases k with _ | k'
    · rcases rest with _ | ⟨s₁, rest₁⟩
      · simp at hk_lt
      · intro z hz
        have hss1 : s ≠ s₁ := fun h ↦ hs_not (h ▸ List.mem_cons_self)
        have hj1 : (s :: s₁ :: rest₁)[j] = s₁ := by simpa using hj_eq
        have hj0 : (s :: s₁ :: rest₁)[j.val - 1]'(by omega) = s := by simp [hk]
        have hs : φ s = Pi.single 1 1 := by
          have h := hφ s List.mem_cons_self
          rw [hj1, hj0, ite_eq_right hss1, ite_eq_left rfl] at h; exact h
        have hs₁ : φ s₁ = Qubit.hadamard *ᵥ Pi.single x 1 := by
          have h := hφ s₁ (List.mem_cons_of_mem s List.mem_cons_self)
          rw [hj1, ite_eq_left rfl] at h; exact h
        rw [chainMap_cons_zero_productVector out s (s₁ :: rest₁) φ 1 hs]
        exact chainMap_site_X_zero out s₁ rest₁ hnd_rest hout_rest x φ hs₁ z (hj1 ▸ hz)
    · intro z hz
      let j' : Fin rest.length := ⟨k' + 1, hk_lt⟩
      have h1 : (s :: rest)[j] = rest[j'] := by simp [Fin.getElem_fin, hk, j']
      have h2 : (s :: rest)[j.val - 1]'(by omega) = rest[j'.val - 1]'(by omega) := by simp [hk, j']
      have hs_ne1 : s ≠ (s :: rest)[j] := by
        rw [h1]; exact fun h ↦ hs_not (h ▸ List.getElem_mem j'.isLt)
      have hs_ne2 : s ≠ (s :: rest)[j.val - 1]'(by omega) := by
        rw [h2]; exact fun h ↦ hs_not (h ▸ List.getElem_mem (by omega))
      have hs : φ s = Pi.single 0 1 := by
        have h := hφ s List.mem_cons_self
        rw [ite_eq_right hs_ne1, ite_eq_right hs_ne2] at h; exact h
      rw [chainMap_cons_zero_productVector out s rest φ 0 hs]
      exact chainMap_site_X_pos out rest hnd_rest hout_rest j' (Nat.succ_pos k') x φ
        (fun t ht ↦ by have h := hφ t (List.mem_cons_of_mem s ht); rw [h1, h2] at h; exact h)
        z (h1 ▸ hz)

/-! ### Control-selected permutation measurement channel -/

/-- Measures the first `k` control qubits `ctrl 0, …, ctrl (k - 1)` in the computational basis,
recording their outcomes into `acc`, and then executes `body`. -/
noncomputable def measureCtrls {N C : ℕ} (ctrl : Fin C ↪ Fin N)
    (body : (Fin C → Fin 2) →
      Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ →ₗ[ℂ]
        Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ) :
    (k : ℕ) → k ≤ C → (Fin C → Fin 2) →
    Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ →ₗ[ℂ]
      Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ
  | 0, _, acc => body acc
  | k + 1, hk, acc =>
    let idx : Fin C := ⟨k, hk⟩
    ∑ b : Fin 2,
      measureCtrls ctrl body k (Nat.le_of_succ_le hk) (Function.update acc idx b) ∘ₗ
        singleKrausMap (placeSingleSite (ctrl idx) (basisMeasOp 0 b))

private theorem measureCtrls_isBoundedSequentialControl {N C : ℕ} (ctrl : Fin C ↪ Fin N)
    (body : (Fin C → Fin 2) →
      Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ →ₗ[ℂ]
        Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ) :
    ∀ (k : ℕ) (hk : k ≤ C) (acc : Fin C → Fin 2) (rem : Finset (Fin N)),
      (∀ j : Fin C, j.val < k → ctrl j ∈ rem) →
      (∀ bits, IsBoundedSequentialControl N 2
        (rem.filter fun s ↦ ∀ j : Fin C, j.val < k → s ≠ ctrl j) (body bits)) →
      IsBoundedSequentialControl N 2 rem (measureCtrls ctrl body k hk acc)
  | 0, _, acc, rem, _, hbody => by
    have hflt : (rem.filter fun s ↦ ∀ j : Fin C, j.val < 0 → s ≠ ctrl j) = rem := by ext s; simp
    simpa [measureCtrls, hflt] using hbody acc
  | k + 1, hk, acc, rem, hrem, hbody => by
    let idx : Fin C := ⟨k, hk⟩
    have h2 : ∀ _ : Fin N, 0 < Nat.card (Fin 2) ∧ Nat.card (Fin 2) ≤ 2 := fun _ ↦ by simp
    refine IsBoundedSequentialControl.measure (ctrl idx) (hrem idx (Nat.lt_succ_self k))
      (basisMeas 0) (basisMeas_isTP 0) h2 _ fun b ↦
        measureCtrls_isBoundedSequentialControl ctrl body k (Nat.le_of_succ_le hk)
          (Function.update acc idx b) (rem.erase (ctrl idx))
          (fun j hj ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ (Nat.ne_of_lt hj) (congrArg Fin.val (ctrl.injective h)),
              hrem j (Nat.lt_succ_of_lt hj)⟩)
          fun bits ↦ ?_
    have hflt : ((rem.erase (ctrl idx)).filter fun s ↦ ∀ j : Fin C, j.val < k → s ≠ ctrl j) =
        rem.filter fun s ↦ ∀ j : Fin C, j.val < k + 1 → s ≠ ctrl j := by
      ext s; simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨hne, hs⟩, hall⟩ ↦ ⟨hs, fun j hj ↦ ?_⟩,
        fun ⟨hs, hall⟩ ↦ ⟨⟨hall idx (Nat.lt_succ_self k), hs⟩,
          fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)⟩⟩
      by_cases hjk : j.val < k
      · exact hall j hjk
      · have hjeq : j = idx := Fin.ext (by dsimp only [idx]; omega)
        subst hjeq; exact hne
    rw [hflt]; exact hbody bits

private theorem measureCtrls_apply_productVector {N C : ℕ} (ctrl : Fin C ↪ Fin N)
    (body : (Fin C → Fin 2) →
      Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ →ₗ[ℂ]
        Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ)
    (target : Fin C → Fin 2) (φ : ∀ _ : Fin N, Fin 2 → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ C) (acc : Fin C → Fin 2),
      (∀ j : Fin C, k ≤ j.val → acc j = target j) →
      (∀ j : Fin C, j.val < k → φ (ctrl j) = Pi.single (target j) 1) →
      measureCtrls ctrl body k hk acc (vecMulVec (productVector φ) (star (productVector φ))) =
        body target (vecMulVec (productVector φ) (star (productVector φ)))
  | 0, _, acc, hacc, _ => by
    have heq : acc = target := funext fun j ↦ hacc j (Nat.zero_le _)
    simp [measureCtrls, heq]
  | k + 1, hk, acc, hacc, hφ => by
    let idx : Fin C := ⟨k, hk⟩
    simp only [measureCtrls, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [Finset.sum_eq_single (target idx)]
    · rw [singleKrausMap_apply, singleKrausMap_vecMulVec,
        placeSingleSite_basisMeasOp_zero_productVector (ctrl idx) φ (target idx) (target idx)
          (hφ idx (Nat.lt_succ_self k)),
        ite_eq_left rfl]
      refine measureCtrls_apply_productVector ctrl body target φ k (Nat.le_of_succ_le hk)
        (Function.update acc idx (target idx)) (fun j hj ↦ ?_)
        (fun j hj ↦ hφ j (Nat.lt_succ_of_lt hj))
      by_cases hji : j = idx
      · subst hji; simp
      · have hgt : k + 1 ≤ j.val := by
          have hne : j.val ≠ k := fun h ↦ hji (Fin.ext h)
          omega
        simp [hji, hacc j hgt]
    · intro b _ hb
      rw [singleKrausMap_apply, singleKrausMap_vecMulVec,
        placeSingleSite_basisMeasOp_zero_productVector (ctrl idx) φ b (target idx)
          (hφ idx (Nat.lt_succ_self k)),
        ite_eq_right hb, vecMulVec_zero_eq, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Control-selected adaptive permutation-chain channel on `N` qubits. -/
noncomputable def ctrlMap {N C m : ℕ}
    (ctrl : Fin C ↪ Fin N) (data : Fin m ↪ Fin N) (out : Fin N)
    (enc : Equiv.Perm (Fin m) ↪ (Fin C → Fin 2)) :
    Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ →ₗ[ℂ]
      Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ :=
  letI := Classical.dec
  measureCtrls ctrl (fun bits ↦
    if h : ∃ π : Equiv.Perm (Fin m), enc π = bits then
      chainMap out 0 ((List.finRange m).map fun j ↦ data (h.choose j))
    else
      resetAt out 0) C le_rfl (fun _ ↦ 0)

/-- `ctrlMap` is a `B = 2` bounded sequential classical-control channel on `Fin N`. -/
theorem ctrlMap_isBoundedSequentialControl {N C m : ℕ}
    (ctrl : Fin C ↪ Fin N) (data : Fin m ↪ Fin N) (out : Fin N)
    (enc : Equiv.Perm (Fin m) ↪ (Fin C → Fin 2))
    (hdisj : ∀ (i : Fin C) (j : Fin m), ctrl i ≠ data j) :
    IsBoundedSequentialControl N 2 Finset.univ (ctrlMap ctrl data out enc) := by
  classical
  refine measureCtrls_isBoundedSequentialControl ctrl _ C le_rfl (fun _ ↦ 0) Finset.univ
    (fun _ _ ↦ Finset.mem_univ _) fun bits ↦ ?_
  split_ifs with h
  · refine chainMap_isBoundedSequentialControl out _ 0 _ (fun s hs ↦ ?_) ?_
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i _ ↦ (hdisj i _).symm⟩
    · exact (List.nodup_finRange m).map (data.injective.comp h.choose.injective)
  · exact resetAt_isBoundedSequentialControl _ out 0

private theorem ctrlMap_apply_productVector {N C m : ℕ}
    (ctrl : Fin C ↪ Fin N) (data : Fin m ↪ Fin N) (out : Fin N)
    (enc : Equiv.Perm (Fin m) ↪ (Fin C → Fin 2))
    (π : Equiv.Perm (Fin m)) (φ : ∀ _ : Fin N, Fin 2 → ℂ)
    (hctrl : ∀ i : Fin C, φ (ctrl i) = Pi.single (enc π i) 1) :
    ctrlMap ctrl data out enc (vecMulVec (productVector φ) (star (productVector φ))) =
      chainMap out 0 ((List.finRange m).map fun j ↦ data (π j))
        (vecMulVec (productVector φ) (star (productVector φ))) := by
  classical
  dsimp only [ctrlMap]
  rw [measureCtrls_apply_productVector ctrl _ (enc π) φ C le_rfl (fun _ ↦ 0)
    (fun j hj ↦ absurd hj (Nat.not_le_of_lt j.isLt)) (fun j _ ↦ hctrl j)]
  have hex : ∃ π' : Equiv.Perm (Fin m), enc π' = enc π := ⟨π, rfl⟩
  rw [dite_eq_left hex, enc.injective hex.choose_spec]

private theorem finRange_map_cons_tail {N m : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin N) :
    f ⟨0, hm⟩ :: ((List.finRange m).map f).tail = (List.finRange m).map f := by
  cases m with
  | zero => omega
  | succ m' => simp [List.finRange_succ]

private theorem chainKet_qudits_eq {N : ℕ} (sHead : Fin N) (tail : List (Fin N))
    (φ_bg : ∀ _ : Fin N, Fin 2 → ℂ) (v0 v1 : Fin 2 → ℂ)
    (hbit : Fin 2) (ψ : Fin N → Fin 2 → ℂ) :
    chainKet (Y := Qudits (Fin N) 2) sHead tail φ_bg v0 v1 (fun _ ↦ 1) hbit ψ =
      productVector fun s ↦
        if s = sHead then (if hbit = 0 then v0 else v1)
        else if s ∈ tail then ψ s
        else φ_bg s := by
  rw [chainKet]; congr 1; funext s
  by_cases hs : s = sHead
  · subst hs; simp
  · simp [hs]

/-- For every permutation `π : Equiv.Perm (Fin m)`, `ctrlMap` realizes the measurement chain
`(data (π 0), …, data (π (m - 1)))` with output site `out`. -/
private noncomputable def ctrlMap_realizesChain {N C m : ℕ} (hm : 1 ≤ m)
    (ctrl : Fin C ↪ Fin N) (data : Fin m ↪ Fin N) (out : Fin N)
    (enc : Equiv.Perm (Fin m) ↪ (Fin C → Fin 2))
    (hdisj_cd : ∀ (i : Fin C) (j : Fin m), ctrl i ≠ data j)
    (hdisj_do : ∀ j : Fin m, data j ≠ out)
    (π : Equiv.Perm (Fin m)) :
    RealizesChain (ctrlMap ctrl data out enc) out (fun _ x ↦ x)
      (data (π ⟨0, hm⟩)) (((List.finRange m).map fun j ↦ data (π j)).tail) := by
  classical
  let seqπ : List (Fin N) := (List.finRange m).map fun j ↦ data (π j)
  let sHead : Fin N := data (π ⟨0, hm⟩)
  let tail : List (Fin N) := seqπ.tail
  have hseq_eq : sHead :: tail = seqπ := finRange_map_cons_tail hm fun j ↦ data (π j)
  have hnd : (sHead :: tail).Nodup := by
    rw [hseq_eq]; exact (List.nodup_finRange m).map (data.injective.comp π.injective)
  have hout : out ∉ sHead :: tail := by
    rw [hseq_eq]; intro h; obtain ⟨j, -, hj⟩ := List.mem_map.mp h; exact hdisj_do (π j) hj
  let φ_bg : ∀ _ : Fin N, Fin 2 → ℂ := fun s ↦
    if h : ∃ i : Fin C, ctrl i = s then Pi.single (enc π h.choose) 1 else Pi.single 0 1
  have hctrl_step : ∀ (hbit : Fin 2) (ψ : Fin N → Fin 2 → ℂ),
      ctrlMap ctrl data out enc
        (vecMulVec (chainKet (Y := Qudits (Fin N) 2) sHead tail φ_bg
            (Pi.single 0 1) (Pi.single 1 1) (fun _ ↦ 1) hbit ψ)
          (star (chainKet (Y := Qudits (Fin N) 2) sHead tail φ_bg
            (Pi.single 0 1) (Pi.single 1 1) (fun _ ↦ 1) hbit ψ))) =
      chainMap out hbit tail
        (vecMulVec (productVector fun s ↦
            if s = sHead then (if hbit = 0 then Pi.single 0 1 else Pi.single 1 1)
            else if s ∈ tail then ψ s else φ_bg s)
          (star (productVector fun s ↦
            if s = sHead then (if hbit = 0 then Pi.single 0 1 else Pi.single 1 1)
            else if s ∈ tail then ψ s else φ_bg s))) := fun hbit ψ ↦ by
    rw [chainKet_qudits_eq, ctrlMap_apply_productVector ctrl data out enc π _ (fun i ↦ by
      have hne : ctrl i ∉ sHead :: tail := by
        rw [hseq_eq]; intro h; obtain ⟨j, -, hj⟩ := List.mem_map.mp h
        exact hdisj_cd i (π j) hj.symm
      rw [ite_eq_right fun (h : ctrl i = sHead) ↦ hne (h ▸ List.mem_cons_self),
        ite_eq_right fun (h : ctrl i ∈ tail) ↦ hne (List.mem_cons_of_mem sHead h)]
      dsimp only [φ_bg]
      have hex : ∃ i' : Fin C, ctrl i' = ctrl i := ⟨i, rfl⟩
      rw [dite_eq_left hex, ctrl.injective hex.choose_spec]),
      ← finRange_map_cons_tail hm fun j ↦ data (π j)]
    have hs : (if sHead = sHead then
        (if hbit = 0 then Pi.single (0 : Fin 2) (1 : ℂ) else Pi.single 1 1)
        else if sHead ∈ tail then ψ sHead else φ_bg sHead) = Pi.single hbit 1 := by
      fin_cases hbit <;> simp
    exact chainMap_cons_zero_productVector out sHead tail _ hbit hs
  refine
    { hzbit := fun _ ↦ Fin.zero_ne_one
      hnodup := hnd, hout := hout
      φ_bg := φ_bg
      hbg := fun s _ ↦ by dsimp only [φ_bg]; split_ifs <;> simp [dotProduct, Pi.single_apply]
      v0 := Pi.single 0 1, v1 := Pi.single 1 1
      hv0 := by simp [dotProduct, Pi.single_apply]
      hv1 := by simp [dotProduct, Pi.single_apply]
      V := fun _ ↦ 1, hV := fun _ _ ↦ by simp
      out_last := fun b ↦ ?_, site_Z := fun j x ↦ ?_, site_X := fun j x ↦ ?_ }
  · by_cases ht : tail = []
    · rw [dite_eq_left ht]; intro z hz
      rw [hctrl_step b _, ht]; exact resetAt_outputsAt_out out b _ z hz
    · rw [dite_eq_right ht]; intro z hz
      rw [hctrl_step 0 _]
      refine chainMap_out_last out tail ht (List.nodup_cons.mp hnd).2 b _ (fun s hs' ↦ ?_) z hz
      have hne : s ≠ sHead := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hs')
      rw [ite_eq_right hne, ite_eq_left hs']
  · intro z hz
    rw [hctrl_step 0 _]
    refine chainMap_site_Z out tail (List.nodup_cons.mp hnd).2
      (fun h ↦ hout (List.mem_cons_of_mem sHead h)) j x _ (fun s hs' ↦ ?_) z hz
    have hne : s ≠ sHead := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hs')
    rw [ite_eq_right hne, ite_eq_left hs']
  · by_cases hj0 : j.val = 0
    · rw [dite_eq_left hj0]
      rcases htail_eq : tail with _ | ⟨s₁, rest₁⟩
      · exact absurd j.isLt (by change ¬ j.val < tail.length; rw [htail_eq]; simp)
      · intro z hz
        rw [hctrl_step 1 _, htail_eq]
        have hj_s1 : tail[j] = s₁ := by simp [Fin.getElem_fin, htail_eq, hj0]
        have hs1_ne : s₁ ≠ sHead := fun h ↦
          (List.nodup_cons.mp hnd).1 (by rw [htail_eq, h]; exact List.mem_cons_self)
        have hs1_val : (if s₁ = sHead then
            (if (1 : Fin 2) = 0 then Pi.single (0 : Fin 2) (1 : ℂ) else Pi.single 1 1)
            else if s₁ ∈ s₁ :: rest₁ then
              (if s₁ = tail[j] then Qubit.hadamard *ᵥ Pi.single x 1 else Pi.single 0 1)
            else φ_bg s₁) = Qubit.hadamard *ᵥ Pi.single x 1 := by
          rw [ite_eq_right hs1_ne, ite_eq_left List.mem_cons_self, ite_eq_left hj_s1.symm]
        exact chainMap_site_X_zero out s₁ rest₁ (htail_eq ▸ (List.nodup_cons.mp hnd).2)
          (fun h ↦ hout (List.mem_cons_of_mem sHead (htail_eq ▸ h))) x _ hs1_val z
          (by rwa [hj_s1] at hz)
    · rw [dite_eq_right hj0]; intro z hz
      rw [hctrl_step 0 _]
      refine chainMap_site_X_pos out tail (List.nodup_cons.mp hnd).2
        (fun h ↦ hout (List.mem_cons_of_mem sHead h)) j (Nat.pos_of_ne_zero hj0) x _
        (fun s hs' ↦ ?_) z hz
      have hne : s ≠ sHead := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hs')
      rw [ite_eq_right hne, ite_eq_left hs']

/-! ### Lifting `RealizesChain` through sitewise wire codes -/

private theorem basisInclusion_conjTranspose_mul_self {α β : Type} [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ↪ β) :
    (basisInclusion e)ᴴ * basisInclusion e = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, basisInclusion, submatrix_apply, id_eq,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e i) (fun y _ hy ↦ by simp [hy])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [e.injective.eq_iff]

private theorem outputsAt_encodeCircuit {N : ℕ} {Y : Fin N → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (a b : ∀ s : Fin N, Fin 2 ↪ Y s)
    {Φ : Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ →ₗ[ℂ]
      Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ}
    {Ψ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ}
    (hsim : Ψ ∘ₗ (encodeCircuit (Geometry.ring N) a).map KrausGate.ev =
      (encodeCircuit (Geometry.ring N) b).map KrausGate.ev ∘ₗ Φ)
    {φ : ∀ _ : Fin N, Fin 2 → ℂ} {s : Fin N} {x : Fin 2}
    (ho : OutputsAt Φ (productVector φ) s x) :
    OutputsAt Ψ (productVector fun t ↦ basisInclusion (a t) *ᵥ φ t) s (b s x) := fun z hz ↦ by
  have henc_in : (encodeCircuit (Geometry.ring N) a).map KrausGate.ev
        (vecMulVec (productVector φ) (star (productVector φ))) =
      vecMulVec (productVector fun t ↦ basisInclusion (a t) *ᵥ φ t)
        (star (productVector fun t ↦ basisInclusion (a t) *ᵥ φ t)) := by
    rw [map_encodeCircuit, ← piKronecker_basisInclusion, singleKrausMap_vecMulVec,
      piKronecker_mulVec_productVector]
  have heq := LinearMap.congr_fun hsim (vecMulVec (productVector φ) (star (productVector φ)))
  simp only [LinearMap.comp_apply, henc_in] at heq
  rw [heq, map_encodeCircuit]
  set M := Φ (vecMulVec (productVector φ) (star (productVector φ)))
  set e := Function.Embedding.piCongrRight b
  simp only [Matrix.mul_apply, conjTranspose_apply, basisInclusion, submatrix_apply, id_eq,
    Matrix.one_apply]
  refine Finset.sum_eq_zero fun c₂ _ ↦ ?_
  by_cases h2 : e c₂ = z
  · have hsum : ∑ c₁, (if z = e c₁ then (1 : ℂ) else 0) * M c₁ c₂ = M c₂ c₂ := by
      rw [Finset.sum_eq_single c₂]
      · simp [h2]
      · intro c₁ _ hc₁; rw [ite_eq_right fun h ↦ hc₁ (e.injective (h.symm.trans h2.symm)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc2_ne : c₂ s ≠ x := fun h ↦ hz (by have hzs : z s = b s (c₂ s) := by rw [← h2]; rfl
                                             rw [hzs, h])
    rw [hsum, show M c₂ c₂ = 0 from ho c₂ hc2_ne, zero_mul]
  · rw [ite_eq_right fun h ↦ h2 h.symm, star_zero, mul_zero]

private def realizesChain_of_encodeSim {N : ℕ} {Y : Fin N → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (a b : ∀ s : Fin N, Fin 2 ↪ Y s)
    {Φ : Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ →ₗ[ℂ]
      Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ}
    {Ψ : Matrix (Config Y) (Config Y) ℂ →ₗ[ℂ] Matrix (Config Y) (Config Y) ℂ}
    (hsim : Ψ ∘ₗ (encodeCircuit (Geometry.ring N) a).map KrausGate.ev =
      (encodeCircuit (Geometry.ring N) b).map KrausGate.ev ∘ₗ Φ)
    {out sHead : Fin N} {tail : List (Fin N)}
    (hR : RealizesChain Φ out (fun _ x ↦ x) sHead tail)
    (hV1 : hR.V = fun _ ↦ 1) :
    RealizesChain Ψ out (fun s x ↦ b s x) sHead tail := by
  have hunit : ∀ (s : Fin N) (u : Fin 2 → ℂ),
      star u ⬝ᵥ u = 1 → star (basisInclusion (a s) *ᵥ u) ⬝ᵥ (basisInclusion (a s) *ᵥ u) = 1 :=
    fun s u hu ↦ by
      rw [star_mulVec_dotProduct, mulVec_mulVec, basisInclusion_conjTranspose_mul_self, one_mulVec,
        hu]
  have hket : ∀ (hbit : Fin 2) (ψ : Fin N → Fin 2 → ℂ),
      (productVector fun s ↦ basisInclusion (a s) *ᵥ
        (if s = sHead then (if hbit = 0 then hR.v0 else hR.v1)
         else if s ∈ tail then ψ s else hR.φ_bg s)) =
      chainKet sHead tail (fun s ↦ basisInclusion (a s) *ᵥ hR.φ_bg s)
        (basisInclusion (a sHead) *ᵥ hR.v0) (basisInclusion (a sHead) *ᵥ hR.v1)
        (fun s ↦ basisInclusion (a s)) hbit ψ := fun hbit ψ ↦ by
    rw [chainKet]; congr 1; funext s
    by_cases hs : s = sHead
    · subst hs; simp only [↓reduceDIte, ↓reduceIte]; split_ifs <;> rfl
    · rw [ite_eq_right hs, dite_eq_right hs]; by_cases ht : s ∈ tail <;> simp [ht]
  have hlift : ∀ (hbit : Fin 2) (ψ : Fin N → Fin 2 → ℂ) (s : Fin N) (x : Fin 2),
      OutputsAt Φ (chainKet sHead tail hR.φ_bg hR.v0 hR.v1 hR.V hbit ψ) s x →
      OutputsAt Ψ (chainKet sHead tail (fun s ↦ basisInclusion (a s) *ᵥ hR.φ_bg s)
        (basisInclusion (a sHead) *ᵥ hR.v0) (basisInclusion (a sHead) *ᵥ hR.v1)
        (fun s ↦ basisInclusion (a s)) hbit ψ) s (b s x) := fun hbit ψ s x ho ↦ by
    rw [hV1, chainKet_qudits_eq] at ho; simpa only [hket] using outputsAt_encodeCircuit a b hsim ho
  exact
    { hzbit := fun s ↦ (b s).injective.ne Fin.zero_ne_one
      hnodup := hR.hnodup, hout := hR.hout
      φ_bg := fun s ↦ basisInclusion (a s) *ᵥ hR.φ_bg s
      hbg := fun s hs ↦ hunit s (hR.φ_bg s) (hR.hbg s hs)
      v0 := basisInclusion (a sHead) *ᵥ hR.v0, v1 := basisInclusion (a sHead) *ᵥ hR.v1
      hv0 := hunit sHead hR.v0 hR.hv0, hv1 := hunit sHead hR.v1 hR.hv1
      V := fun s ↦ basisInclusion (a s)
      hV := fun s _ ↦ basisInclusion_conjTranspose_mul_self (a s)
      out_last := fun bit ↦ by
        by_cases ht : tail = []
        · have ho := hR.out_last bit; rw [dite_eq_left ht] at ho ⊢; exact hlift bit _ out bit ho
        · have ho := hR.out_last bit; rw [dite_eq_right ht] at ho ⊢; exact hlift 0 _ out bit ho
      site_Z := fun j x ↦ hlift 0 _ tail[j] x (hR.site_Z j x)
      site_X := fun j x ↦ by
        by_cases hj0 : j.val = 0
        · have ho := hR.site_X j x; rw [dite_eq_left hj0] at ho ⊢; exact hlift 1 _ tail[j] x ho
        · have ho := hR.site_X j x; rw [dite_eq_right hj0] at ho ⊢; exact hlift 0 _ tail[j] x ho }

/-! ### Main adaptive measurement-order separation theorems -/

private theorem factorial_le_pow_of_all_sublist {N m L : ℕ} (data : Fin m ↪ Fin N)
    (seq : List (Fin N)) (hcnt : ∀ i : Fin m, seq.count (data i) ≤ L)
    (hall : ∀ π : Equiv.Perm (Fin m),
      List.Sublist ((List.finRange m).map fun j ↦ data (π j)) seq) :
    m.factorial ≤ L ^ m := by
  let ePerm : Equiv.Perm (Fin m) ≃
      {π : Equiv.Perm (Fin m) // List.Sublist ((List.finRange m).map fun j ↦ data (π j)) seq} :=
    ⟨fun π ↦ ⟨π, hall π⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  calc
    m.factorial = Fintype.card {π : Equiv.Perm (Fin m) //
        List.Sublist ((List.finRange m).map fun j ↦ data (π j)) seq} := by
      simpa [Fintype.card_perm] using Fintype.card_congr ePerm
    _ ≤ ∏ i : Fin m, seq.count (data i) := card_sublist_perms_le data seq
    _ ≤ L ^ m := by simpa using Finset.prod_le_prod (s := Finset.univ) fun i _ ↦ hcnt i

/-- `ctrlMap` is a depth-`0`, `B = 2` bounded `QCcc` block on `Fin N`. -/
theorem ctrlMap_isBoundedQCccBlock {N C m : ℕ}
    (ctrl : Fin C ↪ Fin N) (data : Fin m ↪ Fin N) (out : Fin N)
    (enc : Equiv.Perm (Fin m) ↪ (Fin C → Fin 2))
    (hdisj : ∀ (i : Fin C) (j : Fin m), ctrl i ≠ data j) :
    IsBoundedQCccBlock N 2 0 (ctrlMap ctrl data out enc) :=
  ⟨Qudits (Fin N) 2, inferInstance, inferInstance, LinearMap.id, ctrlMap ctrl data out enc,
    IsBoundedProtocol.id (fun _ ↦ by simp),
    ctrlMap_isBoundedSequentialControl ctrl data out enc hdisj, (LinearMap.comp_id _).symm⟩

/-- **Adaptive measurement-order separation on `Geometry.portRing`.** For every block budget `k`,
wire multiplicity `W ≥ 1`, and physical dimension `d ≥ 1`, there exists a ring size `N ≥ 2` and a
`1`-block depth-`0`, `B = 2` bounded adaptive channel `Φ` on `N` qubits that cannot be simulated
between any sitewise wire codes `a, b` by any `k`-block depth-`0` `IsQCccProtocol` on
`Geometry.portRing N W`, for any discard set `D` and ancilla bound `B_port`.

Source: Piroli, Styliaris and Cirac, arXiv:2103.13367, "State transformations with QC and LOCC"
(showing why fixed measurement order is genuinely needed for constant-block compilation into
wire-level `QCcc`). -/
theorem exists_boundedAdaptive_not_depthZero_portRing_isQCccProtocol
    (k W d : ℕ) [NeZero W] [NeZero d] :
    ∃ (N : ℕ) (_ : 2 ≤ N)
      (Φ : Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ →ₗ[ℂ]
        Matrix (Config (Qudits (Fin N) 2)) (Config (Qudits (Fin N) 2)) ℂ),
      IsBoundedAdaptiveProtocol N 2 1 0 Φ ∧
      ∀ (D : Finset (Fin N × Fin W)) (B_port : ℕ)
        (a b : ∀ s : Fin N, Fin 2 ↪ blockSystem Prod.fst (Qudits (Fin N × Fin W) d) s)
        (Φ' : Matrix (Config (Qudits (Fin N × Fin W) d))
            (Config (Qudits (Fin N × Fin W) d)) ℂ →ₗ[ℂ]
          Matrix (Config (Qudits (Fin N × Fin W) d))
            (Config (Qudits (Fin N × Fin W) d)) ℂ),
        IsQCccProtocol (Geometry.portRing N W) D B_port k 0 Φ' →
        Φ' ∘ₗ
          (reindexAlgEquiv ℂ ℂ
            (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) a).map KrausGate.ev ≠
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring N) b).map KrausGate.ev ∘ₗ Φ := by
  let L : ℕ := max 1 (k * W); have hL : 1 ≤ L := le_max_left 1 (k * W)
  let m : ℕ := 2 * L ^ 2 + 1; have hm : 1 ≤ m := by omega
  let C : ℕ := m * m; let N : ℕ := C + 1 + m
  have hcard : Fintype.card (Equiv.Perm (Fin m)) ≤ Fintype.card (Fin C → Fin 2) := by
    rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact factorial_le_two_pow_sq m
  obtain ⟨enc⟩ : Nonempty (Equiv.Perm (Fin m) ↪ (Fin C → Fin 2)) :=
    Function.Embedding.nonempty_of_card_le hcard
  let ctrl : Fin C ↪ Fin N :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let out : Fin N := ⟨C, by omega⟩
  let data : Fin m ↪ Fin N :=
    ⟨fun j ↦ ⟨C + 1 + j.val, by omega⟩, fun i j h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
  have hdisj_cd : ∀ (i : Fin C) (j : Fin m), ctrl i ≠ data j := fun i j h ↦ by
    have hv := congrArg Fin.val h; change i.val = C + 1 + j.val at hv; omega
  have hdisj_do : ∀ j : Fin m, data j ≠ out := fun j h ↦ by
    have hv := congrArg Fin.val h; change C + 1 + j.val = C at hv; omega
  let Φ := ctrlMap ctrl data out enc
  refine ⟨N, by omega, Φ,
    (ctrlMap_isBoundedQCccBlock ctrl data out enc hdisj_cd).isBoundedAdaptiveProtocol,
    fun D B_port a b Φ' hΦ' hsim ↦ ?_⟩
  obtain ⟨seq, hcnt, hlocc⟩ := isSiteProductLOCC_of_portRing_isQCccProtocol_depthZero hΦ'
  let Φ_blk :=
    (reindexAlgEquiv ℂ ℂ
      (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).symm).toLinearMap ∘ₗ
      Φ' ∘ₗ
      (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d))).toLinearMap
  have hsim_blk : Φ_blk ∘ₗ (encodeCircuit (Geometry.ring N) a).map KrausGate.ev =
      (encodeCircuit (Geometry.ring N) b).map KrausGate.ev ∘ₗ Φ := by
    refine LinearMap.ext fun ρ ↦ ?_
    have h1 := congrArg
      (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst (Qudits (Fin N × Fin W) d)).symm)
      (LinearMap.congr_fun hsim ρ)
    simp only [Φ_blk, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, coe_reindexAlgEquiv,
      reindex_apply, submatrix_submatrix] at h1 ⊢
    simpa using h1
  have hcard_le : m.factorial ≤ L ^ m :=
    factorial_le_pow_of_all_sublist data seq
      (fun i ↦ (hcnt (data i)).trans (le_max_right 1 (k * W))) fun π ↦ by
        by_contra hnot
        let hR := ctrlMap_realizesChain hm ctrl data out enc hdisj_cd hdisj_do π
        let hR' := realizesChain_of_encodeSim a b hsim_blk hR rfl
        exact hlocc.not_realizesChain_of_not_sublist
          ((finRange_map_cons_tail hm fun j ↦ data (π j)).symm ▸ hnot) hR'
  exact (Nat.not_lt_of_ge hcard_le) (pow_lt_factorial_two_mul_sq_add_one hL)

/-- **Sharp four-qubit ring separation.** On `Geometry.ring 4`, there exists a depth-`0`, `B = 2`
bounded `QCcc` block `Φ` (using one control qubit to adaptively choose the measurement order of two
data qubits, with one output qubit) that is not a depth-`0` fixed-order `IsQCccBlock` for any
discard set `D` or ancilla dimension bound `B`.

Source: Piroli, Styliaris and Cirac, arXiv:2103.13367, "State transformations with QC and LOCC". -/
theorem exists_ring4_boundedAdaptive_not_depthZero_isQCccBlock :
    ∃ Φ : Matrix (Config (Qudits (Fin 4) 2)) (Config (Qudits (Fin 4) 2)) ℂ →ₗ[ℂ]
        Matrix (Config (Qudits (Fin 4) 2)) (Config (Qudits (Fin 4) 2)) ℂ,
      IsBoundedQCccBlock 4 2 0 Φ ∧
      ∀ (D : Finset (Fin 4)) (B : ℕ), ¬ IsQCccBlock (Geometry.ring 4) D B 0 Φ := by
  let ctrl : Fin 1 ↪ Fin 4 := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
  let out : Fin 4 := 1
  let data : Fin 2 ↪ Fin 4 :=
    ⟨fun j ↦ ⟨2 + j.val, by omega⟩, fun i j h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
  let enc : Equiv.Perm (Fin 2) ↪ (Fin 1 → Fin 2) :=
    ⟨fun π _ ↦ π 0, fun π₁ π₂ h ↦ Equiv.ext fun x ↦ by
      have h0 : π₁ 0 = π₂ 0 := congrFun h 0
      fin_cases x
      · exact h0
      · have h1 : π₁ 1 ≠ π₂ 0 := h0 ▸ π₁.injective.ne (by decide)
        have h2 : π₂ 1 ≠ π₂ 0 := π₂.injective.ne (by decide)
        exact (by decide : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b) (π₁ 1) (π₂ 1) (π₂ 0) h1 h2⟩
  have hdisj_cd : ∀ (i : Fin 1) (j : Fin 2), ctrl i ≠ data j := fun _ j h ↦ by
    have hv := congrArg Fin.val h; change 0 = 2 + j.val at hv; omega
  have hdisj_do : ∀ j : Fin 2, data j ≠ out := fun j h ↦ by
    have hv := congrArg Fin.val h; change 2 + j.val = 1 at hv; omega
  refine ⟨ctrlMap ctrl data out enc, ctrlMap_isBoundedQCccBlock ctrl data out enc hdisj_cd,
    fun D B hqccc ↦ ?_⟩
  obtain ⟨sites, hnd, hlocc⟩ := isSiteProductLOCC_of_ring_isQCccBlock_depthZero hqccc
  have hle : (2 : ℕ).factorial ≤ 1 ^ 2 :=
    factorial_le_pow_of_all_sublist data sites
      (fun i ↦ List.Nodup.count (a := data i) hnd ▸ (by split_ifs <;> omega))
      fun π ↦ by
        by_contra hnot
        exact hlocc.not_realizesChain_of_not_sublist
          ((finRange_map_cons_tail (by omega) fun j ↦ data (π j)).symm ▸ hnot)
          (ctrlMap_realizesChain (by omega) ctrl data out enc hdisj_cd hdisj_do π)
  exact absurd hle (by decide)

end Separation

end QuantumCircuit
