/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.NetworkSetup
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Exact finite-round LOCC from ordinary network pairs

All data meet at the sink. Measure remaining copies of the controls
in local Fourier bases and correct their phases at the sink. The
resulting implementation preserves the entire input alphabet with
one amplitude per physical branch, including coherent inputs.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit

open Matrix Finset QuantumInfo.Repeater
open scoped Matrix Kronecker

namespace PureLOCC

section Fourier

variable {C : Type} [Fintype C] [Nonempty C]

local instance : NeZero (Fintype.card C) := ⟨Fintype.card_ne_zero⟩

private def wave (r x : C) : ℂ :=
  root (Fintype.card C) ^ ((alphabet C r).val * (alphabet C x).val)

private theorem wave_norm (r x : C) : wave r x * star (wave r x) = 1 := by
  have hz : IsPrimitiveRoot (root (Fintype.card C)) (Fintype.card C) :=
    Complex.isPrimitiveRoot_exp _ Fintype.card_ne_zero
  rw [wave, Complex.star_def, map_pow, starRingEnd_eq_inv_of_isPrimitiveRoot hz,
    ← mul_pow, mul_inv_cancel₀ (hz.ne_zero Fintype.card_ne_zero), one_pow]

private def coeff (r x : C) : ℂ := amp (Fintype.card C) * wave r x

private theorem coeff_gram [DecidableEq C] (x y : C) :
    ∑ r, star (coeff r x) * coeff r y = if x = y then 1 else 0 := by
  have hz : IsPrimitiveRoot (root (Fintype.card C)) (Fintype.card C) :=
    Complex.isPrimitiveRoot_exp _ Fintype.card_ne_zero
  have h : ∑ r, wave r y * star (wave r x) = if y = x then (Fintype.card C : ℂ) else 0 := by
    have ht := sum_rootOfUnity_pow_eq hz (alphabet C y) (alphabet C x)
    rw [← (alphabet C).sum_comp] at ht
    simpa only [wave, Complex.star_def, EmbeddingLike.apply_eq_iff_eq] using ht
  have he (r) : star (coeff r x) * coeff r y =
      (Fintype.card C : ℂ)⁻¹ * (wave r y * star (wave r x)) := by
    rw [coeff, coeff, star_mul, star_amp, ← amp_sq]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, h]
  by_cases e : y = x
  · subst y; simp [Fintype.card_ne_zero]
  simp [e, Ne.symm e]

end Fourier

variable {V A : Type} [DecidableEq V] [Fintype V] {X : Bundle V}
  [Fintype A] [DecidableEq A] [Nonempty A]

/-- Unit phases on a local basis can be corrected coherently. -/
theorem Sends.phase (u : V) (c : A → ℂ) (hc : ∀ a, c a * star (c a) = 1) :
    Sends (fun a ↦ c a • ket (pin u a)) (fun a ↦ ket (pin u a)) := by
  simp only [Complex.star_def] at hc
  let K := diagonal fun a ↦ star (c a)
  have h : K.IsIsometry := by
    unfold K
    rw [IsIsometry, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp [hc]
  have k := (Sends.isometry u K h).linear (D := fun _ : A ↦ Unit)
    (fun a _ ↦ c a) (fun a _ ↦ a)
  simp only [Fintype.sum_unique] at k
  apply k.mono
  refine fun _ ↦ ⟨(), 1, fun a ↦ ?_⟩
  simp [K, diagonal_apply, ite_smul, smul_smul, hc]

private theorem delta_gram {B : Type} [Fintype B] [DecidableEq B] (x y : B) (a b : ℂ) :
    ∑ z, star (if z = x then a else 0) * (if z = y then b else 0) =
      if x = y then star a * b else 0 := by
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp [mul_ite]
  intro z _ hz
  rw [ite_eq_right hz, star_zero, zero_mul]

/-- If one site distinguishes all computational words, it can
coherently collect the complete label there and erase all other
copies by local Fourier measurements followed by phase correction. -/
theorem Sends.collect (u : V) (x : A → X.Label)
    (hu : Function.Injective fun a ↦ x a u) :
    Sends (fun a ↦ ket (x a)) (fun a ↦ ket (pin u a)) := by
  let g (t : V) (r : X.basis t) (a : A) (d : (site u A).basis t) :=
    if d = pin u a t then coeff r (x a t) else 0
  have hs (t : V) (a b : A) (h : x a t = x b t) : pin u a t = pin u b t :=
    (pin_eq u t _ _).mpr fun e ↦ hu (by subst t; exact h)
  have hw (t : V) (a b : A) (h : x a t = x b t) (r : X.basis t) :
      g t r a = g t r b := by
    simp only [g, hs t a b h, h]
  have hg (t : V) (a b : A) : ∑ r, ∑ d, star (g t r a d) * g t r b d =
      if x a t = x b t then 1 else 0 := by
    simp only [g, delta_gram]
    by_cases h : pin u a t = pin u b t
    · simp only [h, ite_true, coeff_gram]
    have hn : x a t ≠ x b t := fun he ↦ h (hs t a b he)
    simp [h, hn]
  have k := Implements.columns (Y := site u A) (O := X.basis) x g hw hg
  let phase (r : X.Label) (a : A) := ∏ t, wave (r t) (x a t)
  let scale := ∏ t, amp (Fintype.card (X.basis t))
  have he (r : X.Label) (a : A) :
      (fun d : (site u A).Label ↦ ∏ t, g t (r t) a (d t)) =
        scale • phase r a • ket (pin u a) := by
    funext d
    by_cases hd : d = pin u a
    · subst d
      simp [g, ket, coeff, scale, phase, prod_mul_distrib]
    have hn : ¬ ∀ t, d t = pin u a t := fun h ↦ hd (funext h)
    obtain ⟨t, ht⟩ := not_forall.mp hn
    simp only [Pi.smul_apply, ket, ite_eq_right hd, smul_zero]
    exact prod_eq_zero (mem_univ t) (ite_eq_right ht)
  have h : Implements (fun a ↦ ket (x a)) (fun r a ↦ phase r a • ket (pin u a)) :=
    k.mono fun r ↦ ⟨r, scale, he r⟩
  apply h.append
  intro r
  apply Sends.phase
  intro a
  unfold phase
  rw [star_prod, ← prod_mul_distrib]
  exact prod_eq_one fun _ _ ↦ wave_norm _ _

end PureLOCC


open PureLOCC PairNetwork

attribute [local instance] Coherent.Network.finiteNonempty

variable {V E Z : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : E → V × V} {src dst : V} {m : ℕ+} {d : E → ℕ+}

namespace Coherent.Network

variable [Fintype Z] [DecidableEq Z] {a b : Shape V Z}

omit [Fintype E] [DecidableEq E] in
private theorem readout_eq (L : Layout V E Z) (f : Instrument a b) (o : f.Record)
    (i : Letters a) :
    readout L f o i =
      ∑ j : Letters b, f.joint o j i • ket (sheet L b j.1 j.2) := by
  obtain ⟨z, x⟩ := i
  rw [Fintype.sum_sigma, sum_eq_single_of_mem z (mem_univ _)]
  · simp only [readout, Instrument.joint, blockDiagonal'_apply_eq]
  intro w _ hw
  simp only [Instrument.joint, blockDiagonal'_apply_ne _ _ _ hw, zero_smul, sum_const_zero]

variable (T : Routing G d src dst m)

omit [Fintype E] in
/-- Erase all redundant registers and undo the reported unitary
at the sink. The output label includes its sector. -/
theorem decode (o : T.program.eval.Record) :
    Sends (readout (layout T.paths) T.program.eval o)
      (fun i ↦ ket (pin dst i)) := by
  let A := slot src T.width
  let B := slot dst T.width
  let L := layout T.paths
  let f := T.program.eval
  let _ : Nonempty (Letters A) := ⟨T.alphabet src ⟨0, m.pos⟩⟩
  let _ : Nonempty (Letters B) := ⟨T.alphabet dst ⟨0, m.pos⟩⟩
  let y (i : Letters B) := sheet L B i.1 i.2
  have hy : Function.Injective fun i ↦ y i dst := by
    rintro ⟨z, x⟩ ⟨w, u⟩ h
    obtain ⟨hs, hi⟩ := (sheet_slot L dst dst x u).mp h
    have hz : z = w := hs.1 (.inr rfl)
    subst w
    exact congrArg (Sigma.mk z) ((Board.single dst T.width z).injective (Fin.ext (hi rfl)))
  have hs := (Sends.collect dst y hy).linear (B := Letters A) (D := fun _ ↦ Letters B)
    (fun i j ↦ f.joint o j i) (fun _ j ↦ j)
  have hu := (f.joint_isometry o).isUnitaryBetween_of_card_eq _
    ((Fintype.card_congr (T.alphabet dst)).symm.trans (Fintype.card_congr (T.alphabet src)))
  have he : readout L f o = fun i ↦ ∑ j, f.joint o j i • ket (y j) :=
    funext (readout_eq L f o)
  rw [he]
  exact Sends.trans hs (Sends.undo dst (f.joint o) hu)

include T in
/-- Deterministic coherent transmission with one ordinary maximally
entangled pair per edge. No control bits are shared in advance. -/
theorem sends (hst : src ≠ dst) :
    Sends (fun i : Fin m ↦ tensor (ket (pin src i)) (resource G d))
      (fun i ↦ ket (pin dst i)) := by
  have hg := execute (layout T.paths) T.program
  unfold Executes at hg
  apply (setup T hst).thenDo
  apply (hg.pull (T.alphabet src)).append
  intro o
  apply Sends.trans ((decode T o).pull (T.alphabet src))
  exact Sends.relabel (fun i ↦ pin dst (T.alphabet src i)) (pin dst (A := Fin m))
    (fun t i j ↦ by rw [pin_eq, pin_eq]; simp only [EmbeddingLike.apply_eq_iff_eq])

end Coherent.Network



namespace PairNetwork

/-- The source input and all ordinary network halves, in site order. -/
abbrev input (G : E → V × V) (d : E → ℕ+) (s : V) (n : ℕ+) :=
  (site s (Fin n)).prod (systems G d)

/-- An input basis vector with the normalized network resource. -/
def encode (G : E → V × V) (d : E → ℕ+) (s : V) {n : ℕ+} (i : Fin n) :
    (input G d s n).Ket :=
  tensor (ket (pin s i)) (resource G d)

/-- An exact coherent transfer of the full alphabet, including
the shared pairs in the physical input. -/
abbrev Transmits (G : E → V × V) (d : E → ℕ+) (s t : V) (m : ℕ+) : Prop :=
  Sends (encode G d s (n := m)) (fun i ↦ ket (pin t i))

/-- One joint computational word at the two terminals. -/
def word (s t : V) {n : ℕ+} (i : Fin m) (j : Fin n) :=
  PureLOCC.pair (pin s i) (pin t j)

/-- Normalized maximally entangled state at the terminals. -/
def bell (s t : V) (m : ℕ+) : ((site s (Fin m)).prod (site t (Fin m))).Ket :=
  ∑ i : Fin m, amp (Fintype.card (Fin m)) • ket (word (m := m) (n := m) s t i i)

/-- An arbitrary normalized bipartite vector may be prepared locally
and its first factor sent using a coherent transfer. The source
keeps the second factor. -/
theorem send_half {n : ℕ+} {X : Bundle V} (x : Fin m × Fin n → ℂ)
    (hx : x ⬝ᵥ star x = 1) (y : Fin m → X.Ket)
    (h : Sends (fun i : Fin m ↦ tensor (ket (pin src i)) (resource G d)) y) :
    Sends (fun _ : Unit ↦ resource G d)
      (fun _ ↦ ∑ a, x a • tensor (ket (pin src a.2)) (y a.1)) := by
  let z (a : Index d) (i : Fin m × Fin n) :=
    PureLOCC.pair (pin src i.2) (PureLOCC.pair (pin src i.1) (ends G d a))
  let K : Unit → Matrix (Fin m × Fin n) Unit ℂ := fun _ ↦ of fun i _ ↦ x i
  have hk : Kraus.IsTP K := by
    rw [dotProduct_comm] at hx
    unfold Kraus.IsTP
    ext i j
    simp only [Fintype.sum_unique, Matrix.mul_apply, conjTranspose_apply, K, of_apply,
      Matrix.one_apply, Subsingleton.elim i j, ite_true]
    exact hx
  have hz (v : V) (a b : Index d) (i j : Fin m × Fin n) :
      z a i v = z b j v ↔ (v = src → i = j) ∧ ends G d a v = ends G d b v := by
    simp only [z, PureLOCC.pair, Prod.mk.injEq, pin_eq, Prod.ext_iff (x := i)]
    tauto
  have hp := Implements.factor src K hk (ends G d) z (ends G d) (fun _ ↦ ())
    (by simp) hz
  have hi := hp.linear (B := Unit) (D := fun _ ↦ Index d)
    (fun _ _ ↦ amp (Fintype.card (Index d))) (fun _ j ↦ j)
  have ho := ((h.pull (fun a : Fin m × Fin n ↦ a.1)).left (fun a ↦ ket (pin src a.2))).linear
    (B := Unit) (D := fun _ ↦ Fin m × Fin n) (fun _ ↦ x) (fun _ i ↦ i)
  simp only [resource, tensor_sum_right, tensor_smul_right, tensor_ket, Finset.smul_sum,
    smul_smul] at ho
  simp only [K, of_apply, Finset.smul_sum, smul_smul] at hi
  apply Sends.trans hi
  rw [sum_comm]
  simp only [mul_comm] at ho ⊢
  exact ho

/-- Prepare a local pair and send one half of it. -/
theorem create (T : Transmits G d src dst m) :
    Sends (fun _ : Unit ↦ resource G d) (fun _ ↦ bell src dst m) := by
  have h : omegaVec m ⬝ᵥ star (omegaVec m) = 1 := by
    simpa only [omegaProj, trace_vecMulVec] using trace_omegaProj m.pos
  have hg := send_half (m := m) (n := m) (omegaVec m) h _ T
  simpa only [Fintype.sum_prod_type, tensor_ket, omegaVec, ite_smul, zero_smul,
    sum_ite_eq, mem_univ, ite_true, one_div, bell, Fintype.card_fin, amp, word] using hg

end PairNetwork



namespace PureLOCC

variable {X Y : Bundle V} {A : Type}

/-- The map of the circuit agrees on every off-diagonal matrix
unit as soon as one pair of vectors is normalized. -/
theorem Sends.outer {x : A → X.Ket} {y : A → Y.Ket} (h : Sends x y)
    (a : A) (hx : x a ⬝ᵥ star (x a) = 1) (hy : y a ⬝ᵥ star (y a) = 1) :
    ∃ Φ, IsFiniteRoundLOCC V (X := X.basis) (Z := Y.basis) Φ ∧
      ∀ i j, Φ (vecMulVec (x i) (star (x j))) = vecMulVec (y i) (star (y j)) := by
  obtain ⟨c, hc, hq⟩ := h
  choose _ r hr using hq
  refine ⟨c.map KrausGate.ev, isFiniteRoundLOCC_iff.mpr ⟨c, hc, rfl⟩, ?_⟩
  have hmap (i j) : c.map KrausGate.ev (vecMulVec (x i) (star (x j))) =
      (∑ q, r q * star (r q)) • vecMulVec (y i) (star (y j)) := by
    change (∑ q : c.Index, c.kraus KrausGate.ev q *
      vecMulVec (x i) (star (x j)) * (c.kraus KrausGate.ev q)ᴴ) = _
    rw [sum_smul]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [mul_vecMulVec_mul_conjTranspose, hr q i, hr q j, star_smul, smul_vecMulVec,
      vecMulVec_smul, smul_smul]
  have he := c.trace_map KrausGate.ev hc (vecMulVec (x a) (star (x a)))
  rw [hmap, trace_smul, trace_vecMulVec, trace_vecMulVec, hx, hy, smul_eq_mul, mul_one] at he
  exact fun i j ↦ by rw [hmap, he, one_smul]

/-- A uniform superposition of distinct computational words has unit norm. -/
theorem uniform_norm [Fintype A] [Nonempty A] (x : A → X.Label)
    (hx : Function.Injective x) :
    let z := ∑ i, amp (Fintype.card A) • ket (x i)
    z ⬝ᵥ star z = 1 := by
  classical
  have h (i j : A) : ket (x i) ⬝ᵥ star (ket (x j)) = if i = j then 1 else 0 := by
    rw [dotProduct, sum_eq_single_of_mem (x i) (mem_univ _)]
    · simp [ket, hx.eq_iff]
    intro u _ hu
    simp [ket, hu]
  dsimp only
  simp only [star_sum, star_smul, star_amp, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, h, smul_eq_mul]
  simp [amp_sq, Fintype.card_ne_zero]

end PureLOCC

namespace PairNetwork

open DimensionFlow Filter

theorem resource_norm (G : E → V × V) (d : E → ℕ+) :
    resource G d ⬝ᵥ star (resource G d) = 1 := by
  apply uniform_norm (ends G d)
  intro i j h
  exact funext fun e ↦ Fin.ext ((ends_eq G d (G e).1 i j).mp (congrFun h _) e (.inl rfl))

theorem bell_norm (s t : V) (m : ℕ+) : bell s t m ⬝ᵥ star (bell s t m) = 1 := by
  apply uniform_norm (fun i ↦ word (m := m) (n := m) s t i i)
  intro i j h
  exact (pin_eq s s i j).mp (congrArg Prod.fst (congrFun h s)) rfl

/-- Deterministic creation of a maximally entangled pair from the
original edge pairs by a finite adaptive circuit of local operations. -/
def Creates (G : E → V × V) (d : E → ℕ+) (s t : V) (m : ℕ+) : Prop :=
  ∃ Φ, IsFiniteRoundLOCC V (X := (systems G d).basis)
    (Z := ((site s (Fin m)).prod (site t (Fin m))).basis) Φ ∧
    Φ (vecMulVec (resource G d) (star (resource G d))) =
      vecMulVec (bell s t m) (star (bell s t m))

/-- Coherent transmission suffices for ordinary deterministic pair creation. -/
theorem Transmits.creates (T : Transmits G d src dst m) :
    Creates G d src dst m := by
  obtain ⟨Φ, hΦ, he⟩ := (create T).outer () (resource_norm G d) (bell_norm src dst m)
  exact ⟨Φ, hΦ, he () ()⟩

/-- Any single-source, single-sink dimension-flow route can be
carried out on ordinary network pairs, without ideal message gates. -/
theorem Transmits.of_route (hst : src ≠ dst)
    (h : Route G d (Pi.mulSingle src m) (Pi.mulSingle dst m)) :
    Transmits G d src dst m := by
  obtain ⟨T⟩ := Coherent.Routing.of_route h
  exact Coherent.Network.sends T hst

/-- All sufficiently large tensor powers transmit the exact power
of the minimum cut by finite-round local operations. -/
theorem eventually_transmits_power (G : E → V × V) (d : E → ℕ+) (hst : src ≠ dst) :
    ∀ᶠ j : ℕ in atTop, Transmits G (d ^ j) src dst (minCut G d hst ^ j) :=
  (eventually_isGreatest G d hst).mono fun _ h ↦ .of_route hst h.1

/-- At all sufficiently large common integer multipliers, the full
minimum-cut dimension can be created by finite-round LOCC. -/
theorem eventually_creates (G : E → V × V) (d : E → ℕ+) (hst : src ≠ dst) :
    ∀ᶠ k : ℕ+ in atTop, Creates G (scale d k) src dst (minCut G (scale d k) hst) := by
  filter_upwards [Coherent.eventually_routing G d hst] with k h
  obtain ⟨T⟩ := h
  exact Transmits.creates (Coherent.Network.sends T hst)

end PairNetwork


end QuantumCircuit
