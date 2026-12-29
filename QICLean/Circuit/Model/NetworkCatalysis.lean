/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Model.PureCatalysis
public import QICLean.Circuit.Model.NetworkCut

/-!
# Exact catalytic entanglement distribution

Group copies of each ordinary pair using the mixed-radix product
equivalence. The exact power theorem then gives a single network
protocol with a finite pure multipartite catalyst. No shared pairs
outside the network and the returned state are used.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.PairNetwork

open Matrix ManyBody PureLOCC Finset DimensionFlow Filter
open scoped Matrix Kronecker

open QuantumInfo.Repeater (amp)
open Expansion

attribute [local instance] Coherent.Network.finiteNonempty

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : E → V × V} {s t : V} {d : E → ℕ+} {m : ℕ+}

/-- Expansion of the product of all input pairs. -/
def pairs (G : E → V × V) (d : E → ℕ+) : Expansion V where
  space := systems G d
  Index := Index d
  code := ⟨ends G d, fun i j h ↦ funext fun e ↦
    Fin.ext ((ends_eq G d (G e).1 i j).mp (congrFun h _) e (.inl rfl))⟩
  coeff _ := amp (Fintype.card (Index d))

/-- Expansion of a single terminal pair. -/
def demand (s t : V) (m : ℕ+) : Expansion V where
  space := target s t m m
  Index := Fin m
  code := ⟨fun i ↦ word (m := m) (n := m) s t i i,
    fun i j h ↦ (pin_eq s s i j).mp (congrArg Prod.fst (congrFun h s)) rfl⟩
  coeff _ := amp (Fintype.card (Fin m))

private theorem uniform_amp {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (e : A × B ≃ C) :
    amp (Fintype.card A) * amp (Fintype.card B) = amp (Fintype.card C) := by
  rw [← Fintype.card_congr e, Fintype.card_prod]
  simp [amp, Real.sqrt_mul, mul_comm]

private def combine (d w : E → ℕ+) : Index d × Index w ≃ Index (d * w) :=
  (Equiv.arrowProdEquivProdArrow E (fun e ↦ Fin (d e)) (fun e ↦ Fin (w e))).symm.trans
    (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)

omit [Fintype E] [DecidableEq E] in
private theorem combine_eq (d w : E → ℕ+) (i j : Index d × Index w) (e : E) :
    ((combine d w i) e).val = ((combine d w j) e).val ↔
      (i.1 e).val = (j.1 e).val ∧ (i.2 e).val = (j.2 e).val := by
  rw [← Fin.ext_iff, ← Fin.ext_iff, ← Fin.ext_iff]
  change finProdFinEquiv (i.1 e, i.2 e) = finProdFinEquiv (j.1 e, j.2 e) ↔ _
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

/-- Multiplying dimensions amounts to changing local bases on
the ordinary pair resources, including loops and parallel edges. -/
theorem pairs_times (G : E → V × V) (d w : E → ℕ+) :
    ((pairs G d).times (pairs G w)).Matches (pairs G (d * w)) := by
  refine ⟨combine d w, fun _ ↦ uniform_amp (combine d w), ?_⟩
  change ∀ v (i j : Index d × Index w),
    (ends G d i.1 v, ends G w i.2 v) = (ends G d j.1 v, ends G w j.2 v) ↔
    ends G (d * w) (combine d w i) v = ends G (d * w) (combine d w j) v
  intro v i j
  rw [Prod.mk.injEq, ends_eq, ends_eq, ends_eq]
  simp only [combine_eq, forall_and]

private theorem demand_word (s t v : V) (a : ℕ+) (i j : Fin a) :
    word (m := a) (n := a) s t i i v = word (m := a) (n := a) s t j j v ↔
      (v = s → i = j) ∧ (v = t → i = j) := by
  change (pin s i v, pin t i v) = (pin s j v, pin t j v) ↔ _
  rw [Prod.mk.injEq, pin_eq, pin_eq]

theorem demand_times (s t : V) (a b : ℕ+) :
    ((demand s t a).times (demand s t b)).Matches (demand s t (a * b)) := by
  let e : Fin a × Fin b ≃ Fin (a * b : ℕ+) := finProdFinEquiv
  refine ⟨e, fun _ ↦ uniform_amp e, ?_⟩
  change ∀ v (i j : Fin a × Fin b),
    (word (m := a) (n := a) s t i.1 i.1 v, word (m := b) (n := b) s t i.2 i.2 v) =
    (word (m := a) (n := a) s t j.1 j.1 v, word (m := b) (n := b) s t j.2 j.2 v) ↔
    word (m := a * b) (n := a * b) s t (e i) (e i) v =
    word (m := a * b) (n := a * b) s t (e j) (e j) v
  intro v i j
  rw [Prod.mk.injEq, demand_word, demand_word, demand_word, e.injective.eq_iff, Prod.ext_iff]
  tauto

omit [DecidableEq V] in
private theorem zero_copies (x y : Expansion V) [Unique y.Index] (h : ∀ i, y.coeff i = 1) :
    (x.copies 0).Matches y := by
  refine ⟨Equiv.ofUnique Unit y.Index, fun i ↦ (h _).symm, fun v i j ↦ ?_⟩
  have he : i = j := @Subsingleton.elim Unit _ i j
  rw [he]
  exact iff_of_true rfl rfl

theorem pairs_copies (G : E → V × V) (d : E → ℕ+) (n : ℕ) :
    ((pairs G d).copies n).Matches (pairs G (d ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero]
    let _ : Unique ((pairs G 1).Index) := inferInstanceAs (Unique (E → Fin 1))
    refine zero_copies _ _ (fun i ↦ ?_)
    change amp (Fintype.card ((pairs G 1).Index)) = 1
    rw [Fintype.card_unique]
    simp [amp]
  | succ n ih =>
    rw [copies, pow_succ']
    exact ((Matches.refl _).times ih).trans (pairs_times _ _ _)

theorem demand_copies (s t : V) (m : ℕ+) (n : ℕ) :
    ((demand s t m).copies n).Matches (demand s t (m ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero]
    let _ : Unique ((demand s t 1).Index) := inferInstanceAs (Unique (Fin 1))
    refine zero_copies _ _ (fun i ↦ ?_)
    change amp (Fintype.card ((demand s t 1).Index)) = 1
    rw [Fintype.card_unique]
    simp [amp]
  | succ n ih =>
    rw [copies, pow_succ']
    exact ((Matches.refl _).times ih).trans (demand_times _ _ _ _)

theorem pairs_mass [Finite V] (G : E → V × V) (d : E → ℕ+) : (pairs G d).mass = 1 := by
  let _ := Fintype.ofFinite V
  apply Complex.ofReal_injective
  rw [← Expansion.norm, dotProduct_comm, Complex.ofReal_one]
  exact resource_norm G d

theorem demand_mass [Finite V] (s t : V) (m : ℕ+) : (demand s t m).mass = 1 := by
  let _ := Fintype.ofFinite V
  apply Complex.ofReal_injective
  rw [← Expansion.norm, dotProduct_comm, Complex.ofReal_one]
  exact bell_norm s t m

variable [Fintype V]

/-- The same catalyst vector occurs, uncorrelated, on the two
sides of an ordinary finite-round LOCC transformation. -/
def CreatesWith (G : E → V × V) (d : E → ℕ+) (s t : V) (m : ℕ+)
    {W : Bundle V} (z : W.Ket) : Prop :=
  ∃ Φ, IsFiniteRoundLOCC V (X := ((systems G d).prod W).basis)
    (Z := ((target s t m m).prod W).basis) Φ ∧
    Φ (vecMulVec (tensor (resource G d) z) (star (tensor (resource G d) z))) =
      vecMulVec (tensor (bell s t m) z) (star (tensor (bell s t m) z))

/-- A single-copy circuit with the pure stock of `n+1` sectors.
Only the grouped power on the active sector requires a protocol. -/
theorem with_stock [Nonempty V] {n : ℕ}
    (h : Transmits G (d ^ (n + 1)) s t (m ^ (n + 1))) :
    let z := (pairs G d).catalyst (demand s t m) n
    Sends (fun _ : Unit ↦ tensor (resource G d) z) (fun _ ↦ tensor (bell s t m) z) := by
  refine catalysis s (pairs_mass _ _) (demand_mass _ _ _) n ?_
  refine (pairs_copies G d _).sends.trans ?_
  exact (create h).trans (demand_copies s t m _).symm.sends

theorem tensor_norm {A B : Bundle V} {a : A.Ket} {b : B.Ket}
    (ha : a ⬝ᵥ star a = 1) (hb : b ⬝ᵥ star b = 1) :
    tensor a b ⬝ᵥ star (tensor a b) = 1 := by
  let e := Equiv.arrowProdEquivProdArrow V A.basis B.basis
  refine Eq.trans (b := (a ⬝ᵥ star a) * (b ⬝ᵥ star b)) ?_ (by rw [ha, hb, one_mul])
  rw [dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [dotProduct, dotProduct, Finset.sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  change a i * b j * star (a i * b j) = a i * star (a i) * (b j * star (b j))
  rw [star_mul]
  ac_rfl

theorem createsWith_of_sends {W : Bundle V} {z : W.Ket} (hz : star z ⬝ᵥ z = 1)
    (h : Sends (fun _ : Unit ↦ tensor (resource G d) z)
      (fun _ ↦ tensor (bell s t m) z)) :
    CreatesWith G d s t m z := by
  rw [dotProduct_comm] at hz
  obtain ⟨Φ, hΦ, he⟩ := h.outer () (tensor_norm (resource_norm G d) hz)
    (tensor_norm (bell_norm s t m) hz)
  exact ⟨Φ, hΦ, he () ()⟩

/-- Every finite network attains its single-copy minimum cut with
a finite, exactly returned pure multipartite catalyst. -/
theorem catalytic (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∃ (W : Bundle V) (z : W.Ket), star z ⬝ᵥ z = 1 ∧ CreatesWith G d s t (minCut G d hst) z := by
  let _ : Nonempty V := ⟨s⟩
  obtain ⟨j, hj, h⟩ := ((eventually_ge_atTop 1).and
    (eventually_transmits_power G d hst)).exists
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hz := catalyst_norm (pairs_mass G d) (demand_mass s t (minCut G d hst)) n
  exact ⟨_, _, hz, createsWith_of_sends hz (with_stock h)⟩

end QuantumCircuit.PairNetwork
