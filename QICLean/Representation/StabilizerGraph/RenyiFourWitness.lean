/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.BipartiteReplica
public import QICLean.Representation.StabilizerGraph.GraphForm
public import QICLean.Entropy.MultiEntropy.GenuineMultiEntropyFive
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Four six-qubit graph states for the five-party collapse question

All four states have qubits `0,1` in the same party, and one qubit in each remaining party.
They are bipartite graph states, so their Rényi-4 contractions can be evaluated by the
binary equations of `MultiEntropy.Bipartite`.
-/

@[expose] public section

open Finset Matrix StabilizerPolytope MultiEntropy MultiEntropy.RenyiTwo

namespace StabilizerGraph

/-- Graph states have exactly the eigenlabels `(a, Γa)`. -/
theorem isStabilizerState_graphState {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : IsStabilizerState (graphState G) := by
  have hn : ∑ x, ‖graphState G x‖ ^ 2 = 1 := by
    simp only [norm_graphState_sq, sum_const, card_univ, Fintype.card_fun, ZMod.card,
      nsmul_eq_mul]
    push_cast
    rw [← mul_pow]; norm_num
  have hne : graphState G ≠ 0 := by
    rintro h
    simp [h] at hn
  let f (a : V → ZMod 2) := (a, adjApply G a)
  have he (a : V → ZMod 2) : f a ∈ eigenLabels (graphState G) := by
    refine ⟨bitSign (graphPhase G a), ?_⟩
    ext x
    have ha : adjApply G a ⬝ᵥ a = 0 := by
      rw [dotProduct_comm, ← adjDot_self G a, adjDot_eq]; rfl
    have hx : (∑ u, ∑ v, if G.Adj u v then x u * a v else 0) = adjApply G a ⬝ᵥ x := by
      rw [dotProduct_comm]; exact adjDot_eq G x a
    simp only [f, pauliString_mulVec, dotProduct_add, ha, add_zero, graphState,
      graphPhase_add, hx, bitSign_add, Pi.smul_apply, smul_eq_mul]
    linear_combination
      (((√(1 / 2) : ℝ) : ℂ) ^ Fintype.card V * bitSign (graphPhase G x) *
        bitSign (graphPhase G a)) * bitSign_mul_self (adjApply G a ⬝ᵥ x)
  have hs : {p | IsEigen (graphState G) p} = Set.range f := by
    ext ⟨a, b⟩
    refine ⟨fun h ↦ ⟨a, Prod.ext rfl ?_⟩, ?_⟩
    · have h' : (0, b + adjApply G a) ∈ eigenLabels (graphState G) := by
        have h'' := (eigenLabels (graphState G)).add_mem (mem_eigenLabels.mpr h) (he a)
        rwa [show (a, b) + f a = (0, b + adjApply G a) from
          Prod.ext (funext fun _ ↦ CharTwo.add_self_eq_zero _) rfl] at h''
      funext i
      have hi := symp_eq_zero_of_mem hne h' (he (Pi.single i 1))
      simp only [symp, f, zero_dotProduct, zero_add, dotProduct_single, mul_one,
        Pi.add_apply] at hi
      exact (eq_neg_of_add_eq_zero_right hi).trans (ZMod.neg_eq_self_mod_two _)
    · rintro ⟨y, hy⟩
      exact hy ▸ he y
  refine ⟨hn, ?_⟩
  change {p | IsEigen (graphState G) p}.ncard = _
  rw [hs, Set.ncard_range_of_injective (show Function.Injective f from
    fun _ _ h ↦ congrArg Prod.fst h)]
  simp [Nat.card_eq_fintype_card]

namespace RenyiFour

open MultiEntropy.Bipartite

/-- Common five-party partition. -/
def parties : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]

/-- Vertex order `0,1,3 | 2,4,5`. -/
def split33 : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv.trans (Equiv.swap 2 3)

/-- Vertex order `4,5 | 0,1,2,3`. -/
def split24 : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv.trans (Equiv.addRight 4)

def edgesA : Fin 3 → Fin 3 → Bool :=
  ![![false, true, true], ![true, false, false], ![true, true, false]]

def edgesB : Fin 2 → Fin 4 → Bool :=
  ![![false, true, false, true], ![true, false, true, false]]

def edgesC : Fin 3 → Fin 3 → Bool :=
  ![![true, false, true], ![true, true, false], ![false, true, false]]

def edgesD : Fin 2 → Fin 4 → Bool :=
  ![![false, true, false, true], ![true, false, true, true]]

noncomputable def A := graphState (graph edgesA split33)
noncomputable def B := graphState (graph edgesB split24)
noncomputable def C := graphState (graph edgesC split33)
noncomputable def D := graphState (graph edgesD split24)

variable {m : ℕ}

/-- The signed contrast used throughout the counterexample. -/
noncomputable def contrast (F : ((Fin 6 → ZMod 2) → ℂ) → ℝ) : ℝ := F A + F B - (F C + F D)

/-- The integer coefficient before normalization and multiplication by `log 2`. -/
noncomputable def signedRank (f : Fin 5 → Fin (m + 1)) : ℤ :=
  let p := fun v ↦ f (parties v)
  (replicaRank edgesA split33 4 p : ℤ) + replicaRank edgesB split24 4 p -
    (replicaRank edgesC split33 4 p + replicaRank edgesD split24 4 p)

theorem contrast_rank (f : Fin 5 → Fin (m + 1)) :
    contrast (fun ψ ↦ multiEntropy 4 ψ (fun v ↦ f (parties v))) =
      (signedRank f : ℝ) * (Real.log 2 / (3 * (4 : ℝ) ^ ((m : ℤ) - 1))) := by
  simp only [contrast, A, B, C, D, multiEntropy_eq_rank, signedRank]
  push_cast
  ring

private theorem contrast_zero (f : Fin 5 → Fin (m + 1)) (h : signedRank f = 0) :
    contrast (fun ψ ↦ multiEntropy 4 ψ (fun v ↦ f (parties v))) = 0 := by
  rw [contrast_rank, h, Int.cast_zero, zero_mul]

/-- Exchange the reference party with `k` in the three-party replica lattice. -/
private def reflect (k : Fin 3) (ρ : Copy 4 2) : Copy 4 2 :=
  fun i ↦ if k = i.castSucc then -(ρ 0 + ρ 1) else ρ i

set_option maxRecDepth 4096 in
private theorem swap_reference (k : Fin 3) (p : Fin 6 → Fin 3) (ψ : (Fin 6 → ZMod 2) → ℂ) :
    multiEntropy 4 ψ (fun v ↦ Equiv.swap k 2 (p v)) = multiEntropy 4 ψ p := by
  have inv : ∀ t ρ, reflect t (reflect t ρ) = ρ := by decide
  let e : Equiv.Perm (Copy 4 2) := ⟨reflect k, reflect k, inv k, inv k⟩
  have hs : ∀ (t : Fin 3) (ρ : Copy 4 2) (j : Fin 3),
      reflect t (ρ + partyShift 4 (Equiv.swap t 2 j)) =
        reflect t ρ - partyShift 4 t + partyShift 4 j := by decide
  have hZ : replicaContraction 4 ψ (fun v ↦ Equiv.swap k 2 (p v)) =
      replicaContraction 4 ψ p := by
    unfold replicaContraction
    rw [← Equiv.sum_comp (e.symm.arrowCongr (Equiv.refl (Fin 6 → ZMod 2)))]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [prod_mul_distrib, prod_mul_distrib]
    congr 1
    · exact Equiv.prod_comp e (fun ρ ↦ star (ψ (x ρ)))
    · refine Eq.trans ?_ (Equiv.prod_comp (e.trans (Equiv.subRight (partyShift 4 k)))
        fun ρ ↦ ψ (fun v ↦ x (ρ + partyShift 4 (p v)) v))
      refine prod_congr rfl fun ρ _ ↦ ?_
      change ψ (fun v ↦ x (reflect k (ρ + partyShift 4 (Equiv.swap k 2 (p v)))) v) = _
      simp only [hs]; rfl
  rw [multiEntropy, multiEntropy, hZ, replicaContraction_one, replicaContraction_one]

set_option maxRecDepth 100000 in
private theorem small_ranks : ∀ i j k l : Fin 3,
    signedRank (m := 2) ![2, i, j, k, l] = 0 := by
  decide +kernel

/-- All three-party data agree in pairs, including coarsenings with empty parts. -/
theorem contrast_three (f : Fin 5 → Fin 3) :
    contrast (fun ψ ↦ multiEntropy 4 ψ (fun v ↦ f (parties v))) = 0 := by
  let g (i : Fin 5) := Equiv.swap (f 0) 2 (f i)
  have he : g = ![2, g 1, g 2, g 3, g 4] := by
    funext i
    fin_cases i
    · simp [g]
    all_goals rfl
  have hg := contrast_zero (m := 2) g (by rw [he]; apply small_ranks)
  simpa only [g, swap_reference] using hg

set_option maxRecDepth 100000 in
/-- The same identity for all bipartitions. -/
theorem contrast_two (f : Fin 5 → Fin 2) :
    contrast (fun ψ ↦ multiEntropy 4 ψ (fun v ↦ f (parties v))) = 0 := by
  apply contrast_zero
  revert f
  decide +kernel

/-- A single block contributes zero. -/
theorem contrast_one (f : Fin 5 → Fin 1) :
    contrast (fun ψ ↦ multiEntropy 4 ψ (fun v ↦ f (parties v))) = 0 := by
  apply contrast_zero
  revert f
  decide +kernel

end RenyiFour

end StabilizerGraph
