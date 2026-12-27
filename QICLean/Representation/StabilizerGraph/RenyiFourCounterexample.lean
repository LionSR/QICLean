/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerGraph.RenyiFourMergers
public import QICLean.Entropy.MultiEntropy.GraphStateProduct

/-!
# Failure of genuine multi-entropy collapse for qubit stabilizer states

Akella, Iizuka and Miyata, arXiv:2607.06050v1, §I (before (1)), conjecture reduction to
at most `q - 2` parties at integer `n < q` for `q ≥ 4`. Equations (2) and (3) concern `q = 4`.
We use the five-party family of arXiv:2612.15680v1, Eq. (8), with arbitrary parameter `b`.

At `(q,n) = (5,4)`, two pure twelve-qubit stabilizer states with the same partition have
identical multi-entropies of all coarsenings to at most three parties. Their five-party
genuine multi-entropies differ by `log 2 / 32`. In fact, even the ordinary five-party
multi-entropies agree. The obstruction comes from the four-party mergers.
-/

@[expose] public section

open MultiEntropy MultiEntropy.Bipartite StabilizerPolytope

namespace StabilizerGraph.RenyiFour

/-- Two copies of the six-site partition, with corresponding parties grouped together. -/
def partition (v : Fin 12) : Fin 5 :=
  Sum.elim parties parties ((finSumFinEquiv : Fin 6 ⊕ Fin 6 ≃ Fin 12).symm v)

noncomputable local instance (G H : SimpleGraph (Fin 6)) :
    DecidableRel (joinGraphs G H).Adj := Classical.decRel _

/-- The state `A ⊗ B`. -/
noncomputable def leftState :=
  graphState (joinGraphs (graph edgesA split33) (graph edgesB split24))

/-- The state `C ⊗ D`. -/
noncomputable def rightState :=
  graphState (joinGraphs (graph edgesC split33) (graph edgesD split24))

theorem left_stabilizer : IsStabilizerState leftState := isStabilizerState_graphState _
theorem right_stabilizer : IsStabilizerState rightState := isStabilizerState_graphState _

variable {m : ℕ}

private theorem positive {l r : ℕ} (E : Fin l → Fin r → Bool) (e : Fin l ⊕ Fin r ≃ Fin 6)
    (p : Fin 6 → Fin (m + 1)) :
    ∃ t : ℝ, 0 < t ∧ replicaContraction 4 (graphState (graph E e)) p = t := by
  rw [replicaContraction_eq_pow]
  exact ⟨(1 / 2 : ℝ) ^ _, by positivity, by push_cast; rfl⟩

private theorem partition_left (i : Fin 6) : partition (Fin.castAdd 6 i) = parties i := by
  revert i; decide

private theorem partition_right (i : Fin 6) : partition (Fin.natAdd 6 i) = parties i := by
  revert i; decide

private theorem product_entropy (E : Fin 3 → Fin 3 → Bool) (F : Fin 2 → Fin 4 → Bool)
    (f : Fin 5 → Fin (m + 1)) :
    multiEntropy 4 (graphState (joinGraphs (graph E split33) (graph F split24)))
      (fun v ↦ f (partition v)) =
      multiEntropy 4 (graphState (graph E split33)) (fun v ↦ f (parties v)) +
      multiEntropy 4 (graphState (graph F split24)) (fun v ↦ f (parties v)) := by
  let p := fun v ↦ f (partition v)
  obtain ⟨u, hu, hG⟩ := positive E split33 (p ∘ Fin.castAdd 6)
  obtain ⟨v, hv, hH⟩ := positive F split24 (p ∘ Fin.natAdd 6)
  have hl : p ∘ Fin.castAdd 6 = fun i ↦ f (parties i) := by
    funext i; exact congrArg f (partition_left i)
  have hr : p ∘ Fin.natAdd 6 = fun i ↦ f (parties i) := by
    funext i; exact congrArg f (partition_right i)
  have h := multiEntropy_joinGraphs (graph E split33) (graph F split24) 4 p hu hv hG hH
  rw [hl, hr] at h
  exact h

/-- Difference between the two states, for a given observable. -/
noncomputable def difference (F : ((Fin 12 → ZMod 2) → ℂ) → ℝ) := F leftState - F rightState

private theorem diff_entropy (f : Fin 5 → Fin (m + 1)) :
    difference (fun ψ ↦ multiEntropy 4 ψ (fun v ↦ f (partition v))) =
      contrast (fun ψ ↦ multiEntropy 4 ψ (fun v ↦ f (parties v))) := by
  simp only [difference, leftState, rightState, product_entropy, contrast, A, B, C, D]

variable (F G : ((Fin 12 → ZMod 2) → ℂ) → ℝ)

private theorem diff_add : difference (fun ψ ↦ F ψ + G ψ) = difference F + difference G := by
  unfold difference; ring

theorem lower_eq (hm : m ≤ 2) (f : Fin 5 → Fin (m + 1)) :
    multiEntropy 4 leftState (fun v ↦ f (partition v)) =
      multiEntropy 4 rightState (fun v ↦ f (partition v)) := by
  apply sub_eq_zero.mp
  change difference (fun ψ ↦ multiEntropy 4 ψ (fun v ↦ f (partition v))) = 0
  rw [diff_entropy]
  interval_cases m
  · exact contrast_one f
  · exact contrast_two f
  · exact contrast_three f

theorem five_eq : multiEntropy 4 leftState partition = multiEntropy 4 rightState partition :=
  sub_eq_zero.mp ((diff_entropy (m := 4) id).trans contrast_five)

theorem mergers_sub : S2111 4 leftState partition - S2111 4 rightState partition =
    -(Real.log 2 / 8) := by
  change difference (fun ψ ↦ S2111 4 ψ partition) = _
  rw [← contrast_mergers]
  simp only [S2111, diff_add, contrast_add, diff_entropy]

theorem genuine_sub (b : ℝ) :
    genuineMultiEntropyFive 4 b leftState partition -
      genuineMultiEntropyFive 4 b rightState partition = Real.log 2 / 32 := by
  simp only [genuineMultiEntropyFive, S221, S311, S32, S41, five_eq,
    lower_eq (m := 1) (by decide), lower_eq (m := 2) (by decide)]
  linear_combination (-1 / 4) * mergers_sub

/-- The full lower-party data, including all labellings of all coarsenings. -/
noncomputable def lower (ψ : (Fin 12 → ZMod 2) → ℂ) (k : Fin 3)
    (f : Fin 5 → Fin (k.val + 1)) : ℝ := multiEntropy 4 ψ (fun v ↦ f (partition v))

theorem lower_left_eq_right : lower leftState = lower rightState := by
  funext k f
  exact lower_eq (Nat.le_of_lt_succ k.isLt) f

theorem partition_surjective : Function.Surjective partition := by
  intro i
  have h : ∀ i, ∃ j, parties j = i := by decide
  obtain ⟨j, rfl⟩ := h i
  exact ⟨_, partition_left j⟩

end StabilizerGraph.RenyiFour

namespace StabilizerGraph

open RenyiFour

/-- **Counterexample to the low-replica stabilizer collapse conjecture** of
Akella–Iizuka–Miyata (arXiv:2607.06050v1, §I) at five parties and index four.
The two stabilizer states agree also on the unmerged five-party multi-entropy. -/
theorem genuineMultiEntropyFive_four_counterexample :
    ∃ (p : Fin 12 → Fin 5) (ψ φ : (Fin 12 → ZMod 2) → ℂ),
      Function.Surjective p ∧ IsStabilizerState ψ ∧ IsStabilizerState φ ∧
      (∀ m : ℕ, m ≤ 2 → ∀ f : Fin 5 → Fin (m + 1),
        multiEntropy 4 ψ (fun v ↦ f (p v)) = multiEntropy 4 φ (fun v ↦ f (p v))) ∧
      multiEntropy 4 ψ p = multiEntropy 4 φ p ∧
      ∀ b : ℝ, genuineMultiEntropyFive 4 b ψ p - genuineMultiEntropyFive 4 b φ p =
        Real.log 2 / 32 :=
  ⟨partition, leftState, rightState, partition_surjective, left_stabilizer, right_stabilizer,
    fun _ ↦ lower_eq, five_eq, genuine_sub⟩

/-- For every `b`, no function of the one-, two- and three-party multi-entropies recovers
the genuine five-party multi-entropy, even at this single fixed partition. -/
theorem not_genuineMultiEntropyFive_four_of_lower (b : ℝ) :
    ¬ ∃ F : ((k : Fin 3) → (Fin 5 → Fin (k.val + 1)) → ℝ) → ℝ,
      ∀ ψ : (Fin 12 → ZMod 2) → ℂ, IsStabilizerState ψ →
        genuineMultiEntropyFive 4 b ψ partition = F (lower ψ) := by
  rintro ⟨F, h⟩
  have hgap := genuine_sub b
  rw [h _ left_stabilizer, h _ right_stabilizer, lower_left_eq_right, sub_self] at hgap
  exact (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by norm_num : (0 : ℝ) < 32)).ne hgap

end StabilizerGraph
