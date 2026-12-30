/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.ProductFormula
public import QICLean.Algebra.Combinatorics.SymmetricSweeps
public import QICLean.Circuit.Core.Seq
import QICLean.Circuit.Core.LightCone
import QICLean.Analysis.Exponential.MatrixFilter

/-!
# Second-order circuits with fused layers

Use disjoint colour classes as parallel layers. A symmetric step runs
through the colours and back, applying each gate for half a step on each
pass. The two innermost layers fuse, as do the two outermost layers where
consecutive steps meet. With `m` colours and `n` steps this gives depth at
most `2n(m-1)+1`. For just one colour the entire evolution is a single layer.

The circuit is defined in the circuit core. Its Kraus operator and its
Heisenberg picture agree exactly with the matrix product formula. No
commutation is assumed between different colours.
-/

@[expose] public section

open Matrix ManyBody ProductFormula SimpleGraph SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace QuantumCircuit

variable {S κ : Type} [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
  {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  {T : κ → Finset S} {m : ℕ} (c : (overlapGraph T).Coloring (Fin m))
  (h : (k : κ) → Matrix (RegionConfig X (T k)) (RegionConfig X (T k)) ℂ)
  (t : ℝ) (n : ℕ)

/-- One parallel layer of colour `p.1`, with `p.2` half steps fused into each gate. -/
noncomputable def strangLayer (p : Fin m × ℕ) : Layer (Geometry.ofSupports T) KrausGate X X :=
  productLayer c (fun k ↦ KrausFamily.single
    (hermitianUnitaryPath (h k) (-t / n / 2) ^ p.2)) p.1

/-- The symmetric splitting circuit, with consecutive gates of the same colour fused. -/
noncomputable def strangCircuit : Circuit (Geometry.ofSupports T) KrausGate X X :=
  Circuit.seq (((List.finRange m).symmetricSweeps n).map (strangLayer c h t n))

omit [Fintype S] in
theorem isUnbranched_strangCircuit : (strangCircuit c h t n).IsUnbranched :=
  Circuit.isUnbranched_seq _

/-- Fusing both ends gives depth at most `2n(m-1)+1`, also for empty schedules. -/
theorem depth_strangCircuit_le : (strangCircuit c h t n).depth ≤ 2 * n * (m - 1) + 1 := by
  refine (Circuit.depth_seq_le _).trans ((List.sum_le_length_nsmul _ 1 fun d hd ↦ ?_).trans ?_)
  · obtain ⟨L, -, rfl⟩ := List.mem_map.mp hd
    exact Layer.depth_le_one L
  · simp only [List.length_map, Nat.nsmul_eq_mul, mul_one]
    by_cases hl : List.finRange m = []
    · rw [hl]
      cases n <;> simp [List.symmetricSweeps]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [List.symmetricSweeps]
    rw [List.length_symmetricSweeps hl hn, List.length_finRange]

omit [Fintype S] in
private theorem nonempty_index_strangLayer (p : Fin m × ℕ) :
    Nonempty (strangLayer c h t n p).Index :=
  Layer.nonempty_index_ofCells (Γ := Geometry.ofSupports T) _ _ _ fun _ ↦
    ⟨()⟩

/-- The exact number of gates. Compared to `2n` passes, one saves `n` copies
of the last colour class and `n-1` copies of the first. -/
theorem gateCount_strangCircuit :
    let sizes := (List.finRange m).map fun i ↦ (colourClass c i).card
    (strangCircuit c h t n).gateCount + n * sizes.getLastD 0 + (n - 1) * sizes.headD 0 =
      2 * n * Fintype.card κ := by
  have hs : ((List.finRange m).map fun i ↦ (colourClass c i).card).sum = Fintype.card κ := by
    rw [← Fin.sum_univ_def]
    exact (Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _).symm
  have hc := List.sum_map_symmetricSweeps (List.finRange m) n (fun i ↦ (colourClass c i).card)
  rw [hs] at hc
  rw [Circuit.gateCount, strangCircuit, Circuit.total_seq _ _ (by
    intro L hL
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hL
    exact nonempty_index_strangLayer c h t n p), List.map_map]
  simpa only [Function.comp_def, strangLayer, productLayer, Layer.gateCount_eq_sum, Layer.ofCells,
    Geometry.ofSupports, Finset.sum_const, smul_eq_mul, mul_one] using hc

private theorem reverse_prod_map_pow {M : Type*} [Monoid M] {l : List M}
    (hl : l.Pairwise Commute) (r : ℕ) :
    (l.map (· ^ r)).reverse.prod = l.prod ^ r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    have h := Commute.list_prod_right l a hl.1
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      List.prod_cons, ih hl.2, h.mul_pow, ((h.pow_left r).pow_right r).eq]

omit [DecidableEq κ] in
private theorem pairwise_class (i : Fin m)
    (V : (k : κ) → Matrix (RegionConfig X (T k)) (RegionConfig X (T k)) ℂ) :
    ((colourClass c i).toList.map fun k ↦ place (T k) (V k)).Pairwise Commute := by
  refine List.pairwise_map.mpr (List.pairwise_of_forall_mem_list fun k hk j hj ↦ ?_)
  rcases eq_or_ne k j with rfl | hkj
  · exact Commute.refl _
  exact commute_of_mem_supportedOperators_of_disjoint
    (place_mem_supportedOperators (V k)) (place_mem_supportedOperators (V j))
    (pairwiseDisjoint_colourClass c i (Finset.mem_toList.mp hk) (Finset.mem_toList.mp hj) hkj)

/-- The powered gates in a fused layer multiply to the same power of a whole
half-step layer. Gates within this layer have disjoint supports. -/
theorem kraus_strangLayer (p : Fin m × ℕ) (q : (strangLayer c h t n p).Index) :
    (strangLayer c h t n p).kraus KrausGate.ev q =
      ((colourClass c p.1).toList.map
        fun k ↦ place (T k) (hermitianUnitaryPath (h k) (-t / n / 2))).prod ^ p.2 := by
  refine (kraus_productLayer_single c (fun k ↦ hermitianUnitaryPath (h k) (-t / n / 2) ^ p.2)
    p.1 q).trans ?_
  simpa only [List.map_map, Function.comp_def, place_pow] using
    reverse_prod_map_pow (pairwise_class c p.1
      (fun k ↦ hermitianUnitaryPath (h k) (-t / n / 2))) p.2

/-- **Exact implementation.** The fused circuit realizes the symmetric splitting
in colour order. The algebraic identity holds for arbitrary local matrices. -/
theorem kraus_strangCircuit (p : (strangCircuit c h t n).Index) :
    (strangCircuit c h t n).kraus KrausGate.ev p =
      strangEvolution (fun k ↦ place (T k) (h k)) (colourOrder c) t n := by
  let V (k : κ) := hermitianUnitaryPath (h k) (-t / n / 2)
  let P (k : κ) := place (T k) (V k)
  let U (i : Fin m) := ((colourClass c i).toList.map P).prod
  have hU (i : Fin m) : ((colourClass c i).toList.map P).reverse.prod = U i :=
    (List.reverse_perm _).symm.prod_eq' (pairwise_class c i V) |>.symm
  refine (Circuit.kraus_seq_map KrausGate.ev (strangLayer c h t n)
    (fun r ↦ U r.1 ^ r.2) ((List.finRange m).symmetricSweeps n)
    (fun r _ q ↦ kraus_strangLayer c h t n r q) p).trans ?_
  rw [List.reverse_prod_map_symmetricSweeps, strangEvolution_eq]
  simp only [← place_hermitianUnitaryPath]
  change _ = (((colourOrder c).map P).prod * ((colourOrder c).map P).reverse.prod) ^ n
  simp only [colourOrder, List.ofFn_eq_map, List.map_flatten, List.reverse_flatten,
    List.prod_flatten, List.map_reverse, List.map_map, Function.comp_def, hU]
  rfl

/-- Conjugation by the symmetric product is the dual map of the circuit. -/
theorem dual_strangCircuit_eq (A : Matrix (Config X) (Config X) ℂ) :
    (strangCircuit c h t n).dual KrausGate.ev A =
      (strangEvolution (fun k ↦ place (T k) (h k)) (colourOrder c) t n)ᴴ * A *
        strangEvolution (fun k ↦ place (T k) (h k)) (colourOrder c) t n := by
  have hF : ∀ (P : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
      KrausFamily α β → Prop), (∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
        [DecidableEq β] (K : KrausFamily α β), K.Index = Unit → P K) →
      (strangCircuit c h t n).Forall KrausGate.ev P := fun P hP ↦
    Circuit.forall_seq _ _ fun L hL ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hL
      exact Layer.forall_ofCells _ (hP _ rfl) _ _ _ fun _ ↦ hP _ rfl
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev
    (hF _ fun K hK ↦ hK ▸ ⟨inferInstanceAs (Unique Unit)⟩)
  rw [Circuit.dual_eq_of_subsingleton _ _ u.default, kraus_strangCircuit]

variable {h t n} (hh : ∀ i, (h i).IsHermitian)
include hh

omit [Fintype S] in
/-- Fused gates are unitary for Hermitian terms. -/
theorem forall_isUnitary_strangCircuit (t : ℝ) (n : ℕ) :
    (strangCircuit c h t n).Forall KrausGate.ev KrausFamily.IsUnitary := by
  refine Circuit.forall_seq _ _ fun L hL ↦ ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hL
  exact Layer.forall_ofCells _ (fun {_} _ _ ↦ KrausFamily.isUnitary_single (one_mem _)) _ _ _
    fun k ↦ KrausFamily.isUnitary_single
      (pow_mem (hermitianUnitaryPath_mem_unitary (hh k.val) _) p.2)

/-- The light cone of the symmetric circuit uses the fused depth. -/
theorem dual_strangCircuit_mem_supportedOperators (t : ℝ) (n : ℕ) {R : Finset S}
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X R) :
    (strangCircuit c h t n).dual KrausGate.ev A ∈
      supportedOperators X ((Geometry.ofSupports T).neighbourhood^[2 * n * (m - 1) + 1] R) :=
  supportedOperators_mono ((Circuit.lightCone_subset_neighbourhood (fun _ ↦ zero_lt_one) _ R).trans
    ((Geometry.ofSupports T).iterate_neighbourhood_mono (depth_strangCircuit_le c h t n) le_rfl))
    (Circuit.dual_mem_supportedOperators_lightCone KrausGate.ev _
      (isUnbranched_strangCircuit c h t n)
      ((forall_isUnitary_strangCircuit c hh t n).mono fun _ ↦ KrausFamily.IsUnitary.isTP) hA)

/-- **Gate-level Strang error** with the double commutators of the placed local terms. -/
theorem norm_kraus_strangCircuit_sub_le (t : ℝ) {n : ℕ} (hn : 0 < n)
    (p : (strangCircuit c h t n).Index) :
    ‖(strangCircuit c h t n).kraus KrausGate.ev p -
        hermitianUnitaryPath (∑ k, place (T k) (h k)) (-t)‖ ≤
      |t| ^ 3 / (24 * n ^ 2) * nestedCommSum (fun k ↦ place (T k) (h k)) (colourOrder c) := by
  rw [kraus_strangCircuit, ← gen_eq_sum _ (colourOrder_perm c)]
  exact norm_strangEvolution_sub_le_nested (fun k ↦ isHermitian_place (hh k)) _ t hn

/-- **Observable error** for the fused symmetric circuit. -/
theorem norm_dual_strangCircuit_sub_le (t : ℝ) {n : ℕ} (hn : 0 < n)
    (A : Matrix (Config X) (Config X) ℂ) :
    ‖(strangCircuit c h t n).dual KrausGate.ev A -
        hermitianUnitaryPath (∑ k, place (T k) (h k)) t * A *
          hermitianUnitaryPath (∑ k, place (T k) (h k)) (-t)‖ ≤
      2 * ‖A‖ * (|t| ^ 3 / (24 * n ^ 2) *
        nestedCommSum (fun k ↦ place (T k) (h k)) (colourOrder c)) := by
  rw [dual_strangCircuit_eq, ← gen_eq_sum _ (colourOrder_perm c)]
  exact norm_strangEvolution_conj_sub_le_nested (fun k ↦ isHermitian_place (hh k)) _ t hn A

end QuantumCircuit
