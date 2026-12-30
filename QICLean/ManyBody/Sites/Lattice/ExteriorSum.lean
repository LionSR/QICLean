/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.Analysis.Real.SphereTail

/-!
# Exterior sums from lattice sphere counts

Every finite annulus is a disjoint union of shells. An upper comparison
for all shells bounds the exterior weight by the infinite lattice tail.
Exact counts up to a single radius give a matching finite lower bound.
-/

@[expose] public section

open Finset IntegerLattice

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {x : V} {d : ℕ} {F : ℕ∞ → ℝ}

/-- One new shell is added at each radius. -/
theorem graphBall_succ_eq_union (G : SimpleGraph V) (x : V) (r : ℕ) :
    graphBall G x (r + 1) = graphBall G x r ∪
      univ.filter fun y ↦ G.edist x y = ↑(r + 1) := by
  ext y
  simp only [mem_graphBall, mem_union, mem_filter, mem_univ, true_and]
  cases G.edist x y using ENat.recTopCoe with
  | top => simp only [top_le_iff, eq_comm (a := (⊤ : ℕ∞)), ENat.natCast_ne_top, or_self]
  | coe k => simp only [Nat.cast_le, Nat.cast_inj]; omega

omit [DecidableEq V] in
private theorem disjoint_shell (G : SimpleGraph V) (x : V) (r : ℕ) :
    Disjoint (graphBall G x r) (univ.filter fun y ↦ G.edist x y = ↑(r + 1)) := by
  refine disjoint_left.mpr fun y hy hy' ↦ ?_
  have h := mem_graphBall.mp hy
  rw [(mem_filter.mp hy').2, Nat.cast_le] at h
  omega

omit [DecidableEq V] in
/-- Successive exact ball volumes imply the exact outer sphere size. -/
theorem card_sphere_eq_of_card_graphBall {r : ℕ}
    (h₁ : (graphBall G x r).card = Nat.delannoy d r)
    (h₂ : (graphBall G x (r + 1)).card = Nat.delannoy d (r + 1)) :
    (univ.filter fun y ↦ G.edist x y = ↑(r + 1)).card =
      (IntegerLattice.sphere d (r + 1)).card := by
  classical
  rw [graphBall_succ_eq_union, card_union_of_disjoint (disjoint_shell G x r), h₁] at h₂
  cases d with
  | zero =>
    have hz : IntegerLattice.sphere 0 (r + 1) = ∅ := by
      ext z
      simp [mem_sphere, IntegerLattice.length]
    simpa [hz] using h₂
  | succ d =>
    rw [Nat.delannoy_succ_succ] at h₂
    rw [card_sphere_succ]
    omega

/-- Exact radial sum on a finite annulus. No connectedness is assumed. -/
theorem sum_graphAnnulus (G : SimpleGraph V) (x : V) (F : ℕ∞ → ℝ) (l n : ℕ) :
    ∑ y ∈ graphBall G x (n + l) \ graphBall G x l, F (G.edist x y) =
      ∑ i ∈ range n, ((univ.filter fun y ↦ G.edist x y = ↑(i + (l + 1))).card : ℝ) *
        F ↑(i + (l + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, graphBall_succ_eq_union, union_sdiff_distrib, sum_range_succ]
    have hd := disjoint_shell G x (n + l)
    have hl : graphBall G x l ⊆ graphBall G x (n + l) :=
      graphBall_mono G x (by omega)
    rw [sdiff_eq_self_of_disjoint (hd.symm.mono_right hl),
      sum_union (hd.mono_left sdiff_subset), ih, ← Nat.add_assoc]
    congr 1
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy ↦ congrArg F (mem_filter.mp hy).2

/-- Upper comparison on any finite graph dominated by the lattice spheres. -/
theorem sum_exterior_le_exteriorMass (hF : ∀ r, 0 ≤ F r) (htop : F ⊤ = 0)
    (hcard : ∀ r : ℕ, (univ.filter fun y ↦ G.edist x y = r).card ≤
      (IntegerLattice.sphere d r).card)
    (hs : Summable (shellWeight d (fun r ↦ F ↑r))) (l : ℕ) :
    ∑ y ∈ (graphBall G x l)ᶜ, F (G.edist x y) ≤ exteriorMass d (fun r ↦ F ↑r) l := by
  let n := univ.sup (G.dist x)
  calc
    _ = ∑ y ∈ graphBall G x (n + l) \ graphBall G x l, F (G.edist x y) := by
      symm
      refine sum_subset (fun y hy ↦ mem_compl.mpr (mem_sdiff.mp hy).2) fun y hy hy' ↦ ?_
      have h : y ∉ graphBall G x (n + l) :=
        fun h ↦ hy' (mem_sdiff.mpr ⟨h, mem_compl.mp hy⟩)
      rw [graphBall_eq_componentFinset G x (Nat.le_add_right n l), mem_componentFinset] at h
      rw [not_ne_iff.mp (mt SimpleGraph.reachable_of_edist_ne_top h), htop]
    _ ≤ ∑ i ∈ range n, shellWeight d (fun r ↦ F ↑r) (i + (l + 1)) := by
      rw [sum_graphAnnulus]
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hcard _)) (hF _)
    _ ≤ _ := ((summable_nat_add_iff (l + 1)).mpr hs).sum_le_tsum _
      fun _ _ ↦ shellWeight_nonneg (fun r ↦ hF r) _ _

/-- Lower comparison needs exact spheres only up to the truncation radius. -/
theorem sum_shellWeight_le_exterior (hF : ∀ r, 0 ≤ F r) (l n : ℕ)
    (hcard : ∀ r ≤ n + l, (graphBall G x r).card = Nat.delannoy d r) :
    ∑ i ∈ range n, shellWeight d (fun r ↦ F ↑r) (i + (l + 1)) ≤
      ∑ y ∈ (graphBall G x l)ᶜ, F (G.edist x y) := by
  calc
    _ = ∑ y ∈ graphBall G x (n + l) \ graphBall G x l, F (G.edist x y) := by
      rw [sum_graphAnnulus]
      refine sum_congr rfl fun i hi ↦ ?_
      have hin := mem_range.mp hi
      rw [← Nat.add_assoc, card_sphere_eq_of_card_graphBall
        (hcard _ (by omega)) (hcard _ (by omega))]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ h ↦ mem_compl.mpr (mem_sdiff.mp h).2) fun _ _ _ ↦ hF _

end ManyBody
