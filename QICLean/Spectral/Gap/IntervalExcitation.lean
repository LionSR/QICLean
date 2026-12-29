/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.FiniteRangeKnabe
public import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Spectral.Gap.WeightedPositiveKernel
import QICLean.Algebra.Combinatorics.ZModCyclicSums

/-!
# Projecting an excitation onto a shorter interval

Let `H` be a sum of nearest-neighbor positive contractions on a ring. The part `z` of a
vector `v` orthogonal to the kernel of the sum on an interval satisfies two locality facts.

* Every term inside the interval takes the same value on `z` and `v`.
* Applying the full sum to `z` puts it in the orthogonal complement of the kernel for the
  interval enlarged by one term at either end.

The second assertion concerns one application of the Hamiltonian. It uses commutation at
distance two and holds without a spectral gap or translation symmetry.
-/

@[expose] public section

open scoped InnerProductSpace
open LinearMap Submodule

namespace ProjectionGeometry.IntervalGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {N : ℕ} {h : ZMod N → E →ₗ[ℂ] E}

/-- Real bilinear form associated to a complex linear map. -/
noncomputable def form (p : E →ₗ[ℂ] E) (x y : E) : ℝ := (⟪p x, y⟫_ℂ).re

theorem form_symm {p : E →ₗ[ℂ] E} (hp : p.IsSymmetric) (x y : E) :
    form p x y = form p y x := by
  rw [form, hp x y]
  exact inner_re_symm (𝕜 := ℂ) _ _

theorem form_add (p q : E →ₗ[ℂ] E) (x y : E) :
    form (p + q) x y = form p x y + form q x y := by
  simp only [form, LinearMap.add_apply, inner_add_left, Complex.add_re]

/-- Positive contractions whose only possible noncommuting pairs are cyclic neighbors. -/
structure IsChain (h : ZMod N → E →ₗ[ℂ] E) : Prop where
  positive : ∀ i, (h i).IsPositive
  bounded : ∀ i v, form (h i) v v ≤ ‖v‖ ^ 2
  commute : ∀ (d : ℕ), 2 ≤ d → d + 2 ≤ N → ∀ i : ZMod N, Commute (h i) (h (i + d))

/-- Restrict the sum to the interval `[s,s+n)` on the ring. -/
theorem window_range (h : ZMod N → E →ₗ[ℂ] E) (n : ℕ) (s : ZMod N) :
    cyclicWindowSum h n s = ∑ j ∈ Finset.range n, h (s + j) :=
  Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ h (s + (j : ZMod N))) n

theorem window_add (h : ZMod N → E →ₗ[ℂ] E) (n r : ℕ) (s : ZMod N) :
    cyclicWindowSum h (n + r) s = cyclicWindowSum h n s + cyclicWindowSum h r (s + n) := by
  simp only [window_range, Finset.sum_range_add, Nat.cast_add, add_assoc]

theorem window_one (h : ZMod N → E →ₗ[ℂ] E) (s : ZMod N) :
    cyclicWindowSum h 1 s = h s := by simp [window_range]

theorem window_enlarge (h : ZMod N → E →ₗ[ℂ] E) (n : ℕ) (s : ZMod N) :
    cyclicWindowSum h (n + 2) s =
      h s + cyclicWindowSum h n (s + 1) + h (s + 1 + n) := by
  rw [show n + 2 = 1 + (n + 1) by omega, window_add, window_one, Nat.cast_one,
    window_add, window_one, add_assoc (h s)]

theorem window_full [NeZero N] (h : ZMod N → E →ₗ[ℂ] E) (s : ZMod N) :
    cyclicWindowSum h N s = ∑ i, h i := by
  rw [cyclicWindowSum, ← ZModCyclicSums.sum_comp_addRight h s,
    ← Equiv.sum_comp (ZMod.finEquiv N).toEquiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change h (s + (i.val : ZMod N)) = h ((ZMod.finEquiv N) i + s)
  have hv : (ZMod.finEquiv N i).val = i.val := by
    cases N
    · exact (NeZero.ne 0 rfl).elim
    · rfl
  rw [add_comm, ← hv, ZMod.natCast_zmod_val]

namespace IsChain

variable (hc : IsChain h)
include hc

theorem window_pos (n : ℕ) (s : ZMod N) : (cyclicWindowSum h n s).IsPositive :=
  LinearMap.isPositive_sum _ fun _ _ ↦ hc.positive _

theorem sum_pos [NeZero N] : (∑ i, h i).IsPositive :=
  LinearMap.isPositive_sum _ fun i _ ↦ hc.positive i

theorem window_le_sum [NeZero N] {n : ℕ} (hn : n ≤ N) (s : ZMod N) (v : E) :
    form (cyclicWindowSum h n s) v v ≤ form (∑ i, h i) v v := by
  have he := window_add h n (N - n) s
  rw [Nat.add_sub_of_le hn, window_full] at he
  rw [he, form_add]
  exact le_add_of_nonneg_right ((hc.window_pos _ _).re_inner_nonneg_left v)

theorem mem_ker_window {x : E} {n : ℕ} {s : ZMod N} :
    x ∈ ker (cyclicWindowSum h n s) ↔ ∀ j : ℕ, j < n → h (s + j) x = 0 := by
  rw [mem_ker, cyclicWindowSum, WeightedPositiveKernel.apply_sum_eq_zero_iff
    (fun _ ↦ hc.positive _)]
  exact ⟨fun hx j hj ↦ hx ⟨j, hj⟩, fun hx j ↦ hx j.val j.isLt⟩

theorem ker_mono {n r : ℕ} {s : ZMod N} (h₀ : n ≤ r) :
    ker (cyclicWindowSum h r s) ≤ ker (cyclicWindowSum h n s) := by
  intro x hx
  exact hc.mem_ker_window.mpr fun j hj ↦ hc.mem_ker_window.mp hx j (hj.trans_le h₀)

theorem ker_tail (n : ℕ) (s : ZMod N) :
    ker (cyclicWindowSum h (n + 1) s) ≤ ker (cyclicWindowSum h n (s + 1)) := by
  intro x hx
  refine hc.mem_ker_window.mpr fun j hj ↦ ?_
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
    hc.mem_ker_window.mp hx (1 + j) (by omega)

/-- Offsets in the linear order on a cut of the ring. -/
theorem commute_offsets (s : ZMod N) {i j : ℕ} (hij : i + 2 ≤ j) (hji : j + 2 ≤ N + i) :
    Commute (h (s + i)) (h (s + j)) := by
  have hcomm := hc.commute (j - i) (by omega) (by omega) (s + i)
  rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega : i ≤ j)] at hcomm
  exact hcomm

/-- Terms outside an enlarged interval commute with the sum on its interior. -/
theorem commute_exterior (n : ℕ) (s : ZMod N) :
    Commute (cyclicWindowSum h n (s + 1)) (cyclicWindowSum h (N - (n + 2)) (s + (n + 2 : ℕ))) := by
  rw [cyclicWindowSum, cyclicWindowSum]
  refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ ?_
  have hcomm := hc.commute_offsets s (i := 1 + i.val) (j := n + 2 + j.val)
    (by omega) (by omega)
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hcomm

end IsChain

variable [FiniteDimensional ℂ E]

/-- The part of `v` orthogonal to the kernel on the interval starting at `s`. -/
noncomputable def excitation (h : ZMod N → E →ₗ[ℂ] E) (v : E) (n : ℕ) (s : ZMod N) : E :=
  (ker (cyclicWindowSum h n s))ᗮ.starProjection v

theorem excitation_mem (h : ZMod N → E →ₗ[ℂ] E) (v : E) (n : ℕ) (s : ZMod N) :
    excitation h v n s ∈ (ker (cyclicWindowSum h n s))ᗮ := starProjection_apply_mem _ _

theorem sub_excitation_mem (h : ZMod N → E →ₗ[ℂ] E) (v : E) (n : ℕ) (s : ZMod N) :
    v - excitation h v n s ∈ ker (cyclicWindowSum h n s) := by
  simpa only [excitation, orthogonal_orthogonal] using
    (sub_starProjection_mem_orthogonal (K := (ker (cyclicWindowSum h n s))ᗮ) v)

theorem excitation_zero (h : ZMod N → E →ₗ[ℂ] E) (v : E) (s : ZMod N) :
    excitation h v 0 s = 0 := by simp [excitation, cyclicWindowSum]

theorem inner_excitation {h : ZMod N → E →ₗ[ℂ] E} {n : ℕ} {s : ZMod N} {x : E}
    (hx : x ∈ (ker (cyclicWindowSum h n s))ᗮ) (v : E) :
    ⟪x, excitation h v n s⟫_ℂ = ⟪x, v⟫_ℂ := by
  have he := inner_left_of_mem_orthogonal (sub_excitation_mem h v n s) hx
  rw [inner_sub_right, sub_eq_zero] at he
  exact he.symm

theorem form_excitation {h : ZMod N → E →ₗ[ℂ] E} {n : ℕ} {s : ZMod N} {p : E →ₗ[ℂ] E}
    {x : E} (hx : p x ∈ (ker (cyclicWindowSum h n s))ᗮ) (v : E) :
    form p x (excitation h v n s) = form p x v := by rw [form, form, inner_excitation hx]

omit [FiniteDimensional ℂ E] in
theorem map_mem_of_commute {p q : E →ₗ[ℂ] E} (hpq : Commute p q)
    {x : E} (hx : x ∈ (ker p)ᗮ) (hq : q.IsSymmetric) : q x ∈ (ker p)ᗮ := by
  intro y hy
  rw [← hq]
  apply inner_right_of_mem_orthogonal _ hx
  rw [mem_ker, show p (q y) = q (p y) from LinearMap.congr_fun hpq.eq y, mem_ker.mp hy, map_zero]

theorem window_excitation (h : ZMod N → E →ₗ[ℂ] E) (v : E) (n : ℕ) (s : ZMod N) :
    cyclicWindowSum h n s (excitation h v n s) = cyclicWindowSum h n s v := by
  have hx := mem_ker.mp (sub_excitation_mem h v n s)
  rw [map_sub, sub_eq_zero] at hx
  exact hx.symm

theorem window_form_excitation (h : ZMod N → E →ₗ[ℂ] E) (v : E) (n : ℕ) (s : ZMod N)
    (hs : (cyclicWindowSum h n s).IsSymmetric) :
    form (cyclicWindowSum h n s) (excitation h v n s) (excitation h v n s) =
      form (cyclicWindowSum h n s) v v := by
  rw [form, window_excitation, hs, window_excitation, ← hs, form]

namespace IsChain

variable (hc : IsChain h)
include hc

theorem term_excitation (v : E) (s : ZMod N) {n j : ℕ} (hj : j < n) :
    h (s + j) (excitation h v n s) = h (s + j) v := by
  have hx := hc.mem_ker_window.mp (sub_excitation_mem h v n s) j hj
  rw [map_sub, sub_eq_zero] at hx
  exact hx.symm

omit [FiniteDimensional ℂ E] in
/-- One application of the Hamiltonian enlarges an interval by one term at each end. -/
theorem sum_mem_enlargement [NeZero N] {n : ℕ} (hn : n + 2 ≤ N) (s : ZMod N) {x : E}
    (hx : x ∈ (ker (cyclicWindowSum h n (s + 1)))ᗮ) :
    (∑ i, h i) x ∈ (ker (cyclicWindowSum h (n + 2) s))ᗮ := by
  have he := window_add h (n + 2) (N - (n + 2)) s
  rw [Nat.add_sub_of_le hn, window_full] at he
  rw [he, LinearMap.add_apply]
  refine Submodule.add_mem _ ?_ ?_
  · intro y hy
    rw [← (hc.window_pos _ _).isSymmetric, mem_ker.mp hy, inner_zero_left]
  · exact orthogonal_le ((hc.ker_tail (n + 1) s).trans (hc.ker_mono (Nat.le_succ n)))
      (map_mem_of_commute (hc.commute_exterior n s)
        hx (hc.window_pos _ _).isSymmetric)

end IsChain
end ProjectionGeometry.IntervalGap
