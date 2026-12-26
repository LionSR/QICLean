/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Continuity
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Basic

/-!
# Sequential port-SWAP lower bound for gathering and scattering two adjacent blocks

On a one-dimensional physical-port chain `ℤ × Fin W` (`W ≥ 1`), where arbitrary site-preserving
wire permutations cost `0` and each nearest-neighbour port transposition `(p, 0) ↔ (p + 1, 0)`
costs `1`, gathering `2q` physical qudits initially at sites `0, 1, ..., 2q - 1` onto any single
host site `h : ℤ` requires at least `q ^ 2` port swaps (`gather_portSwapCount_ge_sq`), and
gathering them onto any single host site `h` and scattering them back onto `{0, ..., 2q - 1}` (up
to any permutation of the `2q` sites) requires at least `2 * q ^ 2` port swaps
(`gatherScatter_portSwapCount_ge_two_mul_sq`).

This matches the `2 * q ^ 2` port gate count of `exists_unblock_portRing_twoBlock_gate` exactly,
pinpointing the exact off-by-one local fix to the `< 2q²` sequential swap-to-one-site reading of
Piroli, Styliaris and Cirac, arXiv:2103.13367v3, Supplemental Material, `main.tex`, line 289
(see `docs/paper-gaps/psc21_local_channel_phase_scope.tex`).
-/

@[expose] public section

namespace QuantumCircuit

/-- One step of a sequential physical-port routing schedule on `ℤ × Fin W`: either a free
site-preserving permutation of wires within each site (cost `0`), or a nearest-neighbour port
transposition swapping `(p, 0)` with `(p + 1, 0)` (cost `1`)
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289; Prop. 2, p. 8). -/
inductive PortSwapStep (W : ℕ) [NeZero W] where
  /-- An arbitrary site-preserving permutation of wires (cost `0`). -/
  | onsite (σ : Equiv.Perm (ℤ × Fin W)) (h : ∀ p, (σ p).1 = p.1)
  /-- A nearest-neighbour physical-port transposition between sites `p` and `p + 1` (cost `1`). -/
  | portSwap (p : ℤ)

variable {W : ℕ} [NeZero W]

/-- The wire permutation realised by a single `PortSwapStep`. -/
def PortSwapStep.perm : PortSwapStep W → Equiv.Perm (ℤ × Fin W)
  | .onsite σ _ => σ
  | .portSwap p => Equiv.swap (p, 0) (p + 1, 0)

/-- The port-gate cost of a single `PortSwapStep`: `0` for onsite operations, `1` for a port
transposition. -/
def PortSwapStep.cost : PortSwapStep W → ℕ
  | .onsite _ _ => 0
  | .portSwap _ => 1

/-- The composite wire permutation of a sequence of `PortSwapStep`s, applied from head to tail. -/
def portSwapPerm (steps : List (PortSwapStep W)) : Equiv.Perm (ℤ × Fin W) :=
  (steps.map PortSwapStep.perm).reverse.prod

/-- Total number of nearest-neighbour port transpositions in a sequence of `PortSwapStep`s. -/
def portSwapCount (steps : List (PortSwapStep W)) : ℕ :=
  (steps.map PortSwapStep.cost).sum

/-- Total `ℓ¹` site-distance potential of `2 * q` tracked qudits relative to a host site `h : ℤ`. -/
def sitePotential {q W : ℕ} (h : ℤ) (loc : Fin (2 * q) → ℤ × Fin W) : ℕ :=
  ∑ i : Fin (2 * q), ((loc i).1 - h).natAbs

private theorem sum_range_odd_desc : ∀ q : ℕ, ∑ i ∈ Finset.range q, (2 * (q - 1 - i) + 1) = q ^ 2
  | 0 => rfl
  | q + 1 => by
    rw [Finset.sum_range_succ']
    have ih := sum_range_odd_desc q
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    rw [Finset.sum_congr rfl fun x _ ↦ show 2 * (q - (x + 1)) + 1 = 2 * (q - 1 - x) + 1 by omega,
      ih]
    ring

/-- **Initial potential lower bound.** For any host site `h : ℤ`, `2 * q` qudits initially located
at consecutive sites `0, 1, ..., 2 * q - 1` have total `ℓ¹` distance at least `q ^ 2` from `h`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem sq_le_initial_sitePotential {W : ℕ} (q : ℕ) (h : ℤ) (loc : Fin (2 * q) → ℤ × Fin W)
    (hloc : ∀ i : Fin (2 * q), (loc i).1 = (i.val : ℤ)) : q ^ 2 ≤ sitePotential h loc := by
  let e : Fin q ⊕ Fin q ≃ Fin (2 * q) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun i ↦ ⟨2 * q - 1 - i.val, by omega⟩)
      invFun := fun k ↦ if hk : k.val < q then .inl ⟨k.val, hk⟩
          else .inr ⟨2 * q - 1 - k.val, by omega⟩
      left_inv := fun x ↦ by
        cases x with
        | inl i => simp [i.isLt]
        | inr i =>
          have hn : ¬(2 * q - 1 - i.val < q) := by omega
          simp only [Sum.elim_inr, hn, ↓reduceDIte, Sum.inr.injEq]; ext; dsimp; omega
      right_inv := fun k ↦ by
        by_cases hk : k.val < q
        · simp [hk]
        · simp only [hk, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega }
  rw [sitePotential, ← e.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  calc q ^ 2 = ∑ i ∈ Finset.range q, (2 * (q - 1 - i) + 1) := (sum_range_odd_desc q).symm
    _ = ∑ i : Fin q, (2 * (q - 1 - i.val) + 1) := (Fin.sum_univ_eq_sum_range _ q).symm
    _ ≤ ∑ i : Fin q, (((loc (e (.inl i))).1 - h).natAbs + ((loc (e (.inr i))).1 - h).natAbs) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hloc, hloc]
      change 2 * (q - 1 - i.val) + 1 ≤ ((i.val : ℤ) - h).natAbs +
          ((↑(2 * q - 1 - i.val) : ℤ) - h).natAbs
      have hi : i.val < q := i.isLt
      omega

/-- **One-step potential bound.** For any injective configuration `loc` of `2 * q` tracked qudits,
a single `PortSwapStep` changes `sitePotential h` by at most `s.cost` in either direction: onsite
permutations leave `sitePotential h` unchanged, and a port swap changes it by at most `1` (by `0`
if both ports carry tracked qudits)
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem sitePotential_step_le {q : ℕ} (s : PortSwapStep W) (h : ℤ)
    {loc : Fin (2 * q) → ℤ × Fin W} (hinj : Function.Injective loc) :
    sitePotential h loc ≤ sitePotential h (s.perm ∘ loc) + s.cost ∧
    sitePotential h (s.perm ∘ loc) ≤ sitePotential h loc + s.cost := by
  cases s with
  | onsite σ hσ =>
    have heq : sitePotential h (σ ∘ loc) = sitePotential h loc :=
      Finset.sum_congr rfl fun i _ ↦ by simp [hσ]
    simp [PortSwapStep.perm, PortSwapStep.cost, heq]
  | portSwap p =>
    simp only [PortSwapStep.perm, PortSwapStep.cost]
    set f : Fin (2 * q) → ℕ := fun i ↦ ((loc i).1 - h).natAbs
    set g : Fin (2 * q) → ℕ :=
      fun i ↦ ((Equiv.swap (p, (0 : Fin W)) (p + 1, 0) (loc i)).1 - h).natAbs
    have hfix (i : Fin (2 * q)) (h1 : loc i ≠ (p, 0)) (h2 : loc i ≠ (p + 1, 0)) : g i = f i := by
      simp [f, g, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have habs (a : ℤ) : (a - h).natAbs ≤ (a + 1 - h).natAbs + 1 ∧
        (a + 1 - h).natAbs ≤ (a - h).natAbs + 1 := by omega
    by_cases h1 : ∃ i₁, loc i₁ = (p, 0)
    · obtain ⟨i₁, hi₁⟩ := h1
      by_cases h2 : ∃ i₂, loc i₂ = (p + 1, 0)
      · obtain ⟨i₂, hi₂⟩ := h2
        have hperm : ∀ i, g i = f (Equiv.swap i₁ i₂ i) := fun i ↦ by
          by_cases he1 : i = i₁
          · subst he1; simp [f, g, hi₁, hi₂]
          · by_cases he2 : i = i₂
            · subst he2; simp [f, g, hi₁, hi₂]
            · rw [Equiv.swap_apply_of_ne_of_ne he1 he2]
              exact hfix i (fun hc ↦ he1 (hinj (hc.trans hi₁.symm)))
                (fun hc ↦ he2 (hinj (hc.trans hi₂.symm)))
        have hsum : ∑ i, g i = ∑ i, f i := by
          simp_rw [hperm]; exact Equiv.sum_comp (Equiv.swap i₁ i₂) f
        change ∑ i, f i ≤ (∑ i, g i) + 1 ∧ ∑ i, g i ≤ (∑ i, f i) + 1
        omega
      · push Not at h2
        have hrest : ∑ i ∈ Finset.univ.erase i₁, g i = ∑ i ∈ Finset.univ.erase i₁, f i :=
          Finset.sum_congr rfl fun i hi ↦
            hfix i (fun hc ↦ (Finset.mem_erase.mp hi).1 (hinj (hc.trans hi₁.symm))) (h2 i)
        have hsf := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₁)).symm
        have hsg := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₁)).symm
        have hdiff : f i₁ ≤ g i₁ + 1 ∧ g i₁ ≤ f i₁ + 1 := by
          have : f i₁ = (p - h).natAbs ∧ g i₁ = (p + 1 - h).natAbs := by simp [f, g, hi₁]
          rw [this.1, this.2]; exact habs p
        change ∑ i, f i ≤ (∑ i, g i) + 1 ∧ ∑ i, g i ≤ (∑ i, f i) + 1
        omega
    · push Not at h1
      by_cases h2 : ∃ i₂, loc i₂ = (p + 1, 0)
      · obtain ⟨i₂, hi₂⟩ := h2
        have hrest : ∑ i ∈ Finset.univ.erase i₂, g i = ∑ i ∈ Finset.univ.erase i₂, f i :=
          Finset.sum_congr rfl fun i hi ↦
            hfix i (h1 i) (fun hc ↦ (Finset.mem_erase.mp hi).1 (hinj (hc.trans hi₂.symm)))
        have hsf := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₂)).symm
        have hsg := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₂)).symm
        have hdiff : f i₂ ≤ g i₂ + 1 ∧ g i₂ ≤ f i₂ + 1 := by
          have : f i₂ = (p + 1 - h).natAbs ∧ g i₂ = (p - h).natAbs := by simp [f, g, hi₂]
          rw [this.1, this.2]; exact ⟨(habs p).2, (habs p).1⟩
        change ∑ i, f i ≤ (∑ i, g i) + 1 ∧ ∑ i, g i ≤ (∑ i, f i) + 1
        omega
      · push Not at h2
        have hsum : ∑ i, g i = ∑ i, f i := Finset.sum_congr rfl fun i _ ↦ hfix i (h1 i) (h2 i)
        change ∑ i, f i ≤ (∑ i, g i) + 1 ∧ ∑ i, g i ≤ (∑ i, f i) + 1
        omega

private theorem sitePotential_portSwapPerm_le {q : ℕ} (steps : List (PortSwapStep W)) (h : ℤ) :
    ∀ {loc : Fin (2 * q) → ℤ × Fin W}, Function.Injective loc →
      sitePotential h loc ≤ sitePotential h (portSwapPerm steps ∘ loc) + portSwapCount steps ∧
      sitePotential h (portSwapPerm steps ∘ loc) ≤ sitePotential h loc + portSwapCount steps := by
  induction steps with
  | nil => intro loc _; simp [portSwapPerm, portSwapCount]
  | cons s rest ih =>
    intro loc hinj
    have hcomp : portSwapPerm (s :: rest) ∘ loc = portSwapPerm rest ∘ (s.perm ∘ loc) := by
      funext i
      simp [portSwapPerm, List.map_cons, List.reverse_cons, List.prod_append]
    have hstep := sitePotential_step_le s h hinj
    have hrest := ih (s.perm.injective.comp hinj)
    rw [hcomp, show portSwapCount (s :: rest) = s.cost + portSwapCount rest from rfl]
    omega

/-- **Sequential gather lower bound.** Gathering `2 * q` qudits initially at consecutive sites
`0, 1, ..., 2 * q - 1` onto any single host site `h : ℤ` using nearest-neighbour physical-port
swaps and arbitrary free onsite wire permutations requires at least `q ^ 2` port swaps
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem gather_portSwapCount_ge_sq {q : ℕ} (h : ℤ) (loc : Fin (2 * q) → ℤ × Fin W)
    (hloc : ∀ i : Fin (2 * q), (loc i).1 = (i.val : ℤ)) (steps : List (PortSwapStep W))
    (hgather : ∀ i : Fin (2 * q), (portSwapPerm steps (loc i)).1 = h) :
    q ^ 2 ≤ portSwapCount steps := by
  have hinj : Function.Injective loc := fun i j heq ↦
    Fin.ext <| Int.ofNat.inj <| (hloc i).symm.trans ((congrArg Prod.fst heq).trans (hloc j))
  have h0 : sitePotential h (portSwapPerm steps ∘ loc) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hgather i]
  have h1 := sq_le_initial_sitePotential q h loc hloc
  have h2 := (sitePotential_portSwapPerm_le steps h hinj).1
  omega

/-- **Sequential gather-and-scatter lower bound (`≥ 2 * q ^ 2`).** Gathering `2 * q` qudits
initially at consecutive sites `0, 1, ..., 2 * q - 1` onto any single host site `h : ℤ` and
scattering them back onto `{0, ..., 2 * q - 1}` (up to any permutation `π` of those `2 * q` sites)
requires at least `2 * q ^ 2` nearest-neighbour physical-port swaps, tightly matching the
`2 * q ^ 2` port gate count of `exists_unblock_portRing_twoBlock_gate`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem gatherScatter_portSwapCount_ge_two_mul_sq {q : ℕ} (h : ℤ) (loc : Fin (2 * q) → ℤ × Fin W)
    (hloc : ∀ i : Fin (2 * q), (loc i).1 = (i.val : ℤ)) (gather scatter : List (PortSwapStep W))
    (hgather : ∀ i : Fin (2 * q), (portSwapPerm gather (loc i)).1 = h)
    (hscatter : ∃ π : Equiv.Perm (Fin (2 * q)),
      ∀ i : Fin (2 * q), (portSwapPerm scatter (portSwapPerm gather (loc i))).1 = ((π i).val : ℤ)) :
    2 * q ^ 2 ≤ portSwapCount gather + portSwapCount scatter := by
  have hgat := gather_portSwapCount_ge_sq h loc hloc gather hgather
  have hinj : Function.Injective loc := fun i j heq ↦
    Fin.ext <| Int.ofNat.inj <| (hloc i).symm.trans ((congrArg Prod.fst heq).trans (hloc j))
  have hinj₁ : Function.Injective (portSwapPerm gather ∘ loc) :=
    (portSwapPerm gather).injective.comp hinj
  have h0 : sitePotential h (portSwapPerm gather ∘ loc) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hgather i]
  obtain ⟨π, hπ⟩ := hscatter
  have hsc_pot : q ^ 2 ≤ sitePotential h (portSwapPerm scatter ∘ (portSwapPerm gather ∘ loc)) := by
    have hperm : sitePotential h (portSwapPerm scatter ∘ (portSwapPerm gather ∘ loc)) =
        sitePotential h ((portSwapPerm scatter ∘ (portSwapPerm gather ∘ loc)) ∘ π.symm) :=
      (Equiv.sum_comp π.symm _).symm
    rw [hperm]
    exact sq_le_initial_sitePotential q h _ fun i ↦ by
      change (portSwapPerm scatter (portSwapPerm gather (loc (π.symm i)))).1 = _
      rw [hπ (π.symm i), Equiv.apply_symm_apply]
  have hsc := (sitePotential_portSwapPerm_le scatter h hinj₁).2
  omega

end QuantumCircuit
