/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Data.Nat.Bitwise

/-!
# Counting identities for subsets of the cube

Subsets of the eight vertices `j = j₀ + 2 j₁ + 4 j₂` of the cube `{0,1}³` are encoded by the
natural numbers `m < 256` whose binary digits mark their elements. Four vertices form a plane if
their bitwise sum vanishes; a set of vertices is independent if it lies in a set of four vertices
that is not a plane.

For a subset `m` let `excess m` be `1`, `6` or `21` if `m` has six, seven or eight elements and `0`
otherwise. This file verifies two finite facts, by evaluation in the kernel.

* `CubeCertificate.balance` is an inclusion–exclusion identity: the indicator of the empty set is a
  signed sum over the independent sets `K ⊆ m`, plus the number of planes contained in `m`, minus
  the number of pairs of a plane in `m` and a further vertex of `m`, plus `excess m`.
* `CubeCertificate.excess_bound`: for each of thirty orderings of the vertices, `excess m` is
  at most a signed count of the four-element sets contained in `m` that are obtained greedily from
  the ordering with at most two vertices deleted, with equality if `m` contains, with any three
  vertices of a plane, the vertex of that plane that is largest in the ordering.

They are the combinatorial part of the bound on the stabilizer purity for Schmidt spectra with
steps at the ranks `2^n - 2^k`.
-/

@[expose] public section

namespace CubeCertificate

/-- The set `K` is contained in the set `m`. -/
def has (m K : ℕ) : Bool := Nat.beq (Nat.land m K) K

/-- The number of sets in a list that are contained in `m`. -/
def count (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | K :: r => bif has m K then Nat.succ (count m r) else count m r

/-- The number of elements of `m`. -/
def card (m : ℕ) : ℕ := count m [1, 2, 4, 8, 16, 32, 64, 128]

/-- The value `∑ (-1)^{|K|}` over the sets `K ⊆ m` with at least six elements. -/
def excess (m : ℕ) : ℕ :=
  match card m with
  | 6 => 1
  | 7 => 6
  | 8 => 21
  | _ => 0

/-! ### Greedy sets -/

/-- The first element of a list different from `e`, as a set. -/
def firstNe (e : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: r => bif Nat.beq d e then firstNe e r else Nat.pow 2 d

/-- The first three elements of a list with the first further one outside their plane. -/
def greedy : List ℕ → ℕ
  | a :: b :: c :: r =>
    Nat.pow 2 a + Nat.pow 2 b + Nat.pow 2 c + firstNe (Nat.xor (Nat.xor a b) c) r
  | _ => 0

/-- The lists obtained by deleting one element. -/
def deleteOne : List ℕ → List (List ℕ)
  | [] => []
  | a :: r => r :: (deleteOne r).map (a :: ·)

/-- The lists obtained by deleting two elements. -/
def deleteTwo : List ℕ → List (List ℕ)
  | [] => []
  | a :: r => deleteOne r ++ (deleteTwo r).map (a :: ·)

/-- The greedy sets counted with a positive sign. -/
def greedyPos (ρ : List ℕ) : List ℕ := greedy ρ :: (deleteTwo ρ).map greedy

/-- The greedy sets counted with a negative sign. -/
def greedyNeg (ρ : List ℕ) : List ℕ := (deleteOne ρ).map greedy

/-! ### Sets closed under the largest element of a plane -/

/-- The planes through `a`, `b` and a later vertex `c` whose fourth vertex is later than `c`, as the
pairs of the set `{a, b, c}` and the fourth vertex. -/
def planesThrough₂ (a b : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | c :: r =>
    (bif r.any (Nat.beq (Nat.xor (Nat.xor a b) c)) then
      [(Nat.pow 2 a + Nat.pow 2 b + Nat.pow 2 c, Nat.pow 2 (Nat.xor (Nat.xor a b) c))] else []) ++
      planesThrough₂ a b r

/-- The planes whose first vertex in the ordering is `a`. -/
def planesThrough (a : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | b :: r => planesThrough₂ a b r ++ planesThrough a r

/-- The planes, as pairs of their first three vertices and the last one in the ordering. -/
def orderedPlanes : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: r => planesThrough a r ++ orderedPlanes r

/-- The set `m` contains the second member of a pair if it contains the first one. -/
def closed (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | q :: r => (bif has m q.1 then has m q.2 else true) && closed m r

/-! ### The bound on the excess -/

/-- The orderings of the vertices that begin with `0, 1, 2`, in which `4` comes before `5, 6, 7`. -/
def orders : List (List ℕ) :=
  [[5, 6, 7], [5, 7, 6], [6, 5, 7], [6, 7, 5], [7, 5, 6], [7, 6, 5]].flatMap fun p ↦
    [0, 1, 2, 3, 4].map fun i ↦ [0, 1, 2] ++ (4 :: p).insertIdx i 3

/-- The bound on the excess of `m`, with equality for closed sets. -/
def checkExcess (P N : List ℕ) (Q : List (ℕ × ℕ)) (m : ℕ) : Bool :=
  Nat.ble (excess m + count m N) (count m P) &&
    (bif closed m Q then Nat.beq (excess m + count m N) (count m P) else true)

/-- A Boolean statement holds for all numbers below a bound. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m + 1 => f m && allBelow f m

theorem of_allBelow {f : ℕ → Bool} {N : ℕ} (h : allBelow f N = true) {m : ℕ} (hm : m < N) :
    f m = true := by
  induction N with
  | zero => exact absurd hm (Nat.not_lt_zero m)
  | succ N ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h' | rfl
    · exact ih h.2 h'
    · exact h.1

private theorem checkExcess_orders : (orders.all fun ρ ↦
    allBelow (checkExcess (greedyPos ρ) (greedyNeg ρ) (orderedPlanes ρ)) 256) = true := by
  decide +kernel

/-- **The bound on the excess**, with equality for closed sets. -/
theorem excess_bound {ρ : List ℕ} (hρ : ρ ∈ orders) {m : ℕ} (hm : m < 256) :
    excess m + count m (greedyNeg ρ) ≤ count m (greedyPos ρ) ∧
      (closed m (orderedPlanes ρ) = true →
        excess m + count m (greedyNeg ρ) = count m (greedyPos ρ)) := by
  have h := of_allBelow (List.all_eq_true.mp checkExcess_orders ρ hρ) hm
  rw [checkExcess, Bool.and_eq_true] at h
  refine ⟨Nat.le_of_ble_eq_true h.1, fun hc ↦ ?_⟩
  have h2 := h.2
  rw [hc, Bool.cond_true] at h2
  exact Nat.eq_of_beq_eq_true h2

/-! ### Inclusion–exclusion -/

/-- The fourteen planes, each given by three vertices, its fourth vertex and the four vertices
outside it. -/
def planes : List (Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(0, 1, 2, 3, 4, 5, 6, 7), (4, 5, 6, 7, 0, 1, 2, 3), (0, 1, 4, 5, 2, 3, 6, 7),
    (2, 3, 6, 7, 0, 1, 4, 5), (0, 1, 6, 7, 2, 3, 4, 5), (2, 3, 4, 5, 0, 1, 6, 7),
    (0, 2, 4, 6, 1, 3, 5, 7), (1, 3, 5, 7, 0, 2, 4, 6), (0, 2, 5, 7, 1, 3, 4, 6),
    (1, 3, 4, 6, 0, 2, 5, 7), (0, 3, 4, 7, 1, 2, 5, 6), (1, 2, 5, 6, 0, 3, 4, 7),
    (0, 3, 5, 6, 1, 2, 4, 7), (1, 2, 4, 7, 0, 3, 5, 6)]

/-- The set of the first four vertices of a plane datum. -/
def planeSet : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → ℕ
  | (a, b, c, e, _, _, _, _) => 2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ e.val

/-- The four sets consisting of a plane and one more vertex. -/
def planeAddVertex : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → List ℕ
  | (a, b, c, e, f, g, h, i) =>
    let P := 2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ e.val
    [P + 2 ^ f.val, P + 2 ^ g.val, P + 2 ^ h.val, P + 2 ^ i.val]

/-- The planes as sets. -/
def planeSets : List ℕ := planes.map planeSet

/-- The sets of a plane and one more vertex. -/
def planeVertexSets : List ℕ := planes.flatMap planeAddVertex

/-- The sets of four vertices that are not planes. -/
def frameSets : List ℕ :=
  (List.range 256).filter fun m ↦ Nat.beq (card m) 4 && !planeSets.any (Nat.beq m)

/-- The independent sets with an even number of elements. -/
def evenSets : List ℕ :=
  ((List.range 256).filter fun m ↦ Nat.beq (card m) 0 || Nat.beq (card m) 2) ++ frameSets

/-- The independent sets with an odd number of elements. -/
def oddSets : List ℕ := (List.range 256).filter fun m ↦ Nat.beq (card m) 1 || Nat.beq (card m) 3

private theorem check_balance : allBelow (fun m ↦ Nat.beq
    ((bif Nat.beq m 0 then 1 else 0) + count m oddSets + count m planeVertexSets)
    (count m evenSets + count m planeSets + excess m)) 256 = true := by
  decide +kernel

/-- **Inclusion–exclusion** for the indicator of the empty set. -/
theorem balance {m : ℕ} (hm : m < 256) :
    (if m = 0 then 1 else 0) + count m oddSets + count m planeVertexSets =
      count m evenSets + count m planeSets + excess m := by
  have h := Nat.eq_of_beq_eq_true (of_allBelow check_balance hm)
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · exact h
  · have : Nat.beq m 0 = false := by
      rw [Bool.eq_false_iff]; exact fun hc ↦ Nat.ne_of_gt h0 (Nat.eq_of_beq_eq_true hc)
    rw [this, Bool.cond_false] at h
    rw [ite_eq_right (Nat.ne_of_gt h0), h]

/-! ### Membership in the lists -/

theorem has_iff {m K : ℕ} : has m K = true ↔ ∀ i, K.testBit i = true → m.testBit i = true := by
  constructor
  · intro h i hi
    have := congrArg (Nat.testBit · i) (Nat.eq_of_beq_eq_true h)
    change (Nat.land m K).testBit i = K.testBit i at this
    rw [show Nat.land m K = m &&& K from rfl, Nat.testBit_and, hi, Bool.and_true] at this
    exact this
  · intro h
    have : m &&& K = K := by
      refine Nat.eq_of_testBit_eq fun i ↦ ?_
      rw [Nat.testBit_and]
      cases hK : K.testBit i with
      | false => rw [Bool.and_false]
      | true => rw [h i hK, Bool.and_true]
    rw [has, show Nat.land m K = m &&& K from rfl, this]
    exact Nat.beq_refl K

theorem mem_planesThrough₂ {a b : ℕ} {q : ℕ × ℕ} : ∀ {r : List ℕ}, q ∈ planesThrough₂ a b r →
    ∃ c e, [c, e].Sublist r ∧ e = a ^^^ b ^^^ c ∧ q = (2 ^ a + 2 ^ b + 2 ^ c, 2 ^ e)
  | [], h => absurd h (List.not_mem_nil)
  | c :: r, h => by
    rw [planesThrough₂, List.mem_append] at h
    rcases h with h | h
    · cases hc : r.any (Nat.beq (Nat.xor (Nat.xor a b) c)) with
      | false => rw [hc, Bool.cond_false] at h; exact absurd h (List.not_mem_nil)
      | true =>
        rw [hc, Bool.cond_true, List.mem_singleton] at h
        obtain ⟨e, he, hee⟩ := List.any_eq_true.mp hc
        have hee' := Nat.eq_of_beq_eq_true hee
        refine ⟨c, e, List.Sublist.cons_cons c (List.singleton_sublist.mpr he), hee'.symm, ?_⟩
        rw [h, ← hee']
        rfl
    · obtain ⟨c', e, hs, h1, h2⟩ := mem_planesThrough₂ h
      exact ⟨c', e, hs.cons c, h1, h2⟩

theorem mem_planesThrough {a : ℕ} {q : ℕ × ℕ} : ∀ {r : List ℕ}, q ∈ planesThrough a r →
    ∃ b c e, [b, c, e].Sublist r ∧ e = a ^^^ b ^^^ c ∧ q = (2 ^ a + 2 ^ b + 2 ^ c, 2 ^ e)
  | [], h => absurd h (List.not_mem_nil)
  | b :: r, h => by
    rw [planesThrough, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨c, e, hs, h1, h2⟩ := mem_planesThrough₂ h
      exact ⟨b, c, e, hs.cons_cons b, h1, h2⟩
    · obtain ⟨b', c, e, hs, h1, h2⟩ := mem_planesThrough h
      exact ⟨b', c, e, hs.cons b, h1, h2⟩

/-- An ordered plane consists of four vertices `a, b, c, e` in the given order with
`e = a ^^^ b ^^^ c`. -/
theorem mem_orderedPlanes {q : ℕ × ℕ} : ∀ {r : List ℕ}, q ∈ orderedPlanes r →
    ∃ a b c e, [a, b, c, e].Sublist r ∧ e = a ^^^ b ^^^ c ∧ q = (2 ^ a + 2 ^ b + 2 ^ c, 2 ^ e)
  | [], h => absurd h (List.not_mem_nil)
  | a :: r, h => by
    rw [orderedPlanes, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨b, c, e, hs, h1, h2⟩ := mem_planesThrough h
      exact ⟨a, b, c, e, hs.cons_cons a, h1, h2⟩
    · obtain ⟨a', b, c, e, hs, h1, h2⟩ := mem_orderedPlanes h
      exact ⟨a', b, c, e, hs.cons a, h1, h2⟩

theorem closed_iff {m : ℕ} : ∀ {Q : List (ℕ × ℕ)},
    closed m Q = true ↔ ∀ q ∈ Q, has m q.1 = true → has m q.2 = true
  | [] => by simp [closed]
  | q :: r => by
    rw [closed, Bool.and_eq_true, closed_iff, List.forall_mem_cons]
    refine and_congr_left fun _ ↦ ?_
    cases has m q.1 <;> simp

private theorem check_greedy : (orders.all fun ρ ↦
    (greedyPos ρ ++ greedyNeg ρ).all fun K ↦ frameSets.any (Nat.beq K)) = true := by
  decide +kernel

private theorem mem_of_any_beq {K : ℕ} {l : List ℕ} (h : l.any (Nat.beq K) = true) : K ∈ l := by
  obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
  rwa [Nat.eq_of_beq_eq_true he]

theorem greedy_mem_frameSets {ρ : List ℕ} (hρ : ρ ∈ orders) {K : ℕ}
    (hK : K ∈ greedyPos ρ ∨ K ∈ greedyNeg ρ) : K ∈ frameSets :=
  mem_of_any_beq (List.all_eq_true.mp (List.all_eq_true.mp check_greedy ρ hρ) K
    (List.mem_append.mpr hK))

private theorem check_independent :
    ((evenSets ++ oddSets).all fun K ↦ frameSets.any fun F ↦ has F K) = true := by
  decide +kernel

theorem exists_frameSet {K : ℕ} (hK : K ∈ evenSets ∨ K ∈ oddSets) :
    ∃ F ∈ frameSets, has F K = true :=
  List.any_eq_true.mp (List.all_eq_true.mp check_independent K (List.mem_append.mpr hK))

theorem mem_frameSets {F : ℕ} (hF : F ∈ frameSets) :
    F < 256 ∧ card F = 4 ∧ F ∉ planeSets := by
  rw [frameSets, List.mem_filter, List.mem_range, Bool.and_eq_true] at hF
  refine ⟨hF.1, Nat.eq_of_beq_eq_true hF.2.1, fun h ↦ ?_⟩
  have := hF.2.2
  rw [List.any_eq_true.mpr ⟨F, h, Nat.beq_refl F⟩] at this
  exact absurd this (by decide)

end CubeCertificate
