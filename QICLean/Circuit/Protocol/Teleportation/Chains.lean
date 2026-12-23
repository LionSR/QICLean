/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Embedding
public import QICLean.Circuit.Geometry.Ring
public import QICLean.Circuit.Protocol.Teleportation.Round
public import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Teleportation chains between distant sites

The tree-RG circuit of arXiv:2307.01696, eq. (16), applies isometries to registers that are far
apart on the chain. The paragraph "Tree-RG circuit with measurements" observes that these
registers "can be teleported at neighboring registers with a constant overhead". This file
provides the chains of hops that do so:

* for any valid lists of hops `there` and `back` and any unitary circuit `u`, the round
  teleporting along `there`, followed by the round applying `u` and teleporting along `back`,
  implements `P_back U P_there` (`QuantumCircuit.TeleportHop.isImplementationOn_round_comp_round`);
* valid lists of hops whose sites lie in pairwise disjoint regions concatenate into a valid list
  whose permutation of sites acts independently on each region
  (`QuantumCircuit.TeleportHop.valid_flatMap`, `QuantumCircuit.TeleportHop.sitePerm_flatMap_apply`,
  `QuantumCircuit.TeleportHop.sitePerm_flatMap_there_eq_symm`,
  `QuantumCircuit.TeleportHop.sitePermOp_flatMap_back_mul_localGates_mul_there`);
* on the ring of `N` sites, the forward chain of `L` hops from `a` to `a + 2L` and the backward
  chain from `a + 2L` to `a`, whose permutations of sites are inverse to each other
  (`QuantumCircuit.TeleportHop.sitePerm_backwardChain`); the forward chain leaves `|0⟩` at the
  sites `a, …, a + 2L - 1` when the sites `a + 1, …, a + 2L` carry `|0⟩`
  (`QuantumCircuit.TeleportHop.isZeroOn_sitePermOp_forwardChain`).

The gates between distant registers and distant sites built from these chains are in
`QICLean.Circuit.Protocol.Teleportation.RegisterGates` and
`QICLean.Circuit.Protocol.Teleportation.LongRangeGates`.

## Main definitions

* `QuantumCircuit.TeleportHop.chainHop`, `QuantumCircuit.TeleportHop.chainHopBack`,
  `QuantumCircuit.TeleportHop.forwardChain`, `QuantumCircuit.TeleportHop.backwardChain`.
* `QuantumCircuit.TeleportHop.After` — the relation between a hop and an earlier one.

## Main results

* `QuantumCircuit.TeleportHop.isImplementationOn_round_comp_round`.
* `QuantumCircuit.TeleportHop.valid_iff_pairwise`.
* `QuantumCircuit.TeleportHop.valid_flatMap`, `QuantumCircuit.TeleportHop.sitePerm_flatMap_apply`,
  `QuantumCircuit.TeleportHop.sitePerm_flatMap_there_eq_symm`,
  `QuantumCircuit.TeleportHop.sitePermOp_flatMap_back_mul_localGates_mul_there` — chains on
  pairwise disjoint sets of sites run in parallel.
* `QuantumCircuit.TeleportHop.sitePerm_forwardChain`,
  `QuantumCircuit.TeleportHop.sitePerm_backwardChain`,
  `QuantumCircuit.TeleportHop.isZeroOn_sitePermOp_forwardChain`.

The declarations restate `TNLean/Circuit/Teleportation/Chains.lean` at commit `414a18fb88`
(Apache-2.0), with `allSites_backwardChain_subset` and the parallel-chain lemmas of
`TNLean/Circuit/Teleportation/LongRangeGates.lean`. The changes: the hops of the chains are hops
on `Geometry.ring N`, the cells `{k, k + 1}`; two rounds in sequence are `Circuit.comp`, and the
statement that every output is a multiple of `P_back U P_there v` is an implementation of the
composed circuit; the permutation matrices are `ManyBody.sitePermOp`.

## References

* arXiv:2307.01696 (Malz, Styliaris, Wei, Cirac), eq. (16) and paragraph "Tree-RG circuit with
  measurements".
-/

@[expose] public section

open Matrix ManyBody

/-- A permutation fixing every point outside `S` maps `S` into `S`. -/
theorem Equiv.Perm.apply_mem_of_forall_notMem {α : Type*} {π : Equiv.Perm α}
    {S : Set α} (hπ : ∀ i ∉ S, π i = i) {i : α} (hi : i ∈ S) : π i ∈ S := by
  by_contra h
  exact h (by rw [π.injective (hπ _ h)]; exact hi)

/-- Conjugating a product by `P` with inverse `Q` conjugates every factor. -/
theorem List.mul_prod_mul_of_mul_eq_one {M : Type*} [Monoid M] {P Q : M}
    (hQP : Q * P = 1) (hPQ : P * Q = 1) (l : List M) :
    P * l.prod * Q = (l.map fun X ↦ P * X * Q).prod := by
  induction l with
  | nil => simpa using hPQ
  | cons X l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    calc P * (X * l.prod) * Q = P * X * (Q * P) * l.prod * Q := by
          rw [hQP, mul_one]; simp only [mul_assoc]
      _ = P * X * Q * (P * l.prod * Q) := by simp only [mul_assoc]

namespace QuantumCircuit

namespace TeleportHop

section General

variable {S : Type} [DecidableEq S] {Γ : Geometry S}

/-- **Gates conjugated by teleportation.** Let `there` and `back` be valid lists of hops and `u`
a unitary circuit. The round teleporting along `there`, followed by the round applying `u` and
teleporting along `back`, implements `P_back U P_there` on the vectors `v` with `|0⟩` at the
sites `e`, `f` of `there` such that `U P_there v` has `|0⟩` at the sites `e`, `f` of `back`. The
rounds have depth at most `2` and `depth u + 2`.

Source: arXiv:2307.01696, paragraph "Tree-RG circuit with measurements". -/
theorem isImplementationOn_round_comp_round [Fintype S] {d : ℕ} [NeZero d]
    {there back : List (TeleportHop Γ)}
    (hthere : Valid there) (hback : Valid back) (u : UnitaryCircuit Γ (Qudits S d)) :
    ((round (UnitaryCircuit.id Γ _) there hthere).comp (round u back hback)).IsImplementationOn
      KrausGate.ev {v | IsZeroOn (pairSites there) v ∧
        IsZeroOn (pairSites back) (u.op *ᵥ (sitePermOp (sitePerm there) *ᵥ v))}
      (sitePermOp (sitePerm back) * u.op * sitePermOp (sitePerm there)) := by
  have h₁ := (isImplementationOn_round (UnitaryCircuit.id Γ (Qudits S d)) hthere).mono
    (E' := {v | IsZeroOn (pairSites there) v ∧
      IsZeroOn (pairSites back) (u.op *ᵥ (sitePermOp (sitePerm there) *ᵥ v))})
    fun v hv ↦ by simpa using hv.1
  have h := h₁.comp (isImplementationOn_round u hback) fun v hv ↦ by simpa using hv.2
  rwa [UnitaryCircuit.op_id, Matrix.mul_one] at h

/-- The hop `h` may follow the earlier hop `h'` in a valid list: the sites `e` and `f` of
`h` are not sites of `h'`, and the site `c` of `h` is not the site `c` or `e` of `h'`. -/
def After (h h' : TeleportHop Γ) : Prop :=
  h.e ∉ h'.sites ∧ h.f ∉ h'.sites ∧ h.c ≠ h'.c ∧ h.c ≠ h'.e

theorem valid_iff_pairwise {hs : List (TeleportHop Γ)} : Valid hs ↔ hs.Pairwise After := by
  induction hs with
  | nil => simp [Valid]
  | cons h hs ih =>
    rw [List.pairwise_cons, ← ih]
    constructor
    · rintro ⟨hv, he, hf, hc⟩
      exact ⟨fun h' hh' ↦ ⟨fun hi ↦ he (mem_allSites.mpr ⟨h', hh', hi⟩),
        fun hi ↦ hf (mem_allSites.mpr ⟨h', hh', hi⟩), (hc h' hh').1, (hc h' hh').2⟩, hv⟩
    · rintro ⟨hR, hv⟩
      refine ⟨hv, fun hi ↦ ?_, fun hi ↦ ?_, fun h' hh' ↦ ⟨(hR h' hh').2.2.1, (hR h' hh').2.2.2⟩⟩
      · obtain ⟨h', hh', hi⟩ := mem_allSites.mp hi; exact (hR h' hh').1 hi
      · obtain ⟨h', hh', hi⟩ := mem_allSites.mp hi; exact (hR h' hh').2.1 hi

theorem sitePerm_append (hs hs' : List (TeleportHop Γ)) :
    sitePerm (hs ++ hs') = sitePerm hs * sitePerm hs' := by
  induction hs with
  | nil => simp [sitePerm]
  | cons h hs ih => rw [List.cons_append, sitePerm, sitePerm, ih, mul_assoc]

theorem pairSites_append (hs hs' : List (TeleportHop Γ)) :
    pairSites (hs ++ hs') = pairSites hs ∪ pairSites hs' := by
  induction hs with
  | nil => simp [pairSites]
  | cons h hs ih => rw [List.cons_append, pairSites, pairSites, ih, Finset.union_assoc]

end General

/-! ### Parallel chains -/

section Parallel

variable {S : Type} [DecidableEq S] {Γ : Geometry S}

theorem mem_allSites_flatMap {ι : Type*} {l : List ι} {f : ι → List (TeleportHop Γ)}
    {i : S} : i ∈ allSites (l.flatMap f) ↔ ∃ g ∈ l, i ∈ allSites (f g) := by
  simp only [mem_allSites, List.mem_flatMap]
  exact ⟨fun ⟨h, ⟨g, hg, hh⟩, hi⟩ ↦ ⟨g, hg, h, hh, hi⟩,
    fun ⟨g, hg, h, hh, hi⟩ ↦ ⟨h, ⟨g, hg, hh⟩, hi⟩⟩

theorem mem_pairSites_flatMap {ι : Type*} {l : List ι} {f : ι → List (TeleportHop Γ)}
    {i : S} : i ∈ pairSites (l.flatMap f) ↔ ∃ g ∈ l, i ∈ pairSites (f g) := by
  induction l with
  | nil => simp [pairSites]
  | cons g l ih => simp [List.flatMap_cons, pairSites_append, ih]

/-- Two hops with disjoint sites can follow each other in a valid list. -/
theorem after_of_disjoint {h h' : TeleportHop Γ} (hd : Disjoint h.sites h'.sites) :
    After h h' := by
  have hmem : ∀ {i}, i ∈ h.sites → i ∉ h'.sites := fun hi hi' ↦
    Finset.disjoint_left.mp hd hi hi'
  refine ⟨hmem (by simp [sites]), hmem (by simp [sites]), fun he ↦ ?_, fun he ↦ ?_⟩
  · exact hmem (show h.c ∈ h.sites by simp [sites]) (he ▸ by simp [sites])
  · exact hmem (show h.c ∈ h.sites by simp [sites]) (he ▸ by simp [sites])

/-- The sites of a hop of a list are sites of the list. -/
theorem sites_subset_allSites {h : TeleportHop Γ} {hs : List (TeleportHop Γ)} (hh : h ∈ hs) :
    h.sites ⊆ allSites hs :=
  fun _ hi ↦ mem_allSites.mpr ⟨h, hh, hi⟩

/-- **Parallel chains.** Lists of hops whose sites lie in pairwise disjoint sets form a valid
list when concatenated. -/
theorem valid_flatMap {ι : Type*} {l : List ι} {f : ι → List (TeleportHop Γ)}
    {D : ι → Finset S} (hf : ∀ g ∈ l, Valid (f g)) (hD : ∀ g ∈ l, allSites (f g) ⊆ D g)
    (hl : l.Pairwise fun g g' ↦ Disjoint (D g) (D g')) : Valid (l.flatMap f) := by
  rw [valid_iff_pairwise, List.pairwise_flatMap]
  refine ⟨fun g hg ↦ valid_iff_pairwise.mp (hf g hg), ?_⟩
  refine List.Pairwise.imp_of_mem (fun {g g'} hg hg' hd h hh h' hh' ↦ ?_) hl
  exact after_of_disjoint (hd.mono ((sites_subset_allSites hh).trans (hD g hg))
    ((sites_subset_allSites hh').trans (hD g' hg')))

/-- On the set `D g`, the permutation of sites of parallel chains is that of the chain `f g`. -/
theorem sitePerm_flatMap_apply {ι : Type*} {l : List ι} {f : ι → List (TeleportHop Γ)}
    {D : ι → Finset S} (hD : ∀ g ∈ l, allSites (f g) ⊆ D g)
    (hl : l.Pairwise fun g g' ↦ Disjoint (D g) (D g')) {g : ι} (hg : g ∈ l) {i : S}
    (hi : i ∈ D g) : sitePerm (l.flatMap f) i = sitePerm (f g) i := by
  induction l with
  | nil => simp at hg
  | cons g₀ l ih =>
    rw [List.pairwise_cons] at hl
    have hD' : ∀ g ∈ l, allSites (f g) ⊆ D g := fun g hg ↦ hD g (List.mem_cons_of_mem _ hg)
    rw [List.flatMap_cons, sitePerm_append, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hg with rfl | hg
    · have hfix : sitePerm (l.flatMap f) i = i := sitePerm_apply_of_notMem fun hi' ↦ by
        obtain ⟨g', hg', hi'⟩ := mem_allSites_flatMap.mp hi'
        exact Finset.disjoint_left.mp (hl.1 g' hg') hi (hD' g' hg' hi')
      rw [hfix]
    · rw [ih hD' hl.2 hg]
      refine sitePerm_apply_of_notMem fun hi' ↦ ?_
      have hmem : sitePerm (f g) i ∈ D g :=
        Equiv.Perm.apply_mem_of_forall_notMem (S := (D g : Set S))
          (fun j hj ↦ sitePerm_apply_of_notMem fun hj' ↦ hj (hD' g hg hj')) hi
      exact Finset.disjoint_left.mp (hl.1 g hg) (hD g₀ List.mem_cons_self hi') hmem

/-- Off the sets `D g`, the permutation of sites of parallel chains is the identity. -/
theorem sitePerm_flatMap_apply_of_notMem {ι : Type*} {l : List ι}
    {f : ι → List (TeleportHop Γ)} {D : ι → Finset S} (hD : ∀ g ∈ l, allSites (f g) ⊆ D g)
    {i : S} (hi : ∀ g ∈ l, i ∉ D g) : sitePerm (l.flatMap f) i = i := by
  refine sitePerm_apply_of_notMem fun hi' ↦ ?_
  obtain ⟨g, hg, hi'⟩ := mem_allSites_flatMap.mp hi'
  exact hi g hg (hD g hg hi')

/-- For parallel forward and backward chains lying in pairwise disjoint sets `D g` whose
individual permutations invert one another, the concatenated backward permutation inverts the
concatenated forward permutation. -/
theorem sitePerm_flatMap_there_eq_symm {ι : Type*} {gs : List ι} {D : ι → Finset S}
    {there back : ι → List (TeleportHop Γ)}
    (hthere : ∀ g ∈ gs, allSites (there g) ⊆ D g)
    (hback : ∀ g ∈ gs, allSites (back g) ⊆ D g)
    (hgs : gs.Pairwise fun g g' ↦ Disjoint (D g) (D g'))
    (hinv : ∀ g ∈ gs, ∀ i, sitePerm (back g) (sitePerm (there g) i) = i) :
    sitePerm (gs.flatMap there) = (sitePerm (gs.flatMap back)).symm := by
  refine Equiv.ext fun i ↦ ?_
  rw [Equiv.eq_symm_apply]
  by_cases hi : ∃ g ∈ gs, i ∈ D g
  · obtain ⟨g, hg, hi⟩ := hi
    have hmem : sitePerm (there g) i ∈ D g :=
      Equiv.Perm.apply_mem_of_forall_notMem (S := (D g : Set S))
        (fun j hj ↦ sitePerm_apply_of_notMem fun hj' ↦ hj (hthere g hg hj')) hi
    rw [sitePerm_flatMap_apply hthere hgs hg hi, sitePerm_flatMap_apply hback hgs hg hmem,
      hinv g hg i]
  · simp only [not_exists, not_and] at hi
    rw [sitePerm_flatMap_apply_of_notMem hthere hi, sitePerm_flatMap_apply_of_notMem hback hi]

/-- Conjugating a product of local two-site gates by the parallel backward and forward chain
permutations moves every gate from `{near g, far g}` to `{a g, far g}`. -/
theorem sitePermOp_flatMap_back_mul_localGates_mul_there {ι : Type*} [Fintype S] {d : ℕ}
    {gs : List ι} {D : ι → Finset S} {there back : ι → List (TeleportHop Γ)}
    {u : ι → Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ}
    {a near far : ι → S}
    (hne_near : ∀ g, near g ≠ far g) (hne_a : ∀ g, a g ≠ far g)
    (hthere : ∀ g ∈ gs, allSites (there g) ⊆ D g)
    (hback : ∀ g ∈ gs, allSites (back g) ⊆ D g)
    (hgs : gs.Pairwise fun g g' ↦ Disjoint (D g) (D g'))
    (hinv : ∀ g ∈ gs, ∀ i, sitePerm (back g) (sitePerm (there g) i) = i)
    (hnear_mem : ∀ g ∈ gs, near g ∈ D g) (hfar_mem : ∀ g ∈ gs, far g ∈ D g)
    (hback_near : ∀ g ∈ gs, sitePerm (back g) (near g) = a g)
    (hback_far : ∀ g ∈ gs, sitePerm (back g) (far g) = far g) :
    sitePermOp (α := Fin d) (sitePerm (gs.flatMap back)) *
        (gs.map fun g ↦ placeAlong (Function.Embedding.embFinTwo (hne_near g)) (u g)).prod *
        sitePermOp (α := Fin d) (sitePerm (gs.flatMap there)) =
      (gs.map fun g ↦ placeAlong (Function.Embedding.embFinTwo (hne_a g)) (u g)).prod := by
  set σ := sitePerm (gs.flatMap back)
  have hPQ : sitePermOp (α := Fin d) σ * sitePermOp σ⁻¹ = 1 := by
    rw [sitePermOp_mul, mul_inv_cancel, sitePermOp_one]
  have hQP : sitePermOp (α := Fin d) σ⁻¹ * sitePermOp σ = 1 := by
    rw [sitePermOp_mul, inv_mul_cancel, sitePermOp_one]
  rw [sitePerm_flatMap_there_eq_symm hthere hback hgs hinv, show σ.symm = σ⁻¹ from rfl,
    List.mul_prod_mul_of_mul_eq_one hQP hPQ, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun g hg ↦ ?_)
  rw [Function.comp_apply, ← conjTranspose_sitePermOp, sitePermOp_mul_placeAlong_mul_conjTranspose]
  have hσ_back : ∀ {i}, i ∈ D g → σ i = sitePerm (back g) i := fun hi ↦
    sitePerm_flatMap_apply hback hgs hg hi
  have hσ : ∀ t, ((Function.Embedding.embFinTwo (hne_near g)).trans (Equiv.toEmbedding σ)) t =
      Function.Embedding.embFinTwo (hne_a g) t := by
    intro t
    fin_cases t
    · change σ (near g) = a g
      rw [hσ_back (hnear_mem g hg), hback_near g hg]
    · change σ (far g) = far g
      rw [hσ_back (hfar_mem g hg), hback_far g hg]
  rw [Function.Embedding.ext hσ]

end Parallel

end TeleportHop

variable {N : ℕ} [NeZero N]

/-! ### The sites `a + j` of the ring -/

section Offsets

open Fin.NatCast

theorem add_natCast_injective (a : Fin N) {j k : ℕ} (hj : j < N) (hk : k < N)
    (h : a + (j : Fin N) = a + (k : Fin N)) : j = k := by
  have := congrArg Fin.val (add_left_cancel h)
  rwa [Fin.val_cast_of_lt hj, Fin.val_cast_of_lt hk] at this

theorem add_natCast_succ (a : Fin N) (j : ℕ) :
    a + (j : Fin N) + 1 = a + ((j + 1 : ℕ) : Fin N) := by
  rw [add_assoc, Nat.cast_succ]

/-- The sites `a + j` and `a + k` differ when `j ≠ k`, both offsets below `N`. -/
theorem add_natCast_ne (a : Fin N) {j k : ℕ} (hj : j < N) (hk : k < N) (hjk : j ≠ k) :
    a + (j : Fin N) ≠ a + (k : Fin N) :=
  fun h ↦ hjk (add_natCast_injective a hj hk h)

end Offsets

namespace TeleportHop

/-! ### The chains between two distant sites of the ring -/

section Chains

open Fin.NatCast

/-- The forward hop from `a + j` to `a + j + 2` on the ring. -/
def chainHop (a : Fin N) (j : ℕ) (hj : j + 2 < N) : TeleportHop (Geometry.ring N) where
  c := a + (j : Fin N)
  e := a + ((j + 1 : ℕ) : Fin N)
  f := a + ((j + 2 : ℕ) : Fin N)
  b₁ := a + ((j + 1 : ℕ) : Fin N)
  b₂ := a + (j : Fin N)
  cell_b₁ := by rw [Geometry.ring_cell, add_natCast_succ]
  cell_b₂ := by rw [Geometry.ring_cell, add_natCast_succ]
  c_ne_e h := by have := add_natCast_injective a (by omega) (by omega) h; omega
  c_ne_f h := by have := add_natCast_injective a (by omega) (by omega) h; omega
  e_ne_f h := by have := add_natCast_injective a (by omega) (by omega) h; omega

/-- The backward hop from `a + j + 2` to `a + j` on the ring. -/
def chainHopBack (a : Fin N) (j : ℕ) (hj : j + 2 < N) : TeleportHop (Geometry.ring N) where
  c := a + ((j + 2 : ℕ) : Fin N)
  e := a + ((j + 1 : ℕ) : Fin N)
  f := a + (j : Fin N)
  b₁ := a + (j : Fin N)
  b₂ := a + ((j + 1 : ℕ) : Fin N)
  cell_b₁ := by rw [Geometry.ring_cell, add_natCast_succ, Finset.pair_comm]
  cell_b₂ := by rw [Geometry.ring_cell, add_natCast_succ, Finset.pair_comm]
  c_ne_e h := by have := add_natCast_injective a (by omega) (by omega) h; omega
  c_ne_f h := by have := add_natCast_injective a (by omega) (by omega) h; omega
  e_ne_f h := by have := add_natCast_injective a (by omega) (by omega) h; omega

/-- The forward chain of `L` hops from `a` to `a + 2L`, the most recent hop first. -/
def forwardChain (a : Fin N) : (L : ℕ) → 2 * L < N → List (TeleportHop (Geometry.ring N))
  | 0, _ => []
  | L + 1, hL => chainHop a (2 * L) (by omega) :: forwardChain a L (by omega)

/-- The backward chain of `L` hops from `a + 2L` to `a`, the most recent hop first. -/
def backwardChain (a : Fin N) : (L : ℕ) → 2 * L < N → List (TeleportHop (Geometry.ring N))
  | 0, _ => []
  | L + 1, hL => backwardChain a L (by omega) ++ [chainHopBack a (2 * L) (by omega)]

theorem mem_forwardChain {a : Fin N} {L : ℕ} {hL : 2 * L < N} {h : TeleportHop (Geometry.ring N)}
    (hh : h ∈ forwardChain a L hL) : ∃ i < L, ∃ hi, h = chainHop a (2 * i) hi := by
  induction L with
  | zero => simp [forwardChain] at hh
  | succ L ih =>
    rcases List.mem_cons.mp hh with rfl | hh
    · exact ⟨L, by omega, _, rfl⟩
    · obtain ⟨i, hi, hi', rfl⟩ := ih hh
      exact ⟨i, by omega, hi', rfl⟩

theorem mem_backwardChain {a : Fin N} {L : ℕ} {hL : 2 * L < N}
    {h : TeleportHop (Geometry.ring N)} (hh : h ∈ backwardChain a L hL) :
    ∃ i < L, ∃ hi, h = chainHopBack a (2 * i) hi := by
  induction L with
  | zero => simp [backwardChain] at hh
  | succ L ih =>
    rcases List.mem_append.mp hh with hh | hh
    · obtain ⟨i, hi, hi', rfl⟩ := ih hh
      exact ⟨i, by omega, hi', rfl⟩
    · rw [List.mem_singleton] at hh
      exact ⟨L, by omega, _, hh⟩

theorem valid_forwardChain (a : Fin N) (L : ℕ) (hL : 2 * L < N) :
    Valid (forwardChain a L hL) := by
  rw [valid_iff_pairwise]
  induction L with
  | zero => exact List.Pairwise.nil
  | succ L ih =>
    refine List.Pairwise.cons (fun h' hh' ↦ ?_) (ih (by omega))
    obtain ⟨i, hi, hi', rfl⟩ := mem_forwardChain hh'
    simp only [After, sites, chainHop, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      exact add_natCast_ne a (by omega) (by omega) (by omega)

theorem valid_backwardChain (a : Fin N) (L : ℕ) (hL : 2 * L < N) :
    Valid (backwardChain a L hL) := by
  rw [valid_iff_pairwise]
  induction L with
  | zero => exact List.Pairwise.nil
  | succ L ih =>
    refine List.pairwise_append.mpr ⟨ih (by omega), List.pairwise_singleton _ _,
      fun h' hh' h'' hh'' ↦ ?_⟩
    obtain ⟨i, hi, hi', rfl⟩ := mem_backwardChain hh'
    rw [List.mem_singleton] at hh''
    subst hh''
    simp only [After, sites, chainHopBack, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      exact add_natCast_ne a (by omega) (by omega) (by omega)

/-- The forward chain moves `a` to `a + 2L` and fixes the sites `a + j` with `2L < j < N`. -/
theorem sitePerm_forwardChain (a : Fin N) (L : ℕ) (hL : 2 * L < N) :
    sitePerm (forwardChain a L hL) a = a + ((2 * L : ℕ) : Fin N) ∧
      ∀ j, 2 * L < j → j < N → sitePerm (forwardChain a L hL) (a + (j : Fin N)) =
        a + (j : Fin N) := by
  induction L with
  | zero => simp [forwardChain, sitePerm]
  | succ L ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    simp only [forwardChain, sitePerm, chainHop, Equiv.Perm.mul_apply]
    refine ⟨?_, fun j hj hjN ↦ ?_⟩
    · rw [h1, Equiv.swap_apply_left]
      congr 2
    · rw [h2 j (by omega) hjN, Equiv.swap_apply_of_ne_of_ne
        (add_natCast_ne a hjN (by omega) (by omega)) (add_natCast_ne a hjN (by omega) (by omega))]

theorem sitePerm_backwardChain (a : Fin N) (L : ℕ) (hL : 2 * L < N) :
    sitePerm (backwardChain a L hL) = (sitePerm (forwardChain a L hL))⁻¹ := by
  induction L with
  | zero => simp [forwardChain, backwardChain, sitePerm]
  | succ L ih =>
    rw [backwardChain, sitePerm_append, ih (by omega), forwardChain]
    simp only [sitePerm, mul_one, _root_.mul_inv_rev, Equiv.swap_inv]
    congr 1
    exact Equiv.swap_comm _ _

/-- The sites `e` and `f` of the forward chain lie among the sites `a + j`, `1 ≤ j ≤ 2L`. -/
theorem pairSites_forwardChain_subset (a : Fin N) (L : ℕ) (hL : 2 * L < N) :
    pairSites (forwardChain a L hL) ⊆
      (Finset.Icc 1 (2 * L)).image fun j : ℕ ↦ a + (j : Fin N) := by
  induction L with
  | zero => simp [forwardChain, pairSites]
  | succ L ih =>
    intro i hi
    simp only [forwardChain, pairSites, chainHop, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hi
    simp only [Finset.mem_image, Finset.mem_Icc]
    rcases hi with (rfl | rfl) | hi
    · exact ⟨2 * L + 1, ⟨by omega, by omega⟩, rfl⟩
    · exact ⟨2 * L + 2, ⟨by omega, by omega⟩, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (ih (by omega) hi)
      rw [Finset.mem_Icc] at hj
      exact ⟨j, ⟨hj.1, by omega⟩, rfl⟩

/-- The sites `e` and `f` of the backward chain lie among the sites `a + j`, `j < 2L`. -/
theorem pairSites_backwardChain_subset (a : Fin N) (L : ℕ) (hL : 2 * L < N) :
    pairSites (backwardChain a L hL) ⊆
      (Finset.range (2 * L)).image fun j : ℕ ↦ a + (j : Fin N) := by
  induction L with
  | zero => simp [backwardChain, pairSites]
  | succ L ih =>
    rw [backwardChain, pairSites_append]
    intro i hi
    simp only [pairSites, chainHopBack, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.union_empty] at hi
    simp only [Finset.mem_image, Finset.mem_range]
    rcases hi with hi | rfl | rfl
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (ih (by omega) hi)
      exact ⟨j, by simp at hj; omega, rfl⟩
    · exact ⟨2 * L + 1, by omega, rfl⟩
    · exact ⟨2 * L, by omega, rfl⟩

/-- The sites of the forward chain lie among the sites `a + j`, `j ≤ 2L`. -/
theorem allSites_forwardChain_subset (a : Fin N) (L : ℕ) (hL : 2 * L < N) :
    allSites (forwardChain a L hL) ⊆
      (Finset.range (2 * L + 1)).image fun j : ℕ ↦ a + (j : Fin N) := by
  intro i hi
  obtain ⟨h, hh, hi⟩ := mem_allSites.mp hi
  obtain ⟨k, hk, hk', rfl⟩ := mem_forwardChain hh
  simp only [sites, chainHop, Finset.mem_insert, Finset.mem_singleton] at hi
  simp only [Finset.mem_image, Finset.mem_range]
  rcases hi with rfl | rfl | rfl
  · exact ⟨2 * k, by omega, rfl⟩
  · exact ⟨2 * k + 1, by omega, rfl⟩
  · exact ⟨2 * k + 2, by omega, rfl⟩

/-- The sites of the backward chain lie among the sites `a + j`, `j ≤ 2L`. -/
theorem allSites_backwardChain_subset (a : Fin N) (L : ℕ) (hL : 2 * L < N) :
    allSites (backwardChain a L hL) ⊆
      (Finset.range (2 * L + 1)).image fun j : ℕ ↦ a + (j : Fin N) := by
  intro i hi
  obtain ⟨h, hh, hi⟩ := mem_allSites.mp hi
  obtain ⟨k, hk, hk', rfl⟩ := mem_backwardChain hh
  simp only [sites, chainHopBack, Finset.mem_insert, Finset.mem_singleton] at hi
  simp only [Finset.mem_image, Finset.mem_range]
  rcases hi with rfl | rfl | rfl
  · exact ⟨2 * k + 2, by omega, rfl⟩
  · exact ⟨2 * k + 1, by omega, rfl⟩
  · exact ⟨2 * k, by omega, rfl⟩

/-- After the forward chain, a vector with `|0⟩` at the sites `a + j`, `1 ≤ j ≤ 2L`, has `|0⟩` at
the sites `a + j`, `j < 2L`. -/
theorem isZeroOn_sitePermOp_forwardChain {d : ℕ} [NeZero d] (a : Fin N) (L : ℕ)
    (hL : 2 * L < N) {v : Config (Qudits (Fin N) d) → ℂ}
    (hv : IsZeroOn ((Finset.Icc 1 (2 * L)).image fun j : ℕ ↦ a + (j : Fin N)) v) :
    IsZeroOn ((Finset.range (2 * L)).image fun j : ℕ ↦ a + (j : Fin N))
      (sitePermOp (sitePerm (forwardChain a L hL)) *ᵥ v) := by
  induction L generalizing v with
  | zero => intro y _ i hi; simp at hi
  | succ L ih =>
    have hv' : IsZeroOn ((Finset.Icc 1 (2 * L)).image fun j : ℕ ↦ a + (j : Fin N)) v :=
      hv.mono (Finset.image_subset_image (Finset.Icc_subset_Icc_right (by omega)))
    have hrest : IsZeroOn {a + ((2 * L + 1 : ℕ) : Fin N), a + ((2 * L + 2 : ℕ) : Fin N)} v := by
      refine hv.mono ?_
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_image, Finset.mem_Icc]
      rcases hi with rfl | rfl <;> exact ⟨_, ⟨by omega, by omega⟩, rfl⟩
    have hrest' := hrest.sitePermOp_sitePerm_mulVec (hs := forwardChain a L (by omega)) (by
      rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (allSites_forwardChain_subset a L (by omega) hi')
      rw [Finset.mem_range] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hi | hi <;> exact add_natCast_ne a (by omega) (by omega) (by omega) hi)
    have hall : IsZeroOn (((Finset.range (2 * L)).image fun j : ℕ ↦ a + (j : Fin N)) ∪
        {a + ((2 * L + 1 : ℕ) : Fin N), a + ((2 * L + 2 : ℕ) : Fin N)})
        (sitePermOp (sitePerm (forwardChain a L (by omega))) *ᵥ v) :=
      fun y hy i hi ↦ (Finset.mem_union.mp hi).elim (ih (by omega) hv' y hy i) (hrest' y hy i)
    rw [forwardChain, sitePerm, ← sitePermOp_mul, ← mulVec_mulVec]
    refine (hall.sitePermOp_mulVec_image _).mono ?_
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hj
    simp only [chainHop, Finset.mem_image, Finset.mem_union, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    rcases Nat.lt_or_ge j (2 * L) with hj' | hj'
    · refine ⟨a + (j : Fin N), Or.inl ⟨j, hj', rfl⟩, ?_⟩
      exact Equiv.swap_apply_of_ne_of_ne (add_natCast_ne a (by omega) (by omega) (by omega))
        (add_natCast_ne a (by omega) (by omega) (by omega))
    · rcases (show j = 2 * L ∨ j = 2 * L + 1 by omega) with rfl | rfl
      · exact ⟨_, Or.inr (Or.inr rfl), Equiv.swap_apply_right _ _⟩
      · refine ⟨a + ((2 * L + 1 : ℕ) : Fin N), Or.inr (Or.inl rfl), ?_⟩
        exact Equiv.swap_apply_of_ne_of_ne (add_natCast_ne a (by omega) (by omega) (by omega))
          (add_natCast_ne a (by omega) (by omega) (by omega))

end Chains

end TeleportHop

end QuantumCircuit
