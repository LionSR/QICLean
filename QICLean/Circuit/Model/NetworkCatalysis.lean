/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Model.PureCatalysis
public import QICLean.Circuit.Model.NetworkCut
public import QICLean.Circuit.Model.CatalyticCut

/-!
# Exact catalytic entanglement distribution

Group copies of each ordinary pair using the mixed-radix product
equivalence. The exact power theorem then gives a single network
protocol with a finite pure multipartite catalyst. No shared pairs
outside the network and the returned state are used. Conversely,
a single cut bounds even postselected product protocols with
arbitrary mixed catalysts.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.PairNetwork

open Matrix ManyBody PureLOCC Finset DimensionFlow Filter
open scoped Matrix Kronecker ComplexOrder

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


section Cut

private theorem matching_rank {x y : Expansion V} (h : x.Matches y)
    (hx : x.mass = 1) (hy : y.mass = 1) (D : Finset V) :
    cutRank D x.state = cutRank D y.state := by
  have nz {z : Expansion V} (hz : z.mass = 1) : z.state ≠ 0 := by
    intro he
    have hd := Expansion.unit hz
    rw [he, dotProduct_zero] at hd
    exact zero_ne_one hd
  exact le_antisymm (h.symm.sends.cutRank_le () (nz hy) D) (h.sends.cutRank_le () (nz hx) D)

omit [Fintype V] in
/-- A profile supported on one edge is one ordinary maximally
entangled pair, even if its two halves meet at a single site. -/
theorem pairs_single (G : E → V × V) (e : E) (m : ℕ+) :
    (pairs G (Pi.mulSingle e m)).Matches (demand (G e).1 (G e).2 m) := by
  let a : E → ℕ+ := Pi.mulSingle e m
  have ha : a e = m := Pi.mulSingle_eq_same _ _
  let f : Index a → Fin m := fun i ↦ finCongr (congrArg PNat.val ha) (i e)
  have h1 (j) (hj : j ≠ e) : a j = 1 := Pi.mulSingle_eq_of_ne hj _
  have hh (i k : Index a) (j) (hj : j ≠ e) : i j = k j := by
    have ht : Subsingleton (Fin (a j)) := by
      rw [h1 j hj]
      exact inferInstanceAs (Subsingleton (Fin 1))
    exact ht.elim _ _
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro i k h
      funext j
      by_cases hj : j = e
      · subst j
        exact (finCongr (congrArg PNat.val ha)).injective h
      exact hh i k j hj
    change Fintype.card ((j : E) → Fin (a j)) = _
    rw [Fintype.card_pi, prod_eq_single_of_mem e (mem_univ _), ha]
    exact fun j _ hj ↦ by rw [h1 j hj, Fintype.card_fin]; rfl
  let g := Equiv.ofBijective f hf
  refine ⟨g, fun i ↦ congrArg amp (Fintype.card_congr g), ?_⟩
  change ∀ v (i k : Index a), ends G a i v = ends G a k v ↔
    word (m := m) (n := m) (G e).1 (G e).2 (g i) (g i) v =
    word (m := m) (n := m) (G e).1 (G e).2 (g k) (g k) v
  intro v i k
  rw [ends_eq, demand_word, Fin.ext_iff]
  constructor
  · intro h
    exact ⟨fun he ↦ h e (.inl he), fun he ↦ h e (.inr he)⟩
  intro h j hj
  by_cases hje : j = e
  · subst j
    exact hj.elim h.1 h.2
  exact congrArg Fin.val (hh i k j hje)

variable {n : ℕ+} {D : Finset V}

omit [Fintype V] in
/-- At the terminals the separated cut rank is the ordinary
Schmidt rank in receiver-first coordinates. -/
theorem terminal_rank (hs : s ∈ D) (ht : t ∉ D) (x : (target s t m n).Ket) :
    cutRank D x = (schmidtCoeffMatrix (x ∘ flatten s t m n)).rank := by
  let X := target s t m n
  let l : Fin n ≃ RegionConfig X.basis D :=
    { toFun := fun i v ↦ (fun _ ↦ i, fun h ↦ (ht (h ▸ v.property)).elim)
      invFun := fun a ↦ (a ⟨s, hs⟩).1 rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun a ↦ by
        funext v
        refine Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ (ht (h ▸ v.property)).elim)
        obtain ⟨v, hv⟩ := v
        change v = s at h
        subst v; rfl }
  let r : Fin m ≃ ComplConfig X.basis D :=
    { toFun := fun i v ↦ (fun h ↦ (v.property (h.symm ▸ hs)).elim, fun _ ↦ i)
      invFun := fun a ↦ (a ⟨t, ht⟩).2 rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun a ↦ by
        funext v
        refine Prod.ext (funext fun h ↦ (v.property (h.symm ▸ hs)).elim) (funext fun h ↦ ?_)
        obtain ⟨v, hv⟩ := v
        change v = t at h
        subst v; rfl }
  rw [cutRank, ← rank_submatrix (cutMatrix D x) l r, ← Matrix.rank_transpose]
  congr 1
  ext i j
  change x ((cutEquiv X.basis D).symm (l j, r i)) = x (flatten s t m n (i, j))
  apply congrArg x
  apply (cutEquiv X.basis D).symm_apply_eq.mpr
  refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
  · exact Prod.ext rfl (funext fun h ↦ (ht (h ▸ v.property)).elim)
  exact Prod.ext (funext fun h ↦ (v.property (h.symm ▸ hs)).elim) rfl


private theorem bell_cross (hs : s ∈ D) (ht : t ∉ D) (m : ℕ+) :
    cutRank D (bell s t m) = m.val := by
  rw [terminal_rank (m := m) (n := m) hs ht, bell_flat]
  let c := (1 : ℂ) / ((m.val : ℝ).sqrt : ℂ)
  have hc : c ≠ 0 := by
    have hm := m.pos
    unfold c
    positivity
  have he : schmidtCoeffMatrix (omegaVec m) = c • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    simp only [schmidtCoeffMatrix, omegaVec, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, c]
  rw [he, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc),
    Matrix.rank_one, Fintype.card_fin]

private theorem bell_outside (hs : s ∉ D) (ht : t ∉ D) (m : ℕ+) :
    cutRank D (bell s t m) = 1 := by
  have hn : bell s t m ≠ 0 := by
    intro h
    have e := bell_norm s t m
    rw [h, zero_dotProduct] at e
    exact zero_ne_one e
  refine le_antisymm ((rank_le_card_height _).trans
    (Fintype.card_le_one_iff_subsingleton.mpr ?_)) (cutRank_pos hn)
  refine ⟨fun i j ↦ funext fun v ↦ ?_⟩
  exact Prod.ext (funext fun h ↦ (hs (h ▸ v.property)).elim)
    (funext fun h ↦ (ht (h ▸ v.property)).elim)

/-- A single pair contributes its dimension exactly when separated. -/
theorem bell_rank (s t : V) (m : ℕ+) (D : Finset V) :
    cutRank D (bell s t m) = if s ∈ D ↔ t ∈ D then 1 else m.val := by
  by_cases hs : s ∈ D <;> by_cases ht : t ∈ D
  · rw [ite_eq_left (iff_of_true hs ht), ← cutRank_compl]
    exact bell_outside (by simpa using hs) (by simpa using ht) _
  · simpa [hs, ht] using bell_cross hs ht m
  · rw [ite_eq_right (by simp [hs, ht]), ← cutRank_compl]
    exact bell_cross (by simpa using hs) (by simpa using ht) _
  simpa [hs, ht] using bell_outside hs ht m

private theorem rank_product (G : E → V × V) (a b : E → ℕ+) (D : Finset V) :
    cutRank D (resource G (a * b)) =
      cutRank D (resource G a) * cutRank D (resource G b) := by
  have h := matching_rank (pairs_times G a b)
    (by rw [mass_times, pairs_mass, pairs_mass, one_mul]) (pairs_mass _ _) D
  rw [state_times] at h
  exact h.symm.trans (cutRank_tensor D _ _)

/-- The input's exact cut rank is the product of dimensions on
the crossing edges, with no contribution from loops. -/
theorem resource_rank (G : E → V × V) (d : E → ℕ+) (D : Finset V) :
    cutRank D (resource G d) = (cut G d D).val := by
  have h0 : cutRank D (resource G (1 : E → ℕ+)) = 1 := by
    have h := rank_product G 1 1 D
    rw [one_mul] at h
    have hn : resource G 1 ≠ 0 := by
      intro he
      have h1 := resource_norm G 1
      rw [he, zero_dotProduct] at h1
      exact zero_ne_one h1
    exact Nat.eq_of_mul_eq_mul_left (cutRank_pos hn (D := D))
      ((mul_one _).trans h).symm
  have he (e : E) : cutRank D (resource G (Pi.mulSingle e (d e))) =
      (cut G (Pi.mulSingle e (d e)) D).val := by
    have h := matching_rank (pairs_single G e (d e)) (pairs_mass _ _) (demand_mass _ _ _) D
    refine h.trans ?_
    change cutRank D (bell _ _ _) = _
    rw [bell_rank, cut_single]
    split <;> rfl
  suffices ∀ S : Finset E, cutRank D (resource G (∏ e ∈ S, Pi.mulSingle e (d e))) =
      (cut G (∏ e ∈ S, Pi.mulSingle e (d e)) D).val by
    rw [← univ_prod_mulSingle d]
    exact this univ
  intro S
  induction S using Finset.induction_on with
  | empty => rw [prod_empty, cut_one, h0]; rfl
  | @insert e S h ih => rw [prod_insert h, cut_mul, rank_product, he, ih]; rfl


/-- A nonzero success probability, an arbitrary finite mixed
catalyst returned exactly, and limits of product operations at
these fixed input and output systems. -/
def CatalyticSuccess (G : E → V × V) (d : E → ℕ+) (s t : V) (m : ℕ+) : Prop :=
  ∃ (W : Bundle V) (σ : Matrix W.Label W.Label ℂ) (p : ℝ),
    σ.PosSemidef ∧ σ.trace = 1 ∧ 0 < p ∧
    (p : ℂ) • joint (bell s t m) σ ∈ closure (productEvents V (joint (resource G d) σ))

theorem CreatesWith.success {W : Bundle V} {z : W.Ket} (h : CreatesWith G d s t m z)
    (hz : star z ⬝ᵥ z = 1) : CatalyticSuccess G d s t m := by
  obtain ⟨Φ, hΦ, he⟩ := h
  refine ⟨W, vecMulVec z (star z), 1, posSemidef_vecMulVec_self_star z,
    by rw [trace_vecMulVec, dotProduct_comm, hz], one_pos, ?_⟩
  rw [Complex.ofReal_one, one_smul, joint_pure, joint_pure, ← he]
  exact subset_closure (hΦ.mem_productEvents _)

/-- Even arbitrarily rare successful events with an arbitrary
mixed catalyst obey the same cut bound as deterministic ones. -/
theorem CatalyticSuccess.le (h : CatalyticSuccess G d s t m) (hst : s ≠ t) :
    m ≤ minCut G d hst := by
  let _ : Nonempty V := ⟨s⟩
  obtain ⟨W, σ, p, hs, ht, hp, he⟩ := h
  have hz : σ ≠ 0 := fun hz ↦ by rw [hz, trace_zero] at ht; exact zero_ne_one ht
  obtain ⟨D, h1, h2, hd⟩ := (minCut_spec G d hst).1
  have hk := catalytic_rank_le hs hz hp he D
  rw [bell_rank, ite_eq_right (fun h ↦ h2 (h.mp h1)), resource_rank, hd] at hk
  exact hk

/-- The largest single-copy dimension with a catalyst is
exactly the minimum cut. The lower bound uses a pure finite
catalyst and a deterministic finite-round LOCC circuit. -/
theorem catalytic_maximal (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    IsGreatest {m | CatalyticSuccess G d s t m} (minCut G d hst) := by
  obtain ⟨W, z, hz, h⟩ := catalytic G d hst
  exact ⟨h.success hz, fun _ he ↦ CatalyticSuccess.le he hst⟩

end Cut

end QuantumCircuit.PairNetwork
