/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.CoherentRoute
public import QICLean.Algebra.DimensionFlow.Uniform

/-!
# Splitting a carrier around the constant wires

One path carries a letter split into two summands. On the large
summand the incoming letter supplies the missing reverse factors
at the tails of the edges. The factors at the opposite endpoints
then fill the same slots of the outgoing letter. The small summand
passes through unchanged. Separate the two parts of this procedure
so that a single circuit on the constant wires can be run between
them, simultaneously for all paths.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.Coherent

open DimensionFlow Finset

variable {V E Z : Type} [DecidableEq V] [DecidableEq E]
  {L : Layout V E Z} {s t : V} {S : Finset E}

/-- The first procedure produces the inputs of a middle circuit and
retains some data. The second procedure uses the middle outputs and
the retained data. -/
def Around (L : Layout V E Z) (a b x y : Shape V Z) (r : Price E) : Prop :=
  ∃ (c : Shape V Z) (u v : Price E), Visible L c ∧ Runs L a (x * c) u ∧
    Runs L (y * c) b v ∧ u * v = r

namespace Around

variable {a b c d x y m n : Shape V Z} {r w : Price E}

theorem run (h : Around L a b x y r) (f : Runs L x y w) : Runs L a b (r * w) := by
  obtain ⟨p, i, j, hp, hi, hj, rfl⟩ := h
  have ht : Runs L p p 1 := ⟨.idle hp⟩
  simpa only [mul_one, mul_right_comm i w j] using (hi.seq (f.parallel ht)).seq hj

theorem insert (ha : Visible L a) (hb : Visible L b) : Around L a b a b 1 :=
  ⟨1, 1, 1, .one _, by rw [mul_one]; exact ⟨.idle ha⟩,
    by rw [mul_one]; exact ⟨.idle hb⟩, one_mul _⟩

theorem parallel (h : Around L a b x y r) (g : Around L c d m n w) :
    Around L (a * c) (b * d) (x * m) (y * n) (r * w) := by
  obtain ⟨p, i, j, hp, hi, hj, rfl⟩ := h
  obtain ⟨q, u, v, hq, hu, hv, rfl⟩ := g
  refine ⟨p * q, i * u, j * v, hp.mul hq, ?_, ?_, by ac_rfl⟩
  · rw [mul_mul_mul_comm x m p q]
    exact hi.parallel hu
  rw [mul_mul_mul_comm y n p q]
  exact hj.parallel hv

theorem prod {I : Type} (S : Finset I) {a b x y : I → Shape V Z} {r : I → Price E}
    (h : ∀ i ∈ S, Around L (a i) (b i) (x i) (y i) (r i)) :
    Around L (∏ i ∈ S, a i) (∏ i ∈ S, b i) (∏ i ∈ S, x i)
      (∏ i ∈ S, y i) (∏ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact insert (.one _) (.one _)
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).parallel (ih fun j hj ↦ h _ (mem_insert_of_mem hj))

end Around

/-- Large and small summands, respectively. -/
def letter (K R : ℕ+) (i : Bool) : ℕ+ := if i then R else K

/-- Transport a conditional register down one path, using its own
label at every edge. -/
theorem send_path {σ : Z → Bool} (h : Strand L.edge s t S)
    (hσ : ∀ e ∈ S, L.flag e = σ) (ht : ∀ z w, Same L t z w → σ z = σ w) (a : Bool → ℕ+) :
    Runs L (slot s (a ∘ σ)) (slot t (a ∘ σ)) (∏ e ∈ S, pay e a) := by
  induction h with
  | nil =>
    rw [prod_empty]
    exact ⟨.idle (.single _ _ (fun z w he ↦ congrArg a (ht z w he)))⟩
  | @step e v S he _ ih =>
    rw [prod_insert he]
    refine Runs.seq (b := slot (L.edge e).2 (a ∘ σ)) ?_
      (ih (fun i hi ↦ hσ _ (mem_insert_of_mem hi)) ht)
    rw [← hσ e (mem_insert_self _ _)]
    exact ⟨.send e a⟩

private theorem slot_factor (v : V) (σ : Z → Bool) (x K R : ℕ+) :
    slot v (letter (x * K) R ∘ σ) =
      slot v (letter x 1 ∘ σ) * slot v (letter K R ∘ σ) := by
  have h : letter (x * K) R ∘ σ = (letter x 1 ∘ σ) * (letter K R ∘ σ) := by
    funext z
    simp only [letter, Pi.mul_apply, Function.comp_apply]
    split <;> simp
  rw [slot, h, Pi.mulSingle_mul]

private theorem pay_factor (e : E) (x K R : ℕ+) :
    pay e (letter (x * K) R) = pay e (letter x 1) * pay e (letter K R) := by
  have h : letter (x * K) R = letter x 1 * letter K R := by
    funext i
    cases i <;> simp [letter]
  rw [pay, h, Pi.mulSingle_mul]

private theorem path_price {q : E → ℕ+} {K R : ℕ+} {e : E} (he : e ∉ S)
    {u v : Price E}
    (h : u * v * (∏ i ∈ S, pay i (letter (q i) 1)) = ∏ i ∈ S, pay i (letter K R)) :
    (pay e (letter K R) * u) * ((∏ i ∈ S, pay i (letter (q e) 1)) * v) *
      (∏ i ∈ insert e S, pay i (letter (q i) 1)) =
      ∏ i ∈ insert e S, pay i (letter (q e * K) R) := by
  rw [prod_insert he, prod_insert he]
  simp_rw [pay_factor]
  rw [prod_mul_distrib, ← h]
  ac_rfl

/-- **Charge for a single path.** Each removed factor is paid for
once on the prefix leading to its edge and once on the disjoint
suffix starting beyond that edge. -/
theorem around_path {σ : Z → Bool} (h : Strand L.edge s t S)
    (hσ : ∀ e ∈ S, L.flag e = σ) (ht : ∀ z w, Same L t z w → σ z = σ w)
    (q : E → ℕ+) {K R : ℕ+} (hk : (∏ e ∈ S, q e) ∣ K) :
    ∃ r : Price E,
      Around L (slot s (letter K R ∘ σ)) (slot t (letter K R ∘ σ))
        (∏ e ∈ S, slot (L.edge e).1 (cutSlot L e (q e)))
        (∏ e ∈ S, slot (L.edge e).2 (cutSlot L e (q e))) r ∧
      r * (∏ e ∈ S, pay e (letter (q e) 1)) = ∏ e ∈ S, pay e (letter K R) := by
  induction h generalizing K with
  | nil s =>
    simp only [prod_empty]
    let a := slot s (letter K R ∘ σ)
    have ha : Visible L a := .single _ _ fun z w he ↦ congrArg (letter K R) (ht z w he)
    refine ⟨1, ⟨a, 1, 1, ha, ?_, ?_, one_mul _⟩, one_mul _⟩ <;>
      rw [one_mul] <;> exact ⟨.idle ha⟩
  | @step e v S he hp ih =>
    have hσ' (i) (hi : i ∈ S) := hσ i (mem_insert_of_mem hi)
    have hflag := hσ e (mem_insert_self _ _)
    rw [prod_insert he] at hk
    obtain ⟨M, rfl⟩ := hk
    rw [mul_assoc]
    let K := (∏ i ∈ S, q i) * M
    obtain ⟨r, ⟨c, u, w, hc, hu, hw, rfl⟩, hr⟩ := ih hσ' ht (dvd_mul_right _ M)
    have hs : Runs L (slot (L.edge e).1 (letter K R ∘ σ))
        (slot (L.edge e).2 (letter K R ∘ σ)) (pay e (letter K R)) := by
      rw [← hflag]
      exact ⟨.send _ _⟩
    have hkeep : Runs L (slot (L.edge e).1 (letter (q e) 1 ∘ σ))
        (slot (L.edge e).1 (letter (q e) 1 ∘ σ)) 1 := by
      rw [← hflag]
      exact ⟨.idle (.endpoint e (.inl rfl) _)⟩
    have hsend := send_path hp hσ' ht (letter (q e) 1)
    have hcut : cutSlot L e (q e) = letter (q e) 1 ∘ σ := by
      rw [← hflag]; rfl
    rw [slot_factor, slot_factor v, prod_insert he, prod_insert he, hcut]
    refine ⟨_, ⟨c, pay e (letter K R) * u, (∏ i ∈ S, pay i (letter (q e) 1)) * w,
      hc, ?_, ?_, rfl⟩, ?_⟩
    · rw [mul_assoc]
      simpa only [one_mul] using hkeep.parallel (hs.seq hu)
    · rw [mul_assoc]
      exact hsend.parallel hw
    exact path_price he hr


section Assembly

variable {H : E → V × V} {T : Finset E} {c : ℕ}

/-- A sector records one coherent flag for each unit path. -/
abbrev Sector (c : ℕ) := Fin c → Bool

/-- Active edges see their own flag. Inactive edges use the true
summand only. -/
def layout (P : Strands H s t T c) : Layout V E (Sector c) :=
  ⟨H, fun e z ↦ if h : e ∈ T then z (P.owner ⟨e, h⟩) else true, s, t⟩

omit [DecidableEq V] in
theorem flag_on (P : Strands H s t T c) {i : Fin c} {e : E} (h : e ∈ P.path i) :
    (layout P).flag e = fun z ↦ z i := by
  have he := P.subset i h
  funext z
  simp only [layout, dite_eq_left he, P.owner_eq (e := ⟨e, he⟩) h]

omit [DecidableEq V] in
private theorem group_paths {M : Type} [CommMonoid M] (P : Strands H s t T c) (f : E → M) :
    (∏ i, ∏ e ∈ P.path i, f e) = ∏ e ∈ T, f e := by
  have hU : univ.biUnion P.path = T := by
    ext e
    simp [P.cover e]
  have hd : (↑(univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint P.path := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun _ hi hj ↦ hij (P.unique hi hj)
  rw [← prod_biUnion hd, hU]

/-- The number of data levels on a given coherent sector. -/
def payload (m K R : ℕ+) (z : Sector c) : ℕ+ := m * ∏ i, letter K R (z i)

theorem total_payload (m K R : ℕ+) (c : ℕ) :
    ∑ z : Sector c, (payload m K R z).val = (m * (K + R) ^ c).val := by
  have h (z : Sector c) : (payload m K R z).val = m.val * ∏ i, (letter K R (z i)).val := by
    rw [payload, PNat.mul_coe]
    congr 1
    generalize (univ : Finset (Fin c)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [prod_insert hi, prod_insert hi, PNat.mul_coe, ih]
  simp_rw [h]
  rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ : Fin c ↦ Bool)
    (fun _ b ↦ (letter K R b).val)]
  simp [letter, add_comm]

private theorem shape_payload (v : V) (m K R : ℕ+) :
    (slot v (fun _ ↦ m) * ∏ i : Fin c, slot v (fun z : Sector c ↦ letter K R (z i))) =
      slot v (payload m K R) := by
  funext u z
  by_cases hv : u = v <;> simp [slot, Finset.prod_apply, hv, payload]

variable [Fintype E]

private theorem cut_slots (P : Strands H s t T c) (g : E → V) (q : E → ℕ+) :
    (∏ i, ∏ e ∈ P.path i, slot (g e) (cutSlot (layout P) e (q e))) =
      ∏ e, slot (g e) (cutSlot (layout P) e (q e)) := by
  rw [group_paths]
  apply prod_subset (subset_univ _)
  intro e _ he
  have h : cutSlot (layout P) e (q e) = 1 := by
    funext z
    simp [cutSlot, layout, he]
  rw [h, slot, Pi.mulSingle_one]

/-- Assemble all carriers and the common input register. The equation
for prices restores the saved factors and charges exactly one full
letter on each active edge. -/
theorem around (P : Strands H s t T c) (m R : ℕ+) (q : E → ℕ+) {K : ℕ+}
    (hk : (∏ e, q e) ∣ K) :
    ∃ r : Price E,
      Around (layout P) (slot s (payload m K R)) (slot t (payload m K R))
        (start (layout P) m q) (finish (layout P) m q) r ∧
      r * (∏ e ∈ T, pay e (letter (q e) 1)) = ∏ e ∈ T, pay e (letter K R) := by
  have each (i : Fin c) := around_path (L := layout P) (σ := fun z ↦ z i)
    (R := R) (P.follows i) (fun _ he ↦ flag_on P he)
    (fun z w he ↦ congrFun (he.1 (.inr rfl)) i) q
    ((prod_dvd_prod_of_subset _ _ q (subset_univ (P.path i))).trans hk)
  choose r hr hp using each
  have h := Around.prod univ (fun i _ ↦ hr i)
  let a := fun _ : Sector c ↦ m
  have hi : Visible (layout P) (slot s a) := .terminal (.inl rfl) _
  have ho : Visible (layout P) (slot t a) := .terminal (.inr rfl) _
  have ht := (Around.insert hi ho).parallel h
  refine ⟨∏ i, r i, ?_, ?_⟩
  · simp only [a, one_mul, Function.comp_def, shape_payload, cut_slots] at ht
    exact ht
  have hprice := prod_congr (s₁ := univ) (s₂ := univ) rfl fun i _ ↦ hp i
  rw [prod_mul_distrib, group_paths P, group_paths P] at hprice
  exact hprice

end Assembly


section Routing

/-- Required dimension of the distributed pair. On an active edge
the two summands are orthogonal, so the price is their sum. -/
def spent (T : Finset E) (r : Price E) (e : E) : ℕ+ :=
  if e ∈ T then r e false + r e true else r e true

variable {H G : E → V × V} {T : Finset E} {c : ℕ} {d p q : E → ℕ+} {k m : ℕ+}

private theorem pay_at (T : Finset E) (r : E → Bool → ℕ+) (e : E) (b : Bool) :
    (∏ i ∈ T, pay i (r i)) e b = if e ∈ T then r e b else 1 := by
  rw [Finset.prod_apply]
  by_cases he : e ∈ T
  · rw [prod_eq_single_of_mem e he, ite_eq_left he]
    · simp [pay]
    intro i _ hi
    simp [pay, Ne.symm hi]
  rw [prod_eq_one, ite_eq_right he]
  · rfl
  intro i hi
  have h : e ≠ i := by rintro rfl; exact he hi
  simp [pay, h]

/-- The two controls on a path pay for both the forward carrier and
the quantum registers of the constant circuit. -/
theorem spent_le (P : Partition T d p q k) {r : Price E}
    (hr : r * (∏ e ∈ T, pay e (letter (q e) 1)) = ∏ e ∈ T, pay e (letter P.K P.R)) :
    spent T (r * constantPrice p q) ≤ scale d k := by
  intro e
  have h (b : Bool) : r e b * (if e ∈ T then letter (q e) 1 b else 1) =
      if e ∈ T then letter P.K P.R b else 1 := by
    have he := congrFun (congrFun hr e) b
    rw [Pi.mul_apply, Pi.mul_apply, pay_at T (fun i ↦ letter (q i) 1),
      pay_at T (fun _ ↦ letter P.K P.R)] at he
    exact he
  have hf := h false
  have ht := h true
  by_cases he : e ∈ T
  · simp only [ite_eq_left he, letter, Bool.false_eq_true, ite_false, ite_true,
      mul_one] at hf ht
    have hb : r e false = P.L e := by
      apply mul_right_cancel (b := q e)
      exact hf.trans ((P.group e).trans (mul_comm _ _))
    simp only [spent, he, ite_true, Pi.mul_apply, constantPrice, Bool.false_eq_true,
      ite_false, mul_one, hb, ht]
    apply le_trans _ (P.active e he)
    rw [mul_add, mul_comm (P.L e), mul_left_comm P.R (p e)]
  simp only [ite_eq_right he, mul_one] at ht
  simpa only [spent, scale, he, ite_false, Pi.mul_apply, ht, one_mul, constantPrice,
    ite_true] using P.resting e he

/-- A finite coherent circuit with local controls. The flags are sent
along the specified edge-disjoint trails before any data moves. -/
structure Routing (G : E → V × V) (d : E → ℕ+) (s t : V) (M : ℕ+) where
  orientation : E → V × V
  orients : Orients G orientation
  active : Finset E
  count : ℕ
  paths : Strands orientation s t active count
  width : Sector count → ℕ+
  total : ∑ z, (width z).val = M.val
  price : Price E
  budget : spent active price ≤ d
  program : Program (layout paths) (slot s width) (slot t width) price

/-- A dimension-flow route between single terminals is a special
coherent program with no active flags. -/
theorem Routing.of_route
    (h : Route G d (Pi.mulSingle s m) (Pi.mulSingle t m)) :
    Nonempty (Routing G d s t m) := by
  let P : Strands G s t ∅ 0 :=
    ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, fun {_ i} ↦ i.elim0⟩
  obtain ⟨r, hr, hf⟩ := Runs.of_route (layout P) h
  rw [fixed_single, fixed_single] at hf
  obtain ⟨f⟩ := hf
  refine ⟨G, fun _ ↦ .inl rfl, ∅, 0, P, fun _ ↦ m, ?_, r, ?_, f⟩
  · simp [Sector]
  intro e
  simpa only [spent, notMem_empty, ite_false] using hr e true

variable [Fintype E]

/-- Assemble one circuit from an exponent flow and any compatible
choice of constant wires. -/
theorem routing (ho : Orients G H) (P : Strands H s t T c)
    (hb : Balanced H (Pi.mulSingle s m) (Pi.mulSingle t m) p q)
    (b : Partition T d p q k) (hk : (∏ e, q e) ∣ b.K) :
    Nonempty (Routing G (scale d k) s t (m * k ^ c)) := by
  obtain ⟨r, hr, he⟩ := around P m b.R q hk
  obtain ⟨f⟩ := hr.run (constants (L := layout P) hb)
  refine ⟨H, ho, T, c, P, payload m b.K b.R, ?_, _, spent_le b he, f⟩
  rw [total_payload, ← b.parts]

open Filter

/-- The entire minimum-cut dimension admits coherent routing for
every sufficiently large common multiplier. -/
theorem eventually_routing [Fintype V] (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ k : ℕ+ in atTop, Nonempty (Routing G (scale d k) s t (minCut G (scale d k) hst)) := by
  obtain ⟨m, c, h⟩ := minCut_monomial G d hst
  have hf : ∀ᶠ k : ℕ+ in atTop, Feasible G (scale d k)
      (profile (Pi.mulSingle s m) (Pi.single s c) k)
      (profile (Pi.mulSingle t m) (Pi.single t c) k) := by
    filter_upwards [h] with k hk
    rw [profile_single, profile_single, feasible_single_iff _ _ hst, hk]
  obtain ⟨H, T, p, q, ho, hu, hb, hc⟩ := exists_scaled_flow hf
  obtain ⟨P⟩ := hu.strands_single
  filter_upwards [h, hc.eventually_partition] with k hcut hpart
  obtain ⟨b, hk⟩ := hpart
  rw [hcut]
  exact routing ho P hb b hk

end Routing
end QuantumCircuit.Coherent
