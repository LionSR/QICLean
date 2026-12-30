/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Algebra.DimensionFlow.Ports

/-!
# Local tensors with permutation support at a common multiplier

The closed reversible network can be written using one local predicate
per vertex. Values on nonincident edges have no effect on the predicate.
For monomial external dimensions the cut conditions at all large
multipliers suffice for the relation to be the graph of a permutation.
-/

@[expose] public section

noncomputable section

open Filter

namespace DimensionFlow

variable {V E : Type} {G H : E → V × V} {p q d : E → ℕ+} {T : Finset E}
  {A B : V → ℕ+} {a b : V → ℕ} {k : ℕ+}

/-- One basis index on every edge of a network. -/
abbrev Labels (d : E → ℕ+) := (i : E) → Fin (d i)

namespace Partition

variable (s : Partition T d p q k)

/-- The two sides read the forward and backward registers and, on
active edges only, one letter. -/
abbrev Test (i : E) := Fin (scale d k i) → Register (p i) → Register (q i) →
  (i ∈ T → Letter s.K s.R) → Prop

private theorem pad {ι α : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι ≤ n)
    (P : ι → α → Prop) :
    ∃ Q : Fin n → α → Prop, ∀ x y, (∃ j, Q j x ∧ Q j y) ↔ ∃ i, P i x ∧ P i y := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := ι) (β := Fin n) (by rwa [Fintype.card_fin])
  refine ⟨fun j x ↦ ∃ i, f i = j ∧ P i x, fun x y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨i, rfl, hi⟩, ⟨i', he, hi'⟩⟩
    cases f.injective he
    exact ⟨_, hi, hi'⟩
  rintro ⟨i, hi, hi'⟩
  exact ⟨_, ⟨i, rfl, hi⟩, ⟨i, rfl, hi'⟩⟩

variable [DecidableEq E]

/-- Pairing the two endpoint tests enforces precisely one edge operation.
Here `u`, `x` and `y` are the forward register, backward register and letter
leaving the vertex maps, with primes denoting the delivered values. -/
def Correct (i : E) (W : s.Test i) : Prop :=
  ∀ u u' x x' y y', (∃ j, W j u x' y ∧ W j u' x y') ↔ u = u' ∧
    if hi : i ∈ T then Letter.move (s.divide i) (x, y hi) = (x', y' hi) else x = x'

theorem exists_test (i : E) : ∃ W : s.Test i, s.Correct i W := by
  by_cases hi : i ∈ T
  · obtain ⟨W, hw⟩ := pad (s.card_activeLabel i hi)
      (fun j (z : Register (p i) × Register (q i) × Letter s.K s.R) ↦
        z.1 = j.1 ∧ Letter.Accepts (s.divide i) z.2.1 z.2.2 j.2)
    refine ⟨fun j u x y ↦ W j (u, x, y hi), fun u u' x x' y y' ↦ ?_⟩
    rw [dite_eq_left hi, hw, ← Letter.accepts_iff]
    constructor
    · rintro ⟨⟨t, j⟩, ⟨hu, hj⟩, ⟨hv, hj'⟩⟩
      exact ⟨hu.trans hv.symm, j, hj, hj'⟩
    rintro ⟨rfl, j, hj, hj'⟩
    exact ⟨⟨u, j⟩, ⟨rfl, hj⟩, ⟨rfl, hj'⟩⟩
  have hh : Fintype.card (Register (p i) × Register (q i)) ≤ (scale d k i).val := by
    rw [Fintype.card_prod, Register.card, Register.card]
    exact s.resting i hi
  obtain ⟨W, hw⟩ := pad hh (fun j z ↦ z = j)
  refine ⟨fun j u x _ ↦ W j (u, x), fun u u' x x' y y' ↦ ?_⟩
  rw [dite_eq_right hi, hw]
  simp [eq_comm]

variable {s} {W : ∀ i, s.Test i}

/-- Existentially summing one label per edge is equivalent to
applying all exchanges in parallel. -/
theorem cross_iff (hw : ∀ i, s.Correct i (W i))
    (z z' : Internal p q T (Letter s.K s.R)) :
    (∃ l : Labels (scale d k), ∀ i,
      W i (l i) (z.1.1 i) (z'.1.2 i) (fun hi ↦ z.2 ⟨i, hi⟩) ∧
      W i (l i) (z'.1.1 i) (z.1.2 i) (fun hi ↦ z'.2 ⟨i, hi⟩)) ↔ s.cross z = z' := by
  rw [← Classical.skolem (p := fun i (l : Fin (scale d k i)) ↦
    W i l (z.1.1 i) (z'.1.2 i) (fun hi ↦ z.2 ⟨i, hi⟩) ∧
    W i l (z'.1.1 i) (z.1.2 i) (fun hi ↦ z'.2 ⟨i, hi⟩))]
  unfold Correct at hw
  simp_rw [hw]
  constructor
  · intro h
    refine Prod.ext (Prod.ext (funext fun i ↦ (h i).1) ?_) ?_
    · funext i
      have hi := (h i).2
      by_cases he : i ∈ T
      · rw [dite_eq_left he] at hi
        simpa only [cross, dite_eq_left he] using congrArg Prod.fst hi
      simpa only [cross, dite_eq_right he] using hi
    funext i
    have hi := (h i.val).2
    rw [dite_eq_left i.property] at hi
    exact congrArg Prod.snd hi
  rintro rfl i
  refine ⟨rfl, ?_⟩
  by_cases hi : i ∈ T
  · simp only [dite_eq_left hi, cross]
  simp only [dite_eq_right hi, cross]

end Partition

/-- A family of entries, with one input and one output leg at each vertex. -/
abbrev Entries (d : E → ℕ+) (A B : V → ℕ+) (R : Type) :=
  (v : V) → Fin (A v) → Fin (B v) → Labels d → R

/-- The entry can only use bond indices at incident edges. -/
def Incident {R : Type} (G : E → V × V) (F : Entries d A B R) : Prop :=
  ∀ v x y l l', (∀ i, (G i).1 = v ∨ (G i).2 = v → l i = l' i) →
    F v x y l = F v x y l'

/-- A network of local predicates whose joint support is the graph
of a permutation. There may be several internal assignments per input. -/
def Permutes (G : E → V × V) (d : E → ℕ+) (A B : V → ℕ+) : Prop :=
  ∃ F : Entries d A B Prop, Incident G F ∧ ∃ f : Labels A ≃ Labels B,
    ∀ x y, (∃ l, ∀ v, F v (x v) (y v) l) ↔ f x = y

theorem Orients.incident {R : Type} {F : Entries d A B R} (ho : Orients G H)
    (hf : Incident H F) : Incident G F := by
  intro v x y l l' he
  refine hf _ _ _ _ _ (fun i hi ↦ he i ?_)
  rcases ho i with h | h
  · rwa [h] at hi
  rw [h] at hi
  exact hi.symm

theorem Orients.permutes (ho : Orients G H) (hf : Permutes H d A B) :
    Permutes G d A B := by
  obtain ⟨F, h, hf⟩ := hf
  exact ⟨F, ho.incident h, hf⟩

namespace Partition

variable (s : Partition T d p q k)

/-- Regroup the external factors of one vertex into its prescribed alphabet. -/
def index (A : V → ℕ+) (a : V → ℕ) (v : V) :
    Register (A v) × (Fin (a v) → Letter s.K s.R) ≃ Fin (profile A a k v) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Register.card, Fintype.card_fun, Fintype.card_fin,
      Letter, Fintype.card_sum, profile, PNat.mul_coe, PNat.pow_coe, s.parts, PNat.add_coe])

/-- Joint relabelling of all external legs. -/
def boundary (A : V → ℕ+) (a : V → ℕ) :
    Boundary A a (Letter s.K s.R) ≃ Labels (profile A a k) where
  toFun x v := s.index A a v (x.1 v, x.2 v)
  invFun y := (fun v ↦ ((s.index A a v).symm (y v)).1,
    fun v ↦ ((s.index A a v).symm (y v)).2)
  left_inv x := by apply Prod.ext <;> funext v <;> simp
  right_inv y := by funext v; simp

variable [DecidableEq V] [Fintype E] (h : Balanced H A B p q)
  (r : Pairing H T a b) (W : ∀ i, s.Test i)

/-- The constraint for one vertex when all input and output port
values have already been specified. -/
def valid (v : V) (x : Fin (profile A a k v)) (y : Fin (profile B b k v))
    (l : Labels (scale d k))
    (u : Ports A a (dst H) (src H) p q T (Letter s.K s.R) v)
    (w : Ports B b (src H) (dst H) p q T (Letter s.K s.R) v) : Prop :=
  s.index A a v (u.1.1, fun j ↦ u.2 (.inl j)) = x ∧
  s.index B b v (w.1.1, fun j ↦ w.2 (.inl j)) = y ∧
  (∀ i (hi : src H i = v), W i (l i) (w.1.2.1 ⟨i, hi⟩) (u.1.2.2 ⟨i, hi⟩)
    (fun ht ↦ w.2 (.inr ⟨⟨i, ht⟩, hi⟩))) ∧
  (∀ i (hi : dst H i = v), W i (l i) (u.1.2.1 ⟨i, hi⟩) (w.1.2.2 ⟨i, hi⟩)
    (fun ht ↦ u.2 (.inr ⟨⟨i, ht⟩, hi⟩)))

/-- Hide the port variables locally, imposing the vertex gate. -/
def test : Entries (scale d k) (profile A a k) (profile B b k) Prop :=
  fun v x y l ↦ ∃ u, s.valid W v x y l u (h.gate r _ v u)

theorem incident : Incident H (s.test h r W) := by
  intro v x y l l' he
  apply propext
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr
  · refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
    rw [he i (.inl hi)]
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rw [he i (.inr hi)]


variable [DecidableEq E] {W}

omit [DecidableEq V] [Fintype E] in
/-- Once grouped by endpoint, the tests jointly impose the external
values and the edge exchanges. -/
private theorem valid_iff (hw : ∀ i, s.Correct i (W i))
    (x : Labels (profile A a k)) (y : Labels (profile B b k))
    (u : Boundary A a (Letter s.K s.R) × Internal p q T (Letter s.K s.R))
    (w : Boundary B b (Letter s.K s.R) × Internal p q T (Letter s.K s.R)) :
    (∃ l, ∀ v, s.valid W v (x v) (y v) l
      (DimensionFlow.group A a (dst H) (src H) p q T _ u v)
      (DimensionFlow.group B b (src H) (dst H) p q T _ w v)) ↔
      s.boundary A a u.1 = x ∧ s.boundary B b w.1 = y ∧ s.cross w.2 = u.2 := by
  rw [← cross_iff hw]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨funext fun v ↦ (hl v).1, funext fun v ↦ (hl v).2.1, l, fun i ↦
      ⟨(hl (src H i)).2.2.1 i rfl, (hl (dst H i)).2.2.2 i rfl⟩⟩
  rintro ⟨rfl, rfl, l, hl⟩
  refine ⟨l, fun v ↦ ⟨rfl, rfl, ?_, ?_⟩⟩
  · rintro i rfl
    exact (hl i).1
  rintro i rfl
  exact (hl i).2

/-- Enforcing all local constraints is exactly the internal fixed
point condition for the parallel update. -/
theorem test_iff (hw : ∀ i, s.Correct i (W i))
    (x : Labels (profile A a k)) (y : Labels (profile B b k)) :
    (∃ l, ∀ v, s.test h r W v (x v) (y v) l) ↔
    ∃ z, s.update h r ((s.boundary A a).symm x, z) = ((s.boundary B b).symm y, z) := by
  have aux (l : Labels (scale d k)) :
      (∀ v, s.test h r W v (x v) (y v) l) ↔
      ∃ u : (v : V) → Ports A a (dst H) (src H) p q T (Letter s.K s.R) v,
      ∀ v, s.valid W v (x v) (y v) l (u v) (h.gate r _ v (u v)) :=
    Classical.skolem (p := fun v u ↦ s.valid W v (x v) (y v) l u (h.gate r _ v u))
  simp_rw [aux]
  rw [exists_comm,
    (DimensionFlow.group A a (dst H) (src H) p q T (Letter s.K s.R)).surjective.exists]
  have step (u : Boundary A a (Letter s.K s.R) × Internal p q T (Letter s.K s.R)) (v : V) :
      h.gate r _ v (DimensionFlow.group A a (dst H) (src H) p q T _ u v) =
        DimensionFlow.group B b (src H) (dst H) p q T _ (h.vertices r _ u) v := by
    rw [Balanced.vertices, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.apply_symm_apply]
    rfl
  simp_rw [step, s.valid_iff hw]
  constructor
  · rintro ⟨⟨u, z⟩, hx, hy, hz⟩
    refine ⟨z, ?_⟩
    rw [← hx, Equiv.symm_apply_apply, ← hy, Equiv.symm_apply_apply]
    exact Prod.ext rfl hz
  rintro ⟨z, hz⟩
  refine ⟨(_, z), (s.boundary A a).apply_symm_apply x, ?_, congrArg Prod.snd hz⟩
  exact (s.boundary B b).eq_symm_apply.mp (congrArg Prod.fst hz)

omit [DecidableEq E] in
/-- The combined network has an exact permutation as its support. -/
theorem permutes [Finite V] (s : Partition T d p q k) (h : Balanced H A B p q)
    (hu : UnitFlow H T (excess a b)) :
    Permutes H (scale d k) (profile A a k) (profile B b k) := by
  classical
  choose W hw using s.exists_test
  obtain ⟨f, hf⟩ := s.permutation h hu.pairing hu
  refine ⟨s.test h hu.pairing W, s.incident h hu.pairing W,
    ((s.boundary A a).symm.trans f).trans (s.boundary B b), fun x y ↦ ?_⟩
  rw [s.test_iff h hu.pairing hw, hf]
  exact (s.boundary B b).eq_symm_apply

end Partition

/-- For monomial profiles, eventual cut feasibility implies permutation
support at every large multiplier. All local tensors can be zero-one. -/
theorem eventually_permutes [DecidableEq V] [Fintype V] [Fintype E]
    (hf : ∀ᶠ k : ℕ+ in atTop, Feasible G (scale d k) (profile A a k) (profile B b k)) :
    ∀ᶠ k : ℕ+ in atTop, Permutes G (scale d k) (profile A a k) (profile B b k) := by
  obtain ⟨H, T, p, q, ho, hu, hb, hc⟩ := exists_scaled_flow hf
  filter_upwards [hc.eventually_partition] with k hk
  obtain ⟨s, _⟩ := hk
  exact ho.permutes (s.permutes hb hu)

end DimensionFlow
