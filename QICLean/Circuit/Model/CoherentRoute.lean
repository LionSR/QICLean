/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Algebra.DimensionFlow.Circulation
public import QICLean.Algebra.DimensionFlow.Strands
public import QICLean.Channel.Entanglement.Repeater.ClosedWire
public import QICLean.Channel.Entanglement.Repeater.OneWay

/-!
# Routing under coherent sector control

The flag on each edge has already been distributed coherently to its
two endpoints. These flags stay unchanged throughout the program.
An edge has two conditional prices, one for each possible value of its
flag. A profile gives the local dimension in each sector. It must be
determined by the flags held locally.

A walk carries one additional register around a circuit. Whenever a
backward step is omitted, that register becomes a local output and a
new local input takes its place. The Bell measurement at the base of
the walk has the same distribution with any set of omitted steps.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.Coherent

open DimensionFlow Finset

variable {V E Z : Type} [DecidableEq V] [DecidableEq E]

/-- Dimensions conditional on the coherent sector. -/
abbrev Shape (V Z : Type) := V → Z → ℕ+

/-- Two prices per edge. Only the price at the available flag matters
when the flag is constant. -/
abbrev Price (E : Type) := E → Bool → ℕ+

/-- Input, output, and conditional edge charges. -/
abbrev Bill (V E Z : Type) := Shape V Z × Shape V Z × Price E

/-- An ordered pair of endpoints per edge and one bit per edge. The
source and the final receiver hold complete copies of the sector. -/
structure Layout (V E Z : Type) where
  edge : E → V × V
  flag : E → Z → Bool
  source : V
  sink : V

/-- One local register, with all other dimensions equal to one. -/
abbrev slot (v : V) (n : Z → ℕ+) : Shape V Z := Pi.mulSingle v n

/-- A conditional charge on a single edge. -/
abbrev pay (e : E) (n : Bool → ℕ+) : Price E := Pi.mulSingle e n

variable (L : Layout V E Z)

/-- Two sectors are indistinguishable at a vertex if all its local
flags agree. The two terminals know the entire sector. -/
def Same (v : V) (z w : Z) : Prop :=
  (v = L.source ∨ v = L.sink → z = w) ∧
    ∀ e, v = (L.edge e).1 ∨ v = (L.edge e).2 → L.flag e z = L.flag e w

/-- The number of levels is known from the local flags. -/
def Visible (a : Shape V Z) : Prop := ∀ v z w, Same L v z w → a v z = a v w

variable {L} {a b c d : Shape V Z} {u v w : V} {x y : Bill V E Z}
  {p : ℕ+} {r q : Price E}

namespace Visible

omit [DecidableEq V] [DecidableEq E] in
theorem one (L : Layout V E Z) : Visible L 1 := fun _ _ _ _ ↦ rfl

omit [DecidableEq V] [DecidableEq E] in
theorem mul (h : Visible L a) (k : Visible L b) : Visible L (a * b) :=
  fun v z w he ↦ congrArg₂ (· * ·) (h v z w he) (k v z w he)

omit [DecidableEq E] in
theorem single (v : V) (m : Z → ℕ+) (h : ∀ z w, Same L v z w → m z = m w) :
    Visible L (slot v m) := by
  intro u z w he
  by_cases hu : u = v
  · subst u
    simpa only [slot, Pi.mulSingle_eq_same] using h z w he
  simp only [slot, Pi.mulSingle_eq_of_ne hu, Pi.one_apply]

omit [DecidableEq E] in
theorem terminal (h : v = L.source ∨ v = L.sink) (m : Z → ℕ+) : Visible L (slot v m) :=
  single v m fun _ _ he ↦ congrArg m (he.1 h)

omit [DecidableEq E] in
theorem endpoint (e : E) (h : v = (L.edge e).1 ∨ v = (L.edge e).2) (m : Bool → ℕ+) :
    Visible L (slot v (m ∘ L.flag e)) := single v _ fun _ _ he ↦ congrArg m (he.2 e h)

end Visible

/-- A permanent link carries the token at the same cost in every sector. -/
def forward (Z : Type) (e : E) (p : ℕ+) : Bill V E Z :=
  (1, 1, pay e fun _ ↦ p)

/-- A reverse link is used on the true flag. On the false flag there
is a data input at the tail and a data output at the head. -/
def reverse (L : Layout V E Z) (e : E) (p : ℕ+) : Bill V E Z :=
  (slot (L.edge e).1 (fun z ↦ if L.flag e z then 1 else p),
   slot (L.edge e).2 (fun z ↦ if L.flag e z then 1 else p),
   pay e (fun i ↦ if i then p else 1))

/-- Always exchange the carried register with a data register. The
current register stays at the first vertex as an output. The next
register starts as an input at the second vertex. -/
def exchange (E Z : Type) (u v : V) (p : ℕ+) : Bill V E Z :=
  (slot v (fun _ ↦ p), slot u (fun _ ↦ p), 1)

/-- One token flows through this walk. An exchange only changes which
register plays that role and needs no communication. -/
inductive Walk (L : Layout V E Z) (p : ℕ+) : V → V → Bill V E Z → Type
  | send (e : E) :
      Walk L p (L.edge e).1 (L.edge e).2 (forward Z e p)
  | back (e : E) :
      Walk L p (L.edge e).2 (L.edge e).1 (reverse L e p)
  | swap (u v : V) :
      Walk L p u v (exchange E Z u v p)
  | join {u v w : V} {x y : Bill V E Z} : Walk L p u v x → Walk L p v w y → Walk L p u w (x * y)

theorem Walk.visible (h : Walk L p u v x) : Visible L x.1 ∧ Visible L x.2.1 := by
  induction h with
  | send => exact ⟨.one _, .one _⟩
  | back e =>
    let m : Bool → ℕ+ := fun i ↦ if i then 1 else p
    exact ⟨.endpoint e (.inl rfl) m, .endpoint e (.inr rfl) m⟩
  | swap => exact ⟨.single _ _ (fun _ _ _ ↦ rfl), .single _ _ (fun _ _ _ ↦ rfl)⟩
  | join _ _ hx hy => exact ⟨hx.1.mul hy.1, hx.2.mul hy.2⟩

/-- The two fixed registers of a dimension exchange. -/
abbrev jointSlots (Z : Type) (w : V × V) (m n : ℕ+) : Shape V Z :=
  slot w.1 (fun _ ↦ m) * slot w.2 (fun _ ↦ n)

/-- A fixed one-way exchange used identically on all sectors.
The transmitted register has size `s`. Every measured branch is
a scalar multiple of an isometry of the two endpoint registers. -/
structure EdgeCode (m n s : ℕ+) where
  write : Matrix (Fin n × Fin s) (Fin m) ℂ
  read : Fin n × Fin n → Matrix (Fin m) (Fin s × Fin n) ℂ
  unit : Fin n × Fin n → Matrix (Fin n × Fin m) (Fin m × Fin n) ℂ
  first : write.IsIsometry
  last : Kraus.IsTP read
  iso : ∀ i, (unit i).IsIsometry
  factor : ∀ i, QuantumInfo.Repeater.handoff write (read i) = (n.val : ℂ)⁻¹ • unit i

/-- Circuits after the coherent distribution of the flags and the link
resources. A send is an ideal transfer of a register of the indicated
dimension. A loop starts with a newly prepared local pair and ends
with the specified local measurement. -/
inductive Program (L : Layout V E Z) : Shape V Z → Shape V Z → Price E → Type
  | idle {a : Shape V Z} : Visible L a → Program L a a 1
  | send (e : E) (m : Bool → ℕ+) :
      Program L (slot (L.edge e).1 (m ∘ L.flag e)) (slot (L.edge e).2 (m ∘ L.flag e))
        (pay e m)
  | trade (e : E) {m n s : ℕ+} : EdgeCode m n s →
      Program L (jointSlots Z (L.edge e) m n) (jointSlots Z (L.edge e) n m) (pay e fun _ ↦ s)
  | loop {p : ℕ+} {v : V} {x : Bill V E Z} :
      Walk L p v v x → QuantumInfo.Repeater.FlatBell (Fin p) →
        Program L x.1 x.2.1 x.2.2
  | parallel {a b c d : Shape V Z} {r q : Price E} : Program L a b r → Program L c d q →
      Program L (a * c) (b * d) (r * q)
  | seq {a b c : Shape V Z} {r q : Price E} :
      Program L a b r → Program L b c q → Program L a c (r * q)

theorem Program.visible (h : Program L a b r) : Visible L a ∧ Visible L b := by
  induction h with
  | idle h => exact ⟨h, h⟩
  | send e m => exact ⟨.endpoint e (.inl rfl) m, .endpoint e (.inr rfl) m⟩
  | trade =>
    exact ⟨.mul (.single _ _ (fun _ _ _ ↦ rfl)) (.single _ _ (fun _ _ _ ↦ rfl)),
      .mul (.single _ _ (fun _ _ _ ↦ rfl)) (.single _ _ (fun _ _ _ ↦ rfl))⟩
  | loop h => exact h.visible
  | parallel _ _ hx hy => exact ⟨hx.1.mul hy.1, hx.2.mul hy.2⟩
  | seq _ _ hx hy => exact ⟨hx.1, hy.2⟩

/-- Existence of a circuit with the indicated interface. -/
abbrev Runs (L : Layout V E Z) (a b : Shape V Z) (r : Price E) :=
  Nonempty (Program L a b r)

namespace Runs

theorem one (L : Layout V E Z) : Runs L 1 1 1 := ⟨.idle (.one _)⟩

theorem parallel (h : Runs L a b r) (k : Runs L c d q) :
    Runs L (a * c) (b * d) (r * q) :=
  h.elim fun f ↦ k.elim fun g ↦ ⟨.parallel f g⟩

theorem seq (h : Runs L a b r) (k : Runs L b c q) : Runs L a c (r * q) :=
  h.elim fun f ↦ k.elim fun g ↦ ⟨.seq f g⟩

theorem prod {I : Type} (S : Finset I) {a b : I → Shape V Z} {r : I → Price E}
    (h : ∀ i ∈ S, Runs L (a i) (b i) (r i)) :
    Runs L (∏ i ∈ S, a i) (∏ i ∈ S, b i) (∏ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact one _
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).parallel (ih fun j hj ↦ h _ (mem_insert_of_mem hj))

end Runs


section Constants

open Circulation

private abbrev Link (L : Layout V E Z) (u v : V) (p : ℕ+) (x : Bill V E Z) :=
  Nonempty (Walk L p u v x)

private theorem forward_family (L : Layout V E Z) (e : E) (p : ℕ+) :
    Family (Link L) (Pi.mulSingle (L.edge e).1 p) (Pi.mulSingle (L.edge e).2 p)
      (forward Z e p) := by
  apply Family.single _ _ _ (forward Z e)
  · simp [forward, pay, show (fun _ : Bool ↦ (1 : ℕ+)) = 1 from rfl, Prod.one_eq_mk]
  · intro x y
    simp only [forward, pay, Prod.mk_mul_mk, one_mul]
    exact congrArg (fun a ↦ (1, 1, a))
      (Pi.mulSingle_mul (f := fun _ : E ↦ Bool → ℕ+) e (fun _ ↦ x) (fun _ ↦ y))
  exact fun _ _ ↦ ⟨.send e⟩

private theorem reverse_family (L : Layout V E Z) (e : E) (p : ℕ+) :
    Family (Link L) (Pi.mulSingle (L.edge e).2 p) (Pi.mulSingle (L.edge e).1 p)
      (reverse L e p) := by
  apply Family.single _ _ _ (reverse L e)
  · simp [reverse, slot, pay, show (fun _ : Bool ↦ (1 : ℕ+)) = 1 from rfl,
      show (fun _ : Z ↦ (1 : ℕ+)) = 1 from rfl, Prod.one_eq_mk]
  · intro x y
    have hr : (fun z ↦ if L.flag e z then (1 : ℕ+) else x * y) =
        (fun z ↦ if L.flag e z then 1 else x) * fun z ↦ if L.flag e z then 1 else y := by
      funext z
      simp only [Pi.mul_apply]
      split <;> simp
    have hp : (fun i : Bool ↦ if i then x * y else (1 : ℕ+)) =
        (fun i : Bool ↦ if i then x else 1) * fun i ↦ if i then y else 1 := by
      funext i
      cases i <;> simp
    simp only [reverse, slot, pay, hr, hp, Pi.mulSingle_mul, Prod.mk_mul_mk]
  exact fun _ _ ↦ ⟨.back e⟩

private theorem exchange_family (L : Layout V E Z) (u v : V) (p : ℕ+) :
    Family (Link L) (Pi.mulSingle u p) (Pi.mulSingle v p) (exchange E Z u v p) := by
  apply Family.single _ _ _ (exchange E Z u v)
  · simp [exchange, slot, show (fun _ : Z ↦ (1 : ℕ+)) = 1 from rfl, Prod.one_eq_mk]
  · intro x y
    have h : (fun _ : Z ↦ x * y) = (fun _ : Z ↦ x) * fun _ ↦ y := rfl
    simp only [exchange, slot, h, Pi.mulSingle_mul, Prod.mk_mul_mk, one_mul]
  exact fun _ _ ↦ ⟨.swap u v⟩

/-- The data registers that a broken reverse link makes available
at its intended destination. -/
def cutSlot (L : Layout V E Z) (e : E) (d : ℕ+) (z : Z) : ℕ+ :=
  if L.flag e z then 1 else d

/-- Conditional cost of the constant wires. -/
def constantPrice (p q : E → ℕ+) : Price E := fun e i ↦ p e * if i then q e else 1

variable [Fintype E]

/-- The constant data input plus the local registers freed by
the broken links. -/
def start (L : Layout V E Z) (m : ℕ+) (q : E → ℕ+) : Shape V Z :=
  slot L.source (fun _ ↦ m) * ∏ e, slot (L.edge e).1 (cutSlot L e (q e))

/-- The constant data output plus the local registers to be put back
on the remaining parts of the paths. -/
def finish (L : Layout V E Z) (m : ℕ+) (q : E → ℕ+) : Shape V Z :=
  slot L.sink (fun _ ↦ m) * ∏ e, slot (L.edge e).2 (cutSlot L e (q e))

private theorem constant_price_eq (p q : E → ℕ+) :
    (∏ e, pay e (fun _ ↦ p e) * pay e (fun i ↦ if i then q e else 1)) =
      constantPrice p q := by
  funext e
  rw [Finset.prod_apply, prod_eq_single_of_mem e (mem_univ _)]
  · funext i
    simp [pay, constantPrice]
  intro i _ hi
  simp [pay, Ne.symm hi]

/-- **Coherent circulation.** Every assignment of broken backward
links works with the same circuit and the same Bell measurements. -/
theorem constants {m : ℕ+} {p q : E → ℕ+}
    (h : Balanced L.edge (Pi.mulSingle L.source m) (Pi.mulSingle L.sink m) p q) :
    Runs L (start L m q) (finish L m q) (constantPrice p q) := by
  have f := h.circulation (fun e ↦ forward_family L e (p e))
    (fun e ↦ reverse_family L e (q e)) (exchange_family L L.sink L.source m)
  have j : ∀ {u v w : V} {p : ℕ+} {x y : Bill V E Z},
      p.val.Prime → Link L u v p x → Link L v w p y → Link L u w p (x * y) :=
    fun _ a b ↦ a.elim fun i ↦ b.elim fun j ↦ ⟨.join i j⟩
  let Q : Bill V E Z → Prop := fun x ↦ Runs L x.1 x.2.1 x.2.2
  have c : ∀ {v : V} {p : ℕ+} {x : Bill V E Z}, p.val.Prime → Link L v v p x → Q x := by
    rintro v d x hd ⟨w⟩
    obtain ⟨b⟩ := QuantumInfo.Repeater.FlatBell.exists_prime hd
    exact ⟨.loop w b⟩
  have hq := f.close (Q := Q) j c (.one L) (fun ha hb ↦ ha.parallel hb) rfl
  simp only [Q, forward, reverse, exchange, Prod.fst_mul, Prod.snd_mul, Prod.fst_prod,
    Prod.snd_prod, one_mul, constant_price_eq] at hq
  exact hq

end Constants

/-- A fixed profile, independent of all controls. -/
abbrev fixed (Z : Type) (a : V → ℕ+) : Shape V Z := fun t _ ↦ a t

omit [DecidableEq E] in
theorem fixed_single (Z : Type) (t : V) (m : ℕ+) :
    fixed Z (Pi.mulSingle t m) = slot t (fun _ ↦ m) := by
  funext u z
  by_cases h : u = t <;> simp [fixed, slot, h]

/-- Compile any dimension-flow route with a constant charge on each
link. The same code can also run inside a larger sector program. -/
theorem Runs.of_route (L : Layout V E Z) {d : E → ℕ+} {a b : V → ℕ+}
    (h : Route L.edge d a b) :
    ∃ r : Price E, (∀ e i, r e i ≤ d e) ∧ Runs L (fixed Z a) (fixed Z b) r := by
  induction h with
  | idle a => exact ⟨1, fun _ _ ↦ le_rfl, ⟨.idle (fun _ _ _ _ ↦ rfl)⟩⟩
  | @exchange e m n r h =>
    have hn : Nonempty (Fin n) := ⟨⟨0, n.pos⟩⟩
    have hm : Nonempty (Fin m) := ⟨⟨0, m.pos⟩⟩
    let f (k : ℕ+) := (Equiv.prodUnique (Fin k) Unit).symm
    obtain ⟨s, hs, hle, A, B, W, ha, hb, hw, hf⟩ :=
      QuantumInfo.Repeater.exchange_handoff h (f m) (f n) (f n) (f m)
    simp only [Fintype.card_fin] at hf
    let C : EdgeCode m n ⟨s, hs⟩ := ⟨A, B, W, ha, hb, hw, hf⟩
    let g : Bool → ℕ+ := fun _ ↦ ⟨s, hs⟩
    refine ⟨pay e g, ?_, ?_⟩
    · intro j i
      by_cases hj : j = e
      · subst j
        simp only [pay, Pi.mulSingle_eq_same]
        exact hle
      simp only [pay, Pi.mulSingle_eq_of_ne hj, Pi.one_apply, le_refl]
    have he (m n : ℕ+) : fixed Z (DimensionFlow.pair (L.edge e) m n) =
        jointSlots Z (L.edge e) m n := by
      unfold jointSlots
      rw [← fixed_single, ← fixed_single]
      rfl
    rw [he, he]
    exact ⟨.trade e C⟩
  | parallel _ _ ha hb =>
    obtain ⟨r, hr, f⟩ := ha
    obtain ⟨q, hq, g⟩ := hb
    exact ⟨r * q, fun e i ↦ mul_le_mul' (hr e i) (hq e i), f.parallel g⟩
  | seq _ _ ha hb =>
    obtain ⟨r, hr, f⟩ := ha
    obtain ⟨q, hq, g⟩ := hb
    exact ⟨r * q, fun e i ↦ mul_le_mul' (hr e i) (hq e i), f.seq g⟩
  | mono _ hle ha =>
    obtain ⟨r, hr, f⟩ := ha
    exact ⟨r, fun e i ↦ (hr e i).trans (hle e), f⟩

end QuantumCircuit.Coherent
